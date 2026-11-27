module

public import Cowling.Weak
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! The fractional-power poloidal barrier in the weak proof satisfies the
conductor and vacuum differential inequalities at every positive radius. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The radial part of the poloidal flux operator acts on functions of radius alone. -/
def radialFluxOp (η a : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  η * (deriv (deriv f) r - deriv f r / r) - a*r*deriv f r

/-- The radial part of the poloidal vector potential equation includes the azimuthal
Laplacian term and the zeroth order term from radial transport. -/
def radialPotentialOp (η a : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  η * (deriv (deriv f) r + deriv f r / r - f r / r^2) - a*r*deriv f r - a*f r

/-- The base barrier for poloidal flux vanishes quadratically at the axis. -/
def baseBarrier (k r : ℝ) := 1 - Real.exp (-k*r^2)

theorem baseBarrier_pos {k r : ℝ} (hk : 0 < k) (hr : 0 < r) : 0 < baseBarrier k r := by
  unfold baseBarrier
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (sq_pos_of_pos hr)))

theorem hasDerivAt_baseBarrier (k r : ℝ) :
    HasDerivAt (baseBarrier k) (2*k*r*Real.exp (-k*r^2)) r := by
  have he := ((hasDerivAt_pow 2 r).const_mul (-k)).exp
  convert! he.const_sub 1 using 1
  ring

theorem hasDerivAt_deriv_baseBarrier (k r : ℝ) :
    HasDerivAt (deriv (baseBarrier k)) ((2*k - 4*k^2*r^2)*Real.exp (-k*r^2)) r := by
  rw [show deriv (baseBarrier k) = _ from funext (fun y => (hasDerivAt_baseBarrier k y).deriv)]
  have he := ((hasDerivAt_pow 2 r).const_mul (-k)).exp
  convert! (((hasDerivAt_id' r).const_mul (2*k)).mul he) using 1
  ring

theorem radialFluxOp_baseBarrier (η a k : ℝ) {r : ℝ} (hr : 0 < r) :
    radialFluxOp η a (baseBarrier k) r = -(2*k*r^2*(2*η*k+a)*Real.exp (-k*r^2)) := by
  rw [radialFluxOp, (hasDerivAt_deriv_baseBarrier k r).deriv, (hasDerivAt_baseBarrier k r).deriv]
  field_simp
  ring

/-- This positive uniform rate uses the upper radius R and the lower diffusivity. -/
def barrierRate (η₀ A k R : ℝ) := 2*(2*η₀*k-A)*Real.exp (-k*R^2)

theorem radial_base_decay {η₀ A k R η a r : ℝ} (hk : 0 < k) (h : A < 2*η₀*k)
    (he : η₀ ≤ η) (ha : -A ≤ a) (hr : 0 < r) (hR : r ≤ R) :
    radialFluxOp η a (baseBarrier k) r ≤ -barrierRate η₀ A k R * baseBarrier k r := by
  have hu : baseBarrier k r ≤ k*r^2 := by
    unfold baseBarrier
    linarith only [Real.add_one_le_exp (-k*r^2)]
  have hc : 2*η₀*k-A ≤ 2*η*k+a := by nlinarith only [mul_le_mul_of_nonneg_right he hk.le, ha]
  have hex : Real.exp (-k*R^2) ≤ Real.exp (-k*r^2) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ((sq_le_sq₀ hr.le (hr.le.trans hR)).2 hR) (neg_nonpos.mpr hk.le))
  have hmul := mul_le_mul hc hex (Real.exp_pos _).le (by linarith : 0 ≤ 2*η*k+a)
  have hpos : 0 ≤ 2*(2*η₀*k-A)*Real.exp (-k*R^2) := by positivity
  rw [radialFluxOp_baseBarrier _ _ _ hr, barrierRate]
  nlinarith only [mul_le_mul_of_nonneg_left hu hpos,
    mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2*k*r^2 by positivity)]

/-- Raising a positive radial flux profile to a fractional power adds a nonpositive
second-derivative term wherever the diffusivity is nonnegative. -/
theorem radialFluxOp_concave_power {f : ℝ → ℝ} {r η a p : ℝ} (hr : 0 < r)
    (hpos : ∀ y > 0, 0 < f y) (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) r) (he : 0 ≤ η) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    radialFluxOp η a (fun y => f y ^ p) r ≤ p * f r ^ (p-1) * radialFluxOp η a f r := by
  have hd (y) (hy : 0 < y) := (hf y hy).hasDerivAt.rpow_const (p := p) (Or.inl (hpos y hy).ne')
  have hnear : deriv (fun y => f y ^ p) =ᶠ[𝓝 r] fun y => deriv f y * p * f y ^ (p-1) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using (hd y hy).deriv
  have hdp := (hf r hr).hasDerivAt.rpow_const (p := p-1) (Or.inl (hpos r hr).ne')
  have hdd := ((hf'.hasDerivAt.mul_const p).mul hdp).congr_of_eventuallyEq hnear
  have hbase := hpos r hr
  have hsign := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ η * p * f r ^ (p-1-1) * (deriv f r)^2 by positivity) (sub_nonpos.mpr hp')
  rw [radialFluxOp, hdd.deriv, (hd r hr).deriv, radialFluxOp]
  simp only [div_eq_mul_inv]
  linarith only [hsign]

/-- Dividing a radial flux profile by radius transforms the radial flux operator into
the vector potential operator at positive radius. -/
theorem radialPotentialOp_div_radius {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (deriv f) r) (η a : ℝ) :
    radialPotentialOp η a (fun y => f y / y) r = radialFluxOp η a f r / r := by
  have hd (y) (hy : 0 < y) := (hf y hy).hasDerivAt.fun_div (hasDerivAt_id' y) hy.ne'
  have hnear : deriv (fun y => f y/y) =ᶠ[𝓝 r] fun y => (deriv f y*y-1*f y)/y^2 := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using by simpa only [mul_one, one_mul] using (hd y hy).deriv
  have hdtop := (hf'.hasDerivAt.fun_mul (hasDerivAt_id' r)).fun_sub ((hf r hr).hasDerivAt.const_mul 1)
  have hdd := (hdtop.div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')).congr_of_eventuallyEq hnear
  have hpr := hnear.self_of_nhds
  rw [radialPotentialOp, hdd.deriv, hpr, radialFluxOp]
  field_simp
  ring

/-- The power three quarters makes the weak poloidal barrier grow as the square
root of radius near the axis, as required by the finite-energy starting estimate. -/
def weakPoloidalBarrier (k r : ℝ) : ℝ := baseBarrier k r ^ (3/4 : ℝ) / r

/-- One positive decay rate and one radial barrier work for the entire coefficient
class. In the vacuum the same radial profile is superharmonic at every positive radius. -/
theorem uniform_poloidal_barrier {η₀ A : ℝ} (hη : 0 < η₀) (hA : 0 ≤ A) (R : ℝ) :
    ∃ k rate : ℝ, 0 < k ∧ 0 < rate ∧
      (∀ r > 0, 0 < weakPoloidalBarrier k r ∧ radialPotentialOp 1 0 (weakPoloidalBarrier k) r ≤ 0) ∧
      ∀ (r η a : ℝ), 0 < r → r ≤ R → η₀ ≤ η → -A ≤ a →
        radialPotentialOp η a (weakPoloidalBarrier k) r ≤ -rate * weakPoloidalBarrier k r := by
  let k := (A+1)/(2*η₀)
  let p : ℝ := 3/4
  have hk : 0 < k := by dsimp [k]; positivity
  have hka : A < 2*η₀*k := by dsimp [k]; field_simp; linarith
  have hrate : 0 < barrierRate η₀ A k R := by unfold barrierRate; positivity
  have hp : 0 < p := by norm_num [p]
  have hp' : p ≤ 1 := by norm_num [p]
  let f := baseBarrier k
  have hf (y : ℝ) (_ : 0 < y) : DifferentiableAt ℝ f y := (hasDerivAt_baseBarrier k y).differentiableAt
  have hpos (y) (hy : 0 < y) : 0 < f y := baseBarrier_pos hk hy
  have hpow (y) (hy : 0 < y) : ContDiffAt ℝ ∞ (fun r => f r ^ p) y := by
    have hc : ContDiff ℝ ∞ f := by
      change ContDiff ℝ ∞ (fun y : ℝ => 1 - Real.exp (-k*y^2))
      fun_prop
    exact hc.contDiffAt.rpow_const_of_ne (hpos y hy).ne'
  have hred (r η a : ℝ) (hr : 0 < r) (he : 0 ≤ η) :
      radialPotentialOp η a (weakPoloidalBarrier k) r ≤
        (p * f r ^ (p-1) * radialFluxOp η a f r)/r := by
    change radialPotentialOp η a (fun y => f y ^ p / y) r ≤ _
    rw [radialPotentialOp_div_radius hr
      (fun y hy => (hpow y hy).differentiableAt (by simp))
      (((hpow r hr).derivWithin (m := ∞) (by simp)).differentiableAt (by simp))]
    exact div_le_div_of_nonneg_right (radialFluxOp_concave_power hr hpos hf
      (hasDerivAt_deriv_baseBarrier k r).differentiableAt he hp.le hp') hr.le
  refine ⟨k, p * barrierRate η₀ A k R, hk, mul_pos hp hrate, ?_, ?_⟩
  · intro r hr
    have hfr := hpos r hr
    refine ⟨div_pos (Real.rpow_pos_of_pos hfr _) hr, (hred r 1 0 hr zero_le_one).trans ?_⟩
    have hbase : radialFluxOp 1 0 f r ≤ 0 := by
      rw [radialFluxOp_baseBarrier 1 0 k hr]
      exact neg_nonpos.mpr (by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbase) hr.le
  · intro r η a hr hR he ha
    have hfr := hpos r hr
    apply (hred r η a hr (hη.le.trans he)).trans
    calc
      _ ≤ (p * f r ^ (p-1) * (-barrierRate η₀ A k R * f r))/r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (radial_base_decay hk hka he ha hr hR) (by positivity)) hr.le
      _ = _ := by
        change _ = -(p * barrierRate η₀ A k R) * (f r ^ p / r)
        rw [Real.rpow_sub_one hfr.ne']
        field_simp

/-- On a bounded range of positive radii the fractional barrier is bounded above
and below by explicit positive multiples of the square root of radius. -/
theorem weakPoloidalBarrier_sqrt_bounds {k r R : ℝ} (hk : 0 < k) (hr : 0 < r) (hR : r ≤ R) :
    (k*Real.exp (-k*R^2))^(3/4 : ℝ) * Real.sqrt r ≤ weakPoloidalBarrier k r ∧
      weakPoloidalBarrier k r ≤ k^(3/4 : ℝ) * Real.sqrt r := by
  let p : ℝ := 3/4
  have hp : 0 ≤ p := by norm_num [p]
  have hprod : Real.exp (k*r^2) * Real.exp (-k*r^2) = 1 := by
    rw [← Real.exp_add, show k*r^2 + -k*r^2 = 0 by ring, Real.exp_zero]
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k*r^2)) (Real.exp_pos (-k*r^2)).le
  have hex : Real.exp (-k*R^2) ≤ Real.exp (-k*r^2) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ((sq_le_sq₀ hr.le (hr.le.trans hR)).2 hR) (neg_nonpos.mpr hk.le))
  have hlo : (k*Real.exp (-k*R^2))*r^2 ≤ baseBarrier k r := by
    unfold baseBarrier
    nlinarith only [h₁, hprod, mul_le_mul_of_nonneg_right hex (show 0 ≤ k*r^2 by positivity)]
  have hhi : baseBarrier k r ≤ k*r^2 := by
    unfold baseBarrier
    linarith only [Real.add_one_le_exp (-k*r^2)]
  have hscale (v : ℝ) (hv : 0 ≤ v) : (v*r^2)^p/r = v^p * Real.sqrt r := by
    have hx : (r^2)^p = r^(1/2 : ℝ)*r := by
      calc
        _ = r ^ ((2 : ℝ)*p) := by rw [Real.rpow_mul hr.le]; norm_num
        _ = r ^ ((1/2 : ℝ)+1) := by norm_num [p]
        _ = _ := Real.rpow_add_one hr.ne' _
    rw [Real.mul_rpow hv (sq_nonneg _), hx, Real.sqrt_eq_rpow]
    field_simp
  change _ ≤ (baseBarrier k r)^p/r ∧ (baseBarrier k r)^p/r ≤ _
  constructor
  · rw [← hscale _ (show 0 ≤ k*Real.exp (-k*R^2) by positivity)]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hlo hp) hr.le
  · rw [← hscale _ hk.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (baseBarrier_pos hk hr).le hhi hp) hr.le

end Cowling.Weak
