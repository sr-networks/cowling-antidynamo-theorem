module

public import Cowling.WeakMeridian
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The global transmission barrier has finite cylindrical Dirichlet energy at the
axis and at infinity. Its radial and axial derivatives have explicit pointwise bounds. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace Cowling.Weak

theorem weakPoloidalBarrier_slope {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    |r * deriv (weakPoloidalBarrier k) r| ≤ weakPoloidalBarrier k r := by
  let h := baseBarrier k r
  let p : ℝ := 3/4
  have hh : 0 < h := baseBarrier_pos hk hr
  have hp : 0 < h^p := Real.rpow_pos_of_pos hh _
  have hzero : 0 ≤ k*r^2*Real.exp (-k*r^2) := by positivity
  have hdisc : k*r^2*Real.exp (-k*r^2) ≤ h := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k*r^2)) (Real.exp_pos (-k*r^2)).le
    rw [show Real.exp (k*r^2)*Real.exp (-k*r^2) = 1 by rw [← Real.exp_add]; ring_nf; simp] at h'
    dsimp [h,baseBarrier]
    linarith only [h']
  have hd := ((hasDerivAt_baseBarrier k r).rpow_const (p := p) (Or.inl hh.ne')).fun_div
    (hasDerivAt_id' r) hr.ne'
  change |r * deriv (fun t => baseBarrier k t ^ p / t) r| ≤ h^p/r
  rw [hd.deriv]
  change |r * (((2*k*r*Real.exp (-k*r^2)) * p * h^(p-1) * r - h^p*1)/r^2)| ≤ h^p/r
  rw [Real.rpow_sub_one hh.ne']
  apply abs_le.mpr
  rw [show -k*r^2 = -(r^2*k) by ring] at hzero hdisc
  constructor <;> field_simp [hr,hh] <;> dsimp [p] <;>
    nlinarith only [hzero, hdisc, hh]

theorem exteriorProfile_slope {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (z : ℝ) :
    |r*deriv (fun t => exteriorProfile c t z) r| ≤ 2*exteriorProfile c r z ∧
    |r*deriv (exteriorProfile c r) z| ≤ exteriorProfile c r z := by
  let S := 1+r^2+z^2
  let Q := exteriorProfile c r z
  have hs : 0 < S := by dsimp [S]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q,exteriorProfile]; positivity
  obtain ⟨dr,dz⟩ := exteriorProfile_first c hr z
  rw [dr.deriv, dz.deriv]
  have hr' : r * (Q*(1/(2*r)-2*r/S)) = Q*(1/2-2*r^2/S) := by field_simp
  have hz' : r * (Q*(-(2*z)/S)) = Q*(-(2*r*z)/S) := by ring
  change |r * (Q*(1/(2*r)-2*r/S))| ≤ 2*Q ∧ |r * (Q*(-(2*z)/S))| ≤ Q
  rw [hr', hz', abs_mul, abs_mul, abs_of_nonneg hQ]
  have h₁ : |1/2-2*r^2/S| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> field_simp [hs] <;> dsimp [S] <;> nlinarith only [sq_nonneg r,sq_nonneg z]
  have h₂ : |-(2*r*z)/S| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> field_simp [hs] <;> dsimp [S] <;> nlinarith only [sq_nonneg (r-z),sq_nonneg (r+z)]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ hQ).trans_eq (mul_comm _ _),
    (mul_le_mul_of_nonneg_left h₂ hQ).trans_eq (mul_one _)⟩

theorem parallelSum_slope {P Q u v r K : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hu : |r*u| ≤ K*P) (hv : |r*v| ≤ K*Q) :
    |r*((Q^2*u+P^2*v)/(P+Q)^2)| ≤ K*parallelSum P Q := by
  have hs := add_pos hp hq
  have h : |Q^2*(r*u)+P^2*(r*v)| ≤ Q^2*(K*P)+P^2*(K*Q) :=
    (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left hu (sq_nonneg _))
      (by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
  rw [show r*((Q^2*u+P^2*v)/(P+Q)^2) = (Q^2*(r*u)+P^2*(r*v))/(P+Q)^2 by ring,
    abs_div, abs_of_nonneg (sq_nonneg (P+Q))]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  refine h.trans_eq ?_
  unfold parallelSum
  field_simp
  ring

/-- The weighted logarithmic derivatives remain bounded both at the axis and far
from the conductor. These are bounds on derivatives of the actual combined profile. -/
theorem transmissionBarrier_slope {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    {x : ℝ × ℝ} (hx : x ∈ meridianHalf) :
    let H := fun p : ℝ × ℝ => transmissionBarrier k c p.1 p.2
    |x.1*meridianD (1,0) H x| ≤ 2*H x ∧ |x.1*meridianD (0,1) H x| ≤ H x := by
  have hr : 0 < x.1 := hx
  have hn : 1+x.1^2+x.2^2 ≠ 0 := by positivity
  have hp : 0 < weakPoloidalBarrier k x.1 := div_pos (Real.rpow_pos_of_pos (baseBarrier_pos hk hr) _) hr
  have hq : 0 < exteriorProfile c x.1 x.2 := by unfold exteriorProfile; positivity
  have sgr : ContDiffAt ℝ 2 (fun y => exteriorProfile c y x.2) x.1 := by
    unfold exteriorProfile; fun_prop (disch := first | exact hr.ne' | exact hn)
  have sgz : ContDiffAt ℝ 2 (exteriorProfile c x.1) x.2 := by
    change ContDiffAt ℝ 2 (fun y => c*Real.sqrt x.1/(1+x.1^2+y^2)) x.2
    fun_prop (disch := exact hn)
  have ⟨dr,dz⟩ := meridianD_slices (((transmissionBarrier_smooth hk hc).contDiffAt
    (isOpen_meridianHalf.mem_nhds hx)).differentiableAt (by norm_num))
  dsimp only
  rw [dr,dz]
  unfold transmissionBarrier
  rw [(deriv_parallelSum (weakPoloidalBarrier_smooth hk hr) sgr (add_pos hp hq).ne').1]
  rw [(deriv_parallelSum (f := fun _ => weakPoloidalBarrier k x.1) contDiffAt_const sgz
    (add_pos hp hq).ne').1]
  have ⟨hq₁,hq₂⟩ := exteriorProfile_slope hr hc x.2
  refine ⟨parallelSum_slope hp hq ((weakPoloidalBarrier_slope hk hr).trans (by linarith)) hq₁,?_⟩
  simpa only [one_mul] using parallelSum_slope (K := 1) hp hq
    (show |x.1 * deriv (fun _ : ℝ => weakPoloidalBarrier k x.1) x.2| ≤ 1 * weakPoloidalBarrier k x.1 by
      simp [hp.le]) (by simpa only [one_mul] using hq₂)

/-- This is the homogeneous energy density of the azimuthal vector field associated
to a meridional scalar, divided by the constant angular factor. -/
def meridianEnergyDensity (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 * ((meridianD (1,0) f x)^2 + (meridianD (0,1) f x)^2 + (f x/x.1)^2)

theorem transmissionBarrier_finite_energy {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    IntegrableOn (meridianEnergyDensity (fun x : ℝ × ℝ => transmissionBarrier k c x.1 x.2))
      meridianHalf := by
  let H := fun x : ℝ × ℝ => transmissionBarrier k c x.1 x.2
  have hs : ContDiffOn ℝ 2 H meridianHalf := transmissionBarrier_smooth hk hc
  have hder (v : ℝ × ℝ) := (meridianD_regular hs (m := 1) (by norm_num) v).continuousOn
  have he : ContinuousOn (meridianEnergyDensity H) meridianHalf := continuous_fst.continuousOn.mul
    ((((hder (1,0)).pow 2).add ((hder (0,1)).pow 2)).add
      ((hs.continuousOn.div continuous_fst.continuousOn (fun p hp => (show 0 < p.1 from hp).ne')).pow 2))
  have hprod : Integrable (fun p : ℝ × ℝ => (1+p.1^2)⁻¹*(1+p.2^2)⁻¹) volume :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  apply ((hprod.const_mul (6*c^2)).integrableOn).mono' (he.aestronglyMeasurable isOpen_meridianHalf.measurableSet)
  filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with x hx
  have hr : 0 < x.1 := hx
  have hp : 0 < weakPoloidalBarrier k x.1 := div_pos (Real.rpow_pos_of_pos (baseBarrier_pos hk hr) _) hr
  have hq : 0 < exteriorProfile c x.1 x.2 := by unfold exteriorProfile; positivity
  have ⟨hH, _, hHQ⟩ := parallelSum_bounds hp hq
  change 0 < H x at hH
  change H x ≤ exteriorProfile c x.1 x.2 at hHQ
  obtain ⟨h₁,h₂⟩ := transmissionBarrier_slope hk hc hx
  have h₁' := (sq_le_sq₀ (abs_nonneg _) (mul_pos (by norm_num) hH).le).2 h₁
  have h₂' := (sq_le_sq₀ (abs_nonneg _) hH.le).2 h₂
  change |x.1*meridianD (1,0) H x|^2 ≤ (2*H x)^2 at h₁'
  change |x.1*meridianD (0,1) H x|^2 ≤ (H x)^2 at h₂'
  rw [sq_abs] at h₁' h₂'
  have hd : meridianEnergyDensity H x ≤ 6*(H x)^2/x.1 := by
    apply (le_div_iff₀ hr).2
    unfold meridianEnergyDensity
    field_simp [hr] at *
    nlinarith only [h₁',h₂']
  change ‖meridianEnergyDensity H x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold meridianEnergyDensity; positivity)]
  refine hd.trans ?_
  let S := 1+x.1^2+x.2^2
  have hS : 0 < S := by dsimp [S]; positivity
  have hQsq : (exteriorProfile c x.1 x.2)^2 = c^2*x.1/S^2 := by
    simp [exteriorProfile,S, div_pow,mul_pow,Real.sq_sqrt hr.le]
  have hb := (sq_le_sq₀ hH.le hq.le).2 hHQ
  rw [hQsq] at hb
  have hprod' : (1+x.1^2)*(1+x.2^2) ≤ S^2 := by
    dsimp [S]
    nlinarith only [sq_nonneg x.1,sq_nonneg x.2,sq_nonneg (x.1^2),sq_nonneg (x.2^2),
      mul_nonneg (sq_nonneg x.1) (sq_nonneg x.2)]
  calc
    _ ≤ 6*(c^2*x.1/S^2)/x.1 := by gcongr
    _ = 6*c^2 / S^2 := by field_simp
    _ ≤ 6*c^2/((1+x.1^2)*(1+x.2^2)) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The source in the poloidal comparison inequality is a conductor volume term.
Its coefficients may vary arbitrarily in space subject to the stated bounds. -/
def poloidalComparisonSource (η a v : ℝ × ℝ → ℝ) (rate : ℝ) (H : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 / η x * (rate * H x - a x * x.1 * meridianD (1,0) H x -
    v x * meridianD (0,1) H x - a x * H x)

/-- One finite-energy supersolution works for all conductors inside the specified
ball and all admissible pointwise coefficients. Its weak inequality holds across
all interfaces for the same test, even when the conductor has holes. -/
theorem exists_weak_transmission_barrier {η₀ L R : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ k c rate : ℝ, 0 < k ∧ 0 < c ∧ 0 < rate ∧
    let H := fun p : ℝ × ℝ => transmissionBarrier k c p.1 p.2
    IntegrableOn (meridianEnergyDensity H) meridianHalf ∧
    (∀ x ∈ meridianHalf, x.1^2+x.2^2 ≤ R^2 → weakPoloidalBarrier k x.1/2 ≤ H x) ∧
    ∀ (D : Set (ℝ × ℝ)) (η a v φ : ℝ × ℝ → ℝ), MeasurableSet D →
      (∀ x ∈ D, x ∈ meridianHalf ∧ x.1^2+x.2^2 ≤ R^2) →
      (∀ᵐ x ∂volume.restrict D, η₀ ≤ η x ∧ |a x| ≤ L ∧ |v x| ≤ L) →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ meridianHalf → (∀ x, 0 ≤ φ x) →
      IntegrableOn (fun x => poloidalComparisonSource η a v rate H x * φ x) D →
      (∫ x in D, poloidalComparisonSource η a v rate H x * φ x) ≤ meridianForm H φ := by
  obtain ⟨k,c,d,hk,hc,hd,hvac,hbulk⟩ := exists_global_transmission_barrier hη hL hR
  let H := fun p : ℝ × ℝ => transmissionBarrier k c p.1 p.2
  have hH : ContDiffOn ℝ 2 H meridianHalf := transmissionBarrier_smooth hk hc
  refine ⟨k,c,d,hk,hc,hd,transmissionBarrier_finite_energy hk hc,?_,?_⟩
  · intro x hx hbox
    exact (hbulk x.1 hx x.2 hbox η₀ 0 0 le_rfl (by simpa using hL) (by simpa using hL)).1
  intro D η a v φ hD hin hco hφ hkφ hφD hpos hI
  have hF (w : ℝ × ℝ) : ContDiffOn ℝ 1 (fun y : ℝ × ℝ => y.1 * meridianD w H y) meridianHalf :=
    contDiff_fst.contDiffOn.mul (meridianD_regular hH (by norm_num) w)
  have hS (w : ℝ × ℝ) := (meridianD_regular (hF w) (m := 0) (by norm_num) w).continuousOn
  have hSrc : ContinuousOn (meridianSource H) meridianHalf := ((hS (1,0)).neg.sub (hS (0,1))).add
    (hH.continuousOn.div continuous_fst.continuousOn (fun y hy => (show 0 < y.1 from hy).ne'))
  refine (integral_mono_ae hI
    (meridian_test_product_integrable hSrc hφ.continuous hkφ hφD).integrableOn ?_).trans
    (meridian_transmission_inequality hH hφ hkφ hφD hpos hD (fun x hx => (hvac x.1 hx.1 x.2).2.2))
  filter_upwards [ae_restrict_mem hD, hco] with x hx hcoef
  obtain ⟨hr,hbox⟩ := hin x hx
  have hηx := hη.trans_le hcoef.1
  have h := (hbulk x.1 hr x.2 hbox (η x) (a x) (v x) hcoef.1 hcoef.2.1 hcoef.2.2).2
  obtain ⟨dr,dz⟩ := meridianD_slices ((hH.contDiffAt (isOpen_meridianHalf.mem_nhds hr)).differentiableAt
    (by norm_num))
  apply mul_le_mul_of_nonneg_right _ (hpos x)
  rw [meridianSource_eq hH hr, poloidalComparisonSource, dr, dz]
  change (x.1 / η x) * _ ≤ _
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hηx).2
  dsimp only [H] at *
  simp only [meridionalOp, radialPotentialOp, one_mul, zero_mul, sub_zero] at h ⊢
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 < x.1 from hr).le]

end Cowling.Weak
