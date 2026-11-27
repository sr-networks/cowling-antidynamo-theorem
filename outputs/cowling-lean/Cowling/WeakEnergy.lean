module

public import Cowling.Weak
public import Cowling.Energy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-! The weak energy argument uses absolutely continuous profiles whose differential
inequalities hold almost everywhere. These comparison results work directly at that regularity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cowling.Weak

/-- An almost-everywhere damped differential inequality orders the endpoints of two
absolutely continuous profiles when their initial values are ordered. -/
theorem ac_damped_comparison {D H : ℝ → ℝ} {s t κ : ℝ} (hst : s ≤ t)
    (hD : AbsolutelyContinuousOnInterval D s t) (hH : AbsolutelyContinuousOnInterval H s t)
    (hinit : D s ≤ H s) (hd : ∀ᵐ x ∂volume.restrict (Icc s t),
      deriv D x + κ * D x ≤ deriv H x + κ * H x) : D t ≤ H t := by
  let W := fun x : ℝ => Real.exp (κ * x)
  have hw : AbsolutelyContinuousOnInterval W s t := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [W]
    fun_prop
  have hw' (x : ℝ) : deriv W x = W x * κ := by
    simpa [W] using (((hasDerivAt_id' x).const_mul κ).exp).deriv
  have hdif {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f s t) :
      ∀ᵐ x ∂volume.restrict (Icc s t), DifferentiableAt ℝ f x := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    simpa [uIcc_of_le hst] using hf.ae_differentiableAt
  let integrand := fun x => deriv W x * (D - H) x + W x * deriv (D - H) x
  have hsign : ∀ᵐ x ∂volume.restrict (Icc s t), 0 ≤ -integrand x := by
    filter_upwards [hd, hdif hD, hdif hH] with x hx h₁ h₂
    have hdiff := neg_nonneg.mpr (sub_nonpos.mpr hx)
    have hp := mul_nonneg (Real.exp_pos (κ * x)).le hdiff
    dsimp [integrand]
    rw [hw', deriv_sub h₁ h₂]
    dsimp [W]
    linarith only [hp]
  have hneg := intervalIntegral.integral_nonneg_of_ae_restrict hst hsign
  have hInt : (∫ x in s..t, integrand x) ≤ 0 := by
    simpa only [intervalIntegral.integral_neg, neg_nonneg] using hneg
  have heq : (∫ x in s..t, integrand x) =
      W t * (D t - H t) - W s * (D s - H s) := hw.integral_deriv_mul_eq_sub (hD.sub hH)
  have hstart : W s * (D s - H s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hinit)
  have hstop : W t * (D t - H t) ≤ W t * 0 := by linarith only [heq, hInt, hstart]
  exact sub_nonpos.mp ((mul_le_mul_iff_right₀ (Real.exp_pos (κ * t))).mp hstop)

/-- Exponentially decaying forcing yields an exponential upper bound on a weak energy
profile, with an explicit supersolution amplitude and a freely chosen smaller rate. -/
theorem ac_forced_energy_bound {D : ℝ → ℝ} {s t κ r γ A K : ℝ} (hst : s ≤ t)
    (hD : AbsolutelyContinuousOnInterval D s t) (hA : 0 ≤ A) (hγr : γ ≤ r)
    (hinit : D s ≤ K) (hamp : A ≤ (κ - γ) * K)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s t),
      deriv D x + κ * D x ≤ A * Real.exp (-r * (x - s))) :
    D t ≤ K * Real.exp (-γ * (t - s)) := by
  let H := fun x : ℝ => K * Real.exp (-γ * (x - s))
  have hH : AbsolutelyContinuousOnInterval H s t := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [H]
    fun_prop
  have hH' (x : ℝ) : deriv H x = K * (Real.exp (-γ * (x - s)) * (-γ)) := by
    simpa [H] using (((((hasDerivAt_id' x).sub_const s).const_mul (-γ)).exp).const_mul K).deriv
  apply ac_damped_comparison (κ := κ) hst hD hH (by simpa [H] using hinit)
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with x hx hxst
  have htime := sub_nonneg.mpr hxst.1
  have hExp : Real.exp (-r * (x-s)) ≤ Real.exp (-γ * (x-s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hγr) htime]
  have hsup := (mul_le_mul_of_nonneg_left hExp hA).trans
    (mul_le_mul_of_nonneg_right hamp (Real.exp_pos _).le)
  rw [hH']
  dsimp [H]
  linarith only [hx, hsup]

/-- The potential pairing absorbs the lower-order energy term in the poloidal weak equation.
Here P is the squared conductor norm of the vector potential and Q is squared current. -/
theorem poloidal_weak_damping {E P Q η c d : ℝ} (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hη : 0 < η) (hc : 0 ≤ c) (hpair : E^2 ≤ P * Q)
    (henergy : d ≤ -η * Q + c * E) :
    d + E ≤ (c + 1)^2 / (2 * η) * P := by
  have h := Energy.absorb_lower_order hE hP hQ hη (show 0 ≤ c + 1 by linarith) hpair
  nlinarith [mul_nonneg hη.le hQ]

/-- The two weak differential inequalities imply a bound for the physical field.
The source amplitudes multiply initial magnetic energy. The poloidal energy may
drive the toroidal energy with an arbitrarily large bounded coupling coefficient. -/
theorem energy_from_component_inequalities {B : ℝ → Field} {P T : ℝ → ℝ}
    {s t L c Aₚ Aₐ K r γ : ℝ} (hst : s ≤ t) (hL : 1 ≤ L) (hc : 2*c ≤ L)
    (hγ : γ ≤ r) (hA : 0 ≤ L*Aₚ + Aₐ) (hK : L*Aₚ + Aₐ ≤ (1/2-γ)*K)
    (hP : AbsolutelyContinuousOnInterval P s t) (hT : AbsolutelyContinuousOnInterval T s t)
    (hn : ∀ x ∈ Icc s t, 0 ≤ P x ∧ 0 ≤ T x)
    (hs : L*P s + T s ≤ K*‖B 0‖^2) (ht : ‖B t‖^2 = P t + T t)
    (hₚ : ∀ᵐ x ∂volume.restrict (Icc s t),
      deriv P x + P x ≤ Aₚ*‖B 0‖^2 * Real.exp (-r*(x-s)))
    (hₐ : ∀ᵐ x ∂volume.restrict (Icc s t),
      deriv T x + T x ≤ Aₐ*‖B 0‖^2 * Real.exp (-r*(x-s)) + c*P x) :
    ‖B t‖^2 ≤ K * Real.exp (-γ*(t-s)) * ‖B 0‖^2 := by
  let D := fun x => L * P x + T x
  have hD : AbsolutelyContinuousOnInterval D s t := (hP.const_mul L).add hT
  have hder {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f s t) :
      ∀ᵐ x ∂volume.restrict (Icc s t), DifferentiableAt ℝ f x := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    simpa [uIcc_of_le hst] using hf.ae_differentiableAt
  have hnonneg := sq_nonneg ‖B 0‖
  have hampl : (L*Aₚ + Aₐ)*‖B 0‖^2 ≤ (1/2-γ)*(K*‖B 0‖^2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK hnonneg
  have hbound : D t ≤ (K*‖B 0‖^2) * Real.exp (-γ*(t-s)) := by
    apply ac_forced_energy_bound (κ := 1/2) hst hD (mul_nonneg hA hnonneg) hγ hs hampl
    filter_upwards [hₚ, hₐ, hder hP, hder hT, ae_restrict_mem measurableSet_Icc]
      with x hp ha hdP hdT hx
    have hd := ((hdP.hasDerivAt.const_mul L).add hdT.hasDerivAt).deriv
    change deriv D x = L * deriv P x + deriv T x at hd
    rw [hd]
    dsimp [D]
    have hw := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hL)
    have hdiss := mul_nonneg (sub_nonneg.mpr hc) (hn x hx).1
    linarith only [hw, ha, hdiss, (hn x hx).2]
  have hPt := (hn t ⟨hst, le_rfl⟩).1
  calc
    ‖B t‖^2 = P t + T t := ht
    _ ≤ D t := by dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr hL) hPt]
    _ ≤ _ := hbound
    _ = _ := by ring

/-- The regularized absolute-value drift defect is dominated by the integrable unsigned mass. -/
theorem kato_drift_defect_le_abs (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    r^2 * ε^2 / (Real.sqrt (r^2 + ε^2))^3 ≤ |r| := by
  let S := Real.sqrt (r^2 + ε^2)
  have hs : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hs2 : S^2 = r^2 + ε^2 := Real.sq_sqrt (by positivity)
  have hroot : |r| ≤ S := by nlinarith [sq_abs r, abs_nonneg r, sq_nonneg ε]
  have he2 : ε^2 ≤ S^2 := by linarith [sq_nonneg r]
  have hprod := mul_le_mul hroot he2 (sq_nonneg ε) hs.le
  have hlast := mul_le_mul_of_nonneg_left hprod (abs_nonneg r)
  apply (div_le_iff₀ (pow_pos hs 3)).2
  calc
    r^2 * ε^2 = |r| * (|r| * ε^2) := by rw [← mul_assoc, ← sq, sq_abs]
    _ ≤ |r| * (S * S^2) := hlast
    _ = _ := by ring

end Cowling.Weak
