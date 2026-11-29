module

public import Cowling.ClassicalParabolicSobolev

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling

/-- The temporal energy bound and the spatial Sobolev inequality control the
higher space-time power on the shorter interval. Every constant is independent
of the time endpoints. -/
theorem parabolic_power_gain {E J H : ℝ → ℝ} {a a' b θ K L : ℝ}
    (ha : a < a') (hb : a' ≤ b) (hθ : 0 < θ) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hE : ContinuousOn E (Icc a b)) (hJ : ContinuousOn J (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (he : ∀ s, 0 ≤ E s) (hj : ∀ s, 0 ≤ J s)
    (hwin : ∀ c ∈ Icc a' b, E c+θ*(∫ s in a'..c, J s) ≤ L*(∫ s in a..b, E s))
    (hsob : ∀ s ∈ Icc a' b, H s ≤ K*(E s)^(2/5:ℝ)*(E s+J s)) :
    (∫ s in a'..b, H s) ≤ ((1+K*(1+θ⁻¹))*L*(∫ s in a..b, E s))^(7/5:ℝ) := by
  let A := ∫ s in a..b, E s
  let X := L*A
  let D := 1+K*(1+θ⁻¹)
  have hI := ha.le.trans hb
  have hsub : Icc a' b ⊆ Icc a b := Icc_subset_Icc ha.le le_rfl
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hI (fun s _ => he s)
  have hX : 0 ≤ X := mul_nonneg (zero_le_one.trans hL) hA
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hK (by positivity))
  have hDX : 0 ≤ D*X := mul_nonneg (zero_le_one.trans hD) hX
  have hsmall {s} (hs : s ∈ Icc a' b) : E s ≤ X := by
    have hjI := intervalIntegral.integral_nonneg (μ := volume) hs.1 (fun t _ => hj t)
    exact (le_add_of_nonneg_right (mul_nonneg hθ.le hjI)).trans (hwin s hs)
  have Hs : IntervalIntegrable H volume a' b := ((hH.mono hsub).intervalIntegrable_of_Icc hb)
  have Es : IntervalIntegrable E volume a' b := ((hE.mono hsub).intervalIntegrable_of_Icc hb)
  have Js : IntervalIntegrable J volume a' b := ((hJ.mono hsub).intervalIntegrable_of_Icc hb)
  have Ew : IntervalIntegrable E volume a b := hE.intervalIntegrable_of_Icc hI
  have main := intervalIntegral.integral_mono_on (μ := volume) hb (f := H) (g := fun s => (K*X^(2/5:ℝ))*(E s+J s))
    Hs ((Es.add Js).const_mul _) (fun s hs => (hsob s hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (he s) (hsmall hs) (by norm_num)) hK)
        (add_nonneg (he s) (hj s))))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add Es Js] at main
  have eInt : (∫ s in a'..b, E s) ≤ X := (intervalIntegral.integral_mono_interval ha.le hb le_rfl (ae_of_all _ he) Ew).trans
    (le_mul_of_one_le_left hA hL)
  have jInt : (∫ s in a'..b, J s) ≤ θ⁻¹*X := by
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hθ).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left (he b)).trans (hwin b ⟨hb,le_rfl⟩)
  have esum : (∫ s in a'..b, E s)+(∫ s in a'..b, J s) ≤ (1+θ⁻¹)*X :=
    (add_le_add eInt jInt).trans_eq (by ring)
  have hdif : K*(1+θ⁻¹) ≤ D := le_add_of_nonneg_left zero_le_one
  have h₁ := Real.rpow_le_rpow hX (le_mul_of_one_le_left hX hD) (by norm_num : 0 ≤ (2/5:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hdif hX
  calc (∫ s in a'..b, H s) ≤ (K*X^(2/5:ℝ))*((1+θ⁻¹)*X) :=
         main.trans (mul_le_mul_of_nonneg_left esum (mul_nonneg hK (Real.rpow_nonneg hX _)))
       _ = X^(2/5:ℝ)*((K*(1+θ⁻¹))*X) := by ring
       _ ≤ (D*X)^(2/5:ℝ)*(D*X) := mul_le_mul h₁ h₂ (mul_nonneg (mul_nonneg hK (by positivity)) hX) (Real.rpow_nonneg hDX _)
       _ = (D*X)^(7/5:ℝ) := by rw [←Real.rpow_add_one' hDX (by norm_num : (2/5:ℝ)+1 ≠ 0)]; norm_num
       _ = _ := by dsimp only [D,X,A]; rw [mul_assoc]

/-- A differential energy inequality with the fourth power of the test
exponent yields the seven-fifths gain. The estimate includes times on the
boundary of the shorter window and requires differentiation only in its interior. -/
theorem differential_parabolic_power_gain {E J H : ℝ → ℝ} {a a' b θ K M p : ℝ}
    (ha : a < a') (hb : a' ≤ b) (hgap : a'-a ≤ 1) (hθ : 0 < θ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hp : 2 ≤ p)
    (hE : ContinuousOn E (Icc a b)) (hJ : ContinuousOn J (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (he : ∀ s, 0 ≤ E s) (hj : ∀ s, 0 ≤ J s) (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ E s)
    (henergy : ∀ s ∈ Ioo a b, deriv E s+θ*J s ≤ M*p^4*E s)
    (hsob : ∀ s ∈ Icc a' b, H s ≤ K*(E s)^(2/5:ℝ)*(E s+J s)) :
    (∫ s in a'..b, H s) ≤
      ((1+K*(1+θ⁻¹))*(1+M)*(p^8+(a'-a)⁻¹)*(∫ s in a..b, E s))^(7/5:ℝ) := by
  let g := (a'-a)⁻¹
  have hg : 1 ≤ g := (one_le_inv₀ (sub_pos.mpr ha)).mpr hgap
  have hv : 0 ≤ M*p^4 := mul_nonneg hM (by positivity)
  have hwin := power_energy_time_window ha hb hθ.le hv hE hJ he hj hd henergy
  have hh := parabolic_power_gain ha hb hθ hK (hg.trans (le_add_of_nonneg_right hv)) hE hJ hH he hj hwin hsob
  have hp1 : 1 ≤ p := by linarith
  have pp : p^4 ≤ p^8 := pow_le_pow_right₀ hp1 (by decide)
  have hk : g+M*p^4 ≤ (1+M)*(p^8+g) := by
    nlinarith only [mul_le_mul_of_nonneg_left pp hM,mul_nonneg hM (zero_le_one.trans hg),show 0 ≤ p^8 by positivity]
  have h₀ : 0 ≤ 1+K*(1+θ⁻¹) := by positivity
  have hInt : 0 ≤ ∫ s in a..b, E s := intervalIntegral.integral_nonneg (ha.le.trans hb) (fun s _ => he s)
  apply hh.trans
  apply Real.rpow_le_rpow (mul_nonneg (mul_nonneg h₀ (zero_le_one.trans (hg.trans (le_add_of_nonneg_right hv)))) hInt) _ (by norm_num)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk h₀) hInt).trans_eq (by ring)

end Cowling
