module

public import Cowling.ClassicalMoserDiffusion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A positive normalization of the signed forcing keeps its coefficient outside
Young's inequality for the conjugate exponents. -/
theorem moser_power_work_pointwise {ε p K : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (hK : 0 < K) (s f : ℝ) :
    |deriv (moserPower ε p) s*f| ≤
      K*((p-1)*moserPower ε p s+(|f|/K)^p) := by
  let r := moserMagnitude ε s
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hY := Real.young_inequality_of_nonneg (Real.rpow_nonneg hr (p-1)) (div_nonneg (abs_nonneg f) hK.le) hpq.symm
  rw [←Real.rpow_mul hr,hpq.sub_one_mul_conj] at hY
  have hq : p/q = p-1 := (div_eq_iff hpq.symm.ne_zero).mpr hpq.sub_one_mul_conj.symm
  have he : (p*K)*(r^p/q+(|f|/K)^p/p) = K*((p-1)*r^p+(|f|/K)^p) := by
    rw [←hq]
    field_simp [hpq.ne_zero,hpq.symm.ne_zero]
  calc |deriv (moserPower ε p) s*f| ≤ (p*r^(p-1))*|f| := by
         rw [abs_mul]
         exact mul_le_mul_of_nonneg_right (moser_power_slope_absolute hε hp s) (abs_nonneg _)
       _ = (p*K)*(r^(p-1)*(|f|/K)) := by field_simp
       _ ≤ (p*K)*(r^p/q+(|f|/K)^p/p) := mul_le_mul_of_nonneg_left hY (mul_nonneg hpq.nonneg hK.le)
       _ = _ := by rw [he,moser_power_magnitude]

/-- If the forcing norm is bounded by a multiple of the conductor energy norm,
its signed work is integrable and that multiple appears only to the first power.
The measure can be either conductor volume or the complete oriented wall's area. -/
theorem moser_power_signed_work {α : Type*} [MeasurableSpace α] {μ : Measure α} {z f : α → ℝ}
    {ε p K E₀ : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (hK : 0 < K) (hE : 0 ≤ E₀)
    (hz : AEStronglyMeasurable z μ) (hf : AEStronglyMeasurable f μ)
    (hΦ : Integrable (fun x => moserPower ε p (z x)) μ) (hfI : Integrable (fun x => |f x|^p) μ)
    (hfeedback : (∫ x, |f x|^p ∂μ)^(1/p) ≤ K*E₀^(1/p)) :
    Integrable (fun x => deriv (moserPower ε p) (z x)*f x) μ ∧
      |∫ x, deriv (moserPower ε p) (z x)*f x ∂μ| ≤ K*((p-1)*(∫ x, moserPower ε p (z x) ∂μ)+E₀) := by
  let W (x : α) := deriv (moserPower ε p) (z x)*f x
  let Q (x : α) := (p-1)*moserPower ε p (z x)+(|f x|/K)^p
  have hp0 : 0 < p := by linarith
  have hpE : (1/p)*p = 1 := div_mul_cancel₀ _ hp0.ne'
  have hpos : 0 ≤ ∫ x, |f x|^p ∂μ := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hfE := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hfeedback hp0.le
  rw [←Real.rpow_mul hpos,Real.mul_rpow hK.le (Real.rpow_nonneg hE _),←Real.rpow_mul hE,hpE,Real.rpow_one,Real.rpow_one] at hfE
  have hKi : 0 < K^p := Real.rpow_pos_of_pos hK _
  have heDiv (x : α) : (|f x|/K)^p = (K^p)⁻¹*|f x|^p := by rw [Real.div_rpow (abs_nonneg _) hK.le]; ring
  have hscaled : Integrable (fun x => (|f x|/K)^p) μ := by
    simpa only [heDiv] using hfI.const_mul (K^p)⁻¹
  have hs : (∫ x, (|f x|/K)^p ∂μ) ≤ E₀ := by
    simp only [heDiv,integral_const_mul]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hKi).mpr (hfE.trans_eq (mul_comm ..))
  have hQ : Integrable Q μ := (hΦ.const_mul (p-1)).add hscaled
  have hdom (x : α) : ‖W x‖ ≤ K*Q x := moser_power_work_pointwise hε hp hK _ _
  have hm : AEStronglyMeasurable W μ :=
    (((moser_power_smooth hε p).continuous_deriv (by simp)).comp_aestronglyMeasurable hz).mul hf
  have hW := (hQ.const_mul K).mono' hm (ae_of_all _ hdom)
  refine ⟨hW,?_⟩
  calc |∫ x, W x ∂μ| ≤ ∫ x, ‖W x‖ ∂μ := by
         simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) W
       _ ≤ ∫ x, K*Q x ∂μ := integral_mono hW.norm (hQ.const_mul K) hdom
       _ = K*((p-1)*(∫ x, moserPower ε p (z x) ∂μ)+(∫ x, (|f x|/K)^p ∂μ)) := by
         rw [integral_const_mul,show (∫ x, Q x ∂μ) = _ from integral_add (hΦ.const_mul (p-1)) hscaled]
         rw [integral_const_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hK.le

end Cowling
