module

public import Cowling.ClassicalCavityCharts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- The Cartesian gradient represents the differential by the real Euclidean
inner product. In particular their norms coincide. -/
theorem cartesian_gradient_dual {n : ℕ} (φ : E n → ℝ) (x : E n) :
    InnerProductSpace.toDual ℝ (E n) (gradient φ x) = fderiv ℝ φ x := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change inner ℝ (gradient φ x) (EuclideanSpace.single i 1) = spatialPartial i φ x
  simp [EuclideanSpace.inner_single_right,gradient]

theorem cartesian_gradient_continuous {n : ℕ} {φ : E n → ℝ} (hf : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) := by
  change Continuous (fun x => WithLp.toLp 2 (fun i => spatialPartial i φ x))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const

/-- A line segment samples the spatial gradient along its full length. -/
theorem cavity_segment_oscillation {φ : E 2 → ℝ} (hf : ContDiff ℝ 1 φ) (x h : E 2) :
    |φ x-φ (x+h)| ≤ ‖h‖*(∫ t in Ioc (0:ℝ) 1, ‖gradient φ (x+t • h)‖) := by
  let p := fun t : ℝ => x+t • h
  have hc : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hd (t : ℝ) : HasDerivAt (fun s => φ (p s)) (fderiv ℝ φ (p t) h) t := by
    apply (hf.differentiable (by decide) (p t)).hasFDerivAt.comp_hasDerivAt t
    simpa only [p,Pi.add_def,zero_add,one_smul] using (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const h)
  have hcont := (cartesian_gradient_continuous hf).norm.comp hc
  have he := norm_sub_le_integral_of_norm_deriv_le_of_le (f := fun s => φ (p s))
    (B := fun t => ‖h‖*‖gradient φ (p t)‖) zero_le_one
    (hf.continuous.comp hc).continuousOn (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun t _ => by
      rw [(hd t).deriv,←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,mul_comm]
      exact abs_real_inner_le_norm ..)) ((continuous_const.mul hcont).intervalIntegrable ..)
  simpa only [p,one_smul,zero_smul,add_zero,Real.norm_eq_abs,abs_sub_comm (φ (x+h)),
    intervalIntegral.integral_of_le zero_le_one,integral_const_mul] using he

/-- Integrating a translated gradient over the plane and a unit time segment
preserves its total mass. -/
theorem translated_segment_lintegral (g : E 2 → ENNReal) (hg : Measurable g) (h : E 2) :
    (∫⁻ x, ∫⁻ t in Ioc (0:ℝ) 1, g (x+t • h)) = ∫⁻ x, g x := by
  rw [lintegral_lintegral_swap (by
    apply Measurable.aemeasurable
    exact hg.comp (measurable_fst.add (measurable_snd.smul measurable_const)))]
  simp only [lintegral_add_right_eq_self]
  simp

/-- If every segment from a patch to an interior ball stays in the domain,
the integral of all pairwise oscillations is controlled by the integral of
the gradient. Changing variables to the relative displacement uses translation
invariance and keeps the constant finite at both endpoints of each segment. -/
theorem cavity_pair_oscillation_lintegral {D A B : Set (E 2)}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (hB : MeasurableSet B)
    {R : ℝ} (hR : 0 < R)
    (hvis : ∀ x ∈ A, ∀ y ∈ B, segment ℝ x y ⊆ D ∧ dist y x < R)
    {φ : E 2 → ℝ} (hf : ContDiff ℝ 1 φ) :
    (∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal |φ x-φ y|) ≤
      ENNReal.ofReal R * (∫⁻ x in D, ENNReal.ofReal ‖gradient φ x‖) * volume (ball (0 : E 2) R) := by
  let g := D.indicator (fun x => ENNReal.ofReal ‖gradient φ x‖)
  have hg : Measurable g := ((cartesian_gradient_continuous hf).norm.measurable.ennreal_ofReal).indicator hD
  let m := ∫⁻ x, g x
  let H := fun (x h : E 2) => B.indicator (fun y => ENNReal.ofReal |φ x-φ y|) (x+h)
  have hH : Measurable (Function.uncurry H) := by
    let S := (fun p : E 2 × E 2 => p.1+p.2) ⁻¹' B
    have hm : MeasurableSet S := (measurable_fst.add measurable_snd) hB
    have he : Function.uncurry H = S.indicator (fun p => ENNReal.ofReal |φ p.1-φ (p.1+p.2)|) := by
      funext p
      by_cases hp : p.1+p.2 ∈ B <;> simp [Function.uncurry,H,S,hp]
    rw [he]
    apply Measurable.indicator _ hm
    exact (show Continuous (fun p : E 2 × E 2 => |φ p.1-φ (p.1+p.2)|) by fun_prop).measurable.ennreal_ofReal
  have htrans (x : E 2) : (∫⁻ y in B, ENNReal.ofReal |φ x-φ y|) = ∫⁻ h, H x h := by
    rw [←lintegral_indicator hB,←lintegral_add_left_eq_self (μ := volume) _ x]
  have hb (x h : E 2) (hx : x ∈ A) (hb : x+h ∈ B) :
      H x h ≤ ENNReal.ofReal R*(∫⁻ t in Ioc (0:ℝ) 1, g (x+t • h)) := by
    obtain ⟨hseg,hd⟩ := hvis x hx (x+h) hb
    have hh : ‖h‖ < R := by simpa only [dist_eq_norm,add_sub_cancel_left] using hd
    have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : g (x+t • h) = ENNReal.ofReal ‖gradient φ (x+t • h)‖ := by
      apply indicator_of_mem
      apply hseg
      rw [segment_eq_image']
      exact ⟨t,⟨ht.1.le,ht.2⟩,by simp⟩
    have hgrad : Continuous (fun t : ℝ => ‖gradient φ (x+t • h)‖) :=
      (cartesian_gradient_continuous hf).norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hi : IntegrableOn (fun t : ℝ => ‖gradient φ (x+t • h)‖) (Ioc (0:ℝ) 1) :=
      (hgrad.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    change B.indicator _ (x+h) ≤ _
    rw [indicator_of_mem hb,lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc he),
      ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => norm_nonneg _)),
      ←ENNReal.ofReal_mul hR.le]
    apply ENNReal.ofReal_le_ofReal
    exact (cavity_segment_oscillation hf x h).trans (mul_le_mul_of_nonneg_right hh.le (integral_nonneg (fun _ => norm_nonneg _)))
  have hbound (h : E 2) : (∫⁻ x in A, H x h) ≤
      (ball (0 : E 2) R).indicator (fun _ => ENNReal.ofReal R*m) h := by
    by_cases hd : h ∈ ball (0 : E 2) R
    · rw [indicator_of_mem hd]
      calc
        _ ≤ ∫⁻ x in A, ENNReal.ofReal R*(∫⁻ t in Ioc (0:ℝ) 1, g (x+t • h)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          by_cases hB' : x+h ∈ B
          · exact hb x h hx hB'
          · simp [H,hB']
        _ ≤ ∫⁻ x, ENNReal.ofReal R*(∫⁻ t in Ioc (0:ℝ) 1, g (x+t • h)) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,translated_segment_lintegral g hg]
    · rw [indicator_of_notMem hd]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem hA] with x hx
      have hn : x+h ∉ B := by
        intro hB'
        apply hd
        simpa only [mem_ball,dist_zero_right,dist_eq_norm,add_sub_cancel_left,sub_zero] using (hvis x hx (x+h) hB').2
      simp [H,hn]
  simp_rw [htrans]
  rw [lintegral_lintegral_swap hH.aemeasurable]
  have he := lintegral_mono (μ := volume) hbound
  simpa only [lintegral_indicator measurableSet_ball,setLIntegral_const,m, g,lintegral_indicator hD] using he

end Cowling
