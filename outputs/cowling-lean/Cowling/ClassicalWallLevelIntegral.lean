module

public import Cowling.ClassicalVacuumLevelFlux

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- Integration over positive levels recovers the primitive of the weight
at the positive part of the wall data. The density may have either sign. -/
theorem signed_wall_layer_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {z N : α → ℝ} {R : ℝ} (zme : Measurable z) (zmax : ∀ᵐ x ∂ν, z x ≤ R) (ni : Integrable N ν)
    {H F : ℝ → ℝ} (hc : Continuous H) (der : ∀ x, HasDerivAt F (H x) x) (h₀ : F 0 = 0) :
    IntegrableOn (fun s => H s*(∫ x in {x | s < z x}, N x ∂ν)) (Ioc 0 R) ∧
    (∫ s in Ioc 0 R, H s*(∫ x in {x | s < z x}, N x ∂ν)) =
      ∫ x, F (max 0 (z x))*N x ∂ν := by
  let m := volume.restrict (Ioc 0 R)
  let S : Set (ℝ × α) := {p | p.1 < z p.2}
  let V := S.indicator (fun p : ℝ × α => H p.1*N p.2)
  have prod : Integrable V (m.prod ν) := by
    apply Integrable.indicator _ (measurableSet_lt measurable_fst (zme.comp measurable_snd))
    exact ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).mul_prod ni
  have left (s : ℝ) : (∫ x, V (s,x) ∂ν) = H s*(∫ x in {x | s < z x}, N x ∂ν) := by
    change (∫ x, {x | s < z x}.indicator (fun x => H s*N x) x ∂ν) = _
    rw [integral_indicator (measurableSet_lt measurable_const zme),integral_const_mul]
  have right (x : α) (hx : z x ≤ R) : (∫ s, V (s,x) ∂m) = F (max 0 (z x))*N x := by
    change (∫ s, (Iio (z x)).indicator (fun s => H s*N x) s ∂m) = _
    rw [integral_indicator measurableSet_Iio,integral_mul_const]
    change (∫ s, H s ∂(volume.restrict (Ioc 0 R)).restrict (Iio (z x)))*N x = _
    rw [Measure.restrict_restrict measurableSet_Iio]
    by_cases hp : 0 < z x
    · have sets : Iio (z x) ∩ Ioc 0 R = Ioo 0 (z x) := by
        ext s
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hx⟩⟩
      rw [sets,restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le hp.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s) (hc.intervalIntegrable _ _),h₀,sub_zero,max_eq_right hp.le]
    · have sets : Iio (z x) ∩ Ioc 0 R = ∅ := eq_empty_iff_forall_notMem.mpr (fun s hs => hp (hs.2.1.trans hs.1))
      rw [sets,setIntegral_empty,zero_mul,max_eq_left (le_of_not_gt hp),h₀,zero_mul]
  refine ⟨prod.integral_prod_left.congr (ae_of_all _ left),?_⟩
  calc
    _ = ∫ s, ∫ x, V (s,x) ∂ν ∂m := integral_congr_ae (ae_of_all _ (fun s => (left s).symm))
    _ = ∫ x, ∫ s, V (s,x) ∂m ∂ν := integral_integral_swap prod
    _ = _ := integral_congr_ae (zmax.mono right)

/-- Nonpositive flux on each positive superlevel set bounds the positive
part of a nonlinear test by the corresponding diffusivity flux. -/
theorem positive_wall_level_work {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {z N W : α → ℝ} {R : ℝ} (zme : Measurable z) (zmax : ∀ᵐ x ∂ν, z x ≤ R)
    (ni : Integrable N ν) (wi : Integrable W ν) {H F P : ℝ → ℝ} (hc : Continuous H) (pos : ∀ s, 0 ≤ H s)
    (der : ∀ s, HasDerivAt F (H s) s) (pder : ∀ s, HasDerivAt P (s*H s) s) (f₀ : F 0 = 0) (p₀ : P 0 = 0)
    (levels : ∀ s, (∫ x in {x | s < z x}, N x-s*W x ∂ν) ≤ 0) :
    (∫ x, F (max 0 (z x))*N x ∂ν) ≤ ∫ x, P (max 0 (z x))*W x ∂ν := by
  obtain ⟨lhs,l⟩ := signed_wall_layer_integral zme zmax ni hc der f₀
  obtain ⟨rhs,r⟩ := signed_wall_layer_integral zme zmax wi (continuous_id.mul hc) pder p₀
  rw [←l,←r]
  apply integral_mono lhs rhs
  intro s
  have lev := levels s
  rw [integral_sub ni.integrableOn (wi.integrableOn.const_mul s),integral_const_mul] at lev
  have est := mul_le_mul_of_nonneg_left (sub_nonpos.mp lev) (pos s)
  exact est.trans_eq (by change _ = s*H s*_; ring)

end Cowling
