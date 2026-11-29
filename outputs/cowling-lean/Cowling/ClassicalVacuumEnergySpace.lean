module

public import Cowling.ClassicalCavityOscillation
public import Cowling.WeakPotential
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical ENNReal NNReal
namespace Cowling

abbrev VacuumPotentialExponent : ℝ≥0∞ := ((10/3 : ℝ≥0) : ℝ≥0∞)

instance vacuumPotentialExponentFact : Fact (1 ≤ VacuumPotentialExponent) :=
  ⟨ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))⟩

abbrev VacuumPotential := Lp ℝ VacuumPotentialExponent (volume : Measure (E 5))
abbrev VacuumGradient := Lp (E 5) 2 (volume : Measure (E 5))
abbrev VacuumEnergyTest (U : TopologicalSpace.Opens (E 5)) := TestFunction U ℝ 1

/-- A compactly supported continuously differentiable test gives a whole-space
function in the five-dimensional Sobolev exponent. -/
def vacuumTestValue {U : TopologicalSpace.Opens (E 5)} : VacuumEnergyTest U →ₗ[ℝ] VacuumPotential where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

theorem vacuum_test_value_ae {U : TopologicalSpace.Opens (E 5)} (f : VacuumEnergyTest U) :
    vacuumTestValue f =ᵐ[volume] (f : E 5 → ℝ) := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).coeFn_toLp

theorem vacuum_test_gradient_memLp {U : TopologicalSpace.Opens (E 5)} (f : VacuumEnergyTest U) :
    MemLp (gradient f) 2 volume := by
  have hfun : gradient f = (InnerProductSpace.toDual ℝ (E 5)).symm ∘ fderiv ℝ (f : E 5 → ℝ) := by
    funext x
    rw [Function.comp_apply,←cartesian_gradient_dual,LinearIsometryEquiv.symm_apply_apply]
  rw [hfun]
  exact ((InnerProductSpace.toDual ℝ (E 5)).symm.continuous.comp (f.contDiff.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
    ((f.hasCompactSupport.fderiv ℝ).comp_left (map_zero _))

/-- This linear map represents the Cartesian gradient of each test in the
whole-space Hilbert space of square-integrable vector fields. -/
def vacuumTestGradient {U : TopologicalSpace.Opens (E 5)} : VacuumEnergyTest U →ₗ[ℝ] VacuumGradient where
  toFun f := (vacuum_test_gradient_memLp f).toLp _
  map_add' f g := by
    have he : gradient (f+g : VacuumEnergyTest U) = gradient f+gradient g := by
      funext x
      apply (InnerProductSpace.toDual ℝ (E 5)).injective
      rw [Pi.add_apply,map_add,cartesian_gradient_dual,cartesian_gradient_dual,cartesian_gradient_dual]
      exact fderiv_add (f.contDiff.differentiable (by simp) x) (g.contDiff.differentiable (by simp) x)
    rw [←MemLp.toLp_add,MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))]
  map_smul' c f := by
    have he : gradient (c • f : VacuumEnergyTest U) = c • gradient f := by
      funext x
      apply (InnerProductSpace.toDual ℝ (E 5)).injective
      rw [Pi.smul_apply,map_smul,cartesian_gradient_dual,cartesian_gradient_dual]
      exact fderiv_const_smul (f.contDiff.differentiable (by simp) x) c
    change _ = c • (vacuum_test_gradient_memLp f).toLp _
    rw [←MemLp.toLp_const_smul,MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))]

theorem vacuum_test_gradient_ae {U : TopologicalSpace.Opens (E 5)} (f : VacuumEnergyTest U) :
    vacuumTestGradient f =ᵐ[volume] gradient f := (vacuum_test_gradient_memLp f).coeFn_toLp

/-- The homogeneous Sobolev estimate bounds the L^{10/3} norm of a potential
by the L² norm of its gradient, independently of its support. -/
theorem vacuum_test_sobolev :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : TopologicalSpace.Opens (E 5)} (f : VacuumEnergyTest U),
      ‖vacuumTestValue f‖ ≤ C*‖vacuumTestGradient f‖ := by
  let S : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E 5)) 2
  refine ⟨(S:ℝ)+1,by positivity,?_⟩
  intro U f
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (E 5)) f.contDiff f.hasCompactSupport
    (p := 2) (p' := 10/3) (by norm_num) (by simp [finrank_euclideanSpace]) (by norm_num [finrank_euclideanSpace])
  have heq : eLpNorm (fderiv ℝ (f : E 5 → ℝ)) 2 volume = eLpNorm (gradient f) 2 volume :=
    eLpNorm_congr_norm_ae (f.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
      (vacuum_test_gradient_memLp f).aestronglyMeasurable (ae_of_all _ (fun x => by
        rw [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map]))
  change eLpNorm (f : E 5 → ℝ) VacuumPotentialExponent volume ≤ (S:ℝ≥0∞)*eLpNorm (fderiv ℝ (f : E 5 → ℝ)) 2 volume at hs
  rw [heq] at hs
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (vacuum_test_gradient_memLp f).eLpNorm_ne_top) hs
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hb
  change ‖(f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport (p := VacuumPotentialExponent) (μ := volume)).toLp f‖ ≤
    ((S:ℝ)+1)*‖(vacuum_test_gradient_memLp f).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  linarith only [hb,ENNReal.toReal_nonneg (a := eLpNorm (gradient f) 2 volume)]

/-- Sobolev completion recovers a scalar potential from a limit of gradients
of tests. Membership in L^{10/3} on the whole space fixes its additive constant. -/
theorem vacuum_potential_recovery_exists (U : TopologicalSpace.Opens (E 5)) :
    ∃ P : VacuumGradient →L[ℝ] VacuumPotential, ∀ f : VacuumEnergyTest U, P (vacuumTestGradient f) = vacuumTestValue f := by
  obtain ⟨C,hC,h⟩ := vacuum_test_sobolev
  let B := C⁻¹ • (vacuumTestValue (U := U))
  have hB (f : VacuumEnergyTest U) : ‖B f‖ ≤ ‖vacuumTestGradient f‖ := by
    change ‖C⁻¹ • vacuumTestValue f‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
    exact (mul_le_mul_of_nonneg_left (h f) (inv_nonneg.mpr hC.le)).trans_eq (inv_mul_cancel_left₀ hC.ne' _)
  obtain ⟨P,_,hP⟩ := Weak.exists_test_contraction vacuumTestGradient B hB
  refine ⟨C • P,fun f => ?_⟩
  change C • P (vacuumTestGradient f) = _
  rw [hP]
  change C • C⁻¹ • vacuumTestValue f = _
  rw [smul_smul,mul_inv_cancel₀ hC.ne',one_smul]

/-- These gradients are limits in whole-space energy of variations supported
strictly inside the open vacuum. Their zero Sobolev trace imposes Dirichlet
matching on every component of the fixed wall. -/
def vacuumVariationSpace (D : TopologicalSpace.Opens (E 5)) : Submodule ℝ VacuumGradient :=
  (LinearMap.range (vacuumTestGradient (U := D))).topologicalClosure

instance (D : TopologicalSpace.Opens (E 5)) : CompleteSpace (vacuumVariationSpace D) :=
  (LinearMap.range (vacuumTestGradient (U := D))).isClosed_topologicalClosure.completeSpace_coe

theorem vacuum_test_gradient_mem_variations {D : TopologicalSpace.Opens (E 5)} (f : VacuumEnergyTest D) :
    vacuumTestGradient f ∈ vacuumVariationSpace D :=
  Submodule.le_topologicalClosure _ ⟨f,rfl⟩

end Cowling
