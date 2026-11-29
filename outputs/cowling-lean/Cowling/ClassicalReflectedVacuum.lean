module

public import Cowling.ClassicalVacuumCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Reflecting the signed radius across the rotation axis preserves planar area. -/
def radiusReflection : E 2 ≃ₗᵢ[ℝ] E 2 where
  toFun p := !₂[-p 0,p 1]
  invFun p := !₂[-p 0,p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem radius_reflection_twice (p : E 2) : radiusReflection (radiusReflection p) = p :=
  radiusReflection.left_inv p

theorem reflected_area_integral_zero {D : Set (E 2)} (hD : MeasurableSet D)
    (hsym : ∀ p, radiusReflection p ∈ D ↔ p ∈ D) {f : E 2 → ℝ}
    (hf : ∀ p ∈ D, f (radiusReflection p) = -f p) : (∫ p in D, f p) = 0 := by
  have hpre : radiusReflection ⁻¹' D = D := Set.ext hsym
  have h := radiusReflection.measurePreserving.restrict_preimage hD
  rw [hpre] at h
  have heq := h.integral_comp radiusReflection.toHomeomorph.measurableEmbedding f
  rw [setIntegral_congr_fun hD hf,integral_neg] at heq
  linarith

/-- The curl of an equivariant planar electric field is odd in the signed
radius. This is a spatial chain rule for the two Cartesian components. -/
theorem reflected_planar_curl {e : E 2 → E 2} (he : ContDiff ℝ 1 e)
    (hs : ∀ p, e (radiusReflection p) = radiusReflection (e p)) (p : E 2) :
    cavityPlanarCurl e (radiusReflection p) = -cavityPlanarCurl e p := by
  let R := radiusReflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hd (j : Fin 2) (x : E 2) : DifferentiableAt ℝ (fun y => e y j) x :=
    (EuclideanSpace.proj j : E 2 →L[ℝ] ℝ).differentiableAt.comp x (he.differentiable (by decide) x)
  have h₀ : (fun y => e (R y) 1) = fun y => e y 1 := by
    funext y; change e (radiusReflection y) 1 = _; rw [hs y]; rfl
  have h₁ : (fun y => e (R y) 0) = fun y => -e y 0 := by
    funext y; change e (radiusReflection y) 0 = _; rw [hs y]; rfl
  have hr (j : Fin 2) (v : E 2) : fderiv ℝ (fun y => e (R y) j) p v = fderiv ℝ (fun y => e y j) (R p) (R v) := by
    change fderiv ℝ ((fun y => e y j) ∘ R) p v = _
    rw [fderiv_comp p (hd j _) R.differentiableAt,R.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  have hr₀ : R (EuclideanSpace.single 0 1) = -(EuclideanSpace.single 0 1) := by
    ext i; fin_cases i <;> simp [R,radiusReflection,EuclideanSpace.single]
  have hr₁ : R (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [R,radiusReflection,EuclideanSpace.single]
  have hZ := hr 1 (EuclideanSpace.single 0 1)
  have hR := hr 0 (EuclideanSpace.single 1 1)
  rw [hr₀,map_neg,h₀] at hZ
  rw [hr₁,h₁,fderiv_fun_neg,neg_apply] at hR
  change spatialPartial 0 (fun y => e y 1) p = -spatialPartial 0 (fun y => e y 1) (radiusReflection p) at hZ
  change -spatialPartial 1 (fun y => e y 0) p = spatialPartial 1 (fun y => e y 0) (radiusReflection p) at hR
  unfold cavityPlanarCurl
  linarith

/-- If a signed vacuum section is invariant under reflection, the residual
curl of a symmetric wall lift automatically has zero integral. This produces
a global square-integrable correction on the revolved region whose curl
cancels that of the wall lift. -/
theorem reflected_vacuum_curl_correction {D : Set (E 2)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : IsConnected D) (hw : Weak.SmoothBoundary D) (hR : ∀ p, radiusReflection p ∈ D ↔ p ∈ D)
    {e : E 2 → E 2} (he : ContDiff ℝ 1 e) (hs : ∀ p, e (radiusReflection p) = radiusReflection (e p)) :
    let Ω := revolvedDomain (D ∩ positiveMeridian)
    let f := fun p => -cavityPlanarCurl e p
    ∃ P : Field, (∀ᵐ x ∂volume, x ∉ Ω → P x = 0) ∧
      MemLp (Ω.indicator (revolvedSource f)) 2 volume ∧ HasGlobalCurl P (realizedField (Ω.indicator (revolvedSource f))) := by
  let f := fun p => -cavityPlanarCurl e p
  have hf : Continuous f := (cavity_planar_curl_continuous he).neg
  obtain ⟨K,hK⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  apply revolved_vacuum_correction ho hb hc hw hf.measurable (cavity_continuous_integrable hb hf) (abs_nonneg K)
    (ae_restrict_of_forall_mem ho.measurableSet (fun p hp => (hK p (subset_closure hp)).trans (le_abs_self K)))
  exact reflected_area_integral_zero ho.measurableSet hR (fun p _ => congrArg Neg.neg (reflected_planar_curl he hs p))

end Cowling
