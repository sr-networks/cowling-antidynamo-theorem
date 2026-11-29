module

public import Cowling.ClassicalOffAxisCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Reflection averaging preserves the conductor values and gives a compact
extension whose radial component is odd and whose axial component is even. -/
theorem symmetric_meridional_lift {S : Set (E 2)} (hS : IsCompact S)
    (hR : ∀ p ∈ S, radiusReflection p ∈ S) {v : E 2 → E 2}
    (hv : ∀ p ∈ S, ContDiffAt ℝ 1 v p)
    (hs : ∀ p ∈ S, v (radiusReflection p) = radiusReflection (v p)) :
    ∃ e : E 2 → E 2, ContDiff ℝ 1 e ∧ HasCompactSupport e ∧ EqOn e v S ∧
      ∀ p, e (radiusReflection p) = radiusReflection (e p) := by
  obtain ⟨w,hw,hc,hm⟩ := cavity_compact_wall_lift hS hv
  let u := fun p => radiusReflection (w (radiusReflection p))
  have hd : ContDiff ℝ 1 u := radiusReflection.toContinuousLinearEquiv.contDiff.comp
    (hw.comp radiusReflection.toContinuousLinearEquiv.contDiff)
  have hk : HasCompactSupport u := (hc.comp_homeomorph radiusReflection.toHomeomorph).comp_left
    (g := radiusReflection) (map_zero _)
  refine ⟨fun p => (1/2 : ℝ) • (w p+u p),(contDiff_const (c := (1/2 : ℝ))).smul (hw.add hd),
    (hc.add hk).comp_left (g := fun x : E 2 => (1/2 : ℝ) • x) (smul_zero _),?_,?_⟩
  · intro p hp
    change (1/2 : ℝ) • (w p+radiusReflection (w (radiusReflection p))) = v p
    rw [hm hp,hm (hR p hp),hs p hp,radius_reflection_twice,←two_smul ℝ,smul_smul]
    norm_num
  · intro p
    dsimp only [u]
    rw [map_smul,map_add,radius_reflection_twice,radius_reflection_twice,add_comm]

/-- The curl of a planar field vanishes off its closed support. -/
theorem cavity_planar_curl_off_support {e : E 2 → E 2} {p : E 2} (hp : p ∉ tsupport e) :
    cavityPlanarCurl e p = 0 := by
  have h (i j : Fin 2) : spatialPartial i (fun y => e y j) p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => hp ((tsupport_comp_subset (g := fun a : E 2 => a j) rfl e)
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) hx)))
  rw [cavityPlanarCurl,h,h,sub_zero]

/-- The compact test function gives the distributional sign of the scalar
curl on the entire signed meridian. -/
theorem compact_planar_curl_pair {e : E 2 → E 2} (he : ContDiff ℝ 1 e) (φ : CavityProbe) :
    (∫ p, inner ℝ (e p) (cavityRotation (gradient φ p))) = ∫ p, cavityPlanarCurl e p*φ p := by
  have hd (j : Fin 2) : ContDiff ℝ 1 (fun p => e p j) :=
    (EuclideanSpace.proj j : E 2 →L[ℝ] ℝ).contDiff.comp he
  have hφ : ContDiff ℝ 1 (φ : E 2 → ℝ) := φ.contDiff.of_le (by simp)
  have hc (i j : Fin 2) : Integrable (fun p => spatialPartial i (fun y => e y j) p * φ p) :=
    ((((hd j).continuous_fderiv (by decide)).clm_apply continuous_const).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have hp (i j : Fin 2) : Integrable (fun p => e p j * spatialPartial i φ p) :=
    ((hd j).continuous.mul ((hφ.continuous_fderiv (by decide)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left
  have h (i j : Fin 2) : (∫ p, e p j*spatialPartial i φ p) = -(∫ p, spatialPartial i (fun y => e y j) p*φ p) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hc i j) (hp i j)
      (((hd j).continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
      (fun p _ => (hd j).differentiable (by decide) p) (fun p _ => hφ.differentiable (by decide) p)
  have hv (p : E 2) : inner ℝ (e p) (cavityRotation (gradient φ p)) =
      e p 0*spatialPartial 1 φ p-e p 1*spatialPartial 0 φ p := by
    simp [cavity_rotation_apply,inner_eq_dot,dot,Fin.sum_univ_two,gradient]
    ring
  simp_rw [hv,cavityPlanarCurl,sub_mul]
  rw [integral_sub (hp 1 0) (hp 0 1),integral_sub (hc 0 1) (hc 1 0),h,h]
  ring

/-- Revolving a compact continuously differentiable meridional electric
profile gives a whole-space energy field. Its curl is the rotated scalar
curl, including when the support crosses the rotation axis. -/
theorem compact_meridional_global_curl {e : E 2 → E 2} (he : ContDiff ℝ 1 e) (hk : HasCompactSupport e) :
    MemLp (fun x => -revolvedElectric e x) 2 volume ∧ MemLp (revolvedSource (cavityPlanarCurl e)) 2 volume ∧
      HasGlobalCurl (realizedField (fun x => -revolvedElectric e x)) (realizedField (revolvedSource (cavityPlanarCurl e))) := by
  let D := tsupport e
  let Ω := revolvedDomain (D ∩ positiveMeridian)
  have hs := cavity_planar_curl_continuous he
  have hsk : HasCompactSupport (cavityPlanarCurl e) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun p hp => by
      by_contra h
      exact hp (cavity_planar_curl_off_support h)) (isClosed_tsupport _))
  have hplanar (φ : CavityProbe) : (∫ p in D, inner ℝ (e p) (cavityRotation (gradient φ p))) =
      ∫ p in D, cavityPlanarCurl e p*φ p := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun p => inner ℝ (e p) _) (fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport hp,inner_zero_left]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun p => cavityPlanarCurl e p*φ p) (fun p hp => by
        rw [cavity_planar_curl_off_support hp,zero_mul])]
    exact compact_planar_curl_pair he φ
  obtain ⟨hE,hF,hcurl⟩ := signed_section_global_curl (isClosed_tsupport e).measurableSet hk.isBounded hs.measurable
    ((hs.memLp_of_hasCompactSupport hsk).restrict D) he.continuous.measurable
    ((he.continuous.memLp_of_hasCompactSupport hk).restrict D) hplanar
  have heq : Ω.indicator (fun x => -revolvedElectric e x) =ᵐ[volume] (fun x => -revolvedElectric e x) ∧
      Ω.indicator (revolvedSource (cavityPlanarCurl e)) =ᵐ[volume] revolvedSource (cavityPlanarCurl e) := by
    apply eventually_and.mp
    filter_upwards [radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx
    have hr : physicalMeridian x ∈ positiveMeridian := hx
    by_cases hD : physicalMeridian x ∈ D
    · have hΩ : x ∈ Ω := ⟨hD,hr⟩
      simp only [indicator_of_mem hΩ,and_self]
    · have hΩ : x ∉ Ω := fun h => hD h.1
      have hz := image_eq_zero_of_notMem_tsupport hD
      have hz' := cavity_planar_curl_off_support hD
      simp [indicator_of_notMem hΩ,revolvedElectric,revolvedSource,hz,hz']
      ext i
      fin_cases i <;> rfl
  have E₂ := hE.ae_eq heq.1
  have F₂ := hF.ae_eq heq.2
  have hid {f g : E 3 → E 3} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (h : f =ᵐ[volume] g) :
      realizedField f = realizedField g :=
    Lp.ext ((realizedField_rep hf).trans (h.trans (realizedField_rep hg).symm))
  exact ⟨E₂,F₂,hid hE E₂ heq.1 ▸ hid hF F₂ heq.2 ▸ hcurl⟩

end Cowling
