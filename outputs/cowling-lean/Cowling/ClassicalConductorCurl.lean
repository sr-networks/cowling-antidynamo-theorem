module

public import Cowling.ClassicalConductorLift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- On the interior of the signed conductor section, differentiating the
actual electric trace gives the angular component of its physical curl. -/
theorem conductor_slice_curl (d : PhysicalData) (geo : Geometry d.conductor) {t : ℝ} {p : E 2}
    (hp : meridianPhysical p ∈ d.conductor) {e : E 2 → E 2}
    (hm : EqOn e (d.cavityWallElectric t) (meridianPhysical ⁻¹' closure d.conductor))
    (hd : DifferentiableAt ℝ (d.toroidalElectric t) (meridianPhysical p)) :
    cavityPlanarCurl e p = curl3 (d.toroidalElectric t) (meridianPhysical p) 1 := by
  let X := angleEmbedding 0
  let F := d.toroidalElectric t
  rw [meridian_physical_embedding] at hp hm hd ⊢
  let ids : Fin 2 → Fin 3 := ![0,2]
  have hX (i : Fin 2) : X (EuclideanSpace.single i 1) = EuclideanSpace.single (ids i) 1 := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [X,angle_embedding_apply,ids,EuclideanSpace.single]
  have hnear : e =ᶠ[𝓝 p] fun q => d.cavityWallElectric t q := by
    filter_upwards [(show IsOpen (X ⁻¹' d.conductor) from geo.isOpen.preimage X.continuous).mem_nhds hp]
      with q hq using hm (subset_closure hq)
  have he (i : Fin 2) : (fun q => e q i) =ᶠ[𝓝 p] (fun q => -(F (X q) (ids i))) := by
    filter_upwards [hnear] with q hq
    rw [hq]
    fin_cases i <;> simp [PhysicalData.cavityWallElectric,meridian_physical_embedding,X,F,ids]
  have h (i j : Fin 2) : spatialPartial i (fun q => e q j) p =
      -spatialPartial (ids i) (fun x => F x (ids j)) (X p) := by
    have hd' : DifferentiableAt ℝ (fun x => F x (ids j)) (X p) :=
      (EuclideanSpace.proj (ids j) : E 3 →L[ℝ] ℝ).differentiableAt.comp _ hd
    change fderiv ℝ (fun q => e q j) p _ = _
    rw [(he j).fderiv_eq,fderiv_fun_neg,neg_apply]
    congr 1
    change fderiv ℝ ((fun x => F x (ids j)) ∘ X) p _ = _
    rw [fderiv_comp _ hd' X.differentiableAt,X.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,hX]
    rfl
  rw [cavityPlanarCurl,h,h]
  change -spatialPartial 0 (fun x => F x 2) _ - -spatialPartial 2 (fun x => F x 0) _ = _
  change _ = spatialPartial 2 (fun x => F x 0) (X p)-spatialPartial 0 (fun x => F x 2) (X p)
  ring

/-- The rotated curl of the lifted conductor profile is the time derivative
of the actual toroidal magnetic field at every positive-radius conductor
point. The scalar toroidal equation supplies the derivative. -/
theorem conductor_meridional_curl_source (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hq : d.ToroidalEquation) {t : ℝ} (ht : 0 < t)
    (hcoef : ∀ x ∈ d.conductor, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], DifferentiableAt ℝ f (liftPhysical x))
    {e : E 2 → E 2} (heq : EqOn e (d.cavityWallElectric t) (meridianPhysical ⁻¹' closure d.conductor))
    {x : E 3} (hx : x ∈ d.conductor) (hρ : 0 < physicalMeridian x 0) :
    HasDerivAt (fun s => d.toroidalField s x) (revolvedSource (cavityPlanarCurl e) x) t := by
  let p := physicalMeridian x
  let y := liftPhysical x
  let k := deriv (fun s => d.qInterior s y) t
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  have hpx : meridianPhysical p ∈ d.conductor := by
    change meridianSection (rhoSquared3 x,x 2) ∈ d.conductor
    exact hθ ▸ (geo.rotational θ x).mpr hx
  obtain ⟨hd,hcurl⟩ := toroidal_electric_of_scalar_equation d geo hs hr hq ht hpx (hcoef _ hpx)
  have htime : (fun s => d.qInterior s (liftPhysical (meridianPhysical p))) =ᶠ[𝓝 t] fun s => d.qInterior s y := by
    filter_upwards [Ioi_mem_nhds ht] with s h
    rw [meridian_physical_lift]
    exact (hs s (le_of_lt h)).2.2.2.1 _ _ (physical_meridian_lift_radius x) rfl
  have hsec : cavityPlanarCurl e p = k*p 0 := by
    rw [conductor_slice_curl d geo hpx heq hd,hcurl,htime.deriv_eq]
    rfl
  have hsrc : revolvedSource (cavityPlanarCurl e) x = k • rotationGenerator x := by
    change (!₂[-x 1/p 0*cavityPlanarCurl e p,x 0/p 0*cavityPlanarCurl e p,0] : E 3) = _
    rw [hsec]
    have hp : p 0 ≠ 0 := hρ.ne'
    ext i
    fin_cases i <;> simp [rotationGenerator] <;> field_simp
  have hy := (d.mem_lift_conductor geo x).mpr hx
  rw [hsrc]
  apply (((hr t ht).2.2.2 y hy).hasDerivAt.smul_const (rotationGenerator x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s h
  rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,(hm s (le_of_lt h) y (subset_closure hy)).2]

end Cowling
