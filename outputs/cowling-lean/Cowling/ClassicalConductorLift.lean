module

public import Cowling.ClassicalMeridionalLift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The radial Euler derivative and the axial derivative of a rotation-invariant
scalar depend only on its radius and height. -/
theorem lifted_meridional_derivatives {u : E 5 → ℝ} (hs : Axisymmetric5 u) :
    Axisymmetric5 (radialEuler u) ∧ Axisymmetric5 (spatialPartial 4 u) := by
  have hpair (x y : E 5) (hr : rhoSquared5 x = rhoSquared5 y) (hz : x 4 = y 4) :
      radialEuler u x = radialEuler u y ∧ spatialPartial 4 u x = spatialPartial 4 u y := by
    obtain ⟨R,hxy,hR⟩ := lifted_radius_isometry hr hz
    let k := EuclideanSpace.single (4 : Fin 5) (1:ℝ)
    have hk : R k = k := by
      apply ext_inner_right ℝ
      intro v
      obtain ⟨z,rfl⟩ := R.surjective v
      rw [R.inner_map_map]
      simpa [k,EuclideanSpace.inner_single_left] using (hR z).2.symm
    have hcomp : u ∘ R.toContinuousLinearEquiv = u := funext (fun z => hs (R z) z (hR z).1 (hR z).2)
    have hder (a : E 5) : fderiv ℝ u x a = fderiv ℝ u y (R a) := by
      have h := R.toContinuousLinearEquiv.comp_right_fderiv (f := u) (x := x)
      rw [hcomp] at h
      have ha := congrArg (fun L : E 5 →L[ℝ] ℝ => L a) h
      change fderiv ℝ u x a = fderiv ℝ u (R x) (R a) at ha
      rwa [hxy] at ha
    have hvec (z : E 5) : ∑ i : Fin 4, z i.castSucc • EuclideanSpace.single i.castSucc (1:ℝ) = z-z 4 • k := by
      ext j
      fin_cases j <;> simp [k,Fin.sum_univ_succ,EuclideanSpace.single]
    have hrule (z : E 5) : radialEuler u z = fderiv ℝ u z (z-z 4 • k) := by
      rw [←hvec,map_sum]
      simp [radialEuler,spatialPartial]
    refine ⟨?_,?_⟩
    · simpa only [hrule,map_sub,map_smul,hxy,hk,hz] using hder (x-x 4 • k)
    · have h := hder k
      rwa [hk] at h
  exact ⟨fun x y hr hz => (hpair x y hr hz).1,fun x y hr hz => (hpair x y hr hz).2⟩

/-- The first scalar multiplies the horizontal position and the second scalar
is the axial component of the conductor's negative meridional electric field. -/
def PhysicalData.meridionalOhmFactors (d : PhysicalData) (t : ℝ) (y : E 5) : E 2 :=
  !₂[-d.vz t y*d.qInterior t y + d.omega t y*(2*d.wInterior t y+radialEuler (d.wInterior t) y)
      + d.eta t y*spatialPartial 4 (d.qInterior t) y,
    rhoSquared5 y*(d.a t y*d.qInterior t y+d.omega t y*spatialPartial 4 (d.wInterior t) y)
      - d.eta t y*(2*d.qInterior t y+radialEuler (d.qInterior t) y)]

theorem meridional_ohm_invariant (d : PhysicalData) (hs : d.AxisymmetricData) {t : ℝ} (ht : 0 ≤ t)
    {y z : E 5} (hr : rhoSquared5 y = rhoSquared5 z) (hz : y 4 = z 4) :
    d.meridionalOhmFactors t y = d.meridionalOhmFactors t z := by
  obtain ⟨_,_,hw,hq,hη,ha,hv,hΩ⟩ := hs t ht
  obtain ⟨hwr,hwz⟩ := lifted_meridional_derivatives hw
  obtain ⟨hqr,hqz⟩ := lifted_meridional_derivatives hq
  simp only [PhysicalData.meridionalOhmFactors,hw y z hr hz,hq y z hr hz,hη y z hr hz,ha y z hr hz,
    hv y z hr hz,hΩ y z hr hz,hwr y z hr hz,hwz y z hr hz,hqr y z hr hz,hqz y z hr hz,hr]

theorem physical_meridional_ohm (d : PhysicalData) {t : ℝ} {x : E 3}
    (hs : Axisymmetric5 (d.wInterior t)) (hw : DifferentiableAt ℝ (d.wInterior t) (liftPhysical x)) :
    let a := d.meridionalOhmFactors t (liftPhysical x)
    d.toroidalElectric t x = !₂[x 0*a 0,x 1*a 0,a 1] := by
  dsimp only
  rw [PhysicalData.toroidalElectric,physical_flux_gradient hs hw]
  ext i
  fin_cases i <;> simp [meridionalTransport,physicalFlux,PhysicalData.meridionalOhmFactors,
    PhysicalData.poloidalFrom,slice_radius,slice_euler] <;> ring

theorem signed_wall_electric (d : PhysicalData) {t : ℝ} {p : E 2} (hs : Axisymmetric5 (d.wInterior t))
    (hw : DifferentiableAt ℝ (d.wInterior t) (meridionalPoint p)) :
    let a := d.meridionalOhmFactors t (meridionalPoint p)
    d.cavityWallElectric t p = !₂[-(p 0*a 0),-a 1] := by
  rw [←meridian_physical_lift] at hw
  simp only [PhysicalData.cavityWallElectric,physical_meridional_ohm d hs hw,meridian_physical_lift]
  rfl

theorem meridian_physical_embedding : meridianPhysical = angleEmbedding 0 := by
  funext p
  simp [meridianPhysical,angle_embedding_apply]

theorem reflected_meridian_at_pi (p : E 2) :
    meridianPhysical (radiusReflection p) = rotate Real.pi (meridianPhysical p) := by
  ext i
  fin_cases i <;> simp [meridianPhysical,radiusReflection,rotate]

theorem physical_meridian_lift_radius (x : E 3) :
    rhoSquared5 (meridionalPoint (physicalMeridian x)) = rhoSquared5 (liftPhysical x) := by
  rw [slice_radius]
  simp [meridionalPoint,physicalMeridian,radiusHeight,rhoSquared5,Fin.sum_univ_succ,
    Real.sq_sqrt (show 0 ≤ rhoSquared3 x by unfold rhoSquared3; positivity)]

/-- A compact signed planar lift can be chosen from the actual conductor Ohm
field on a bounded conductor of revolution. Its rotation agrees with the
physical meridional electric field throughout the positive-radius conductor
and its wall. -/
theorem compact_conductor_meridional_lift (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) {t : ℝ} (ht : 0 ≤ t)
    (hreg : ∀ x ∈ closure d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ ContDiffAt ℝ 2 (d.qInterior t) (liftPhysical x) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (liftPhysical x)) :
    ∃ e : E 2 → E 2, ContDiff ℝ 1 e ∧ HasCompactSupport e ∧
      (∀ p, e (radiusReflection p) = radiusReflection (e p)) ∧
      EqOn e (d.cavityWallElectric t) (meridianPhysical ⁻¹' closure d.conductor) ∧
      ∀ x ∈ closure d.conductor, 0 < physicalMeridian x 0 → -revolvedElectric e x = d.toroidalElectric t x := by
  let S := meridianPhysical ⁻¹' closure d.conductor
  have hS : IsCompact S := by
    change IsCompact (meridianPhysical ⁻¹' _)
    rw [meridian_physical_embedding]
    exact (angle_embedding_isometry 0).isClosedEmbedding.isProperMap.isCompact_preimage geo.bounded.isCompact_closure
  have hrot (θ : ℝ) : MapsTo (rotate θ) (closure d.conductor) (closure d.conductor) :=
    (show MapsTo (rotate θ) d.conductor d.conductor from fun p hp => (geo.rotational θ p).2 hp).closure
      (show Continuous (rotate θ) by unfold rotate; fun_prop)
  have hR (p : E 2) (hp : p ∈ S) : radiusReflection p ∈ S := by
    change meridianPhysical (radiusReflection p) ∈ closure d.conductor
    rw [reflected_meridian_at_pi]
    exact hrot _ hp
  have hr (p : E 2) (hp : p ∈ S) := hreg (meridianPhysical p) hp
  simp only [meridian_physical_lift] at hr
  have hd (p : E 2) (hp : p ∈ S) := ((hr p hp).1).differentiableAt (by decide)
  have sw := (hs t ht).2.2.1
  have hsym (p : E 2) (hp : p ∈ S) : d.cavityWallElectric t (radiusReflection p) = radiusReflection (d.cavityWallElectric t p) := by
    rw [signed_wall_electric d sw (hd _ (hR p hp)),signed_wall_electric d sw (hd _ hp)]
    have h := meridional_ohm_invariant d hs ht (y := meridionalPoint (radiusReflection p)) (z := meridionalPoint p)
      (by simp [meridionalPoint,radiusReflection,rhoSquared5,Fin.sum_univ_succ]) rfl
    rw [h]
    ext i
    fin_cases i <;> simp [radiusReflection]
  obtain ⟨e,he,hk,hm,hsym'⟩ := symmetric_meridional_lift hS hR (fun p hp =>
    physical_cavity_wall_regular d t p (hr p hp).1 (hr p hp).2.1 (hr p hp).2.2) hsym
  refine ⟨e,he,hk,hsym',hm,?_⟩
  intro x hx hρ
  let p := physicalMeridian x
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  have hp : p ∈ S := by
    change meridianSection (rhoSquared3 x,x 2) ∈ closure d.conductor
    rw [hθ]
    exact hrot _ hx
  have hf := meridional_ohm_invariant d hs ht (physical_meridian_lift_radius x) rfl
  rw [physical_meridional_ohm d sw ((hreg x hx).1.differentiableAt (by decide))]
  change -(!₂[x 0/p 0*e p 0,x 1/p 0*e p 0,e p 1] : E 3) = _
  rw [hm hp,signed_wall_electric d sw (hd p hp),show d.meridionalOhmFactors t (meridionalPoint p) = _ from hf]
  have hp₀ : p 0 ≠ 0 := hρ.ne'
  ext i
  fin_cases i <;> simp <;> field_simp

end Cowling
