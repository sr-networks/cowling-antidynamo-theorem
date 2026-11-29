module

public import Cowling.ClassicalRadialCalculus

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling
open Weak

/-- The physical scalar flux is the five-dimensional poloidal potential
multiplied by the squared cylindrical radius. -/
def physicalFlux (u : E 5 → ℝ) (x : E 3) : ℝ := rhoSquared3 x*u (liftPhysical x)

theorem physical_radius_partial (x : E 3) (i : Fin 3) : spatialPartial i rhoSquared3 x =
    2*x 0*(if (0 : Fin 3)=i then 1 else 0)+2*x 1*(if (1 : Fin 3)=i then 1 else 0) := by
  let p (j : Fin 3) := (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ)
  have hd := ((((p 0).hasFDerivAt (x := x)).pow 2).add (((p 1).hasFDerivAt (x := x)).pow 2)).fderiv
  change fderiv ℝ rhoSquared3 x = _ at hd
  unfold spatialPartial
  rw [hd]
  fin_cases i <;> simp [p,EuclideanSpace.single]

theorem physical_flux_gradient {u : E 5 → ℝ} (hs : Axisymmetric5 u) {x : E 3}
    (hd : DifferentiableAt ℝ u (liftPhysical x)) :
    let y := liftPhysical x
    gradient (physicalFlux u) x =
      !₂[x 0*(2*u y+radialEuler u y),x 1*(2*u y+radialEuler u y),rhoSquared3 x*spatialPartial 4 u y] := by
  let y := liftPhysical x
  have h₀ : spatialPartial 0 u y = x 0*liftedRadialDerivative u y := lifted_radial_partial hs hd 0
  have h₁ : spatialPartial 1 u y = x 1*liftedRadialDerivative u y := lifted_radial_partial hs hd 1
  have he : radialEuler u y = rhoSquared3 x*liftedRadialDerivative u y :=
    (lifted_euler_radial hs hd).trans (by rw [show rhoSquared5 y = rhoSquared3 x from slice_radius x])
  have hr : DifferentiableAt ℝ rhoSquared3 x := by unfold rhoSquared3; fun_prop
  have h (i : Fin 3) : spatialPartial i (physicalFlux u) x =
      rhoSquared3 x*spatialPartial (physicalDirection i) u y+u y*spatialPartial i rhoSquared3 x :=
    (cartesian_partial_mul hr (differentiableAt_physical_slice hd) i).trans
      (by rw [physical_slice_partial hd])
  ext i
  change spatialPartial i (physicalFlux u) x = _
  fin_cases i <;> simp [h,physicalDirection,physical_radius_partial,he,h₀,h₁,y] <;> ring

/-- The advection contribution to the meridional electric field has horizontal
components from axial velocity and a vertical component from radial velocity. -/
def meridionalTransport (h k : E 5 → ℝ) (x : E 3) : E 3 :=
  !₂[-x 0*h (liftPhysical x),-x 1*h (liftPhysical x),physicalFlux k x]

theorem meridional_transport_curl {h k : E 5 → ℝ} (ha : Axisymmetric5 h) (hb : Axisymmetric5 k) {x : E 3}
    (hh : DifferentiableAt ℝ h (liftPhysical x)) (hk : DifferentiableAt ℝ k (liftPhysical x)) :
    let y := liftPhysical x
    curl3 (meridionalTransport h k) x =
      (-(spatialPartial 4 h y + 2*k y+radialEuler k y)) • rotationGenerator x := by
  let y := liftPhysical x
  have hg := physical_flux_gradient hb hk
  have h₀ : spatialPartial 0 (physicalFlux k) x = x 0*(2*k y+radialEuler k y) := congrArg (fun v : E 3 => v 0) hg
  have h₁ : spatialPartial 1 (physicalFlux k) x = x 1*(2*k y+radialEuler k y) := congrArg (fun v : E 3 => v 1) hg
  have hrot : x 0*spatialPartial 1 h y-x 1*spatialPartial 0 h y = 0 := lifted_angular_derivative ha hh 0 1
  have he0 : (fun z => meridionalTransport h k z 0) = fun z => -z 0*h (liftPhysical z) := rfl
  have he1 : (fun z => meridionalTransport h k z 1) = fun z => -z 1*h (liftPhysical z) := rfl
  have he2 : (fun z => meridionalTransport h k z 2) = physicalFlux k := rfl
  simp only [curl3,he0,he1,he2,h₀,h₁,physical_neg_coord_partial hh]
  ext i
  fin_cases i <;> simp [rotationGenerator,physicalDirection,y]
  · ring
  · ring
  · linarith only [hrot]

theorem axisymmetric_product {u v : E 5 → ℝ} (hu : Axisymmetric5 u) (hv : Axisymmetric5 v) :
    Axisymmetric5 (fun y => u y*v y) :=
  fun x y hr hz => congrArg₂ (fun a b : ℝ => a*b) (hu x y hr hz) (hv x y hr hz)

/-- The curl of the meridional advection field gives the full compressible
transport and reaction terms of the lifted toroidal equation. -/
theorem toroidal_advection_curl (d : PhysicalData) {q : E 5 → ℝ} {t : ℝ} {x : E 3}
    (sa : Axisymmetric5 (d.a t)) (sv : Axisymmetric5 (d.vz t)) (sq : Axisymmetric5 q)
    (ha : DifferentiableAt ℝ (d.a t) (liftPhysical x)) (hv : DifferentiableAt ℝ (d.vz t) (liftPhysical x))
    (hq : DifferentiableAt ℝ q (liftPhysical x)) :
    let y := liftPhysical x
    curl3 (meridionalTransport (fun z => d.vz t z*q z) (fun z => d.a t z*q z)) x =
      (-(dot (d.liftedVelocity t y) (gradient q y)+(divergence (d.liftedVelocity t) y-2*d.a t y)*q y)) •
        rotationGenerator x := by
  dsimp only
  rw [meridional_transport_curl (axisymmetric_product sv sq) (axisymmetric_product sa sq) (hv.mul hq) (ha.mul hq),
    cartesian_partial_mul hv hq,euler_mul ha hq,physical_lifted_advection,lifted_velocity_divergence d ha,
    ←slice_euler q x]
  congr 1
  ring


theorem physical_slice_contDiffAt {u : E 5 → ℝ} {n : ℕ∞ω} {x : E 3}
    (hu : ContDiffAt ℝ n u (liftPhysical x)) :
    ContDiffAt ℝ n (fun z => u (liftPhysical z)) x := by
  have h : ContDiffAt ℝ n u (physicalLiftLinear x) := (physicalLiftLinear_apply x) ▸ hu
  simpa only [Function.comp_def,physicalLiftLinear_apply] using h.comp x physicalLiftLinear.contDiff.contDiffAt

theorem physical_flux_contDiffAt {u : E 5 → ℝ} {n : ℕ∞ω} {x : E 3}
    (hu : ContDiffAt ℝ n u (liftPhysical x)) : ContDiffAt ℝ n (physicalFlux u) x :=
  (show ContDiffAt ℝ n rhoSquared3 x by unfold rhoSquared3; fun_prop).mul (physical_slice_contDiffAt hu)

theorem local_poloidal_reconstruction {u : E 5 → ℝ} {x : E 3} (hu : ContDiffAt ℝ 2 u (liftPhysical x)) :
    ContDiffAt ℝ 1 (PhysicalData.poloidalFrom u) x := by
  have hU := physical_slice_contDiffAt (hu.of_le (m := 1) (by decide))
  have h (i : Fin 5) : ContDiffAt ℝ 1 (fun p => spatialPartial i u (liftPhysical p)) x :=
    physical_slice_contDiffAt ((hu.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.neg.mul (h 4)
  · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.neg.mul (h 4)
  · exact (((contDiffAt_const.mul hU).add ((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.mul (h 0))).add
      ((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.mul (h 1)))

theorem local_curl_smul {f : E 3 → ℝ} {g : E 3 → E 3} {x : E 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    curl3 (fun y => f y • g y) x = cross3 (gradient f x) (g x)+f x • curl3 g x := by
  have h (i j : Fin 3) : spatialPartial i (fun y => f y*g y j) x =
      f x*spatialPartial i (fun y => g y j) x+g x j*spatialPartial i f x :=
    cartesian_partial_mul hf ((EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).differentiableAt.comp x hg) i
  ext i
  fin_cases i <;> simp [curl3,cross3,gradient,h] <;> ring

theorem slice_gradient_radial {u : E 5 → ℝ} (hs : Axisymmetric5 u) {x : E 3}
    (hd : DifferentiableAt ℝ u (liftPhysical x)) :
    let y := liftPhysical x
    gradient (fun p => u (liftPhysical p)) x =
      !₂[x 0*liftedRadialDerivative u y,x 1*liftedRadialDerivative u y,spatialPartial 4 u y] := by
  ext i
  change spatialPartial i (fun p => u (liftPhysical p)) x = _
  rw [physical_slice_partial hd]
  fin_cases i
  · exact lifted_radial_partial hs hd 0
  · exact lifted_radial_partial hs hd 1
  · rfl

/-- The rotational part of the meridional Ohm field is angular velocity times
the gradient of poloidal flux. Its curl is precisely the published shear forcing
in the toroidal scalar equation. -/
theorem toroidal_rotational_curl {Ω u : E 5 → ℝ} (sΩ : Axisymmetric5 Ω) (su : Axisymmetric5 u) {x : E 3}
    (hΩ : DifferentiableAt ℝ Ω (liftPhysical x)) (hu : ContDiffAt ℝ 2 u (liftPhysical x)) :
    let y := liftPhysical x
    curl3 (fun p => Ω (liftPhysical p) • gradient (physicalFlux u) p) x =
      (-spatialPartial 4 u y*radialEuler Ω y+(2*u y+radialEuler u y)*spatialPartial 4 Ω y) • rotationGenerator x := by
  dsimp only
  have hflux := physical_flux_contDiffAt hu
  have hd := (wall_gradient_contDiffAt (m := 1) hflux (by decide)).differentiableAt_one
  rw [local_curl_smul (differentiableAt_physical_slice hΩ) hd,wall_curl_gradient hflux,smul_zero,add_zero,
    slice_gradient_radial sΩ hΩ,physical_flux_gradient su (hu.differentiableAt (by decide)),
    lifted_euler_radial sΩ hΩ,slice_radius]
  ext i
  fin_cases i <;> simp [cross3,rotationGenerator] <;> ring

/-- Variable scalar diffusivity contributes the divergence-form lifted
diffusion and the radial coefficient multiplying the toroidal amplitude. -/
theorem toroidal_diffusion_curl {η q : E 5 → ℝ} (sη : Axisymmetric5 η) (sq : Axisymmetric5 q) {x : E 3}
    (hη : DifferentiableAt ℝ η (liftPhysical x)) (hq : ContDiffAt ℝ 2 q (liftPhysical x)) :
    let y := liftPhysical x
    curl3 (fun p => η (liftPhysical p) • PhysicalData.poloidalFrom q p) x =
      (-(divergence (fun z => η z • gradient q z) y+2*liftedRadialDerivative η y*q y)) • rotationGenerator x := by
  dsimp only
  rw [local_curl_smul (differentiableAt_physical_slice hη) (local_poloidal_reconstruction hq).differentiableAt_one,
    slice_gradient_radial sη hη,curl_poloidal_reconstruction sq hq,lifted_diffusion_expansion sη hη hq,
    slice_euler q]
  ext i
  fin_cases i <;> simp [cross3,PhysicalData.poloidalFrom,rotationGenerator] <;> ring


theorem local_curl_add {f g : E 3 → E 3} {x : E 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    curl3 (fun y => f y+g y) x = curl3 f x+curl3 g x := by
  have h (i j : Fin 3) : spatialPartial i (fun y => f y j+g y j) x =
      spatialPartial i (fun y => f y j) x+spatialPartial i (fun y => g y j) x := by
    have h₁ : DifferentiableAt ℝ (fun y => f y j) x := (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).differentiableAt.comp x hf
    have h₂ : DifferentiableAt ℝ (fun y => g y j) x := (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).differentiableAt.comp x hg
    unfold spatialPartial; rw [fderiv_fun_add h₁ h₂]; rfl
  ext i
  fin_cases i <;> simp [curl3,h] <;> ring

theorem local_meridional_transport {h k : E 5 → ℝ} {x : E 3}
    (hh : DifferentiableAt ℝ h (liftPhysical x)) (hk : DifferentiableAt ℝ k (liftPhysical x)) :
    DifferentiableAt ℝ (meridionalTransport h k) x := by
  have hi := differentiableAt_physical_slice hh
  have hc (i : Fin 3) : DifferentiableAt ℝ (fun p => meridionalTransport h k p i) x := by
    fin_cases i
    · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).differentiableAt.neg.mul hi
    · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).differentiableAt.neg.mul hi
    · exact (show DifferentiableAt ℝ rhoSquared3 x by unfold rhoSquared3; fun_prop).mul (differentiableAt_physical_slice hk)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiableAt.comp x (differentiableAt_pi.mpr hc)

/-- The conductor's meridional negative electric field consists of meridional
advection, differential rotation and resistive diffusion of the toroidal field. -/
def PhysicalData.toroidalElectric (d : PhysicalData) (t : ℝ) (p : E 3) : E 3 :=
  meridionalTransport (fun z => d.vz t z*d.qInterior t z) (fun z => d.a t z*d.qInterior t z) p+
    d.omega t (liftPhysical p) • gradient (physicalFlux (d.wInterior t)) p-
    d.eta t (liftPhysical p) • PhysicalData.poloidalFrom (d.qInterior t) p

/-- The toroidal scalar equation implies the ordinary meridional electric curl
law throughout the conductor. All variable diffusion, compressible transport
and rotational forcing terms are included at the rotation axis as well. -/
theorem toroidal_electric_of_scalar_equation (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (htor : d.ToroidalEquation)
    {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∈ d.conductor)
    (hcoef : ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], DifferentiableAt ℝ f (liftPhysical x)) :
    DifferentiableAt ℝ (d.toroidalElectric t) x ∧
      curl3 (d.toroidalElectric t) x = deriv (fun s => d.qInterior s (liftPhysical x)) t • rotationGenerator x := by
  let y := liftPhysical x
  have hy : y ∈ d.conductor5 := (d.mem_lift_conductor geo x).mpr hx
  have ho : IsOpen d.conductor5 := geo.isOpen.preimage (show Continuous physicalSlice by
    unfold physicalSlice rho5 rhoSquared5
    fun_prop)
  have hw := ((hr t ht).1 y hy).contDiffAt (ho.mem_nhds hy)
  have hq := ((hr t ht).2.1 y hy).contDiffAt (ho.mem_nhds hy)
  obtain ⟨_,_,sw,sq,se,sa,sv,sΩ⟩ := hs t ht.le
  have hη := hcoef (d.eta t) (by simp)
  have ha := hcoef (d.a t) (by simp)
  have hv := hcoef (d.vz t) (by simp)
  have hΩ := hcoef (d.omega t) (by simp)
  have hA := local_meridional_transport (hv.mul (hq.differentiableAt (by decide))) (ha.mul (hq.differentiableAt (by decide)))
  have hS := (differentiableAt_physical_slice hΩ).smul
    (wall_gradient_contDiffAt (m := 1) (physical_flux_contDiffAt hw) (by decide)).differentiableAt_one
  have hD := (differentiableAt_physical_slice hη).smul (local_poloidal_reconstruction hq).differentiableAt_one
  refine ⟨(hA.add hS).sub hD,?_⟩
  let A := meridionalTransport (fun z => d.vz t z*d.qInterior t z) (fun z => d.a t z*d.qInterior t z)
  let S := fun p => d.omega t (liftPhysical p) • gradient (physicalFlux (d.wInterior t)) p
  let D := fun p => d.eta t (liftPhysical p) • PhysicalData.poloidalFrom (d.qInterior t) p
  change DifferentiableAt ℝ A x at hA
  change DifferentiableAt ℝ S x at hS
  change DifferentiableAt ℝ D x at hD
  have hAS : DifferentiableAt ℝ (fun p => A p+S p) x := hA.add hS
  change curl3 (fun p => (A p+S p)-D p) x = _
  rw [wall_curl_sub hAS hD,local_curl_add hA hS]
  dsimp only [A,S,D]
  rw [toroidal_advection_curl d sa sv sq ha hv (hq.differentiableAt (by decide)),
    toroidal_rotational_curl sΩ sw hΩ hw,toroidal_diffusion_curl se sq hη hq,←add_smul,←sub_smul]
  congr 1
  have h := htor t ht y hy
  unfold PhysicalData.forcing5 PhysicalData.toroidalReaction at h
  change _-(divergence (fun z => d.eta t z • gradient (d.qInterior t) z) y)+_+
    (divergence (d.liftedVelocity t) y-2*d.a t y-2*liftedRadialDerivative (d.eta t) y)*d.qInterior t y = _ at h
  dsimp only [y] at h
  linarith only [h]

/-- Recombining the two scalar electric fields recovers the full physical
Ohm law in the open conductor. -/
theorem conductor_electric_reconstruction (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∈ d.conductor) :
    cross3 (d.physicalVelocity t x) (d.magneticField t x)-d.eta t (liftPhysical x) • d.conductorCurrent t x =
      d.poloidalElectric t x+d.toroidalElectric t x := by
  let y := liftPhysical x
  have hy : y ∈ d.conductor5 := (d.mem_lift_conductor geo x).mpr hx
  have ho : IsOpen d.conductor5 := geo.isOpen.preimage (show Continuous physicalSlice by
    unfold physicalSlice rho5 rhoSquared5
    fun_prop)
  have hw := ((hr t ht).1 y hy).contDiffAt (ho.mem_nhds hy)
  have hq := ((hr t ht).2.1 y hy).contDiffAt (ho.mem_nhds hy)
  have sw := (hs t ht.le).2.2.1
  have he : (fun s => d.wInterior s y) =ᶠ[𝓝 t] (fun s => d.w s y) := by
    filter_upwards [Ioi_mem_nhds ht] with s h using (hm s (le_of_lt h) y (subset_closure hy)).1
  have htime := he.deriv_eq.symm.trans (hp t ht y hy)
  rw [←(d.interior_field_and_current geo hm ht.le).1 hx,(classical_current_decomposition d sw hw (hq.differentiableAt (by decide))).1,
    PhysicalData.poloidalElectric,toroidal_reconstruction_generator,PhysicalData.toroidalElectric,
    physical_flux_gradient sw (hw.differentiableAt (by decide)),slice_euler]
  change deriv (fun s => d.w s (liftPhysical x)) t = _ at htime
  rw [htime,physical_lifted_advection]
  ext i
  fin_cases i <;> simp [cross3,PhysicalData.physicalVelocity,PhysicalData.interiorMagneticField,
    PhysicalData.poloidalFrom,PhysicalData.toroidalFrom,rotationGenerator,meridionalTransport,physicalFlux,rhoSquared3,y] <;> ring


/-- Both scalar evolution equations imply the full physical Maxwell–Faraday
equation with the conductor Ohm field, including on the rotation axis. -/
theorem conductor_faraday_of_scalar_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∈ d.conductor)
    (hcoef : ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], DifferentiableAt ℝ f (liftPhysical x))
    (hjoint : SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x)) :
    HasDerivAt (fun s => d.magneticField s x) (curl3 (fun p => cross3 (d.physicalVelocity t p) (d.magneticField t p)-
      d.eta t (liftPhysical p) • d.conductorCurrent t p) x) t := by
  let y := liftPhysical x
  have hy : y ∈ d.conductor5 := (d.mem_lift_conductor geo x).mpr hx
  obtain ⟨hT,hcurl⟩ := toroidal_electric_of_scalar_equation d geo hs hr hq ht hx hcoef
  have htime : HasDerivAt (fun s => d.toroidalField s x) (curl3 (d.toroidalElectric t) x) t := by
    rw [hcurl]
    apply (((hr t ht).2.2.2 y hy).hasDerivAt.smul_const (rotationGenerator x)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s h
    rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,(hm s (le_of_lt h) y (subset_closure hy)).2]
  have hdt := (poloidal_component_faraday d hjoint).add htime
  have hdt' : HasDerivAt (fun s => d.magneticField s x)
      (curl3 (d.poloidalElectric t) x+curl3 (d.toroidalElectric t) x) t := hdt
  apply hdt'.congr_deriv
  have heq : (fun p => cross3 (d.physicalVelocity t p) (d.magneticField t p)-
      d.eta t (liftPhysical p) • d.conductorCurrent t p) =ᶠ[𝓝 x] fun p => d.poloidalElectric t p+d.toroidalElectric t p := by
    filter_upwards [geo.isOpen.mem_nhds hx] with p h using conductor_electric_reconstruction d geo hs hr hm hp ht h
  have hu := physical_slice_contDiffAt (show ContDiffAt ℝ 1 (fun y => deriv (fun s => d.w s y) t) (liftPhysical x) from hjoint.point.temporal)
  have hP : DifferentiableAt ℝ (d.poloidalElectric t) x := by
    have hrot : ContDiff ℝ 1 rotationGenerator := by
      apply (contDiff_piLp 2).2
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.neg
      · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff
      · exact contDiff_const
    have H := hu.differentiableAt_one.smul (hrot.differentiable (by decide) x)
    apply H.congr_of_eventuallyEq
    filter_upwards with p using toroidal_reconstruction_generator (fun z => deriv (fun s => d.w s z) t) p
  rw [curl3_congr_near heq,local_curl_add hP hT]


/-- For the scalar conductor model, an electric extension into the vacuum
completes the classical traces once it solves the vacuum curl equation and
matches the tangential boundary values. The conductor curl is supplied by
the two scalar PDEs. -/
theorem electric_traces_of_scalar_and_vacuum (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) {t : ℝ} (ht : 0 < t)
    (hcoef : ∀ x ∈ d.conductor, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], DifferentiableAt ℝ f (liftPhysical x))
    (hjoint : ∀ x ∈ d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    {f g : E 3 → E 3} (hf : ∀ x ∈ closure d.conductor, ContDiffAt ℝ 1 f x)
    (hg : ∀ x ∈ d.conductorᶜ, ContDiffAt ℝ 1 g x)
    (hj : ∀ x ∈ frontier d.conductor, ContDiffAt ℝ 2 (fun y => f y-g y) x)
    (htan : TangentialWallJump d.conductor (fun y => f y-g y))
    (hohm : ∀ x ∈ d.conductor, f x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-
      d.eta t (liftPhysical x) • d.conductorCurrent t x)
    (hv : ∀ x ∉ closure d.conductor, deriv (fun s => d.magneticField s x) t = curl3 g x)
    (hfar : ∃ K R : ℝ, 0 ≤ K ∧ ∀ x ∈ d.conductorᶜ, R < ‖x‖ → ‖g x‖ ≤ K/(1+‖x‖)^2) :
    ClassicalElectricTraces d t (fun x => deriv (fun s => d.magneticField s x) t) f g := by
  refine ⟨hf,hg,hj,htan,?_,hv,hohm,hfar⟩
  intro x hx
  have he : f =ᶠ[𝓝 x] fun p => cross3 (d.physicalVelocity t p) (d.magneticField t p)-
      d.eta t (liftPhysical p) • d.conductorCurrent t p := by
    filter_upwards [geo.isOpen.mem_nhds hx] with p h using hohm p h
  exact (conductor_faraday_of_scalar_equations d geo hs hr hm hp hq ht hx (hcoef _ hx) (hjoint _ hx)).deriv.trans
    (curl3_congr_near he).symm

end Cowling
