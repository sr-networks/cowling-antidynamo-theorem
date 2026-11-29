module

public import Cowling.ClassicalSpatialTimeHigher

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- In the negative-electric-field convention the azimuthal potential is the
angular generator multiplied by the time derivative of the poloidal flux lift. -/
def PhysicalData.poloidalElectric (d : PhysicalData) (t : ℝ) : E 3 → E 3 :=
  PhysicalData.toroidalFrom (fun y => deriv (fun s => d.w s y) t)

theorem toroidal_reconstruction_generator (u : E 5 → ℝ) (x : E 3) :
    PhysicalData.toroidalFrom u x = u (liftPhysical x) • rotationGenerator x := by
  ext i
  fin_cases i <;> simp [PhysicalData.toroidalFrom,rotationGenerator] <;> ring

theorem azimuthal_of_moment {x b : E 3} {c : ℝ}
    (h : toroidalAmplitude x b = rhoSquared3 x*c) : azimuthalPart x b = c • rotationGenerator x := by
  have hu : unitCavityField x = (rhoSquared3 x)⁻¹ • rotationGenerator x := by
    ext i
    fin_cases i <;> simp [unitCavityField,rotationGenerator,div_eq_mul_inv] <;> ring
  rw [azimuthalPart,h,hu,smul_smul]
  by_cases hz : rhoSquared3 x = 0
  · have hn := (rotationGenerator_norm_sq x).trans hz
    have he : rotationGenerator x = 0 := norm_eq_zero.mp (by nlinarith only [hn])
    simp [he]
  · rw [show rhoSquared3 x*c*(rhoSquared3 x)⁻¹ = c by field_simp]

theorem physical_lifted_advection (d : PhysicalData) (u : E 5 → ℝ) (t : ℝ) (x : E 3) :
    let y := liftPhysical x
    dot (d.liftedVelocity t y) (gradient u y) =
      d.a t y*(x 0*spatialPartial 0 u y+x 1*spatialPartial 1 u y)+d.vz t y*spatialPartial 4 u y := by
  simp [dot,PhysicalData.liftedVelocity,gradient,liftPhysical,Fin.sum_univ_succ]; ring

/-- The angular moment of Ohm's law is the right hand side of the lifted
poloidal equation times the squared physical radius. Both sides vanish on the axis. -/
theorem conductor_ohm_moment (d : PhysicalData) {t : ℝ} {x : E 3}
    (hrot : Axisymmetric5 (d.wInterior t)) (hw : ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x))
    (hq : DifferentiableAt ℝ (d.qInterior t) (liftPhysical x)) :
    let y := liftPhysical x
    toroidalAmplitude x (cross3 (d.physicalVelocity t x) (d.interiorMagneticField t x)-
      d.eta t y • d.conductorCurrent t x) = rhoSquared3 x*
      (d.eta t y*laplacian (d.wInterior t) y-dot (d.liftedVelocity t y) (gradient (d.wInterior t) y)-
        2*d.a t y*d.wInterior t y) := by
  dsimp only
  rw [(classical_current_decomposition d hrot hw hq).1,physical_lifted_advection]
  simp [toroidalAmplitude,cross3,PhysicalData.physicalVelocity,PhysicalData.interiorMagneticField,
    PhysicalData.poloidalFrom,PhysicalData.toroidalFrom,rotationGenerator,rhoSquared3]
  ring

/-- The lifted scalar equation recovers the azimuthal electric field in Ohm's
law throughout the conductor. This identification uses the physical conductor
current and is valid on as well as off the rotation axis. -/
theorem poloidal_electric_of_scalar_equation (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) {t : ℝ} (ht : 0 < t) {x : E 3} (hx : x ∈ d.conductor) :
    azimuthalPart x (cross3 (d.physicalVelocity t x) (d.magneticField t x)-
      d.eta t (liftPhysical x) • d.conductorCurrent t x) = d.poloidalElectric t x := by
  let y := liftPhysical x
  have hy : y ∈ d.conductor5 := (d.mem_lift_conductor geo x).mpr hx
  have ho : IsOpen d.conductor5 := geo.isOpen.preimage (show Continuous physicalSlice by
    unfold physicalSlice rho5 rhoSquared5
    fun_prop)
  have hw := ((hr t ht).1 y hy).contDiffAt (ho.mem_nhds hy)
  have hq := ((hr t ht).2.1 y hy).contDiffAt (ho.mem_nhds hy)
  have he : (fun s => d.wInterior s y) =ᶠ[𝓝 t] (fun s => d.w s y) := by
    filter_upwards [Ioi_mem_nhds ht] with s h using (hm s (le_of_lt h) y (subset_closure hy)).1
  rw [PhysicalData.poloidalElectric,toroidal_reconstruction_generator,
    ←(d.interior_field_and_current geo hm ht.le).1 hx]
  apply azimuthal_of_moment
  rw [conductor_ohm_moment d (hs t ht.le).2.2.1 hw (hq.differentiableAt (by decide)),
    ←hp t ht y hy,he.deriv_eq]

/-- If both angular traces are continuous up to the wall, the angular identity
from the conductor equation also holds on every wall, including cavity walls. -/
theorem poloidal_electric_wall_trace (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree)
    (hp : d.PoloidalEquation) {t : ℝ} (ht : 0 < t)
    (hO : ContinuousOn (fun x => azimuthalPart x (cross3 (d.physicalVelocity t x) (d.magneticField t x)-
      d.eta t (liftPhysical x) • d.conductorCurrent t x)) (closure d.conductor))
    (hE : ContinuousOn (d.poloidalElectric t) (closure d.conductor)) :
    EqOn (fun x => azimuthalPart x (cross3 (d.physicalVelocity t x) (d.magneticField t x)-
      d.eta t (liftPhysical x) • d.conductorCurrent t x)) (d.poloidalElectric t) (closure d.conductor) := by
  apply EqOn.of_subset_closure _ hO hE subset_closure (Subset.rfl)
  exact fun _ hx => poloidal_electric_of_scalar_equation d geo hs hr hm hp ht hx


/-- The time derivative of a jointly twice differentiable flux is continuously
differentiable in space locally, and its Cartesian gradient is the time
derivative of the spatial gradient. -/
theorem poloidal_mixed_time_space {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : ContDiffAt ℝ 2 W (t,y)) :
    ContDiffAt ℝ 1 (fun z => deriv (fun s => W (s,z)) t) y ∧
      ∀ i : Fin n, HasDerivAt (fun s => spatialPartial i (fun z => W (s,z)) y)
        (spatialPartial i (fun z => deriv (fun s => W (s,z)) t) y) t := by
  let A := fderiv ℝ W
  let u : ℝ × E n := (1,0)
  have hA : ContDiffAt ℝ 1 A (t,y) := h.fderiv_right (by decide)
  have heval (v : ℝ × E n) : ContDiffAt ℝ 1 (fun p => A p v) (t,y) := hA.clm_apply contDiffAt_const
  have hx : Tendsto (fun z : E n => (t,z)) (𝓝 y) (𝓝 (t,y)) := continuousAt_const.prodMk continuousAt_id
  have ht : Tendsto (fun s : ℝ => (s,y)) (𝓝 t) (𝓝 (t,y)) := continuousAt_id.prodMk continuousAt_const
  have he : (fun z => deriv (fun s => W (s,z)) t) =ᶠ[𝓝 y] fun z => A (t,z) u :=
    (hx.eventually (h.eventually (by decide))).mono (fun z hz => (time_slice_jet (hz.differentiableAt (by decide))).deriv)
  refine ⟨((heval u).comp y (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq he,?_⟩
  intro i
  let v : ℝ × E n := (0,EuclideanSpace.single i 1)
  have he' : (fun s => spatialPartial i (fun z => W (s,z)) y) =ᶠ[𝓝 t] fun s => A (s,y) v :=
    (ht.eventually (h.eventually (by decide))).mono (fun s hs => space_slice_jet (hs.differentiableAt (by decide)) i)
  apply (time_slice_jet (heval v).differentiableAt_one).congr_of_eventuallyEq he' |>.congr_deriv
  have hspace := space_slice_jet (heval u).differentiableAt_one i
  have htarget : spatialPartial i (fun z => deriv (fun s => W (s,z)) t) y =
      spatialPartial i (fun z => A (t,z) u) y := by unfold spatialPartial; rw [he.fderiv_eq]
  rw [htarget,hspace]
  simp only [fderiv_clm_apply hA.differentiableAt_one (differentiableAt_const _),fderiv_const_apply,
    ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact h.isSymmSndFDerivAt (by simp) u v

theorem physical_hasDerivAt_coordinates {n : ℕ} {f : ℝ → E n} {b : E n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (b i) t) : HasDerivAt f b t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have H : HasDerivAt (fun s i => f s i) (fun i => b i) t := hasDerivAt_pi.mpr h
  exact e.hasFDerivAt.comp_hasDerivAt t H

/-- The physical poloidal magnetic field satisfies the ordinary Faraday
equation with the azimuthal electric potential wherever the lifted flux has
the stated joint regularity. The identity includes interior points on the axis. -/
theorem poloidal_component_faraday (d : PhysicalData) {t : ℝ} {x : E 3}
    (h : SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x)) :
    HasDerivAt (fun s => d.poloidalField s x) (curl3 (d.poloidalElectric t) x) t := by
  have ht : ContDiffAt ℝ 1 (fun y => deriv (fun s => d.w s y) t) (liftPhysical x) := h.point.temporal
  have hm := h.time_of_partial
  have htime := (time_slice_jet h.point.joint.differentiableAt_one).differentiableAt.hasDerivAt
  rw [PhysicalData.poloidalElectric,curl_toroidal_reconstruction ht.differentiableAt_one]
  apply physical_hasDerivAt_coordinates
  intro i
  fin_cases i
  · exact (hm 4).const_mul (-(x 0))
  · exact (hm 4).const_mul (-(x 1))
  · exact ((htime.const_mul 2).add ((hm 0).const_mul (x 0))).add ((hm 1).const_mul (x 1))


theorem contDiff_toroidal_reconstruction {u : E 5 → ℝ} {m : ℕ∞ω} (hu : ContDiff ℝ m u) :
    ContDiff ℝ m (PhysicalData.toroidalFrom u) := by
  have h : ContDiff ℝ m (fun x => u (liftPhysical x)) := by
    simpa only [Function.comp_def,physicalLiftLinear_apply] using hu.comp physicalLiftLinear.contDiff
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.neg.mul h
  · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.mul h
  · exact contDiff_const

theorem continuous_poloidal_reconstruction {u : E 5 → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (PhysicalData.poloidalFrom u) := by
  have hL : Continuous liftPhysical := physicalLiftLinear.continuous.congr physicalLiftLinear_apply
  have h (k : Fin 5) : Continuous (fun x => spatialPartial k u (liftPhysical x)) :=
    ((hu.continuous_fderiv (by decide)).clm_apply continuous_const).comp hL
  change Continuous (fun x => WithLp.toLp 2 (fun i => PhysicalData.poloidalFrom u x i))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).continuous.neg.mul (h 4)
  · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).continuous.neg.mul (h 4)
  · exact (((continuous_const.mul (hu.continuous.comp hL)).add
      ((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).continuous.mul (h 0))).add
      ((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).continuous.mul (h 1)))

/-- The curl of the azimuthal vector potential is the full poloidal field
in the distributional sense on all of physical space. The spatial transmission
condition includes the wall contributions of every vacuum component. -/
theorem poloidal_potential_curl {G : Set (E 3)} (geo : Geometry G)
    {w : E 5 → ℝ} (hw : ContDiff ℝ 1 w) {K R : ℝ} (hK : 0 ≤ K)
    (far : ∀ x : E 3, R < ‖x‖ → |w (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient w (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    MemLp (PhysicalData.toroidalFrom w) 2 volume ∧ MemLp (PhysicalData.poloidalFrom w) 2 volume ∧
      HasGlobalCurl (realizedField (PhysicalData.toroidalFrom w)) (realizedField (PhysicalData.poloidalFrom w)) := by
  let A := PhysicalData.toroidalFrom w
  let B := PhysicalData.poloidalFrom w
  have cA : ContDiff ℝ 1 A := contDiff_toroidal_reconstruction hw
  have cB : Continuous B := continuous_poloidal_reconstruction hw
  have curl (x) : curl3 A x = B x := curl_toroidal_reconstruction (hw.differentiable (by decide) _)
  have hA : MemLp A 2 volume := by
    have hp := electric_profile_memLp geo (f := A) (g := A) cA.continuous.continuousOn cA.continuous.continuousOn
      (K := 2*K) (R := R) (by positivity) (fun x _ hx => electric_poloidal_far_field hK (far _ hx).1)
    simpa only [Set.piecewise_same] using hp
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E 3) R).exists_bound_of_continuousOn cB.continuousOn
  obtain ⟨U,hU,hu⟩ := exterior_poloidal_envelope (S := univ) (f := fun _ => B) (u := fun _ => w)
    (C := C) hK (fun _ _ x hx => hC x (mem_closedBall_zero_iff.mpr hx)) (fun _ _ x hx => ⟨rfl,far x hx⟩)
  have hB : MemLp B 2 volume := hU.mono' cB.aestronglyMeasurable (ae_of_all _ (hu 0 (mem_univ _)))
  have hm : MatchedC1 G A := fun x => ⟨univ,isOpen_univ,mem_univ x,A,A,
    cA.contDiffOn,cA.contDiffOn,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨hA,hB,fun v => ?_⟩
  calc
    _ = ∫ x, inner ℝ (A x) (curl3 v x) := integral_congr_ae ((realizedField_rep hA).mono
      (fun x h => by dsimp only; rw [h]))
    _ = ∫ x, inner ℝ (curl3 A x) (v x) := (hm.curl_div_pair geo.isOpen).2 v
    _ = _ := integral_congr_ae ((realizedField_rep hB).mono (fun x h => by dsimp only; rw [curl,h]))

/-- The poloidal sector of the global Faraday equation follows from the flux
itself. The electric field is constructed everywhere from the time derivative
of the flux. Ordinary joint regularity is needed off the wall, and the matched
spatial first derivative and far-field estimates give energy-space fields. -/
theorem poloidal_global_faraday_fields (d : PhysicalData) (geo : Geometry d.conductor) {t : ℝ}
    (hjoint : ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    {K R : ℝ} (hK : 0 ≤ K) (hfar : ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    MemLp (d.poloidalElectric t) 2 volume ∧ MemLp (fun x => deriv (fun s => d.poloidalField s x) t) 2 volume ∧
    HasGlobalCurl (realizedField (d.poloidalElectric t))
      (realizedField (fun x => deriv (fun s => d.poloidalField s x) t)) := by
  let w := fun y => deriv (fun s => d.w s y) t
  obtain ⟨hP,hB,curl⟩ := poloidal_potential_curl geo hw hK hfar
  have wall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have eq : PhysicalData.poloidalFrom w =ᵐ[volume] fun x => deriv (fun s => d.poloidalField s x) t := by
    filter_upwards [wall] with x hx
    exact (curl_toroidal_reconstruction (hw.differentiable (by decide) _)).symm.trans
      (poloidal_component_faraday d (hjoint x hx)).deriv.symm
  have hD := (memLp_congr_ae eq).mp hB
  refine ⟨hP,hD,?_⟩
  have repr : realizedField (PhysicalData.poloidalFrom w) = realizedField (fun x => deriv (fun s => d.poloidalField s x) t) :=
    Lp.ext ((realizedField_rep hB).trans (eq.trans (realizedField_rep hD).symm))
  exact repr ▸ curl

/-- The reconstructed azimuthal electric field has the weak curl prescribed by poloidal evolution. -/
theorem poloidal_global_faraday (d : PhysicalData) (geo : Geometry d.conductor) {t : ℝ}
    (hjoint : ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    {K R : ℝ} (hK : 0 ≤ K) (hfar : ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    HasGlobalCurl (realizedField (d.poloidalElectric t))
      (realizedField (fun x => deriv (fun s => d.poloidalField s x) t)) :=
  (poloidal_global_faraday_fields d geo hjoint hw hK hfar).2.2

end Cowling
