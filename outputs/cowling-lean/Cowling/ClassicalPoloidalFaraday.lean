module

public import Cowling.ClassicalElectricProfiles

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


theorem time_slice_jet {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : DifferentiableAt ℝ W (t,y)) :
    HasDerivAt (fun s => W (s,y)) (fderiv ℝ W (t,y) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem space_slice_jet {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : DifferentiableAt ℝ W (t,y)) (i : Fin n) :
    spatialPartial i (fun z => W (t,z)) y = fderiv ℝ W (t,y) (0,EuclideanSpace.single i 1) := by
  have he := (h.hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))).fderiv
  change fderiv ℝ (W ∘ Prod.mk t) y _ = _
  rw [he]; rfl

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
    (h : ContDiffAt ℝ 2 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x)) :
    HasDerivAt (fun s => d.poloidalField s x) (curl3 (d.poloidalElectric t) x) t := by
  obtain ⟨ht,hm⟩ := poloidal_mixed_time_space h
  have htime := (time_slice_jet (h.differentiableAt (by decide))).differentiableAt.hasDerivAt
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

/-- The poloidal sector of the global Faraday equation follows from the flux
itself. The electric field is constructed everywhere from the time derivative
of the flux. Ordinary joint regularity is needed off the wall, and the matched
spatial first derivative and far-field estimates give energy-space fields. -/
theorem poloidal_global_faraday_fields (d : PhysicalData) (geo : Geometry d.conductor) {t : ℝ}
    (hjoint : ∀ x ∉ frontier d.conductor, ContDiffAt ℝ 2 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    {K R : ℝ} (hK : 0 ≤ K) (hfar : ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    MemLp (d.poloidalElectric t) 2 volume ∧ MemLp (fun x => deriv (fun s => d.poloidalField s x) t) 2 volume ∧
    HasGlobalCurl (realizedField (d.poloidalElectric t))
      (realizedField (fun x => deriv (fun s => d.poloidalField s x) t)) := by
  let w := fun y => deriv (fun s => d.w s y) t
  let P := d.poloidalElectric t
  let D := PhysicalData.poloidalFrom w
  have hP : ContDiff ℝ 1 P := contDiff_toroidal_reconstruction hw
  have hD : Continuous D := continuous_poloidal_reconstruction hw
  have hcurl (x) : curl3 P x = D x := curl_toroidal_reconstruction (hw.differentiable (by decide) _)
  have hPLp : MemLp P 2 volume := by
    have hp := electric_profile_memLp geo (f := P) (g := P) hP.continuous.continuousOn hP.continuous.continuousOn
      (K := 2*K) (R := R) (by positivity) (fun x _ hx => electric_poloidal_far_field hK (hfar _ hx).1)
    simpa only [Set.piecewise_same] using hp
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E 3) R).exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨U,hU,hu⟩ := exterior_poloidal_envelope (S := univ) (f := fun _ => D) (u := fun _ => w)
    (C := C) hK (fun _ _ x hx => hC x (by simpa [Metric.mem_closedBall,dist_zero_right] using hx))
    (fun _ _ x hx => ⟨rfl,hfar x hx⟩)
  have hDLp : MemLp D 2 volume := hU.mono' hD.aestronglyMeasurable (ae_of_all _ (hu 0 (mem_univ _)))
  have hwall : ∀ᵐ x ∂volume, x ∉ frontier d.conductor := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have he : D =ᵐ[volume] fun x => deriv (fun s => d.poloidalField s x) t :=
    hwall.mono (fun x hx => (hcurl x).symm.trans (poloidal_component_faraday d (hjoint x hx)).deriv.symm)
  have hm : MatchedC1 d.conductor P := fun x => ⟨univ,isOpen_univ,mem_univ x,P,P,
    hP.contDiffOn,hP.contDiffOn,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨hPLp,(memLp_congr_ae he).mp hDLp,?_⟩
  intro v
  calc
    _ = ∫ x, inner ℝ (P x) (curl3 v x) := integral_congr_ae ((realizedField_rep hPLp).mono
      (fun x hx => by dsimp only; rw [hx]))
    _ = ∫ x, inner ℝ (curl3 P x) (v x) := (hm.curl_div_pair geo.isOpen).2 v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he,realizedField_rep ((memLp_congr_ae he).mp hDLp)] with x h₁ h₂
      rw [hcurl,h₁,h₂]

/-- The reconstructed azimuthal electric field has the weak curl prescribed by poloidal evolution. -/
theorem poloidal_global_faraday (d : PhysicalData) (geo : Geometry d.conductor) {t : ℝ}
    (hjoint : ∀ x ∉ frontier d.conductor, ContDiffAt ℝ 2 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    {K R : ℝ} (hK : 0 ≤ K) (hfar : ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    HasGlobalCurl (realizedField (d.poloidalElectric t))
      (realizedField (fun x => deriv (fun s => d.poloidalField s x) t)) :=
  (poloidal_global_faraday_fields d geo hjoint hw hK hfar).2.2

end Cowling
