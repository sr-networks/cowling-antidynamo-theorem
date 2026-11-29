module

public import Cowling.ClassicalVacuumCurrent
public import Cowling.ClassicalHarmonicBoundaryTesting

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These pointwise smoothness assumptions give one joint space-time
representative on each side of every wall. The coefficient derivatives in
this condition are spatial. -/
structure PhysicalData.PoloidalWallSmoothness (d : PhysicalData) (t : ℝ) : Prop where
  interior : ∀ y : ↥(frontier d.conductor5), ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,(y:E 5))
  exterior : ∀ y : ↥(frontier d.conductor5), ∃ W : ℝ × E 5 → ℝ, ContDiffAt ℝ 3 W (t,(y:E 5)) ∧
    ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2
  diffusivity : ∀ y : ↥(frontier d.conductor5), ContDiffAt ℝ 1 (d.eta t) y
  reaction : ∀ y : ↥(frontier d.conductor5), ContDiffAt ℝ 1 (d.a t) y
  velocity : ∀ y : ↥(frontier d.conductor5), ContDiffAt ℝ 1 (d.liftedVelocity t) y

/-- The spatial time-derivative profile of a jointly three-times smooth
scalar is twice continuously differentiable near the same point. -/
theorem poloidal_time_slice_c2 {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {x : E n} (h : ContDiffAt ℝ 3 W (t,x)) :
    ContDiffAt ℝ 2 (fun y => deriv (fun s => W (s,y)) t) x := by
  have hs : ContDiffAt ℝ 2 (fun y : E n => (t,y)) x := contDiffAt_const.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ 2 (fun y => fderiv ℝ W (t,y) (1,0)) x :=
    ((h.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const).comp x hs
  exact hg.congr_of_eventuallyEq ((hs.continuousAt.tendsto.eventually (h.eventually (by decide))).mono
    (fun y hy => (time_slice_jet (W := W) (hy.differentiableAt (by decide))).deriv))

/-- Each smooth exterior patch also represents the physical time derivative
through second order from the vacuum side. -/
theorem PhysicalData.vacuum_time_wall_extension (d : PhysicalData) (htx : d.TransmissionRegularity)
    {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t) (y : ↥(frontier d.conductor5)) :
    SmoothSideAt 2 (fun x => deriv (fun s => d.w s x) t) (closure (closure d.conductor5)ᶜ) y := by
  obtain ⟨V,hV,he⟩ := hs.exterior y
  have jets := d.poloidal_vacuum_first_jets htx ht (hV.of_le (by decide)) he
  have space : ContinuousAt (fun z : E 5 => (t,z)) (y:E 5) := continuousAt_const.prodMk continuousAt_id
  refine ⟨fun z => deriv (fun s => V (s,z)) t,poloidal_time_slice_c2 hV,?_⟩
  filter_upwards [(space.tendsto.eventually (eventually_eventually_nhds.mpr jets)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hxc
  have time : ContinuousAt (fun s : ℝ => (s,x)) t := continuousAt_id.prodMk continuousAt_const
  exact (show (fun s => V (s,x)) =ᶠ[𝓝 t] fun s => d.w s x from
    (time.tendsto.eventually hx).mono (fun _ h => (h hxc).1)).deriv_eq

/-- The physical time derivative itself is a harmonic extension of its
boundary trace. Local vacuum regularity and the given far-field limit
suffice on the unbounded component and every cavity. -/
theorem PhysicalData.vacuum_time_harmonic (d : PhysicalData) (geo : Geometry d.conductor)
    (htx : d.TransmissionRegularity) (hh : d.VacuumHarmonicity) {t : ℝ} (ht : 0 < t)
    (hs : d.PoloidalWallSmoothness t)
    (hr : ∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,x))
    (hfar : Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)) :
    let u (x : E 5) := deriv (fun s => d.w s x) t
    VacuumHarmonicExtension (closure d.conductor5)ᶜ u u := by
  intro u
  let D := (closure d.conductor5)ᶜ
  let W (p : ℝ × E 5) := d.w p.1 p.2
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have hreg (x : E 5) (hx : x ∈ D) : ContDiffAt ℝ 2 u x := poloidal_time_slice_c2 (W := W) (hr x hx)
  refine ⟨?_,hreg,?_,fun _ _ => rfl,hfar⟩
  · intro x hx
    by_cases hin : x ∈ D
    · exact (hreg x hin).continuousAt.continuousWithinAt
    have hΓ : x ∈ frontier d.conductor5 := (smooth_vacuum_frontier (d.lifted_conductor_open_bounded geo).1 geo.liftedBoundary) ▸ (hD.frontier_eq.symm ▸ ⟨hx,hin⟩)
    obtain ⟨V,hV,he⟩ := d.vacuum_time_wall_extension htx ht hs ⟨x,hΓ⟩
    exact hV.continuousAt.continuousWithinAt.congr_of_eventuallyEq he.symm (he.self_of_nhdsWithin hx).symm
  · intro x hx
    have he : (fun s => laplacian (d.w s) x) =ᶠ[𝓝 t] fun _ => 0 := mem_of_superset (Ioi_mem_nhds ht) (fun s hs => hh s (le_of_lt hs) x hx)
    exact (poloidal_laplacian_time (W := W) (hr x hx)).deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

/-- The forcing left in the poloidal current boundary condition equals the
difference between the normal derivatives of any matching transport
representative and its harmonic extension. This equality holds separately
on each physical wall. -/
theorem PhysicalData.current_wall_forcing_representation (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htx : d.TransmissionRegularity) (hp : d.PoloidalEquation) (hh : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t)
    (hu : VacuumHarmonicExtension (closure d.conductor5)ᶜ (fun x => deriv (fun s => d.w s x) t) (fun x => deriv (fun s => d.w s x) t))
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x))
    {F : E 5 → ℝ} (hF : ContDiff ℝ 2 F) (L : ClassicalDirichletProfile d.conductor5 F)
    (hmatch : ∀ y : ↥(frontier d.conductor5), F =ᶠ[𝓝[closure (closure d.conductor5)ᶜ] (y:E 5)]
      poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)) :
    let hG := d.lifted_conductor_open_bounded geo
    let z := laplacian (d.wInterior t)
    ∀ y : ↥(frontier d.conductor5), let N := smoothWallNormal geo.liftedBoundary y
      d.eta t y*fderiv ℝ z y N + (fderiv ℝ (d.eta t) y N-inner ℝ N (d.liftedVelocity t y))*z y-H.normalDerivative A hG.1 hG.2 y =
        fderiv ℝ F y N-L.normalDerivative A hG.1 hG.2 y := by
  intro hG z
  let D := (closure d.conductor5)ᶜ
  let U (x : E 5) := deriv (fun s => d.w s x) t
  let P := poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)
  have closedVac (y : ↥(frontier d.conductor5)) : (y:E 5) ∈ closure D :=
    frontier_subset_closure ((smooth_vacuum_frontier hG.1 geo.liftedBoundary).symm ▸ y.property)
  choose V hV hmV using hs.exterior
  have hj (y : ↥(frontier d.conductor5)) := d.poloidal_current_wall_flux geo hm htx hp hh ht y (hs.interior y) (hV y) (hmV y)
    (hs.diffusivity y) (hs.reaction y) (hs.velocity y) A H
  have hdata : EqOn (fun x => d.eta t x*z x-F x) U (frontier D) := by
    intro x hx
    let y : ↥(frontier d.conductor5) := ⟨x,(smooth_vacuum_frontier hG.1 geo.liftedBoundary) ▸ hx⟩
    have hval : U x+P x-H.value x = 0 := (hj y).1
    have hη : H.value x = d.eta t x*z x := H.harmonic.boundary x hx
    have hFv : F x = P x := (hmatch y).self_of_nhdsWithin (closedVac y)
    change d.eta t x*z x-F x = U x
    linarith only [hval,hη,hFv]
  have heq := ((H.harmonic.sub L.harmonic).congr_datum hdata).unique isClosed_closure.isOpen_compl hu
  intro y N
  obtain ⟨B,hB,heB⟩ := L.regularAtWall y y.property
  have hBN := vacuum_normal_trace_unique (vacuum_normal_trace_of_side hG.1 geo.liftedBoundary y (hB.differentiableAt (by decide)) heB) ((L.normalDerivative_spec A hG.1 hG.2).2 y)
  have heR : (fun x => F x-B x) =ᶠ[𝓝[closure D] (y:E 5)] d.vacuumCurrentCorrection t H.value := by
    filter_upwards [heB,hmatch y,self_mem_nhdsWithin] with x hbx hfx hxc
    have hU : H.value x-L.value x = U x := heq hxc
    change F x-B x = U x+P x-H.value x
    change F x = P x at hfx
    linarith only [hU,hfx,hbx]
  have hr := vacuum_normal_trace_of_side hG.1 geo.liftedBoundary y ((hF.differentiable (by decide) _).sub (hB.differentiableAt (by decide))) heR
  have he := vacuum_normal_trace_unique (hj y).2 hr
  have hn : fderiv ℝ (fun x => F x-B x) y N = fderiv ℝ F y N-L.normalDerivative A hG.1 hG.2 y := by
    rw [fderiv_fun_sub (hF.differentiable (by decide) _) (hB.differentiableAt (by decide)),sub_apply]
    exact congrArg (fderiv ℝ F y N - ·) hBN
  exact he.trans hn

/-- The physical boundary forcing is bounded in every power norm by the
vacuum Laplacian of a compact transport representative. The bound uses the
original equations on both sides and harmonic approximation of wall tests. -/
theorem PhysicalData.poloidal_wall_forcing_norm_from_harmonic_tests (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {K : Set (E 5)} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → d.InteriorExtensionsAgree → d.TransmissionRegularity → d.PoloidalEquation → d.VacuumHarmonicity →
    ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
      (∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)) →
      Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      ∀ {F : E 5 → ℝ}, ContDiff ℝ 2 F → HasCompactSupport F → (∀ x ∈ (closure d.conductor5)ᶜ, x ∉ K → laplacian F x = 0) →
      (∀ y : ↥(frontier d.conductor5), F =ᶠ[𝓝[closure (closure d.conductor5)ᶜ] (y:E 5)] poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)) →
      ∀ H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x),
      let hG := d.lifted_conductor_open_bounded geo
      let z := laplacian (d.wInterior t)
      (∫ x, |d.eta t x*fderiv ℝ z x (A.normal x) +
        (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x|^p
        ∂(A.measure : Measure (E 5)))^(1/p) ≤ C*(∫ x in K ∩ (closure d.conductor5)ᶜ, |laplacian F x|^p)^(1/p) := by
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have hn : d.conductor5.Nonempty := ⟨liftPhysical x,(d.mem_lift_conductor geo x).mpr hx⟩
  obtain ⟨C,hC,h⟩ := A.poisson_normal_flux_estimate (d.lifted_conductor_open_bounded geo).1 (d.lifted_conductor_open_bounded geo).2 hn hK
  refine ⟨C,hC,?_⟩
  intro p hp hm htx heq hv t ht hs hr hfar F hF hk hsup hmatch H hG z
  let u (x : E 5) := deriv (fun s => d.w s x) t
  let P := poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)
  let D := (closure d.conductor5)ᶜ
  have hu := d.vacuum_time_harmonic geo htx hv ht hs hr hfar
  have hdatum : EqOn (fun x => d.eta t x*z x-u x) F (frontier D) := by
    intro x hx
    let y : ↥(frontier d.conductor5) := ⟨x,(smooth_vacuum_frontier hG.1 geo.liftedBoundary) ▸ hx⟩
    obtain ⟨W,hW,hmW⟩ := hs.exterior y
    have hj := d.poloidal_current_wall_flux geo hm htx heq hv ht y (hs.interior y) hW hmW (hs.diffusivity y) (hs.reaction y) (hs.velocity y) A H
    have h0 : u x+P x-H.value x = 0 := hj.1
    have hη : H.value x = d.eta t x*z x := H.harmonic.boundary x hx
    have hFx : F x = P x := (hmatch y).self_of_nhdsWithin (frontier_subset_closure hx)
    change d.eta t x*z x-u x = F x
    linarith only [h0,hη,hFx]
  let L : ClassicalDirichletProfile d.conductor5 F := {
    value := fun x => H.value x-u x
    harmonic := (H.harmonic.sub hu).congr_datum hdatum
    regularAtWall := fun x hx => by
      obtain ⟨B,hB,hBE⟩ := H.regularAtWall x hx
      obtain ⟨U,hU,hUE⟩ := d.vacuum_time_wall_extension htx ht hs ⟨x,hx⟩
      exact ⟨fun v => B v-U v,hB.sub hU,hBE.sub hUE⟩}
  have hbdy := d.current_wall_forcing_representation geo hm htx heq hv ht hs hu A H hF L hmatch
  refine le_trans (le_of_eq (congrArg (fun a : ℝ => a^(1/p)) (integral_congr_ae (A.carried.mono ?_)))) (h hp L hF hk hsup)
  intro x hx
  let y : ↥(frontier d.conductor5) := ⟨x,hx⟩
  exact congrArg (fun s : ℝ => |s|^p) ((A.normal_eq y).symm ▸ hbdy y)

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_wall_forcing_norm (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {K : Set (E 5)} (hK : IsCompact K)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_wall_forcing_norm_from_harmonic_tests d geo A K hK) :=
  @PhysicalData.poloidal_wall_forcing_norm_from_harmonic_tests d geo A K hK

end Cowling
