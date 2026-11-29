module

public import Cowling.ClassicalCurrentTransmission
public import Cowling.ClassicalVacuumPoissonPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Subtracting a harmonic extension of the diffusive current from the time
derivative and transport of the vacuum potential gives a scalar with zero
boundary value. Its one-sided normal derivative supplies the boundary forcing. -/
def PhysicalData.vacuumCurrentCorrection (d : PhysicalData) (t : ℝ) (H : E 5 → ℝ) (x : E 5) : ℝ :=
  deriv (fun s => d.w s x) t + poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t) x - H x

/-- The time derivative and exterior transport have the weighted current as
their common wall value. Their normal derivative includes the physical drift
term on each interface. -/
theorem PhysicalData.poloidal_total_wall_trace (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htx : d.TransmissionRegularity) (hp : d.PoloidalEquation) (hh : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 < t) (y : ↥(frontier d.conductor5)) {W : ℝ × E 5 → ℝ}
    (hi : ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,(y:E 5)))
    (he : ContDiffAt ℝ 3 W (t,(y:E 5)))
    (hW : ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2)
    (hη : ContDiffAt ℝ 1 (d.eta t) y) (ha : ContDiffAt ℝ 1 (d.a t) y) (hV : ContDiffAt ℝ 1 (d.liftedVelocity t) y) :
    let N := smoothWallNormal geo.liftedBoundary y
    let z := laplacian (d.wInterior t)
    let U (x : E 5) := deriv (fun s => d.w s x) t+poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t) x
    U y = d.eta t y*z y ∧ HasVacuumNormalTrace U y N
      (d.eta t y*fderiv ℝ z y N + (fderiv ℝ (d.eta t) y N-inner ℝ N (d.liftedVelocity t y))*z y) := by
  intro N z U
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  let L (x : E 5) := deriv (fun s => W (s,x)) t+poloidalTransport (d.liftedVelocity t) (d.a t) (fun u => W (t,u)) x
  let F (x : E 5) := deriv (fun s => d.w s x) t+poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t) x
  have hyΓ : (y:E 5) ∈ frontier (closure d.conductor5)ᶜ := (smooth_vacuum_frontier ho geo.liftedBoundary).symm ▸ y.property
  have space : ContDiffAt ℝ 3 (fun x : E 5 => (t,x)) y := contDiffAt_const.prodMk contDiffAt_id
  have hs := d.poloidal_vacuum_first_jets htx ht (he.of_le (by decide)) hW
  have side : L =ᶠ[𝓝[closure (closure d.conductor5)ᶜ] (y:E 5)] F := by
    filter_upwards [(space.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr hs)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx hxc
    have time : ContinuousAt (fun s : ℝ => (s,x)) t := continuousAt_id.prodMk continuousAt_const
    have hg := (mem_of_mem_nhds hx) hxc
    have htime : (fun s => W (s,x)) =ᶠ[𝓝 t] fun s => d.w s x := (time.tendsto.eventually hx).mono (fun s hs => (hs hxc).1)
    change deriv (fun s => W (s,x)) t + (fderiv ℝ (fun u => W (t,u)) x _ + 2*_ *W (t,x)) =
      deriv (fun s => d.w s x) t + (fderiv ℝ (d.w t) x _ + 2*_ *d.w t x)
    rw [htime.deriv_eq,hg.1,hg.2]
  have hw : ContDiffAt ℝ 2 (fun u => W (t,u)) (y:E 5) := (he.comp (y:E 5) space).of_le (by decide)
  have hL : ContDiffAt ℝ 1 L y := (poloidal_mixed_time_space (he.of_le (by decide))).1.add (poloidal_transport_regularity hV ha hw)
  have j := d.poloidal_current_wall_jump geo hm htx hp hh ht y hi he hW hη ha hV
  have hN := vacuum_normal_trace_of_side ho geo.liftedBoundary y hL.differentiableAt_one side
  refine ⟨(side.self_of_nhdsWithin (frontier_subset_closure hyΓ)).symm.trans j.1.symm,?_⟩
  have hdiff : DifferentiableAt ℝ z (y:E 5) :=
    (cartesian_laplacian_c1_at (hi.comp (y:E 5) space)).differentiableAt_one
  have hdiffusion : fderiv ℝ (fun x => d.eta t x*z x) y N-fderiv ℝ L y N = inner ℝ N (d.liftedVelocity t y)*z y := j.2
  rw [fderiv_fun_mul hη.differentiableAt_one hdiff] at hdiffusion
  simp only [add_apply,smul_apply,smul_eq_mul] at hdiffusion
  apply hN.congr_deriv
  change fderiv ℝ L y N = _
  linarith only [hdiffusion]

/-- The exterior correction vanishes on the physical wall. Its derivative
into the vacuum is precisely the normal diffusion of the current plus the
diffusivity and velocity term, minus the harmonic-extension flux. -/
theorem PhysicalData.poloidal_current_wall_flux (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htx : d.TransmissionRegularity) (hp : d.PoloidalEquation) (hh : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 < t) (y : ↥(frontier d.conductor5)) {W : ℝ × E 5 → ℝ}
    (hi : ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,(y:E 5)))
    (he : ContDiffAt ℝ 3 W (t,(y:E 5)))
    (hW : ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2)
    (hη : ContDiffAt ℝ 1 (d.eta t) y) (ha : ContDiffAt ℝ 1 (d.a t) y) (hV : ContDiffAt ℝ 1 (d.liftedVelocity t) y)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x)) :
    let N := smoothWallNormal geo.liftedBoundary y
    let z := laplacian (d.wInterior t)
    let Q := H.normalDerivative A (d.lifted_conductor_open_bounded geo).1 (d.lifted_conductor_open_bounded geo).2
    d.vacuumCurrentCorrection t H.value y = 0 ∧
      HasVacuumNormalTrace (d.vacuumCurrentCorrection t H.value) y N
        (d.eta t y*fderiv ℝ z y N + (fderiv ℝ (d.eta t) y N-inner ℝ N (d.liftedVelocity t y))*z y-Q y) := by
  intro N z Q
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  have hj := d.poloidal_total_wall_trace geo hm htx hp hh ht y hi he hW hη ha hV
  have hΓ : (y:E 5) ∈ frontier (closure d.conductor5)ᶜ := (smooth_vacuum_frontier ho geo.liftedBoundary).symm ▸ y.property
  exact ⟨sub_eq_zero.mpr (hj.1.trans (H.harmonic.boundary y hΓ).symm),
    hj.2.sub ((H.normalDerivative_spec A ho hb).2 y)⟩

/-- In an open harmonic region the Laplacian of transport contains exactly
the volume forcing built from spatial derivatives of the coefficients. -/
theorem poloidal_transport_laplacian_vacuum {n : ℕ} {V : E n → E n} {a w : E n → ℝ} {x : E n}
    (hV : ∀ j, ContDiffAt ℝ 2 (fun y => V y j) x) (ha : ContDiffAt ℝ 2 a x) (hw : ContDiffAt ℝ 3 w x)
    (hh : laplacian w =ᶠ[𝓝 x] fun _ => 0) :
    laplacian (poloidalTransport V a w) x = -poloidalLaplacianForcing V a w x := by
  let T (y : E n) := dot (V y) (gradient w y)
  have hs : ContDiffAt ℝ 2 w x := hw.of_le (by decide)
  have hT : ContDiffAt ℝ 2 T x := ContDiffAt.sum (f := fun j y => V y j*spatialPartial j w y)
    (fun j _ => (hV j).mul (cartesian_partial_regular hw (m := 2) (by decide) j))
  have he : poloidalTransport V a w = fun y => T y+2*(a y*w y) := by
    funext y; rw [poloidal_transport_value]; dsimp only [T]; ring
  have hg : gradient (laplacian w) x = 0 := by
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    rw [cartesian_gradient_dual,hh.fderiv_eq,map_zero]
    exact fderiv_const_apply (c := (0:ℝ))
  rw [he,cartesian_laplacian_add hT (contDiffAt_const.mul (ha.mul hs)),cartesian_laplacian_const_mul (ha.mul hs) 2,
    cartesian_laplacian_product ha hs,show laplacian T x = _ from cartesian_laplacian_transport hV hw,hg,hh.eq_of_nhds]
  simp only [←inner_eq_dot,inner_zero_right,mul_zero,zero_add]
  unfold poloidalLaplacianForcing
  simp only [←inner_eq_dot]
  ring

/-- In every open vacuum component the correction solves a Poisson equation.
The physical time derivative vanishes from the source because the potential is
harmonic at all nearby times. -/
theorem PhysicalData.vacuum_current_correction_laplacian (d : PhysicalData) (hh : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 < t) {x : E 5} (hx : x ∈ (closure d.conductor5)ᶜ)
    (hw : ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,x))
    (hV : ContDiffAt ℝ 2 (d.liftedVelocity t) x) (ha : ContDiffAt ℝ 2 (d.a t) x)
    {b : E 5 → ℝ} (H : ClassicalDirichletProfile d.conductor5 b) :
    laplacian (d.vacuumCurrentCorrection t H.value) x = -poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.w t) x := by
  let W (p : ℝ × E 5) := d.w p.1 p.2
  let wt (z : E 5) := deriv (fun s => d.w s z) t
  let P := poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)
  have space : ContDiffAt ℝ 3 (fun z : E 5 => (t,z)) x := contDiffAt_const.prodMk contDiffAt_id
  have hs : ContDiffAt ℝ 3 (d.w t) x := hw.comp (f := fun z : E 5 => (t,z)) (g := W) x space
  have hg : ContDiffAt ℝ 2 (fun z => fderiv ℝ W (t,z) (1,0)) x :=
    ((hw.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const).comp x (space.of_le (by decide))
  have hwt : ContDiffAt ℝ 2 wt x := hg.congr_of_eventuallyEq ((space.continuousAt.tendsto.eventually (hw.eventually (by decide))).mono
    (fun z hz => (time_slice_jet (W := W) (hz.differentiableAt (by decide))).deriv))
  have hP : ContDiffAt ℝ 2 P x := poloidal_transport_regularity hV ha hs
  have hnear : laplacian (d.w t) =ᶠ[𝓝 x] fun _ => 0 :=
    mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx) (fun y hy => hh t ht.le y hy)
  have htime : (fun s => laplacian (d.w s) x) =ᶠ[𝓝 t] fun _ => 0 :=
    mem_of_superset (Ioi_mem_nhds ht) (fun s hs => hh s (le_of_lt hs) x hx)
  have hl : laplacian wt x = 0 := (poloidal_laplacian_time (W := W) hw).deriv.symm.trans
    (htime.deriv_eq.trans (deriv_const _ _))
  change laplacian (fun z => wt z + P z - H.value z) x = _
  rw [cartesian_laplacian_sub (hwt.add hP) (H.harmonic.regular x hx),cartesian_laplacian_add hwt hP,
    H.harmonic.harmonic x hx,sub_zero,hl,zero_add]
  exact poloidal_transport_laplacian_vacuum (fun j => (EuclideanSpace.proj j : E 5 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hV) ha hs hnear

end Cowling
