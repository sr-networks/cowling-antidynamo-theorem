module

public import Cowling.ClassicalWallTimePair
public import Cowling.ClassicalSquareForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The extra differentiations in the pointwise estimate are confined to the
conductor. The vacuum and its side of each wall retain the two spatial derivatives
and one joint derivative of the classical energy problem. -/
structure PhysicalData.PoloidalConductorRegularity (d : PhysicalData) : Prop where
  parabolic : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t
  spatial : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 4 (d.wInterior t) x
  joint : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5,
    SpatialTimeThreeAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,x)

/-- The prescribed vacuum-side spatial jets can be represented by one (C^2)
function on any fixed compact set that meets any number of walls. -/
theorem PhysicalData.parabolic_vacuum_representative (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) {t : ℝ} (w : d.PoloidalParabolicRegularity t) {K : Set (E 5)}
    (hK : IsCompact K) :
    ∃ v : E 5 → ℝ, ContDiff ℝ 2 v ∧ ∀ x ∈ K ∩ closure (closure d.conductor5)ᶜ,
      v =ᶠ[𝓝[closure (closure d.conductor5)ᶜ] x] d.w t := by
  let D := (closure d.conductor5)ᶜ
  have op : IsOpen D := isClosed_closure.isOpen_compl
  apply compact_smooth_side_representative (hK.inter_right (isClosed_closure (s := D)))
  intro x hx
  by_cases hi : x ∈ D
  · exact ⟨d.w t,(w.vacuum x hi).spatial,EventuallyEq.rfl⟩
  have Γ : x ∈ frontier d.conductor5 := (smooth_vacuum_frontier (d.lifted_conductor_open_bounded geo).1 geo.liftedBoundary) ▸
    (op.frontier_eq.symm ▸ ⟨hx.2,hi⟩)
  obtain ⟨W,hW,eq⟩ := w.exterior ⟨x,Γ⟩
  have jets := d.poloidal_vacuum_first_jets htr w.positive hW.joint eq
  have fix : ContinuousAt (fun y : E 5 => (t,y)) x := continuousAt_const.prodMk continuousAt_id
  refine ⟨fun y => W (t,y),hW.spatial,?_⟩
  filter_upwards [(fix.tendsto.eventually jets).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hc using (hy hc).1

/-- The global matched second-order spatial extensions required by the Newton
estimates follow on each parabolic time slice. -/
theorem PhysicalData.parabolic_matched_spatial (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) {t : ℝ} (w : d.PoloidalParabolicRegularity t) :
    MatchedSpatialExtensions 2 d.conductor5 (d.w t) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨a,ha,he⟩ := compact_smooth_side_representative (S := univ) hb.isCompact_closure (H := d.wInterior t)
    (fun y hy => (show SmoothSideAt 2 (d.wInterior t) univ y from ⟨_,w.spatial y hy,EventuallyEq.rfl⟩))
  intro x
  let U := ball x 1
  let D := (closure d.conductor5)ᶜ
  obtain ⟨b,hb',eq⟩ := d.parabolic_vacuum_representative geo htr w (isCompact_closedBall x 1)
  have out : EqOn (d.w t) b (U ∩ closure D) := fun y hy =>
    ((eq y ⟨ball_subset_closedBall hy.1,hy.2⟩).self_of_nhdsWithin hy.2).symm
  change EqOn (d.w t) b (U ∩ closure ((closure d.conductor5)ᶜ)) at out
  rw [smooth_boundary_vacuum_closure ho geo.liftedBoundary] at out
  refine ⟨U,isOpen_ball,mem_ball_self zero_lt_one,a,b,ha.contDiffOn,hb'.contDiffOn,?_,out⟩
  intro y hy
  have hg := he y hy.2
  rw [nhdsWithin_univ] at hg
  exact (hm t w.positive.le y hy.2).1.symm.trans hg.eq_of_nhds.symm

/-- The conductor equation determines both the value and the first differential
of weighted current on its side of each wall. -/
theorem PhysicalData.conductor_current_first_jet (d : PhysicalData) (geo : Geometry d.conductor)
    (hp : d.PoloidalEquation) {t : ℝ} (ht : 0 < t) {x : E 5} (hx : x ∈ frontier d.conductor5)
    (w : SpatialTimeThreeAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,x))
    (hη : ContDiffAt ℝ 1 (d.eta t) x) (hV : ContDiffAt ℝ 1 (d.liftedVelocity t) x) (ha : ContDiffAt ℝ 1 (d.a t) x) :
    let z := laplacian (d.wInterior t)
    let u (y : E 5) := deriv (fun s => d.wInterior s y) t
    let P := poloidalTransport (d.liftedVelocity t) (d.a t) (d.wInterior t)
    d.eta t x*z x = u x+P x ∧ fderiv ℝ (fun y => d.eta t y*z y) x = fderiv ℝ (fun y => u y+P y) x := by
  intro z u P
  have hr := cartesian_laplacian_c1_at w.point.spatial
  have ps := poloidal_transport_regularity hV ha (w.point.spatial.of_le (by decide))
  apply open_side_first_jet (d.lifted_conductor_open_bounded geo).1 (frontier_subset_closure hx)
    (hη.mul hr) (w.point.lower.point.temporal.add ps)
  filter_upwards [self_mem_nhdsWithin] with y hy
  change d.eta t y*laplacian (d.wInterior t) y = deriv (fun s => d.wInterior s y) t+poloidalTransport _ _ _ y
  rw [hp t ht y hy,poloidal_transport_value]; ring

end Cowling
