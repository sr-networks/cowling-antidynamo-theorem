module

public import Cowling.ClassicalConductorLift
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem physical_component_vacuum {G V : Set (E 3)} (hV : V ∈ vacuumComponents G) :
    V ⊆ (closure G)ᶜ := by
  obtain ⟨x,_,rfl⟩ := hV
  exact connectedComponentIn_subset _ _

theorem physical_component_connected {G V : Set (E 3)} (hV : V ∈ vacuumComponents G) : IsConnected V := by
  obtain ⟨x,hx,rfl⟩ := hV
  exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩

/-- Near the closure of a physical vacuum component, the open vacuum consists
entirely of that component. Finiteness and separation of the closed components
give the required neighbourhood. -/
theorem vacuum_wall_neighborhood {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    {x : E 3} (hx : x ∈ closure V) :
    ∃ W : Set (E 3), IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, y ∈ V ↔ y ∉ closure G := by
  let others := vacuumComponents G \ {V}
  let bad := ⋃ S ∈ others, closure S
  have hbad : IsClosed bad := (geo.finiteVacuum.sdiff : others.Finite).isClosed_biUnion (fun _ _ => isClosed_closure)
  refine ⟨badᶜ,hbad.isOpen_compl,?_,?_⟩
  · intro h
    obtain ⟨S,hS,hy⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (geo.separated S hS.1 V hV hS.2) hy hx
  · intro y hy
    refine ⟨fun h => physical_component_vacuum hV h,?_⟩
    intro hvac
    let S := connectedComponentIn (closure G)ᶜ y
    have hS : S ∈ vacuumComponents G := ⟨y,hvac,rfl⟩
    have hmem : y ∈ S := mem_connectedComponentIn hvac
    by_contra hn
    exact hy (mem_iUnion₂.mpr ⟨S,⟨hS,fun h => hn (h ▸ hmem)⟩,subset_closure hmem⟩)

/-- The boundary of each physical vacuum component lies on the conductor wall. -/
theorem physical_vacuum_frontier {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) :
    frontier V ⊆ frontier G := by
  intro x hx
  have hn := (vacuumComponent_open_disjoint hV).1.frontier_eq ▸ hx
  obtain ⟨_,_,hw,h⟩ := vacuum_wall_neighborhood geo hV (frontier_subset_closure hx)
  have hcl : closure V ⊆ Gᶜ := closure_minimal
    (fun y hy hg => physical_component_vacuum hV hy (subset_closure hg)) geo.isOpen.isClosed_compl
  rw [geo.isOpen.frontier_eq]
  exact ⟨not_not.mp (fun hvac => hn.2 ((h x hw).mpr hvac)),hcl (frontier_subset_closure hx)⟩

/-- The positive side of a regular local defining function is exactly the
open vacuum. A zero in open vacuum would be a local minimum with vanishing
derivative. -/
theorem regular_wall_positive_side {n : ℕ} {G U : Set (E n)} (ho : IsOpen U) {f : E n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hs : ∀ y ∈ U, y ∈ G ↔ f y < 0) {x : E n}
    (hx : x ∈ U) (hd : fderiv ℝ f x ≠ 0) :
    ∃ W : Set (E n), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, y ∉ closure G ↔ 0 < f y := by
  have hdiff : ContinuousAt (fderiv ℝ f) x :=
    ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨W,hWU,hW,hxW⟩ := _root_.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) (hdiff.eventually_ne hd))
  refine ⟨W,hW,hxW,fun y hy => (hWU hy).1,?_⟩
  intro y hy
  have hU := (hWU hy).1
  refine ⟨?_,?_⟩
  · intro hout
    have hy₀ : 0 ≤ f y := le_of_not_gt (fun h => hout (subset_closure ((hs y hU).mpr h)))
    apply lt_of_le_of_ne hy₀
    intro hzero
    have hmin : IsLocalMin f y := by
      filter_upwards [ho.mem_nhds hU,isClosed_closure.isOpen_compl.mem_nhds hout] with z hz hzg
      exact hzero ▸ le_of_not_gt (fun h => hzg (subset_closure ((hs z hz).mpr h)))
    exact (hWU hy).2 hmin.fderiv_eq_zero
  · intro hpos hcl
    have h := (hf.continuousOn.continuousAt (ho.mem_nhds hU)).eventually (Ioi_mem_nhds hpos)
    have hu : ∀ᶠ z in 𝓝 y, z ∈ U := ho.mem_nhds hU
    obtain ⟨z,hzG,hzU,hz⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually (hu.and h)).exists
    exact (hs z hzU).mp hzG |>.not_ge (le_of_lt hz)

/-- Reversing the local conductor defining function gives a regular defining
function for each individual physical vacuum component at every wall point. -/
theorem physical_component_smooth {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) :
    SmoothBoundary V := by
  intro x hx
  obtain ⟨U,ho,hxU,f,hf,hz,hd,hside⟩ := geo.physicalBoundary x (physical_vacuum_frontier geo hV hx)
  obtain ⟨W,hW,hxW,hWU,hpos⟩ := regular_wall_positive_side ho hf hside hxU hd
  obtain ⟨A,hA,hxA,hvac⟩ := vacuum_wall_neighborhood geo hV (frontier_subset_closure hx)
  refine ⟨W ∩ A,hW.inter hA,⟨hxW,hxA⟩,fun y => -f y,
    hf.neg.mono (inter_subset_left.trans hWU),by simp [hz],?_,?_⟩
  · rwa [fderiv_fun_neg,neg_ne_zero]
  · intro y hy
    rw [hvac y hy.2,hpos y hy.1,neg_neg_iff_pos]

end Cowling
