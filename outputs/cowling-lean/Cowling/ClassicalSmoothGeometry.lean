module

public import Cowling.ClassicalMeridianBoundary
public import Cowling.ClassicalPoloidalWall
public import Cowling.WeakConductorPaths

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The entire open vacuum has the same smooth wall, with the opposite
choice of the sign for the defining function. -/
theorem smooth_open_vacuum {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hs : SmoothBoundary G) :
    SmoothBoundary (closure G)ᶜ := by
  intro x hx
  obtain ⟨U,hU,hxU,f,hf,hz,hd,hside⟩ := hs x ((smooth_vacuum_frontier ho hs) ▸ hx)
  obtain ⟨W,hW,hxW,hWU,hpos⟩ := regular_wall_positive_side hU hf hside hxU hd
  refine ⟨W,hW,hxW,fun y => -f y,hf.neg.mono hWU,by simp [hz],?_,?_⟩
  · rwa [fderiv_fun_neg,neg_ne_zero]
  · intro y hy
    simpa only [mem_compl_iff,neg_neg_iff_pos] using hpos y hy

/-- A point on the vacuum side of a smooth wall has a neighbourhood
in which all open vacuum points belong to the same physical component. -/
theorem single_vacuum_component_near {G : Set (E 3)} (ho : IsOpen G) (hs : SmoothBoundary G)
    {x : E 3} (hx : x ∈ closure (closure G)ᶜ) :
    ∃ U : Set (E 3), IsOpen U ∧ x ∈ U ∧ ∃ V ∈ vacuumComponents G,
      ∀ y ∈ U, y ∉ closure G → connectedComponentIn (closure G)ᶜ y = V := by
  let D := (closure G)ᶜ
  obtain ⟨r,C,hr,_,H⟩ := smooth_side_segments isClosed_closure.isOpen_compl (smooth_open_vacuum ho hs) ⟨x,hx⟩
  obtain ⟨z,hz,hzx⟩ := Metric.mem_closure_iff.mp hx r hr
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,connectedComponentIn D z,⟨z,hz,rfl⟩,?_⟩
  intro y hy hD
  have hz' : z ∈ ball x r := by simpa [mem_ball,dist_comm] using hzx
  obtain ⟨p,hy',hz',_⟩ := H y ⟨hD,hy⟩ z ⟨hz,hz'⟩
  have path {a b : E 3} (h : segment ℝ a b ⊆ D) : connectedComponentIn D a = connectedComponentIn D b :=
    connectedComponentIn_eq ((convex_segment (𝕜 := ℝ) a b).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ a b) h (right_mem_segment ℝ a b))
  exact (path hy').trans (path hz').symm

/-- Every point in a physical component gives the same component when
used as the base point in the open vacuum. -/
theorem vacuum_component_of_point {G V : Set (E 3)} (hV : V ∈ vacuumComponents G) {y : E 3} (hy : y ∈ V) :
    connectedComponentIn (closure G)ᶜ y = V := by
  obtain ⟨z,_,rfl⟩ := hV
  exact (connectedComponentIn_eq hy).symm

/-- The unique local vacuum side separates the closures of distinct
components, including at every point of the conductor wall. -/
theorem smooth_vacuum_separated {G : Set (E 3)} (ho : IsOpen G) (hs : SmoothBoundary G)
    {V S : Set (E 3)} (hV : V ∈ vacuumComponents G) (hS : S ∈ vacuumComponents G) (hne : V ≠ S) :
    Disjoint (closure V) (closure S) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨U,hU,hxU,C,_,H⟩ := single_vacuum_component_near ho hs (closure_mono (physical_component_vacuum hV) hx)
  have get {A : Set (E 3)} (ha : A ∈ vacuumComponents G) (hz : x ∈ closure A) : A = C := by
    obtain ⟨y,hyU,hyA⟩ := mem_closure_iff_nhds.mp hz _ (hU.mem_nhds hxU)
    exact (vacuum_component_of_point ha hyA).symm.trans (H y hyU (physical_component_vacuum ha hyA))
  exact hne ((get hV hx).trans (get hS hy).symm)

/-- The frontier of each vacuum component belongs to the conductor wall
using only the local smooth description of the conductor. -/
theorem smooth_vacuum_component_frontier {G V : Set (E 3)} (ho : IsOpen G) (hs : SmoothBoundary G)
    (hV : V ∈ vacuumComponents G) : frontier V ⊆ frontier G := by
  intro x hx
  have hc := frontier_subset_closure hx
  have hxD := closure_mono (physical_component_vacuum hV) hc
  obtain ⟨U,hU,hxU,C,_,H⟩ := single_vacuum_component_near ho hs hxD
  obtain ⟨y,hyU,hyV⟩ := mem_closure_iff_nhds.mp hc _ (hU.mem_nhds hxU)
  rw [←smooth_vacuum_frontier ho hs,isClosed_closure.isOpen_compl.frontier_eq]
  refine ⟨hxD,fun hin => ?_⟩
  have same := (H x hxU hin).trans ((H y hyU (physical_component_vacuum hV hyV)).symm.trans (vacuum_component_of_point hV hyV))
  exact ((vacuumComponent_open_disjoint hV).1.frontier_eq ▸ hx).2 (same ▸ mem_connectedComponentIn hin)

/-- A bounded nonempty conductor with smooth boundary has finitely many
vacuum components. A finite cover of its wall meets all of them. -/
theorem smooth_vacuum_finite {G : Set (E 3)} (ho : IsOpen G) (hs : SmoothBoundary G)
    (hb : Bornology.IsBounded G) (hn : G.Nonempty) : (vacuumComponents G).Finite := by
  classical
  have data (x : ↥(frontier G)) := single_vacuum_component_near ho hs
    (x := (x : E 3)) (frontier_subset_closure (show (x : E 3) ∈ frontier (closure G)ᶜ by
      rw [smooth_vacuum_frontier ho hs]; exact x.property))
  choose U hU inside C _ H using data
  have cover : frontier G ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,inside _⟩
  have compact := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨I,hI⟩ := compact.elim_finite_subcover U hU cover
  apply (I.finite_toSet.image C).subset
  intro V hV
  have proper : V ≠ univ := by
    intro he
    obtain ⟨x,hx⟩ := hn
    exact physical_component_vacuum hV (he ▸ mem_univ x) (subset_closure hx)
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr ⟨(physical_component_connected hV).nonempty,proper⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hI (smooth_vacuum_component_frontier ho hs hV hx))
  obtain ⟨y,hyU,hyV⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx) _ ((hU i).mem_nhds hxi)
  exact ⟨i,hi,(H i y hyU (physical_component_vacuum hV hyV)).symm.trans (vacuum_component_of_point hV hyV)⟩

/-- At a point on the rotation axis, a half-turn reverses every horizontal
direction. A regular wall defining function therefore has no horizontal
derivative there. -/
theorem axis_wall_horizontal_derivative {G U : Set (E 3)} (rot : ∀ θ x, rotate θ x ∈ G ↔ x ∈ G)
    {x v : E 3} (hx₀ : x 0 = 0) (hx₁ : x 1 = 0) (hv : v 2 = 0)
    (ho : IsOpen U) (hxU : x ∈ U) {f : E 3 → ℝ} (hf : DifferentiableAt ℝ f x)
    (hzero : f x = 0) (hside : ∀ y ∈ U, y ∈ G ↔ f y < 0) : fderiv ℝ f x v = 0 := by
  let L := fun t : ℝ => x+t • v
  let g := fun t => f (L t)
  have hL : HasDerivAt L v 0 := by
    simpa only [L,Pi.add_def,zero_add,one_smul] using ((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).smul_const v))
  have h₀ : L 0 = x := by simp [L]
  have hd : HasDerivAt g (fderiv ℝ f x v) 0 := by
    simpa only [g,Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hL h₀.symm
  have hn : HasDerivAt (fun t => g (-t)) (-(fderiv ℝ f x v)) 0 := by
    simpa only [Function.comp_def,Pi.neg_apply,mul_neg_one] using
      hd.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp : (0:ℝ) = (-(fun a : ℝ => a)) 0)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), L t ∈ U := hL.continuousAt.eventually (h₀.symm ▸ ho.mem_nhds hxU)
  have flip (t : ℝ) : rotate Real.pi (L t) = L (-t) := by
    ext i
    fin_cases i <;> simp [rotate,L,hx₀,hx₁,hv]
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), g t < 0 ↔ g (-t) < 0 := by
    have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [near,n.eventually near] with t ht ht'
    change f (L t) < 0 ↔ f (L (-t)) < 0
    rw [←hside _ ht,←hside _ ht',←flip]
    exact (rot _ _).symm
  have z : g 0 = 0 := by simpa [g,L] using hzero
  have h := sublevel_derivative_product hd hn z (by simpa using z) hh
  nlinarith only [h,sq_nonneg (fderiv ℝ f x v)]

/-- A bounded vacuum component of a smooth rotational conductor either
contains an axis point or has positive distance from the axis throughout
its closure. -/
theorem smooth_vacuum_axis_or_gap {G V : Set (E 3)} (ho : IsOpen G) (hs : SmoothBoundary G)
    (rot : ∀ θ x, rotate θ x ∈ G ↔ x ∈ G) (hV : V ∈ vacuumComponents G) (hb : Bornology.IsBounded V) :
    (∃ x ∈ V, rhoSquared3 x = 0) ∨ ∃ r > 0, ∀ x ∈ closure V, r ≤ rhoSquared3 x := by
  classical
  by_cases axis : ∃ x ∈ V, rhoSquared3 x = 0
  · exact Or.inl axis
  right
  have pos (x : E 3) (hx : x ∈ closure V) : 0 < rhoSquared3 x := by
    have hn : 0 ≤ rhoSquared3 x := add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_contra! h
    have hz := le_antisymm h hn
    by_cases hin : x ∈ V
    · exact axis ⟨x,hin,hz⟩
    have hwall : x ∈ frontier V := by rw [(vacuumComponent_open_disjoint hV).1.frontier_eq]; exact ⟨hx,hin⟩
    have wall := smooth_vacuum_component_frontier ho hs hV hwall
    obtain ⟨U,hU,hxU,f,hf,hzero,hd,hside⟩ := hs x wall
    obtain ⟨W,hW,hxW,C,_,H⟩ := single_vacuum_component_near ho hs (closure_mono (physical_component_vacuum hV) hx)
    obtain ⟨y,hyW,hyV⟩ := mem_closure_iff_nhds.mp hx _ (hW.mem_nhds hxW)
    have comp : C = V := (H y hyW (physical_component_vacuum hV hyV)).symm.trans (vacuum_component_of_point hV hyV)
    change (x 0)^2+(x 1)^2 = 0 at hz
    have h₀ : x 0 = 0 := by nlinarith only [hz,sq_nonneg (x 1),sq_nonneg (x 0)]
    have h₁ : x 1 = 0 := by nlinarith only [hz,sq_nonneg (x 1),sq_nonneg (x 0)]
    have diff := (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have horizontal (i : Fin 3) (hi : (cartesianBasis i) 2 = 0) : definingUnitNormal f x i = 0 := by
      have z := axis_wall_horizontal_derivative rot h₀ h₁ hi hU hxU diff hzero hside
      change ‖gradient f x‖⁻¹*fderiv ℝ f x (cartesianBasis i) = 0
      rw [z,mul_zero]
    let n := definingUnitNormal f x
    have n₀ : n 0 = 0 := horizontal 0 (by simp [cartesianBasis,EuclideanSpace.single])
    have n₁ : n 1 = 0 := horizontal 1 (by simp [cartesianBasis,EuclideanSpace.single])
    have near : ∀ᶠ s in 𝓝[>] (0:ℝ), x+s • n ∈ W := by
      have cont : Continuous (fun s : ℝ => x+s • n) := continuous_const.add (continuous_id.smul continuous_const)
      exact ((cont.tendsto 0).eventually (by simpa using hW.mem_nhds hxW)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hopen,hsW⟩ := ((defining_normal_enters_vacuum hU hxU hf hzero hd hside).2.and near).exists
    have hval : connectedComponentIn (closure G)ᶜ (x+s • n) = V := (H _ hsW hopen).trans comp
    exact axis ⟨x+s • n,hval ▸ mem_connectedComponentIn hopen,by simp [rhoSquared3,h₀,h₁,n₀,n₁]⟩
  have cont : Continuous rhoSquared3 := by unfold rhoSquared3; fun_prop
  exact hb.isCompact_closure.exists_forall_le' cont.continuousOn pos

/-- Bounded connected smooth rotational conductors with smooth
five-dimensional lift meet every geometric hypothesis of the weak and
classical theorems, including all conditions on vacuum components. -/
theorem geometry_of_smooth_conductor {G : Set (E 3)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hc : IsConnected G) (rot : ∀ θ x, rotate θ x ∈ G ↔ x ∈ G)
    (hwall : SmoothBoundary G) (hlift : SmoothBoundary (physicalSlice ⁻¹' G)) : Geometry G :=
  ⟨ho,hb,hc,rot,hwall,hlift,smooth_vacuum_finite ho hwall hb hc.nonempty,
    fun _ hV _ hS h => smooth_vacuum_separated ho hwall hV hS h,
    fun _ hV hD => smooth_vacuum_axis_or_gap ho hwall rot hV hD⟩

end Cowling
