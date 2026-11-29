module

public import Cowling.ClassicalMeridianBoundary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These data identify the meridional sections with the actual finite
set of vacuum components capable of carrying toroidal circulation. -/
structure PhysicalCavitySections {G : Set (E 3)} (geo : Geometry G) (c : CavityFamily) where
  component : Fin c.count ≃ ↥(toroidalCavities geo)
  section_eq : ∀ j, c.crossSection j = positiveVacuumSection (component j).val

/-- The cavity data enumerate the actual off-axis vacuum components once.
Each family of wall curves is supported on its section boundary and
represents that oriented boundary as an integration current. -/
structure PhysicalCavityParametrization {G : Set (E 3)} (geo : Geometry G) (c : CavityFamily) where
  component : Fin c.count ≃ ↥(toroidalCavities geo)
  section_eq : ∀ j, c.crossSection j = positiveVacuumSection (component j).val
  curves_on_wall : ∀ j k u, u ∈ Icc (0:ℝ) 1 → c.curve j k u ∈ frontier (c.crossSection j)
  oriented_boundary : ∀ j, RepresentsCavityBoundary (c.crossSection j) (c.curve j)

/-- Oriented boundary curves retain the same underlying physical sections. -/
def PhysicalCavityParametrization.sections {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavityParametrization geo c) : PhysicalCavitySections geo c := ⟨P.component,P.section_eq⟩

theorem revolved_active_section {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    (h : isToroidalCavity V) : revolvedDomain (positiveVacuumSection V) = V := by
  ext x
  refine ⟨fun hx => (component_at_meridian geo hV x).mp hx.1,?_⟩
  intro hx
  change physicalMeridian x ∈ positiveVacuumSection V
  rw [off_axis_section_image geo hV h.2]
  exact ⟨x,hx,rfl⟩

/-- For a physical ordinary component, a bounded signed section suffices on
every compact set. Its rotation is contained in the given component and it
covers every positive-radius point of that component over the compact set. -/
theorem truncate_physical_vacuum {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    (hordinary : ¬isToroidalCavity V) {K : Set (E 2)} (hK : IsCompact K) :
    ∃ D : Set (E 2), IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧ SmoothBoundary D ∧
      (∀ p, radiusReflection p ∈ D ↔ p ∈ D) ∧ revolvedDomain (D ∩ positiveMeridian) ⊆ V ∧
      ∀ x ∈ V, physicalMeridian x ∈ K → 0 < physicalMeridian x 0 → x ∈ revolvedDomain (D ∩ positiveMeridian) := by
  have ha : ∃ x ∈ V, rhoSquared3 x = 0 := by
    by_contra! hn
    by_cases hb : Bornology.IsBounded V
    · exact hordinary ⟨hb,hn⟩
    · obtain ⟨x,hx,heq⟩ := unbounded_vacuum_meets_axis geo.bounded hV hb
      exact hn x hx heq
  obtain ⟨D,ho,hb,hc,hw,hR,hsub,hcover⟩ := bounded_symmetric_vacuum_section
    ((vacuumComponent_open_disjoint hV).1.preimage meridian_physical_continuous)
    (ordinary_signed_section_connected geo hV ha) (signed_section_smooth geo hV)
    (signed_section_bounded_boundary geo hV) hK (signed_section_reflection geo hV)
  exact ⟨D,ho,hb,hc,hw,hR,fun x hx => (component_at_meridian geo hV x).mp (hsub hx.1),
    fun x hx hk hρ => ⟨hcover ⟨(component_at_meridian geo hV x).mpr hx,hk⟩,hρ⟩⟩

/-- The section geometry records smooth bounded off-axis cavities, their
physical walls, and a bounded exhaustion of the ordinary vacuum. -/
structure MeridianVacuumDomains (G : Set (E 3)) (c : CavityFamily) : Prop where
  cavity : ∀ j, IsOpen (c.crossSection j) ∧ Bornology.IsBounded (c.crossSection j) ∧
    IsConnected (c.crossSection j) ∧ SmoothBoundary (c.crossSection j)
  gap : ∀ j, ∃ δ > 0, ∀ p ∈ closure (c.crossSection j), δ ≤ p 0
  wall : ∀ j, ∀ p ∈ frontier (c.crossSection j), meridianPhysical p ∈ closure G
  vacuum : ∀ j, revolvedDomain (c.crossSection j) ⊆ (closure G)ᶜ
  truncation : ∀ K : Set (E 2), IsCompact K → ∃ n : ℕ, ∃ D : Fin n → Set (E 2),
    (∀ k, IsOpen (D k) ∧ Bornology.IsBounded (D k) ∧ IsConnected (D k) ∧ SmoothBoundary (D k) ∧
      (∀ p, radiusReflection p ∈ D k ↔ p ∈ D k) ∧ revolvedDomain (D k ∩ positiveMeridian) ⊆ (closure G)ᶜ) ∧
    Pairwise (fun i j => Disjoint (meridionalVacuumRegion c D i) (meridionalVacuumRegion c D j)) ∧
    ∀ x ∉ closure G, physicalMeridian x ∈ K → 0 < physicalMeridian x 0 → ∃ i, x ∈ meridionalVacuumRegion c D i

/-- The conductor and physical component indices supply the whole vacuum geometry. -/
theorem PhysicalCavitySections.domains {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) : MeridianVacuumDomains G c := by
  classical
  let A := fun j => (P.component j).val
  have hA (j) : A j ∈ vacuumComponents G ∧ isToroidalCavity (A j) :=
    (mem_toroidalCavities geo).mp (P.component j).property
  have hrot (j) : revolvedDomain (c.crossSection j) = A j := by
    rw [P.section_eq j]
    exact revolved_active_section geo (hA j).1 (hA j).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨hv,ha⟩ := hA j
    rw [P.section_eq j]
    refine ⟨(vacuumComponent_open_disjoint hv).1.preimage meridian_physical_continuous |>.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous),
      off_axis_section_bounded ha.1,?_,off_axis_section_smooth geo hv ha⟩
    rw [off_axis_section_image geo hv ha.2]
    exact (physical_component_connected hv).image _ physical_meridian_continuous.continuousOn
  · intro j
    rw [P.section_eq j]
    exact off_axis_section_gap geo (hA j).1 (hA j).2
  · intro j p hwall
    rw [P.section_eq] at hwall
    exact frontier_subset_closure (signed_section_frontier geo (hA j).1 (off_axis_section_frontier geo (hA j).1 (hA j).2 hwall))
  · intro j
    rw [hrot]
    exact physical_component_vacuum (hA j).1
  intro K hK
  let O := geo.finiteVacuum.toFinset.filter (fun V => ¬isToroidalCavity V)
  let B := fun k : Fin O.card => (O.equivFin.symm k).val
  have hO (V : Set (E 3)) : V ∈ O ↔ V ∈ vacuumComponents G ∧ ¬isToroidalCavity V := by simp [O]
  have hB (k) := (hO _).mp (O.equivFin.symm k).property
  have hCut (k) := truncate_physical_vacuum geo (V := B k) (hB k).1 (hB k).2 hK
  choose D ho hb hc hw hR hsub hcov using hCut
  let C := Sum.elim A B
  have hmem (i) : C i ∈ vacuumComponents G := by
    cases i with
    | inl j => exact (hA j).1
    | inr k => exact (hB k).1
  have hinj : Function.Injective C := by
    intro i j hij
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (P.component.injective (Subtype.ext hij))
      | inr b => exact False.elim ((hB b).2 ((congrArg isToroidalCavity (show A a = B b from hij)).mp (hA a).2))
    | inr a =>
      cases j with
      | inl b => exact False.elim ((hB a).2 ((congrArg isToroidalCavity (show A b = B a from hij.symm)).mp (hA b).2))
      | inr b => exact congrArg Sum.inr (O.equivFin.symm.injective (Subtype.ext hij))
  have inside (i) : meridionalVacuumRegion c D i ⊆ C i := by
    cases i with
    | inl j => exact (hrot j).subset
    | inr k => exact hsub k
  refine ⟨O.card,D,fun k => ⟨ho k,hb k,hc k,hw k,hR k,(hsub k).trans (physical_component_vacuum (hB k).1)⟩,?_,?_⟩
  · intro i j hne
    exact (geo.separated _ (hmem i) _ (hmem j) (fun heq => hne (hinj heq))).mono
      ((inside i).trans subset_closure) ((inside j).trans subset_closure)
  · intro x hx hk hρ
    let V := connectedComponentIn (closure G)ᶜ x
    have hvac : V ∈ vacuumComponents G := ⟨x,hx,rfl⟩
    have hxV : x ∈ V := mem_connectedComponentIn hx
    by_cases hactive : isToroidalCavity V
    · let s : ↥(toroidalCavities geo) := ⟨V,(mem_toroidalCavities geo).mpr ⟨hvac,hactive⟩⟩
      refine ⟨Sum.inl (P.component.symm s),?_⟩
      change x ∈ revolvedDomain (c.crossSection _)
      simpa only [hrot,A,Equiv.apply_symm_apply] using hxV
    · let s : ↥O := ⟨V,(hO _).mpr ⟨hvac,hactive⟩⟩
      refine ⟨Sum.inr (O.equivFin s),hcov _ x ?_ hk hρ⟩
      simpa only [B,Equiv.symm_apply_apply] using hxV

/-- Physical geometry and the actual oriented cavity curves imply all the
meridional geometry used in the scalar Faraday energy proof. This includes
the bounded exhaustion of the physical exterior for arbitrary compact sets. -/
theorem PhysicalCavityParametrization.orientedMeridianVacuum {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavityParametrization geo c) : OrientedMeridianVacuum G c := by
  have H := P.sections.domains
  exact ⟨H.cavity,P.oriented_boundary,H.gap,fun j k u hu =>
    ⟨frontier_subset_closure (P.curves_on_wall j k u hu),H.wall j _ (P.curves_on_wall j k u hu)⟩,H.vacuum,H.truncation⟩

end Cowling
