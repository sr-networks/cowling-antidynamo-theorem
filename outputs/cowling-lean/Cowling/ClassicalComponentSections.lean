module

public import Cowling.ClassicalVacuumBoundary
public import Cowling.ClassicalVacuumTruncation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The signed section is the intersection of the physical region with the
entire meridian plane, including its negative-radius half. -/
def signedMeridianSection (V : Set (E 3)) : Set (E 2) := meridianPhysical ⁻¹' V

/-- The meridional section of a toroidal cavity uses positive cylindrical radii. -/
def positiveVacuumSection (V : Set (E 3)) : Set (E 2) := signedMeridianSection V ∩ positiveMeridian

theorem meridian_physical_continuous : Continuous meridianPhysical :=
  meridian_physical_embedding ▸ (angleEmbedding 0).continuous

theorem meridian_physical_norm (p : E 2) : ‖meridianPhysical p‖ = ‖p‖ := by
  rw [meridian_physical_embedding,angle_embedding_norm]

theorem component_at_meridian {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) (x : E 3) :
    physicalMeridian x ∈ signedMeridianSection V ↔ x ∈ V := by
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  change meridianSection (rhoSquared3 x,x 2) ∈ V ↔ _
  rw [hθ]
  exact ⟨fun h => rotate_inverse θ x ▸ rotate_vacuum_component geo hV h (-θ),fun h => rotate_vacuum_component geo hV h θ⟩

theorem signed_section_reflection {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) (p : E 2) :
    radiusReflection p ∈ signedMeridianSection V ↔ p ∈ signedMeridianSection V := by
  change meridianPhysical (radiusReflection p) ∈ V ↔ meridianPhysical p ∈ V
  rw [reflected_meridian_at_pi]
  exact ⟨fun h => rotate_inverse Real.pi (meridianPhysical p) ▸ rotate_vacuum_component geo hV h (-Real.pi),
    fun h => rotate_vacuum_component geo hV h Real.pi⟩

theorem nonnegative_meridian_slice {p : E 2} (hp : 0 ≤ p 0) : physicalMeridian (meridianPhysical p) = p := by
  rw [meridian_physical_embedding]
  exact physical_meridian_revolve (p,0) hp

theorem positive_section_image {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) :
    physicalMeridian '' V = signedMeridianSection V ∩ {p | 0 ≤ p 0} := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(component_at_meridian geo hV x).mpr hx,Real.sqrt_nonneg _⟩
  · rintro ⟨h,hp⟩
    exact ⟨meridianPhysical p,h,nonnegative_meridian_slice hp⟩

theorem signed_section_frontier {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) :
    frontier (signedMeridianSection V) ⊆ meridianPhysical ⁻¹' frontier G :=
  (meridian_physical_continuous.frontier_preimage_subset V).trans (preimage_mono (physical_vacuum_frontier geo hV))

theorem signed_section_bounded_boundary {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G) :
    Bornology.IsBounded (frontier (signedMeridianSection V)) := by
  obtain ⟨b,_,hb⟩ := geo.bounded.closure.exists_pos_norm_le
  apply (Metric.isBounded_iff_subset_closedBall (0 : E 2)).mpr
  refine ⟨b,fun p hp => ?_⟩
  simpa only [mem_closedBall,dist_zero_right,meridian_physical_norm] using
    hb (meridianPhysical p) (frontier_subset_closure (signed_section_frontier geo hV hp))

/-- A physical component meeting the axis has a connected signed section.
The nonnegative-radius image and its reflection share an axis point. -/
theorem ordinary_signed_section_connected {G V : Set (E 3)} (geo : Geometry G)
    (hV : V ∈ vacuumComponents G) (ha : ∃ x ∈ V, rhoSquared3 x = 0) : IsConnected (signedMeridianSection V) := by
  let A := physicalMeridian '' V
  have hA : IsConnected A := (physical_component_connected hV).image _ physical_meridian_continuous.continuousOn
  have hsum : signedMeridianSection V = A ∪ radiusReflection '' A := by
    ext p
    constructor
    · intro hp
      by_cases h : 0 ≤ p 0
      · apply Or.inl
        change p ∈ physicalMeridian '' V
        rw [positive_section_image geo hV]
        exact ⟨hp,h⟩
      · refine Or.inr ⟨radiusReflection p,?_,radius_reflection_twice p⟩
        change radiusReflection p ∈ physicalMeridian '' V
        rw [positive_section_image geo hV]
        exact ⟨(signed_section_reflection geo hV p).mpr hp,neg_nonneg.mpr (le_of_not_ge h)⟩
    · rintro (h|⟨q,hq,rfl⟩)
      · exact (show p ∈ signedMeridianSection V ∩ {z | 0 ≤ z 0} from positive_section_image geo hV ▸ h).1
      · apply (signed_section_reflection geo hV _).mpr
        exact (show q ∈ signedMeridianSection V ∩ {z | 0 ≤ z 0} from positive_section_image geo hV ▸ hq).1
  obtain ⟨x,hx,hr⟩ := ha
  have hfix : radiusReflection (physicalMeridian x) = physicalMeridian x := by
    ext i
    fin_cases i <;> simp [radiusReflection,physicalMeridian,radiusHeight,hr]
  have hmem : physicalMeridian x ∈ A := ⟨x,hx,rfl⟩
  rw [hsum]
  exact hA.union ⟨_,hmem,⟨_,hmem,hfix⟩⟩ (hA.image _ radiusReflection.continuous.continuousOn)

theorem off_axis_section_image {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    (ha : ∀ x ∈ V, rhoSquared3 x ≠ 0) : positiveVacuumSection V = physicalMeridian '' V := by
  ext p
  constructor
  · intro h
    rw [positive_section_image geo hV]
    exact ⟨h.1,(show 0 < p 0 from h.2).le⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(component_at_meridian geo hV x).mpr hx,Real.sqrt_pos.mpr ?_⟩
    exact lt_of_le_of_ne (show 0 ≤ rhoSquared3 x by unfold rhoSquared3; positivity) (ha x hx).symm

theorem off_axis_section_gap {G V : Set (E 3)} (geo : Geometry G) (hV : V ∈ vacuumComponents G)
    (hactive : isToroidalCavity V) : ∃ δ > 0, ∀ p ∈ closure (positiveVacuumSection V), δ ≤ p 0 := by
  obtain ⟨r,hr,hgap⟩ := (geo.axisOrGap V hV hactive.1).resolve_left (fun ⟨x,hx,h⟩ => hactive.2 x hx h)
  have hcl : MapsTo meridianPhysical (closure (positiveVacuumSection V)) (closure V) :=
    (show MapsTo meridianPhysical (positiveVacuumSection V) V from fun _ h => h.1).closure meridian_physical_continuous
  have hn : closure (positiveVacuumSection V) ⊆ {p | 0 ≤ p 0} := closure_minimal (fun q h => (show 0 < q 0 from h.2).le)
    (isClosed_le continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous)
  refine ⟨Real.sqrt r,Real.sqrt_pos.mpr hr,fun p hp => ?_⟩
  have h := hgap _ (hcl hp)
  have hs : r ≤ (p 0)^2 := by simpa [rhoSquared3,meridianPhysical] using h
  simpa only [Real.sqrt_sq (hn hp)] using Real.sqrt_le_sqrt hs

theorem off_axis_section_bounded {V : Set (E 3)} (hb : Bornology.IsBounded V) :
    Bornology.IsBounded (positiveVacuumSection V) := by
  obtain ⟨r,_,hr⟩ := hb.exists_pos_norm_le
  apply (Metric.isBounded_iff_subset_closedBall (0 : E 2)).mpr
  refine ⟨r,fun p hp => ?_⟩
  simpa only [mem_closedBall,dist_zero_right,meridian_physical_norm] using hr (meridianPhysical p) hp.1

end Cowling
