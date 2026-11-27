module

public import Cowling.Weak
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! A regular conductor interface has zero volume. This permits splitting global L²
pairings between the open conductor and the open vacuum, including enclosed components. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology Pointwise ContDiff

namespace Cowling.Weak

/-- A measurable level set is locally null wherever its defining function has a
nonzero strict derivative. Steinhaus' theorem supplies short differences in every direction
if a piece has positive volume. The strict derivative excludes one such direction. -/
theorem null_near_regular_level {n : ℕ} {f : E n → ℝ} {x : E n}
    {A : E n →L[ℝ] ℝ} (hf : HasStrictFDerivAt f A x) (hA : A ≠ 0) :
    ∃ r > 0, ∀ S : Set (E n), MeasurableSet S → S ⊆ ball x r →
      (∀ y ∈ S, f y = 0) → volume S = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  have hv' : v ≠ 0 := fun h => hv (by simp [h])
  have hnorm := norm_pos_iff.mpr hv'
  let e := ‖A v‖ / (2 * ‖v‖)
  have he : 0 < e := div_pos (norm_pos_iff.mpr hv) (by positivity)
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.def he)
  refine ⟨r, hr, ?_⟩
  intro S hS hball hz
  by_contra hn
  have hsub : S - S ∈ 𝓝 (0 : E n) := by
    exact Measure.sub_mem_nhds_zero_of_addHaar_pos volume S hS (pos_iff_ne_zero.mpr hn)
  have htend : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto (0 : ℝ)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ S - S := htend hsub
  obtain ⟨t, ht, htv⟩ := hev.exists_gt
  obtain ⟨y, hy, z, hz', hyz⟩ := Set.mem_sub.mp htv
  have hpair : dist (y,z) (x,x) < r := by
    rw [Prod.dist_eq]
    exact max_lt (hball hy) (hball hz')
  have h := hloc hpair
  change ‖f y - f z - A (y-z)‖ ≤ e * ‖y-z‖ at h
  rw [hz y hy, hz z hz', sub_self, zero_sub, norm_neg, hyz, map_smul,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  have heq : e * ‖v‖ = ‖A v‖ / 2 := by
    dsimp [e]
    field_simp
  nlinarith only [h, heq, mul_pos ht (norm_pos_iff.mpr hv), congrArg (t * ·) heq]

/-- The weak model's local defining-function hypothesis implies that the conductor
boundary has zero three-dimensional volume. -/
theorem smoothBoundary_volume_zero {n : ℕ} {G : Set (E n)} (ho : IsOpen G)
    (hg : SmoothBoundary G) : volume (frontier G) = 0 := by
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨U, hU, hxU, f, hdiff, _, hA, hside⟩ := hg x hx
  have hstrict := ((hdiff x hxU).contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt (by simp)
  obtain ⟨r, hr, hnull⟩ := null_near_regular_level hstrict hA
  let S := (ball x r ∩ U) ∩ frontier G
  refine ⟨S, ?_, ?_⟩
  · simpa only [S, inter_comm (frontier G)] using
      inter_mem_nhdsWithin (frontier G) (inter_mem (ball_mem_nhds x hr) (hU.mem_nhds hxU))
  apply hnull S ((isOpen_ball.inter hU).measurableSet.inter isClosed_frontier.measurableSet)
    (fun _ h => h.1.1)
  intro y hy
  obtain ⟨⟨_, hyU⟩, hyF⟩ := hy
  rw [ho.frontier_eq] at hyF
  apply le_antisymm _ (le_of_not_gt (fun h => hyF.2 ((hside y hyU).2 h)))
  by_contra! hpos
  have hp : {z | 0 < f z} ∈ 𝓝 y :=
    ((hdiff.continuousOn y hyU).continuousAt (hU.mem_nhds hyU))
      (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨z, ⟨hzU, hzpos⟩, hzG⟩ := mem_closure_iff_nhds.mp hyF.1 _
    (inter_mem (hU.mem_nhds hyU) hp)
  exact (not_lt_of_gt hzpos) ((hside z hzU).1 hzG)

/-- Each open vacuum component is disjoint from the conductor. -/
theorem vacuumComponent_open_disjoint {G D : Set (E 3)}
    (hD : D ∈ vacuumComponents G) : IsOpen D ∧ Disjoint G D := by
  obtain ⟨x, _, rfl⟩ := hD
  exact ⟨isClosed_closure.isOpen_compl.connectedComponentIn,
    Set.disjoint_left.mpr (fun ⦃_⦄ hG h =>
      (connectedComponentIn_subset (closure G)ᶜ x h) (subset_closure hG))⟩

/-- A bounded component away from the axis admits a smooth, compactly supported cutoff
that is one near its closure. Its closed support avoids the axis and every other vacuum
component, including their boundaries. -/
theorem exists_cavity_cutoff {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) (hb : Bornology.IsBounded D)
    (ha : ∀ x ∈ D, rhoSquared3 x ≠ 0) :
    ∃ χ : Test ℝ, (∀ x ∈ closure D, (χ : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ x ∈ tsupport (χ : E 3 → ℝ), 0 < rhoSquared3 x) ∧
      ∀ S ∈ vacuumComponents G, S ≠ D → Disjoint (closure S) (tsupport (χ : E 3 → ℝ)) := by
  classical
  obtain ⟨d, hd, hgap⟩ := (geo.axisOrGap D hD hb).resolve_left
    (fun ⟨x, hx, h₀⟩ => ha x hx h₀)
  let others := (vacuumComponents G) \ {D}
  let bad := ⋃ S ∈ others, closure S
  have hclosed : IsClosed bad := (geo.finiteVacuum.sdiff : others.Finite).isClosed_biUnion
    (fun _ _ => isClosed_closure)
  let good := {x : E 3 | 0 < rhoSquared3 x} ∩ badᶜ
  have hcont : Continuous rhoSquared3 := by unfold rhoSquared3; fun_prop
  have hgood : IsOpen good := (isOpen_lt continuous_const hcont).inter hclosed.isOpen_compl
  have hsub : closure D ⊆ good := by
    intro x hx
    refine ⟨hd.trans_le (hgap x hx), ?_⟩
    intro hbad
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hbad
    exact Set.disjoint_left.mp (geo.separated S hS.1 D hD hS.2) hxS hx
  have hc : IsCompact (closure D) := hb.isCompact_closure
  obtain ⟨r, hr, hsafe⟩ := hc.exists_cthickening_subset_open hgood hsub
  obtain ⟨χ, hχ, _, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hr (half_lt_self hr) (closure D))
  have hts : tsupport χ ⊆ cthickening r (closure D) := by
    rw [tsupport, hsupp]
    exact closure_thickening_subset_cthickening _ _
  let χ' : Test ℝ := ⟨χ, hχ, hc.cthickening.of_isClosed_subset (isClosed_tsupport _) hts,
    subset_univ _⟩
  refine ⟨χ', ?_, fun _ hx => (hsafe (hts hx)).1, ?_⟩
  · intro x hx
    filter_upwards [isOpen_thickening.mem_nhds
      (self_subset_thickening (half_pos hr) _ hx)] with y hy
    exact (hone y).1 (thickening_subset_cthickening _ _ hy)
  · intro S hS hne
    exact Set.disjoint_left.mpr (fun ⦃_⦄ hxS hx => (hsafe (hts hx)).2
      (mem_iUnion₂.mpr ⟨S, ⟨hS, hne⟩, hxS⟩))

end Cowling.Weak
