module

public import Cowling.WeakWeightedToroidalGraph
public import Cowling.WeakToroidalWeight

@[expose] public section

/-! The physical Faraday balance separates the conductor and every connected vacuum
component. The nonlinear test uses the actual circulation in each off-axis cavity. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Cowling.Weak

/-- A measure which gives zero mass to the conductor boundary splits over the conductor
and the actual vacuum components of the geometry. -/
theorem integral_all_components_of_null_boundary {G : Set (E 3)} (geo : Geometry G) {μ : Measure (E 3)}
    (hfr : ∀ᵐ x ∂μ, x ∉ frontier G) {f : E 3 → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = (∫ x in G, f x ∂μ)+∑ D ∈ geo.finiteVacuum.toFinset, ∫ x in D, f x ∂μ := by
  classical
  let S := geo.finiteVacuum.toFinset
  have hD {D} (h : D ∈ S) : D ∈ vacuumComponents G := geo.finiteVacuum.mem_toFinset.mp h
  have hm {D} (h : D ∈ S) := (vacuumComponent_open_disjoint (hD h)).1.measurableSet
  have hsplit : f =ᵐ[μ] fun x => G.indicator f x+∑ D ∈ S, D.indicator f x := by
    filter_upwards [hfr] with x hbd
    by_cases hx : x ∈ G
    · have hz (D) (h : D ∈ S) : D.indicator f x = 0 :=
        indicator_of_notMem (fun hy => disjoint_left.mp (vacuumComponent_open_disjoint (hD h)).2 hx hy) _
      rw [indicator_of_mem hx,Finset.sum_eq_zero hz,add_zero]
    · have hv : x ∈ (closure G)ᶜ := fun h => hbd (geo.isOpen.frontier_eq.symm ▸ ⟨h,hx⟩)
      let D := connectedComponentIn (closure G)ᶜ x
      have hcomp : D ∈ vacuumComponents G := ⟨x,hv,rfl⟩
      have hmemb : D ∈ S := geo.finiteVacuum.mem_toFinset.mpr hcomp
      have hxd : x ∈ D := mem_connectedComponentIn hv
      rw [indicator_of_notMem hx,zero_add,Finset.sum_eq_single_of_mem D hmemb,indicator_of_mem hxd]
      intro E hE hne
      exact indicator_of_notMem (fun h => disjoint_left.mp (geo.separated E (hD hE) D hcomp hne)
        (subset_closure h) (subset_closure hxd)) _
  rw [integral_congr_ae hsplit,integral_add (hf.indicator geo.isOpen.measurableSet)
    (integrable_finsetSum S (fun D h => hf.indicator (hm h))),integral_indicator geo.isOpen.measurableSet,
    integral_finsetSum S (fun D h => hf.indicator (hm h))]
  congr 1
  apply Finset.sum_congr rfl
  intro D h; exact integral_indicator (hm h)

/-- The physical volume integral includes every vacuum component of a smooth conductor. -/
theorem integral_all_vacuum_components {G : Set (E 3)} (geo : Geometry G) {f : E 3 → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = (∫ x in G, f x)+∑ D ∈ geo.finiteVacuum.toFinset, ∫ x in D, f x :=
  integral_all_components_of_null_boundary geo (by simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary) hf

def isToroidalCavity (D : Set (E 3)) := Bornology.IsBounded D ∧ ∀ x ∈ D, rhoSquared3 x ≠ 0

/-- The coefficient is zero on the exterior and on cavities meeting the axis. -/
def cavityTestCoefficient (ε : ℝ) (R : Set (E 3) → ℝ) (b : Field) (D : Set (E 3)) : ℝ := by
  classical
  exact if isToroidalCavity D then R D*massSlope ε (normalizedCavityMoment D b) else 0

/-- Every vacuum component carries its stated nonlinear test value, including the
exterior and bounded components touching the axis. -/
theorem solution_all_vacuum_test_values {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {t : ℝ} (ht : 0 ≤ t) (ha : Axisymmetric (B t))
    {D : Set (E 3)} (hD : D ∈ vacuumComponents G) :
    CarriesMode D (weightedToroidalTest W he (B t)) (cavityTestCoefficient ε R (B t) D) := by
  classical
  by_cases h : isToroidalCavity D
  · rw [cavityTestCoefficient,ite_eq_left h]
    have hw := hR D hD h
    exact physical_mass_test_cavity (vacuumComponent_open_disjoint hD).1.measurableSet h.2
      (solution_cavity_mode_storage geo hD h.1 h.2 sol ht ha (ε := ε) hw).1 hw (weightedToroidalTest_ae W he _)
  · rw [cavityTestCoefficient,ite_eq_right h]
    obtain ⟨A,hA,_,hz⟩ := solution_vacuum_circulation geo.isOpen.measurableSet hD sol ht ha
    have haxis : ∃ x ∈ D, rhoSquared3 x = 0 := by
      by_cases hbd : Bornology.IsBounded D
      · by_contra! hn; exact h ⟨hbd,hn⟩
      · exact unbounded_vacuum_meets_axis geo.bounded hD hbd
    rw [hz haxis] at hA
    filter_upwards [ae_restrict_of_ae (s := D) (weightedToroidalTest_ae W he (B t)),hA] with x hx hy
    simp [hx,hy,massSlope]

theorem nonlinear_pair_all_cavities {G : Set (E 3)} (geo : Geometry G) {b F : Field} {k : Set (E 3) → ℝ}
    (h : ∀ D ∈ vacuumComponents G, CarriesMode D F (k D)) :
    inner ℝ b F = conductorPair G b F+∑ D ∈ geo.finiteVacuum.toFinset, k D*cavityMoment D b := by
  rw [L2.inner_def,integral_all_vacuum_components geo (L2.integrable_inner b F)]
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  rw [cavityMoment,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h D (geo.finiteVacuum.mem_toFinset.mp hD)] with x hx
  rw [hx,real_inner_smul_right]

/-- At any axisymmetric graph time r the original weak Faraday equation can be tested
with the nonlinear field frozen at r. Every signed vacuum flux increment appears explicitly. -/
theorem solution_nonlinear_all_cavity_flux {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {r : ℝ} (hr : 0 ≤ r)
    (hg : CurlGraph G (B r) (J r)) (ha : Axisymmetric (B r)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let F := weightedToroidalTest W he (B r)
    let K := weightedToroidalCurrent W he (B r) (J r)
    (∫ u in Ioc s t, emfPair G c B J K u) = conductorPair G (B t) F-conductorPair G (B s) F+
      ∑ D ∈ geo.finiteVacuum.toFinset, cavityTestCoefficient ε R (B r) D*(cavityMoment D (B t)-cavityMoment D (B s)) := by
  have hv (D) (hD : D ∈ vacuumComponents G) := solution_all_vacuum_test_values geo W he R hR sol hr ha hD
  have h := (sol.faraday _ _ (weighted_nonlinear_toroidal_graph W he hg ha) s t hs hst).2
  rw [nonlinear_pair_all_cavities geo (b := B t) hv,nonlinear_pair_all_cavities geo (b := B s) hv] at h
  simp only [mul_sub,Finset.sum_sub_distrib]
  linarith only [h]

end Cowling.Weak
