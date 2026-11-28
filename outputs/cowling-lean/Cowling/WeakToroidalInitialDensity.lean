module

public import Cowling.WeakConductorInitialDensity
public import Cowling.WeakPoloidalIdentification
public import Cowling.WeakAllCavityFlux

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The global distributional curl of a finite-energy poloidal potential is solenoidal. -/
theorem cylindrical_curl_solenoidal (u : poloidalEnergySpace) : Solenoidal (cylindricalCurl u) := by
  intro φ
  change (∫ x, inner ℝ (cylindricalCurl u x) (gradTest φ x)) = 0
  rw [integral_against_test,poloidal_coefficient_curl,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [scalarTestField_ae (angularTestMoment (curlTest (gradTest φ)))] with x hx
  rw [hx]
  change inner ℝ _ (x 0*(curl3 (gradTest φ) x) 1-x 1*(curl3 (gradTest φ) x) 0) = 0
  simp [curl3_grad_test_zero]

/-- The azimuthal projection preserves global solenoidality on axisymmetric fields. -/
theorem axisymmetric_azimuthal_solenoidal {b : Field} (hs : Axisymmetric b) (hb : Solenoidal b) :
    Solenoidal (azimuthalProjection b) := by
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  have he := recovered_curl_eq_full_meridional hs hb (hP b)
  have hm : Solenoidal (meridionalProjection b) := he ▸ cylindrical_curl_solenoidal (P b)
  have hd := solenoidalSpace.sub_mem ((mem_solenoidalSpace _).mpr hb) ((mem_solenoidalSpace _).mpr hm)
  have hsub : b-meridionalProjection b = azimuthalProjection b := by
    change b-(b-azimuthalProjection b) = _
    abel
  exact (mem_solenoidalSpace _).mp (hsub ▸ hd)

/-- A compatible datum has a single azimuthal circulation on each vacuum component.
A global curl-graph field can reproduce that circulation and vanish in the other components. -/
theorem vacuum_azimuthal_graph_match {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    {b : Field} (hb : VacuumInitial G b) (hs : Axisymmetric b) :
    ∃ u : faradayGraph G,
      (∀ᵐ x ∂volume, x ∈ D → azimuthalProjection b x = graphMagnetic G u x) ∧
      (∀ᵐ x ∂volume, x ∉ G → x ∉ D → graphMagnetic G u x = 0) := by
  have ho := (vacuumComponent_open_disjoint hD).1
  obtain ⟨z,hzvac,hcomp⟩ := hD
  have hconn : IsPreconnected D := hcomp ▸ isPreconnected_connectedComponentIn
  have hv : D ⊆ (closure G)ᶜ := hcomp ▸ connectedComponentIn_subset _ _
  obtain ⟨A,hA,_,hz⟩ := vacuum_circulation_constant ho hconn hv hb hs
  have hamp := (ae_restrict_iff' ho.measurableSet).mp hA
  have hmem : D ∈ vacuumComponents G := ⟨z,hzvac,hcomp⟩
  by_cases h : isToroidalCavity D
  · obtain ⟨F,K,hg,hsel⟩ := exists_cavity_graph_test geo hmem h.1 h.2
    refine ⟨A • faradayGraphTest hg,?_,?_⟩
    · rw [map_smul]
      change ∀ᵐ x ∂volume, x ∈ D → azimuthalProjection b x = (A • F : Field) x
      filter_upwards [azimuthalProjection_ae b,hamp,(ae_restrict_iff' ho.measurableSet).mp hsel.unitMode,
        Lp.coeFn_smul A F] with x hp ha hf hsm hx
      rw [hp,azimuthalPart,ha hx,hsm,Pi.smul_apply,hf hx]
    · rw [map_smul]
      change ∀ᵐ x ∂volume, x ∉ G → x ∉ D → (A • F : Field) x = 0
      filter_upwards [Lp.coeFn_smul A F,hsel.elsewhere] with x hsm hv hg' hd
      rw [hsm,Pi.smul_apply,hv hg' hd,smul_zero]
  · have haxis : ∃ x ∈ D, rhoSquared3 x = 0 := by
      by_cases hbd : Bornology.IsBounded D
      · by_contra! hn
        exact h ⟨hbd,hn⟩
      · exact unbounded_vacuum_meets_axis geo.bounded hmem hbd
    refine ⟨0,?_,?_⟩
    · rw [map_zero]
      filter_upwards [azimuthalProjection_ae b,hamp,Lp.coeFn_zero (E 3) 2 volume] with x hp ha hzero hx
      rw [hp,azimuthalPart,ha hx,hz haxis,zero_smul,hzero]
      rfl
    · rw [map_zero]
      filter_upwards [Lp.coeFn_zero (E 3) 2 volume] with x hx _ _
      exact hx

/-- Every compatible axisymmetric initial field has its full azimuthal projection
in the magnetic closure of the graph, including all its initial cavity circulations. -/
theorem azimuthal_initial_in_graph_closure {G : Set (E 3)} (geo : Geometry G) {b : Field}
    (hb : VacuumInitial G b) (hs : Axisymmetric b) :
    azimuthalProjection b ∈ closure (range (graphMagnetic G)) := by
  classical
  let Ds := ↥(vacuumComponents G)
  let : Fintype Ds := geo.finiteVacuum.fintype
  have h (D : Ds) := vacuum_azimuthal_graph_match geo D.property hb hs
  choose u hon hoff using h
  let q := ∑ D : Ds, u D
  apply vacuum_match_in_graph_closure geo (axisymmetric_azimuthal_solenoidal hs hb.1) (faradayGraph_pair q)
  dsimp only [q]
  rw [map_sum]
  filter_upwards [ae_all_iff.mpr hon,ae_all_iff.mpr hoff,Lp.coeFn_fun_finsetSum Finset.univ
    (fun D : Ds => graphMagnetic G (u D))] with x hinside houtside hsum hx
  let d : Ds := ⟨connectedComponentIn (closure G)ᶜ x,x,hx,rfl⟩
  have hd : x ∈ d.val := mem_connectedComponentIn hx
  have hxG : x ∉ G := fun hg => hx (subset_closure hg)
  rw [hsum,Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · exact hinside d hd
  · intro D _ hne
    apply houtside D hxG
    intro hD
    exact (Set.disjoint_left.mp (geo.separated D.val D.property d.val d.property
      (fun he => hne (Subtype.ext he)))) (subset_closure hD) (subset_closure hd)

/-- The weak evolution exists uniquely for every compatible purely toroidal
axisymmetric initial field, including fields with tangential interface jumps. -/
theorem weak_solution_of_toroidal_initial {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {b : Field} (hb : VacuumInitial G b) (hs : Axisymmetric b) (ht : azimuthalProjection b = b) :
    ∃ B J : ℝ → Field, B 0 = b ∧ Solution G c B J ∧
      ∀ B' J', B' 0 = b → Solution G c B' J' → EqOn B B' (Ici 0) :=
  weak_solution_of_graph_closure geo ha hM hL hc (ht ▸ azimuthal_initial_in_graph_closure geo hb hs)

end Cowling.Weak
