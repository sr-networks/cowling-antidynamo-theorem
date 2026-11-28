module

public import Cowling.WeakSmoothRecovery
public import Cowling.WeakSpatialSmoothing

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cowling.Weak

/-- The recovered cylindrical curl equals the full physical meridional field of
every axisymmetric, distributionally solenoidal L² field, on the conductor and
on every vacuum component together. -/
theorem recovered_curl_eq_full_meridional {b : Field} (ha : Axisymmetric b) (hd : Solenoidal b)
    {u : poloidalEnergySpace}
    (hu : ∀ v, inner ℝ (cylindricalCurl u) (cylindricalCurl v) = inner ℝ b (cylindricalCurl v)) :
    cylindricalCurl u = meridionalProjection b := by
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  let K := {v : Field | cylindricalCurl (P v) = meridionalProjection v}
  have hK : IsClosed K := isClosed_eq (cylindricalCurl.continuous.comp P.continuous) meridionalProjection.continuous
  have hmem : b ∈ closure K := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f,hf,hs,hr,hd',he⟩ := smooth_solenoidal_approximation b ha hd hε
    refine ⟨hf.toLp f,smooth_recovered_curl_eq_meridional hs hf hr hd' (hP _),?_⟩
    rwa [dist_comm,dist_eq_norm]
  rw [cylindrical_energy_potential_unique hu (hP b)]
  change b ∈ K
  rwa [hK.closure_eq] at hmem

/-- At each time for which rotation symmetry holds, a weak solution recovers
both components and the exact magnetic-energy decomposition, without trace hypotheses. -/
theorem solution_full_meridional_recovery {G : Set (E 3)} (hm : MeasurableSet G)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧
      (∀ s v, inner ℝ (cylindricalCurl (u s)) (cylindricalCurl v) = inner ℝ (B s) (cylindricalCurl v)) ∧
      ∀ t ≥ 0, Axisymmetric (B t) → cylindricalCurl (u t) = meridionalProjection (B t) ∧
        ‖cylindricalCurl (u t)‖^2+‖azimuthalProjection (B t)‖^2 = ‖B t‖^2 := by
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  refine ⟨fun t => P (B t),P.continuous.comp_continuousOn sol.continuous,fun t => hP _,?_⟩
  intro t ht ha
  have he := recovered_curl_eq_full_meridional ha (solution_vacuumInitial hm sol ht).1 (hP _)
  exact ⟨he,he ▸ physical_component_energy_split (B t)⟩

end Cowling.Weak
