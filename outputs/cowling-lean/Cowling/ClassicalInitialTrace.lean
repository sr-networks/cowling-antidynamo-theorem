module

public import Cowling.ClassicalPositiveRestart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A classical field with finite initial energy and a strong magnetic
trace at time zero has a global energy solution whenever each positive
restart gives the physical Faraday solution. The identification of the
current uses only positive times. -/
theorem PhysicalData.energy_solution_from_restarts (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hc : Admissible d.conductor d.weakCoefficients a M L)
    (hs : d.AxisymmetricData) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hmatch : ∀ t > (0:ℝ), MatchedC1 d.conductor (d.magneticField t))
    (h₀ : d.HasFiniteMagneticEnergy 0) (htrace : ContinuousWithinAt d.magneticTrajectory (Ici 0) 0)
    (restart : ∀ s > (0:ℝ), ClassicalFaradayRealization (d.after s)) :
    ∃ F K : ℝ → Field, Solution d.conductor d.weakCoefficients F K ∧ Axisymmetric (F 0) ∧
      (∀ t ≥ (0:ℝ), F t =ᵐ[volume] d.magneticField t) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), K t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t) := by
  let B := d.magneticTrajectory
  let J := d.currentTrajectory
  have hmag (t : ℝ) (ht : 0 ≤ t) : B t =ᵐ[volume] d.magneticField t := by
    rcases eq_or_lt_of_le ht with rfl|ht
    · exact realizedField_rep ((memLp_two_iff_integrable_sq_norm
        (d.matched_field_continuous htr le_rfl).aestronglyMeasurable).mpr h₀)
    · have h := (restart t ht).magnetic 0 le_rfl
      change B (0+t) =ᵐ[volume] d.magneticField (0+t) at h
      simpa only [zero_add] using h
  have hcur (t : ℝ) (ht : 0 < t) : J t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t) := by
    have h := (restart t ht).current 0 le_rfl
    change J (0+t) =ᵐ[volume] d.conductor.indicator (d.conductorCurrent (0+t)) at h
    simpa only [zero_add] using h
  have cont : ContinuousOn B (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl|ht
    · exact htrace
    let s := t/2
    have hsmall : 0 < s := half_pos ht
    have hpos : 0 < t-s := by dsimp [s]; linarith
    have H := (restart s hsmall).solution.continuous.continuousAt (Ici_mem_nhds hpos)
    change ContinuousAt (fun z => B (z+s)) (t-s) at H
    have c : ContinuousAt (fun z : ℝ => z-s) t := continuousAt_id.sub continuousAt_const
    have outer : Tendsto (fun z : ℝ => B (z+s)) (𝓝 (t-s)) (𝓝 (B ((t-s)+s))) := H
    have inner : Tendsto (fun z : ℝ => z-s) (𝓝 t) (𝓝 (t-s)) := c
    have total : ContinuousAt B t := by
      change Tendsto B (𝓝 t) (𝓝 (B t))
      simpa only [Function.comp_def,sub_add_cancel] using outer.comp inner
    exact total.continuousWithinAt
  have symm (t : ℝ) (ht : 0 ≤ t) : Axisymmetric (B t) := by
    intro θ
    have h := hmag t ht
    filter_upwards [((axialRotation_preserves_volume θ).quasiMeasurePreserving.ae_eq_comp h),h] with x hx hy
    exact hx.trans ((classical_field_rotates d (hs t ht).1 (hs t ht).2.1 ((htr t ht).1.differentiable (by simp)) θ x).trans
      (congrArg (rotate θ) hy.symm))
  have graph : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), CurlGraph d.conductor (B t) (J t) := by
    rw [←restrict_Ioi_eq_restrict_Ici]
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have hi := (d.interior_field_and_current geo hm (le_of_lt ht)).2
    exact matched_magnetic_graph geo (hmatch t ht) (hmag t ht.le) ((hcur t ht).trans (ae_of_all _ (fun x => by
      by_cases hx : x ∈ d.conductor
      · simp [hx,hi hx]
      · simp [hx]))) (hdiv t ht.le) (hv t ht.le)
  obtain ⟨F,K,sol,eq,cur⟩ := faraday_solution_from_positive_restarts geo ha hM hL hc cont symm graph
    (fun s h => (restart s h).solution)
  refine ⟨F,K,sol,(eq (show (0:ℝ) ∈ Ici 0 from le_rfl)) ▸ symm 0 le_rfl,fun t ht =>
    (eq ht).symm ▸ hmag t ht,?_⟩
  rw [←restrict_Ioi_eq_restrict_Ici] at cur ⊢
  filter_upwards [cur,ae_restrict_mem measurableSet_Ioi] with t h ht
  exact h.symm ▸ hcur t ht

/-- The weak global energy theorem and its sliding dissipation estimate
apply to the physical scalar fields identified by positive restarts. -/
theorem PhysicalData.energy_and_dissipation_from_restarts (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hc : Admissible d.conductor d.weakCoefficients a M L)
    (hs : d.AxisymmetricData) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hmatch : ∀ t > (0:ℝ), MatchedC1 d.conductor (d.magneticField t))
    (hw : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (hq : ∀ t > (0:ℝ), ∀ x ∈ d.conductor, DifferentiableAt ℝ (d.qInterior t) (liftPhysical x))
    (h₀ : d.HasFiniteMagneticEnergy 0) (htrace : ContinuousWithinAt d.magneticTrajectory (Ici 0) 0)
    (restart : ∀ s > (0:ℝ), ClassicalFaradayRealization (d.after s)) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ), (∫ t in Ioc s (s+1), d.poloidalDissipation5 t)
      ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 := by
  obtain ⟨F,K,sol,symm,eq,cur⟩ := d.energy_solution_from_restarts geo ha hM hL hc hs hm htr hdiv hv hmatch h₀ htrace restart
  refine ⟨classical_energy_of_representative_solution d geo ha hM hL hc sol symm eq,?_⟩
  have reg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y := by
    rw [←restrict_Ioi_eq_restrict_Ici]; exact ae_restrict_of_forall_mem measurableSet_Ioi hw
  have tor : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ x ∈ d.conductor, DifferentiableAt ℝ (d.qInterior t) (liftPhysical x) := by
    rw [←restrict_Ioi_eq_restrict_Ici]; exact ae_restrict_of_forall_mem measurableSet_Ioi hq
  rw [(d.energy_of_field_representative (eq 0 le_rfl)).2]
  exact lifted_laplacian_window_decay d geo ha hM hL hc sol symm hs cur reg tor

end Cowling
