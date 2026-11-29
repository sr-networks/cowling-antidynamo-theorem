module

public import Cowling.ClassicalReconstruction
public import Cowling.ClassicalTransmission

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling
open Weak

/-- Restriction to physical space gives the diffusivity, radial quotient, vertical
velocity and angular velocity in the global Faraday equation. -/
def PhysicalData.weakCoefficients (d : PhysicalData) : Coefficients :=
  ⟨fun p => d.eta p.1 (liftPhysical p.2), fun p => d.a p.1 (liftPhysical p.2),
   fun p => d.vz p.1 (liftPhysical p.2), fun p => d.omega p.1 (liftPhysical p.2)⟩

/-- A physical point and its five-dimensional lift lie on the same side of the wall. -/
theorem PhysicalData.mem_lift_conductor (d : PhysicalData) (geo : Geometry d.conductor) (x : E 3) :
    liftPhysical x ∈ d.conductor5 ↔ x ∈ d.conductor := by
  have hs : physicalSlice (liftPhysical x) = meridianSection (rhoSquared3 x,x 2) := by
    simp [physicalSlice,liftPhysical,meridianSection,rhoSquared5,rho5,rhoSquared3,Fin.sum_univ_succ]
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  change physicalSlice (liftPhysical x) ∈ d.conductor ↔ x ∈ d.conductor
  rw [hs,hθ]
  exact geo.rotational θ x

/-- The field reconstructed from the conductor extensions agrees with the global
field throughout the open conductor. Its curl there is the one-sided physical current. -/
theorem PhysicalData.interior_field_and_current (d : PhysicalData) (geo : Geometry d.conductor)
    (hagree : d.InteriorExtensionsAgree) {t : ℝ} (ht : 0 ≤ t) :
    EqOn (d.interiorMagneticField t) (d.magneticField t) d.conductor ∧
    EqOn (d.conductorCurrent t) (curl3 (d.magneticField t)) d.conductor := by
  have hopen : IsOpen d.conductor5 := geo.isOpen.preimage (show Continuous physicalSlice by
    unfold physicalSlice rho5 rhoSquared5
    fun_prop)
  have he : EqOn (d.interiorMagneticField t) (d.magneticField t) d.conductor := by
    intro x hx
    have hl := (d.mem_lift_conductor geo x).2 hx
    have hw : d.wInterior t =ᶠ[𝓝 (liftPhysical x)] d.w t :=
      Filter.mem_of_superset (hopen.mem_nhds hl) (fun y hy => (hagree t ht y (subset_closure hy)).1)
    have hq := (hagree t ht _ (subset_closure hl)).2
    simp [PhysicalData.interiorMagneticField,PhysicalData.magneticField,PhysicalData.poloidalField,
      PhysicalData.toroidalField,PhysicalData.poloidalFrom,PhysicalData.toroidalFrom,spatialPartial,
      hw.eq_of_nhds,hw.fderiv_eq,hq]
  refine ⟨he,?_⟩
  intro x hx
  have h i : (fun y => d.interiorMagneticField t y i) =ᶠ[𝓝 x] (fun y => d.magneticField t y i) :=
    Filter.mem_of_superset (geo.isOpen.mem_nhds hx) (fun y hy => congrArg (fun b : E 3 => b i) (he hy))
  simp [PhysicalData.conductorCurrent,curl3,spatialPartial,(h _).fderiv_eq]

/-- For the classical representative, the total magnetic integral equals the
Hilbert-space energy at every time at which the representatives agree. -/
theorem PhysicalData.energy_of_field_representative (d : PhysicalData) {B : Field} {t : ℝ}
    (hb : B =ᵐ[volume] d.magneticField t) :
    d.HasFiniteMagneticEnergy t ∧ d.magneticEnergy t = ‖B‖^2 := by
  have he : (fun x => ‖B x‖^2) =ᵐ[volume] (fun x => ‖d.magneticField t x‖^2) := hb.mono (fun x hx => congrArg (fun z : E 3 => ‖z‖^2) hx)
  have hm := Lp.memLp B
  exact ⟨((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr he,
    (integral_congr_ae he.symm).trans (field_energy_integral B)⟩

/-- An axisymmetric representative of a finite-energy solution inherits the
whole-space energy estimate with its actual magnetic energy integral. -/
theorem classical_energy_of_representative_solution (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L) {B J : ℝ → Field}
    (sol : Solution d.conductor d.weakCoefficients B J) (hax : Axisymmetric (B 0))
    (hb : ∀ t ≥ (0:ℝ), B t =ᵐ[volume] d.magneticField t) : EnergyConclusion d := by
  obtain ⟨K,σ,hK,hσ,hdec⟩ := weak_energy_theorem d.conductor geo a M L ha hM hL
  refine ⟨K*‖B 0‖^2,σ,by positivity,hσ,?_⟩
  intro t ht
  obtain ⟨hi,he⟩ := d.energy_of_field_representative (hb t ht)
  refine ⟨hi,?_⟩
  rw [he]
  calc _ ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := hdec _ hc _ _ sol hax t ht
       _ = _ := by ring

section

variable (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L)
    (hs : d.AxisymmetricData) (htr : d.TransmissionRegularity)
    (hagree : d.InteriorExtensionsAgree) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    {B J D P : ℝ → Field}
    (hb : ∀ t ≥ (0:ℝ), B t =ᵐ[volume] d.magneticField t)
    (hcur : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), J t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t))
    (hm : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), MatchedC1 d.conductor (d.magneticField t))
    (hB : ContinuousOn B (Ici 0)) (hJ : ∀ T > (0:ℝ), MemLp J 2 (volume.restrict (Icc 0 T)))
    (hd : ∀ t > (0:ℝ), HasDerivAt B (D t) t)
    (hfaraday : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), HasGlobalCurl (P t) (D t))
    (hohm : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict d.conductor,
      P t x = cross3 (d.physicalVelocity t x) (B t x)-d.eta t (liftPhysical x) • J t x)

include geo ha hM hL hc hs htr hagree hdiv hv hb hcur hm hB hJ hd hfaraday hohm

/-- Smooth-probe Faraday testing and matching magnetic traces realize the
classical magnetic field and its conductor current as a global weak solution. -/
theorem classical_solution_of_differential_maxwell :
    Solution d.conductor d.weakCoefficients B J ∧ Axisymmetric (B 0) := by
  have hg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), CurlGraph d.conductor (B t) (J t) := by
    filter_upwards [hm,hcur,ae_restrict_mem measurableSet_Ici] with t hm hj ht
    have hi := (d.interior_field_and_current geo hagree ht).2
    exact matched_magnetic_graph geo hm (hb t ht) (hj.trans (ae_of_all _ (fun x => by
      by_cases hx : x ∈ d.conductor
      · simp [hx,hi hx]
      · simp [hx]))) (hdiv t ht) (hv t ht)
  have sol := solution_of_differential_maxwell geo ha hM hL hc hB hJ hg hd hfaraday hohm
  have hax : Axisymmetric (B 0) := by
    intro θ
    have he := hb 0 le_rfl
    filter_upwards [((axialRotation_preserves_volume θ).quasiMeasurePreserving.ae_eq_comp he),he] with x h₁ h₂
    exact h₁.trans ((classical_field_rotates d (hs 0 le_rfl).1 (hs 0 le_rfl).2.1
      ((htr 0 le_rfl).1.differentiable (by simp)) θ x).trans (congrArg (rotate θ) h₂.symm))
  exact ⟨sol,hax⟩

/-- The physical magnetic energy decays exponentially for a classical solution
satisfying differential Maxwell–Faraday and conductor Ohm's law. -/
theorem classical_energy_of_differential_maxwell : EnergyConclusion d := by
  obtain ⟨sol,hax⟩ := classical_solution_of_differential_maxwell d geo ha hM hL hc hs htr hagree
    hdiv hv hb hcur hm hB hJ hd hfaraday hohm
  exact classical_energy_of_representative_solution d geo ha hM hL hc sol hax hb

end

end Cowling
