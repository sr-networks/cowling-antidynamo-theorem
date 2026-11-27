module

public import Cowling.Model
public import Cowling.ODE

@[expose] public section

/-!
This file states the conclusions of Theorem 1 of the open research note and
checks a conditional energy reduction for its actual integral observables.

`EnergyAnalyticEstimates` is a list of UNPROVED analytic obligations. It is not
a list of verified consequences of the induction equation. In particular, no
theorem in this project constructs these estimates from the physical PDE.
The conditional theorem below must not be advertised as a formal proof of
Cowling's theorem. Its hypotheses expose exactly what that claim would require.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Cowling

namespace PhysicalData

/-- The scalar interior energy is the integral called `U` in the research note. -/
def scalarEnergy5 (d : PhysicalData) (t : ℝ) : ℝ :=
  ∫ x in d.conductor5, (d.wInterior t x) ^ 2

lemma scalarEnergy5_nonneg (d : PhysicalData) (t : ℝ) : 0 ≤ d.scalarEnergy5 t := by
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma poloidalEnergy5_nonneg (d : PhysicalData) (t : ℝ) : 0 ≤ d.poloidalEnergy5 t := by
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma poloidalDissipation5_nonneg (d : PhysicalData) (t : ℝ) :
    0 ≤ d.poloidalDissipation5 t := by
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- The weighted mass includes the actual cavity capacity integrals and amplitudes. -/
def weightedMass (d : PhysicalData) (c : CavityFamily) (W : E 2 → ℝ) (R : ℝ)
    (t : ℝ) : ℝ :=
  (∫ p in d.conductor2, W p * |d.toroidalScalar t p|) +
    R * ∑ j : Fin c.count, c.capacity j * |c.amplitude j t|

end PhysicalData

/-- This is the energy conclusion, with real-integral finiteness explicitly included. -/
def EnergyConclusion (d : PhysicalData) : Prop :=
  ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ d.MagneticEnergyBound C σ

/-- This is the uniform field and one-sided current conclusion for times at least two. -/
def StrongConclusion (d : PhysicalData) : Prop :=
  ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ d.UniformFieldCurrentBound C σ

/-- The stronger version of Theorem 1 asks for both of these conclusions.
This definition is a target proposition, not a proof that the PDE implies it. -/
def NoteTheorem1Target (d : PhysicalData) : Prop :=
  EnergyConclusion d ∧ StrongConclusion d

/-- These are the poloidal analytic estimates that still have to be derived from the PDE. -/
structure PoloidalAnalyticEstimates (d : PhysicalData) where
  eta : ℝ
  lambda : ℝ
  C₁ : ℝ
  C₂ : ℝ
  energyDerivative : ℝ → ℝ
  eta_pos : 0 < eta
  lambda_pos : 0 < lambda
  C₁_nonneg : 0 ≤ C₁
  C₂_nonneg : 0 ≤ C₂
  finite_scalar : ∀ t, 0 ≤ t →
    IntegrableOn (fun x : E 5 => (d.wInterior t x) ^ 2) d.conductor5
  finite_lifted : ∀ t, 0 ≤ t → d.HasFiniteLiftedEnergies t
  scalar_decay : ExpUpperBoundFrom d.scalarEnergy5 0
  differentiable_energy : ∀ t, 0 ≤ t →
    HasDerivAt d.poloidalEnergy5 (energyDerivative t) t
  cauchy_schwarz : ∀ t, 0 ≤ t →
    (d.poloidalEnergy5 t) ^ 2 ≤ d.scalarEnergy5 t * d.poloidalDissipation5 t
  restricted_sobolev : ∀ t, 0 ≤ t → lambda * d.scalarEnergy5 t ≤ d.poloidalEnergy5 t
  differential_inequality : ∀ t, 0 ≤ t →
    energyDerivative t ≤ -eta * d.poloidalDissipation5 t +
      C₁ * d.poloidalEnergy5 t + C₂ * d.scalarEnergy5 t

/-- This proof checks energy absorption and the differential-inequality argument.
The estimates supplied by its argument are still explicit PDE obligations. -/
theorem poloidal_decay_of_analytic_estimates {d : PhysicalData}
    (h : PoloidalAnalyticEstimates d) : ExpUpperBoundFrom d.poloidalEnergy5 0 := by
  obtain ⟨C₀, r, hC₀, hr, hsource⟩ := h.scalar_decay
  exact energy_expUpperBoundFrom h.eta_pos h.lambda_pos hr
    h.C₁_nonneg h.C₂_nonneg hC₀ h.differentiable_energy
    (fun t _ => d.poloidalEnergy5_nonneg t)
    (fun t _ => d.scalarEnergy5_nonneg t)
    (fun t _ => d.poloidalDissipation5_nonneg t)
    h.cauchy_schwarz h.restricted_sobolev h.differential_inequality hsource

/-- These remaining estimates expose the weighted-mass and parabolic-smoothing obligations.
Their existence has not been proved from geometry, transmission, or Faraday's law. -/
structure EnergyAnalyticEstimates (d : PhysicalData) (c : CavityFamily)
    (W : E 2 → ℝ) (R : ℝ) where
  poloidal : PoloidalAnalyticEstimates d
  capacity_integrals : c.FinitePositiveCapacities
  weight_lower_bound : ∀ p ∈ d.conductor2, 1 ≤ W p
  node_weight_lower_bound : 1 ≤ R
  finite_mass : ∀ t, 0 ≤ t →
    IntegrableOn (fun p : E 2 => W p * |d.toroidalScalar t p|) d.conductor2
  mass_decay : ExpUpperBoundFrom (d.weightedMass c W R) 0
  finite_magnetic_energy : ∀ t, 0 ≤ t → d.HasFiniteMagneticEnergy t
  short_time_bound : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc (0 : ℝ) 1, d.magneticEnergy t ≤ K
  smoothing_constant : ℝ
  smoothing_constant_nonneg : 0 ≤ smoothing_constant
  window_smoothing : ∀ t : ℝ, 1 ≤ t → ∀ d₀ n₀ : ℝ, 0 ≤ d₀ → 0 ≤ n₀ →
    (∀ s ∈ Icc (t - 1) t, d.poloidalEnergy5 s ≤ d₀) →
    (∀ s ∈ Icc (t - 1) t, d.weightedMass c W R s ≤ n₀) →
    d.magneticEnergy t ≤ smoothing_constant * (d₀ + n₀ ^ 2)

/-- This is a checked conditional reduction to the energy conclusion of Theorem 1.
It does not prove that physical solutions supply `EnergyAnalyticEstimates`. -/
theorem energy_decay_of_analytic_estimates {d : PhysicalData} {c : CavityFamily}
    {W : E 2 → ℝ} {R : ℝ} (h : EnergyAnalyticEstimates d c W R) :
    EnergyConclusion d := by
  have hD := poloidal_decay_of_analytic_estimates h.poloidal
  have hlate : ExpUpperBoundFrom d.magneticEnergy 1 :=
    expUpperBound_of_window_smoothing hD h.mass_decay
      h.smoothing_constant_nonneg h.window_smoothing
  obtain ⟨C, σ, hC, hσ, hbound⟩ := hlate.extend_to_zero h.short_time_bound
  refine ⟨C, σ, hC, hσ, ?_⟩
  intro t ht
  exact ⟨h.finite_magnetic_energy t ht, hbound t ht⟩

/-- This lemma only combines two supplied uniform estimates with common constants.
The DtN/Moser and toroidal regularity proofs that should supply them are not formalized. -/
theorem strong_conclusion_of_uniform_estimates {d : PhysicalData}
    (hB : UniformExpBoundFrom d.magneticField univ 2)
    (hJ : UniformExpBoundFrom d.conductorCurrent (closure d.conductor) 2) :
    StrongConclusion d := by
  obtain ⟨C, σ, hC, hσ, hbound⟩ :=
    uniformExpBounds_common_constants (by norm_num) hB hJ
  refine ⟨C, σ, hC, hσ, ?_⟩
  intro t ht
  have h := hbound t ht
  exact ⟨fun x => h.1 x (mem_univ x), h.2⟩

end Cowling
