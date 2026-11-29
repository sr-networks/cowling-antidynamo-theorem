module

public import Cowling.ClassicalHarmonicBoundaryTesting

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

/-- An exterior potential in the energy space obeys the same local power
estimate as the smooth harmonic approximants. The constant is uniform
for all exponents between one and two and includes every vacuum component. -/
theorem ConductorWallArea.weak_harmonic_power_mass {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : VacuumCoreExhaustion G} {f v L}, X.Extension f v L → ∀ {q : ℝ}, 1 ≤ q → q ≤ 2 →
      (∫ x in K ∩ (closure G)ᶜ, |v x|^q)^(1/q) ≤ C*(∫ x, |f x|^q ∂(A.measure : Measure (E 5)))^(1/q) := by
  obtain ⟨M,hM,est⟩ := A.harmonic_power_mass ho hb hn hK
  let C := max 1 M
  refine ⟨C,le_max_left ..,?_⟩
  intro X f v L h q hq h₂
  let T := K ∩ (closure G)ᶜ
  let μ := volume.restrict T
  let ν : Measure (E 5) := A.measure
  have mT : MeasurableSet T := hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet
  have bT : Bornology.IsBounded T := hK.isBounded.subset inter_subset_left
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict T from rfl,Measure.restrict_apply_univ]; exact bT.measure_lt_top⟩
  have hq₀ := zero_lt_one.trans_le hq
  have q2 : ENNReal.ofReal q ≤ 2 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h₂
  have p2 : (2:ℝ≥0∞) ≤ VacuumPotentialExponent := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  have mv := ((Lp.memLp v).restrict T).mono_exponent (q2.trans p2)
  obtain ⟨b,reg,face,bulk,_⟩ := h.boundary_approximation A ho hb mT bT
  have mb (n) : MemLp (b n) (ENNReal.ofReal q) μ := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (reg n).1.continuous.continuousOn
    exact MemLp.of_bound (reg n).1.continuous.aestronglyMeasurable B
      ((ae_restrict_mem mT).mono (fun x hx => hB x hx.1))
  have lim := finite_measure_power_norm_limit hq h₂ mb mv bulk
  have tr := finite_measure_power_norm_limit hq h₂ (fun n => A.continuous_memLp hb (reg n).1.continuous _)
    (A.continuous_memLp hb f.continuous _) face
  apply le_of_tendsto_of_tendsto lim (tr.const_mul C) (Eventually.of_forall _)
  intro n
  have e := est ((reg n).2.selfProfile (reg n).1) hq
  have r := Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) e (one_div_pos.mpr hq₀).le
  change (∫ x in T, |b n x|^q)^(1/q) ≤ _ at r
  rw [Real.mul_rpow hM.le (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))] at r
  have f₁ := Real.rpow_le_rpow hM.le (le_max_right 1 M) (one_div_pos.mpr hq₀).le
  have f₂ := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ C from le_max_left ..) ((div_le_one hq₀).mpr hq)
  rw [Real.rpow_one] at f₂
  exact r.trans (mul_le_mul_of_nonneg_right (f₁.trans f₂)
    (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))

end Cowling
