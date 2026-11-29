module

public import Cowling.ClassicalToroidalCaccioppoli
public import Cowling.ClassicalDifferentialMoser

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical NNReal ENNReal
namespace Cowling
open Weak

/-- The volume of a unit time window times the conductor equals the volume of
the conductor itself. -/
theorem moser_unit_cylinder_volume (G : Set (E 5)) (t : ℝ) :
    (volume.restrict (moserCylinder G t 1)).real univ = volume.real G := by
  rw [measureReal_def,Measure.restrict_apply_univ,moserCylinder,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Ioo,show t-(t-1) = 1 by ring,ENNReal.ofReal_one,one_mul]
  rfl

/-- A threshold that bounds the wall data and the forcing on a unit time
window gives a pointwise bound for the toroidal scalar on the last half
of the window. The spatial set includes the conductor side of every wall. -/
theorem PhysicalData.toroidal_slab_smoothing (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity)
    (equation : d.ToroidalEquation) :
    ∃ K : ℝ, 0 < K ∧ ∀ t > (1:ℝ), ∀ a > (0:ℝ),
      (∀ s ∈ Icc (t-1) t, (∀ x ∈ frontier d.conductor5, |d.qInterior s x| ≤ a) ∧
        (∀ x ∈ d.conductor5, |d.forcing5 s x| ≤ a)) →
      let Q (q : ℝ × E 5) := d.qInterior q.1 q.2
      ∀ q ∈ Icc (t-1/2) t ×ˢ closure d.conductor5, |Q q| ≤
        K*(lpNorm Q 2 (volume.restrict (moserCylinder d.conductor5 t 1))+a*(volume.real d.conductor5)^((2:ℝ)⁻¹)) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨M,hM,energy⟩ := d.toroidal_power_energy_inequality geo hc reg equation
  obtain ⟨C,hC,step⟩ := moser_steps_of_differential_power ho hb geo.liftedBoundary hc.eta0_pos hM.le
  obtain ⟨K,hK,endpoint⟩ := moser_endpoint_bound C hC
  refine ⟨2*K,by positivity,?_⟩
  intro t ht a ha data Q
  obtain ⟨R⟩ := toroidal_threshold_magnitude ha
  let Z := fun q => R.value (Q q)
  let S := Icc (t-1) t ×ˢ closure d.conductor5
  let μ := volume.restrict (moserCylinder d.conductor5 t 1)
  have pos (q) : 0 < Z q := ha.trans_le (R.floor _)
  have qj (q : ℝ × E 5) (hq : q ∈ S) : ContDiffAt ℝ 1 Q q :=
    reg.joint q.1 (by linarith only [ht,hq.1.1]) q.2 hq.2
  have zj (q) (hq : q ∈ S) : ContDiffAt ℝ 1 Z q :=
    (R.regular.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).contDiffAt.comp q (qj q hq)
  have zc : ContinuousOn Z S := fun q hq => (zj q hq).continuousAt.continuousWithinAt
  have steps := step t Z pos zj (fun p hp s hs =>
    energy (by linarith only [ht,hs.1]) ha hp R (data s (Ioo_subset_Icc_self hs)).1 (data s (Ioo_subset_Icc_self hs)).2)
  have hr (n : ℕ) : moserRadius n ≤ 1 := by
    have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [moserRadius,pow_succ]
    linarith only [h]
  have compactS : IsCompact S := isCompact_Icc.prod hb.isCompact_closure
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict (moserCylinder d.conductor5 t 1) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (moserCylinder_subset t le_rfl)).trans_lt (compactS.measure_lt_top (μ := volume))⟩
  have hQ : MemLp Q 2 μ := moser_slab_memLp hb le_rfl (fun q hq => (qj q hq).continuousAt.continuousWithinAt) _
  have hab : MemLp (fun q => |Q q|) 2 μ := hQ.norm
  have mono := lpNorm_mono_real (f := Z) (hab.add (memLp_const a)) (fun q => by
    rw [Real.norm_eq_abs,abs_of_pos (pos q),Pi.add_apply]
    exact (R.upper _).trans_eq (add_comm ..))
  have tri := lpNorm_add_le hab (g := fun _ => a) (by norm_num)
  rw [lpNorm_fun_abs hQ.aestronglyMeasurable,lpNorm_const' (by norm_num) (by simp),Real.norm_eq_abs,abs_of_pos ha] at tri
  have normBound : lpNorm Z 2 μ ≤ lpNorm Q 2 μ+a*(volume.real d.conductor5)^((2:ℝ)⁻¹) := by
    simpa only [μ,moser_unit_cylinder_volume,ENNReal.toReal_ofNat] using mono.trans tri
  intro q hq
  have bound := endpoint ho t Z zc (fun n => moser_slab_memLp hb (hr n) zc _) steps q hq
  rw [abs_of_pos (pos q)] at bound
  exact (R.controls _).trans ((mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left normBound hK.le)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc ..).symm)

end Cowling
