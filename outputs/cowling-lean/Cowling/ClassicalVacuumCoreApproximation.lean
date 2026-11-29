module

public import Cowling.ClassicalVacuumCoreLimit
public import Cowling.ClassicalVacuumCoreSmoothing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling

/-- Convergence in the global five-dimensional Sobolev exponent implies
square-norm convergence on every bounded measurable set. -/
theorem vacuum_potential_local_L2 {u : ℕ → VacuumPotential} {v : VacuumPotential} (h : Tendsto u atTop (𝓝 v))
    {T : Set (E 5)} (hb : Bornology.IsBounded T) :
    Tendsto (fun n => eLpNorm (fun x => u n x-v x) 2 (volume.restrict T)) atTop (𝓝 0) := by
  let p := VacuumPotentialExponent
  have p2 : 2 ≤ p := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  let m := (volume T)^(1/(2:ℝ≥0∞).toReal-1/p.toReal)
  have em : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num [p,VacuumPotentialExponent]) hb.measure_lt_top.ne
  have H := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp h
  have lim := ENNReal.Tendsto.mul_const H (Or.inr em)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞))) (by simpa only [zero_mul] using lim) (fun _ => bot_le)
  intro n
  let z := (u n : E 5 → ℝ)-(v : E 5 → ℝ)
  have zme : AEStronglyMeasurable z (volume.restrict T) := ((Lp.stronglyMeasurable (u n)).sub (Lp.stronglyMeasurable v)).aestronglyMeasurable
  have est := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := p) p2 zme
  rw [Measure.restrict_apply_univ] at est
  exact est.trans (mul_le_mul_left (eLpNorm_mono_measure z Measure.restrict_le_self) m)

/-- A weak exterior extension can be approximated by globally smooth
profiles that are exactly harmonic in the whole physical vacuum. Their
gradients converge in global energy, and their values converge locally
in the square norm. Their own boundary values are allowed to vary. -/
theorem VacuumCoreExhaustion.Extension.smooth_approximation {G : Set (E 5)} {X : VacuumCoreExhaustion G}
    {f v L} (h : X.Extension f v L) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {T : Set (E 5)} (hT : MeasurableSet T) (hbT : Bornology.IsBounded T) :
    ∃ b : ℕ → E 5 → ℝ, (∀ n, ContDiff ℝ ∞ (b n) ∧ VacuumHarmonicExtension (closure G)ᶜ (b n) (b n)) ∧
      Tendsto (fun n => eLpNorm (fun x => b n x-v x) 2 (volume.restrict T)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => gradient (b n) x-L x) 2 volume) atTop (𝓝 0) := by
  obtain ⟨u,J,ext,hu,hJ⟩ := h.convergence
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have pos (n) : 0 < ε n := by dsimp [ε]; positivity
  choose b smooth profile value grad using fun n => vacuum_smoothing_from_inner_core ho hb (X.compact n) (X.inside n) hT hbT (ext n) (pos n)
  refine ⟨b,fun n => ⟨smooth n,profile n⟩,?_⟩
  have limε : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [ε,Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have close {F : Type} [NormedAddCommGroup F] (μ : Measure (E 5)) {a b : ℕ → E 5 → F} {c : E 5 → F}
      (lim : Tendsto (fun n => eLpNorm (fun x => a n x-c x) 2 μ) atTop (𝓝 0))
      (est : ∀ n, eLpNorm (fun x => b n x-a n x) 2 μ ≤ ENNReal.ofReal (ε n)) :
      Tendsto (fun n => eLpNorm (fun x => b n x-c x) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞))) (by simpa only [add_zero] using limε.add lim) (fun _ => bot_le)
    intro n
    have tri := eLpNorm_add_le (μ := μ) (f := fun x => b n x-a n x) (g := fun x => a n x-c x) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rw [show (fun x => b n x-a n x)+(fun x => a n x-c x) = (fun x => b n x-c x) from funext (fun x => sub_add_sub_cancel ..)] at tri
    exact tri.trans (add_le_add (est n) le_rfl)
  exact ⟨close _ (vacuum_potential_local_L2 hu hbT) value,close _ ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' J L).mp hJ) grad⟩

end Cowling
