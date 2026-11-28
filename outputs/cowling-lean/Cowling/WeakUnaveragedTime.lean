module

public import Cowling.WeakConductorEvolution
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-! A dense family of scalar Faraday observations determines a Bochner time
derivative in a Hilbert space whenever their physical source has an L² envelope. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace Cowling.Weak

variable {Y H : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]

/-- Measurability of scalar products on a dense family suffices for strong
measurability. Finite nearest-point approximations compare squared distances,
whose common term cancels even before measurability of the norm is known. -/
theorem stronglyMeasurable_of_dense_inner {f : Y → H} {S : Set H} (hS : Dense S)
    (hf : ∀ q ∈ S, AEStronglyMeasurable (fun t => inner ℝ q (f t)) μ) : AEStronglyMeasurable f μ := by
  classical
  have : Nonempty S := hS.nonempty.to_subtype
  let e := fun n => (denseSeq S n).val
  have hed : DenseRange e := hS.denseRange_val.comp (denseRange_denseSeq S) continuous_subtype_val
  let d := fun n t => ‖e n‖^2-2*inner ℝ (e n) (f t)
  have hd (n) : AEStronglyMeasurable (d n) μ := aestronglyMeasurable_const.sub
    ((hf (e n) (denseSeq S n).property).const_mul 2)
  let u : ℕ → Y → H × ℝ := Nat.rec (fun t => (e 0,d 0 t))
    (fun n v t => if d (n+1) t < (v t).2 then (e (n+1),d (n+1) t) else v t)
  have hu (n) : AEStronglyMeasurable (u n) μ := by
    induction n with
    | zero => exact aestronglyMeasurable_const.prodMk (hd 0)
    | succ n ih =>
      exact AEStronglyMeasurable.piecewise (s := {t | d (n+1) t < (u n t).2})
        (nullMeasurableSet_lt (hd _).aemeasurable ih.snd.aemeasurable)
        ((aestronglyMeasurable_const (b := e (n+1))).prodMk (hd (n+1))).restrict ih.restrict
  have hscore (n t) : (u n t).2 = ‖(u n t).1‖^2-2*inner ℝ (u n t).1 (f t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (if _ then _ else u n t).2 = ‖(if _ then _ else u n t).1‖^2-_
      by_cases h : d (n+1) t < (u n t).2
      · simp [u,h,d]
      · simpa [u,h] using ih
  have hmin (n k : ℕ) (t : Y) (h : k ≤ n) : (u n t).2 ≤ d k t := by
    induction n with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
    | succ n ih =>
      have hs : (u (n+1) t).2 = min (d (n+1) t) (u n t).2 := by
        by_cases h : d (n+1) t < (u n t).2
        · simp [u,h,min_eq_left h.le]
        · simp [u,h,min_eq_right (le_of_not_gt h)]
      rw [hs]
      rcases Nat.eq_or_lt_of_le h with rfl | hk
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih (Nat.le_of_lt_succ hk))
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu n).fst)
  apply ae_of_all
  intro t
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := hed.exists_dist_lt (f t) hε
  refine ⟨k,fun n hn => lt_of_le_of_lt ?_ hk⟩
  rw [dist_comm (f t),dist_eq_norm,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real]
  have hm := hmin n k t hn
  rw [hscore] at hm
  dsimp only [d] at hm
  linarith

/-- A Hilbert-valued Bochner primitive has absolutely continuous increments,
controlled on each subinterval by the scalar primitive of the norm. -/
theorem bochner_primitive_ac {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {e : ℝ → V} {s t : ℝ} (h : IntervalIntegrable e volume s t) :
    AbsolutelyContinuousOnInterval (fun a => ∫ r in s..a, e r) s t := by
  let g := fun a => ∫ r in s..a, ‖e r‖
  have hg : AbsolutelyContinuousOnInterval g s t := h.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd (a b : ℝ) (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) :
      dist (∫ r in s..a, e r) (∫ r in s..b, e r) ≤ dist (g a) (g b) := by
    have hi (z) (hz : z ∈ uIcc s t) : IntervalIntegrable e volume s z :=
      h.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hz))
    rw [dist_eq_norm,Real.dist_eq]
    dsimp only [g]
    rw [intervalIntegral.integral_interval_sub_left (hi a ha) (hi b hb),
      intervalIntegral.integral_interval_sub_left (hi a ha).norm (hi b hb).norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ,hδ,hg'⟩ := hg ε hε
  refine ⟨δ,hδ,fun E hE hlen => lt_of_le_of_lt (Finset.sum_le_sum (fun i hi =>
    hd _ _ (hE.1 i hi).1 (hE.1 i hi).2)) (hg' E hE hlen)⟩

/-- The original trajectory is the Bochner primitive of its physical source.
Testing only on a dense family suffices. No time derivative is assumed for the trajectory. -/
theorem dense_observations_time_derivative [CompleteSpace H] {s t : ℝ} (hst : s ≤ t)
    (u e : ℝ → H) {S : Set H} (hS : Dense S) {m : ℝ → ℝ}
    (hm : MemLp m 2 (volume.restrict (Ioc s t)))
    (hb : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖e r‖ ≤ m r)
    (h : ∀ q ∈ S, IntegrableOn (fun r => inner ℝ q (e r)) (Ioc s t) ∧
      ∀ z ∈ Icc s t, inner ℝ q (u z-u s) = ∫ r in Ioc s z, inner ℝ q (e r)) :
    MemLp e 2 (volume.restrict (Ioc s t)) ∧
    (∀ z ∈ Icc s t, u z = u s+∫ r in s..z, e r) ∧
    AbsolutelyContinuousOnInterval u s t ∧ ∀ᵐ r ∂volume.restrict (Ioc s t), HasDerivAt u (e r) r := by
  have he : MemLp e 2 (volume.restrict (Ioc s t)) := hm.mono' (stronglyMeasurable_of_dense_inner hS
    (fun q hq => (h q hq).1.aestronglyMeasurable)) hb
  have hi : IntegrableOn e (Ioc s t) := he.integrable (by norm_num)
  have hint : IntervalIntegrable e volume s t := intervalIntegrable_iff.mpr (uIoc_of_le hst ▸ hi)
  have hu (z) (hz : z ∈ Icc s t) : u z = u s+∫ r in s..z, e r := by
    apply (sub_eq_iff_eq_add').mp
    apply ext_inner_left ℝ
    intro q
    let P := {v : H | inner ℝ v (u z-u s) = inner ℝ v (∫ r in s..z, e r)}
    have hP : IsClosed P := isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal (t := P) ?_ hP (hS q)
    intro v hv
    change inner ℝ v (u z-u s) = inner ℝ v (∫ r in s..z, e r)
    rw [intervalIntegral.integral_of_le hz.1]
    exact ((h v hv).2 z hz).trans ((innerSL ℝ v).integral_comp_comm (hi.mono_set (Ioc_subset_Ioc_right hz.2)))
  let v := fun z => u s+∫ r in s..z, e r
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => u s) s t :=
    (LipschitzWith.const (u s)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval v s t := hc.add (bochner_primitive_ac hint)
  refine ⟨he,hu,hv.congr (fun z hz => (hu z (uIcc_of_le hst ▸ hz)).symm),?_⟩
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hint.ae_hasDerivAt_integral] with r hr hd
  have hloc := (hd (uIcc_of_le hst ▸ Ioo_subset_Icc_self hr) s left_mem_uIcc).const_add (u s)
  apply hloc.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz using hu z (Ioo_subset_Icc_self hz)

/-- The moving positive part of an absolutely continuous conductor potential pairs with its
unaveraged time derivative. The equality includes both endpoints of the time interval. -/
theorem unaveraged_positive_energy {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u e : ℝ → Lp ℝ 2 ν} {s t : ℝ} (hst : s ≤ t)
    (hu : AbsolutelyContinuousOnInterval u s t)
    (hd : ∀ᵐ r ∂volume.restrict (Ioc s t), HasDerivAt u (e r) r)
    (H : Lp ℝ 2 ν) {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) :
    let z := fun r => u r-a r • H
    AbsolutelyContinuousOnInterval (fun r => positiveEnergy (z r)) s t ∧
    positiveEnergy (z t)-positiveEnergy (z s) =
      ∫ r in Ioc s t, inner ℝ (Lp.posPart (z r)) (e r-deriv a r • H) := by
  let z := fun r => u r-a r • H
  have hz : AbsolutelyContinuousOnInterval z s t := hu.sub
    (ContDiffOn.absolutelyContinuousOnInterval ((ha.smul (contDiff_const (c := H))).contDiffOn))
  have hp : AbsolutelyContinuousOnInterval (fun r => Lp.posPart (z r)) s t :=
    (Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)).comp_absolutelyContinuousOnInterval hz
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hp
  have hE : AbsolutelyContinuousOnInterval (fun r => positiveEnergy (z r)) s t := by
    have hhalf : AbsolutelyContinuousOnInterval (fun _ : ℝ => (2:ℝ)⁻¹) s t :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    apply ((hn.mul hn).mul hhalf).congr
    intro r _
    change (‖Lp.posPart (z r)‖*‖Lp.posPart (z r)‖)*(2:ℝ)⁻¹ = ‖Lp.posPart (z r)‖^2/2
    ring
  refine ⟨hE,?_⟩
  change (fun r => positiveEnergy (z r)) t-(fun r => positiveEnergy (z r)) s = _
  rw [←hE.integral_deriv_eq_sub,intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [hd] with r he
  exact ((positiveEnergy_hasFDerivAt _).comp_hasDerivAt r
    (he.sub (((ha.differentiable (by norm_num)) r).hasDerivAt.smul_const H))).deriv

end Cowling.Weak
