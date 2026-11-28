module

public import Cowling.WeakEvolutionTraceEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A variational trajectory with a square-integrable dual derivative has a continuous
magnetic representative, including both endpoints. Its initial value is the prescribed
field whenever that field belongs to the magnetic closure of the form domain. -/
theorem evolution_continuous_trace (j : V →L[ℝ] H) (hj : Function.Injective j)
    {s T : ℝ} (hT : s ≤ T) (u f : Lp V 2 (volume.restrict (Ioc s T)))
    (p : ℝ → V) (hp : AbsolutelyContinuousOnInterval p s T)
    (hd : ∀ᵐ r ∂volume.restrict (Ioc s T), HasDerivAt p (f r) r)
    (hu : ∀ᵐ r ∂volume.restrict (Ioc s T), p r = j.adjoint (j (u r)))
    {b : H} (hb : b ∈ closure (range j)) (h₀ : p s = j.adjoint b) :
    ∃ B : ℝ → H, ContinuousOn B (Icc s T) ∧ B s = b ∧ B =ᵐ[volume.restrict (Ioc s T)] fun r => j (u r) := by
  classical
  obtain ⟨R,hcom,hn,hconv,hinit⟩ := evolution_regularizers j hj
  let μ := volume.restrict (Ioc s T)
  let D := j.adjoint.comp j
  let S := fun n => D.comp (R n)
  let X := fun n => (S n).compLpL 2 μ u
  let F := fun n => (S n).compLpL 2 μ f
  let W := fun n t => j (R n (p t))
  have hx : Tendsto X atTop (𝓝 u) := contraction_time_limit S hn hconv u
  have hf : Tendsto F atTop (𝓝 f) := contraction_time_limit S hn hconv f
  have hstart : Tendsto (fun n => W n s) atTop (𝓝 b) := by simpa only [W,h₀] using hinit b hb
  have hbound (n m : ℕ) (t : ℝ) (ht : t ∈ Icc s T) :
      dist (W n t) (W m t)^2 ≤ dist (W n s) (W m s)^2+dist (F n) (F m)^2+dist (X n) (X m)^2 := by
    let Q := R n-R m
    have hQ (x : V) : Q (j.adjoint (j x)) = j.adjoint (j (Q x)) := by
      change R n (D x)-R m (D x) = D (R n x-R m x)
      rw [hcom n x,hcom m x,map_sub]
    have hrep (v : Lp V 2 μ) : (D.comp Q).compLpL 2 μ v = (S n).compLpL 2 μ v-(S m).compLpL 2 μ v := by
      apply Lp.ext
      filter_upwards [(D.comp Q).coeFn_compLpL v,Lp.coeFn_sub ((S n).compLpL 2 μ v) ((S m).compLpL 2 μ v),
        (S n).coeFn_compLpL v,(S m).coeFn_compLpL v] with r hl hr h₁ h₂
      exact hl.trans ((D.map_sub (R n (v r)) (R m (v r))).trans ((congrArg₂ (fun y z : V => y-z) h₁.symm h₂.symm).trans hr.symm))
    have hh := regularized_trace_energy j hT u f p hp hd hu Q hQ ht
    change ‖j (Q (p t))‖^2 ≤ ‖j (Q (p s))‖^2+‖(D.comp Q).compLpL 2 μ f‖^2+‖(D.comp Q).compLpL 2 μ u‖^2 at hh
    simpa only [hrep,Q,sub_apply,map_sub,dist_eq_norm,W,X,F] using hh
  have hC : UniformCauchySeqOn W atTop (Icc s T) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    have hε : 0 < ε/3 := by positivity
    obtain ⟨N₁,h₁⟩ := Metric.cauchySeq_iff.mp hstart.cauchySeq (ε/3) hε
    obtain ⟨N₂,h₂⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (ε/3) hε
    obtain ⟨N₃,h₃⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε/3) hε
    refine ⟨max N₁ (max N₂ N₃),?_⟩
    intro m hm n hn' t ht
    have hsmall {x : ℝ} (hnn : 0 ≤ x) (hz : x < ε/3) : x^2 ≤ (ε/3)^2 := (sq_le_sq₀ hnn hε.le).mpr hz.le
    have h₁' := hsmall dist_nonneg (h₁ m ((le_max_left ..).trans hm) n ((le_max_left ..).trans hn'))
    have h₂' := hsmall dist_nonneg (h₂ m (((le_max_left ..).trans (le_max_right ..)).trans hm) n (((le_max_left ..).trans (le_max_right ..)).trans hn'))
    have h₃' := hsmall dist_nonneg (h₃ m (((le_max_right ..).trans (le_max_right ..)).trans hm) n (((le_max_right ..).trans (le_max_right ..)).trans hn'))
    apply (sq_lt_sq₀ dist_nonneg he.le).mp
    nlinarith only [hbound m n t ht,h₁',h₂',h₃',sq_pos_of_pos he]
  have hpnt (t) (ht : t ∈ Icc s T) : ∃ x, Tendsto (fun n => W n t) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hC ε he
    exact ⟨N,fun m hm n hn => hN m hm n hn t ht⟩
  let B := fun t => if h : t ∈ Icc s T then (hpnt t h).choose else 0
  have hB (t) (ht : t ∈ Icc s T) : Tendsto (fun n => W n t) atTop (𝓝 (B t)) := by
    simpa only [B,dite_eq_left ht] using (hpnt t ht).choose_spec
  have hc : ContinuousOn p (Icc s T) := uIcc_of_le hT ▸ hp.continuousOn
  refine ⟨B,(hC.tendstoUniformlyOn_of_tendsto hB).continuousOn ?_,tendsto_nhds_unique (hB s ⟨le_rfl,hT⟩) hstart,?_⟩
  · exact (Eventually.of_forall (fun n => (j.comp (R n)).continuous.comp_continuousOn hc)).frequently
  · filter_upwards [hu,ae_restrict_mem measurableSet_Ioc] with t h ht
    apply tendsto_nhds_unique (hB t (Ioc_subset_Icc_self ht))
    apply ((j.continuous.tendsto (u t)).comp (hconv (u t))).congr
    intro n
    change j (D (R n (u t))) = j (R n (p t))
    rw [h]
    exact congrArg j (hcom n (u t)).symm

end Cowling.Weak
