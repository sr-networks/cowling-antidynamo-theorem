module

public import Cowling.WeakPoloidalTests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! Positive parts are taken in the cylindrical energy norm. Smooth truncations
approach the indicator of the strict positive set even where the limiting scalar is zero. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

/-- Signed meridional energy tests are limits of arbitrary smooth compact tests
in all three cylindrical energy components. -/
def signedPoloidalTests : Set PoloidalJet := closure {u | ∃ φ : ℝ × ℝ → ℝ,
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ meridianHalf ∧ RepresentsPoloidalJet φ u}

/-- This factor is the slope of the smooth approximation to positive part. -/
def positiveSlope (s : ℝ) := Real.smoothTransition s+s*deriv Real.smoothTransition s

/-- These factors approximate the positive-part chain rule for the value and gradients. -/
theorem positiveSlope_properties :
    Continuous positiveSlope ∧ (∃ M : ℝ, 1 ≤ M ∧ ∀ s, |positiveSlope s| ≤ M) ∧
    (∀ s ≤ 0, positiveSlope s = 0) ∧ (∀ s > 1, positiveSlope s = 1) := by
  have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous positiveSlope := Real.smoothTransition.continuous.add
    (continuous_id.mul (hs.continuous_deriv (by norm_num)))
  have hlo (s : ℝ) (h : s ≤ 0) : positiveSlope s = 0 := by
    rcases eq_or_lt_of_le h with rfl | hn
    · simp [positiveSlope]
    have hn' : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 :=
      (gt_mem_nhds hn).mono (fun _ h' => Real.smoothTransition.zero_of_nonpos h'.le)
    simp [positiveSlope,Real.smoothTransition.zero_of_nonpos h,hn'.deriv_eq]
  have hhi (s : ℝ) (h : 1 < s) : positiveSlope s = 1 := by
    have hn' : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 :=
      (lt_mem_nhds h).mono (fun _ h' => Real.smoothTransition.one_of_one_le h'.le)
    simp [positiveSlope,Real.smoothTransition.one_of_one_le h.le,hn'.deriv_eq]
  obtain ⟨m,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one' ℝ)) hc.abs.continuousOn
  refine ⟨hc,⟨max 1 |positiveSlope m|,le_max_left _ _,fun s => ?_⟩,hlo,hhi⟩
  by_cases h : s ≤ 0
  · rw [hlo s h, abs_zero]; exact zero_le_one.trans (le_max_left _ _)
  by_cases h' : 1 < s
  · rw [hhi s h', abs_one]; exact le_max_left _ _
  exact (hm (show s ∈ Icc 0 1 from ⟨(lt_of_not_ge h).le,le_of_not_gt h'⟩)).trans (le_max_right _ _)

def smoothPositive (n : ℕ) (s : ℝ) := s*Real.smoothTransition ((n : ℝ)*s)

theorem smoothPositive_hasDerivAt (n : ℕ) (s : ℝ) :
    HasDerivAt (smoothPositive n) (positiveSlope ((n : ℝ)*s)) s := by
  have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) ((n:ℝ)*s)
  have ht := hd.hasDerivAt.comp s ((hasDerivAt_id' s).const_mul (n : ℝ))
  convert! (hasDerivAt_id' s).fun_mul ht using 1
  dsimp [positiveSlope]
  ring

theorem smoothPositive_nonneg (n : ℕ) (s : ℝ) : 0 ≤ smoothPositive n s := by
  by_cases h : 0 ≤ s
  · exact mul_nonneg h (Real.smoothTransition.nonneg _)
  · simp [smoothPositive,Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge h))]

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiplication by a bounded scalar coefficient gives a well-defined L² field. -/
def multiplyL2 (m : X → ℝ) (v : Lp ℝ 2 μ) (hm : AEStronglyMeasurable m μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, |m x| ≤ M) : Lp ℝ 2 μ :=
  (memLp_bounded_multiplier (Lp.memLp v) hm hM).toLp _

theorem multiplyL2_ae (m : X → ℝ) (v : Lp ℝ 2 μ) (hm : AEStronglyMeasurable m μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, |m x| ≤ M) :
    multiplyL2 m v hm hM =ᵐ[μ] fun x => m x*v x := MemLp.coeFn_toLp _

theorem real_L2_norm_sq (v : Lp ℝ 2 μ) : ‖v‖^2 = ∫ x, (v x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [pow_two]

/-- A uniformly bounded, almost-everywhere convergent sequence of coefficients
preserves strong L² convergence when multiplying a strongly convergent sequence of fields. -/
theorem multiplyL2_tendsto {m : ℕ → X → ℝ} {a : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ n, AEStronglyMeasurable (m n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, |m n x| ≤ M)
    (ha : AEStronglyMeasurable a μ) (hab : ∀ᵐ x ∂μ, |a x| ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => m n x) atTop (𝓝 (a x)))
    {v : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => multiplyL2 (m n) (v n) (hm n) (hb n)) atTop (𝓝 (multiplyL2 a w ha hab)) := by
  let U := fun n => multiplyL2 (m n) (v n) (hm n) (hb n)
  let Z := fun n => multiplyL2 (m n) w (hm n) (hb n)
  let V := multiplyL2 a w ha hab
  have hz (n) : Z n-V =ᵐ[μ] fun x => (m n x-a x)*w x := by
    filter_upwards [Lp.coeFn_sub (Z n) V, multiplyL2_ae (m n) w (hm n) (hb n),
      multiplyL2_ae a w ha hab] with x h₁ h₂ h₃
    change Z n x = _ at h₂
    change V x = _ at h₃
    rw [h₁,Pi.sub_apply,h₂,h₃,sub_mul]
  have he := (memLp_two_iff_integrable_sq (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
  have hsq : Tendsto (fun n => ‖Z n - V‖^2) atTop (𝓝 0) := by
    simp_rw [real_L2_norm_sq]
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => (2*M)^2*(w x)^2)
      (fun n => (Lp.memLp (Z n-V)).aestronglyMeasurable.pow 2) (he.const_mul _) ?_ ?_
    · intro n
      filter_upwards [hz n,hb n,hab] with x hx h₁ h₂
      rw [hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have H : |m n x-a x| ≤ 2*M := (abs_sub _ _).trans (by linarith)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 H
    · filter_upwards [ae_all_iff.2 hz,hlim] with x hx h
      simp_rw [hx]
      simpa using ((h.sub (tendsto_const_nhds (x := a x))).mul (tendsto_const_nhds (x := w x))).pow 2
  have hnorm : Tendsto (fun n => ‖Z n-V‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hdiff (n) : ‖U n-Z n‖ ≤ M*‖v n-w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (U n) (Z n),Lp.coeFn_sub (v n) w,
      multiplyL2_ae (m n) (v n) (hm n) (hb n),multiplyL2_ae (m n) w (hm n) (hb n),hb n]
      with x h₁ h₂ h₃ h₄ h₅
    change U n x = _ at h₃
    change Z n x = _ at h₄
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,←mul_sub,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₅ (abs_nonneg _)
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (norm_sub_le_norm_sub_add_norm_sub (U n) (Z n) V).trans (add_le_add (hdiff n) le_rfl))
  simpa using ((tendsto_const_nhds (x := M)).mul ((tendsto_iff_norm_sub_tendsto_zero).1 hv)).add hnorm

end

/-- The angular component recovers the scalar itself at positive radius. -/
def poloidalValue (u : PoloidalJet) (x : ℝ × ℝ) := Real.sqrt x.1*u 2 x

theorem poloidalValue_measurable (u : PoloidalJet) :
    AEStronglyMeasurable (poloidalValue u) (volume.restrict meridianHalf) :=
  (Real.continuous_sqrt.comp continuous_fst).aestronglyMeasurable.mul (Lp.memLp (u 2)).aestronglyMeasurable

def truncationFactor (n : ℕ) (i : Fin 3) (s : ℝ) :=
  if i=2 then Real.smoothTransition ((n : ℝ)*s) else positiveSlope ((n : ℝ)*s)

theorem truncationFactor_continuous (n : ℕ) (i : Fin 3) : Continuous (truncationFactor n i) := by
  unfold truncationFactor
  split_ifs
  · exact Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)
  · exact positiveSlope_properties.1.comp (continuous_const.mul continuous_id)

def truncationBound := positiveSlope_properties.2.1.choose

theorem truncationFactor_bound (n : ℕ) (i : Fin 3) (s : ℝ) : |truncationFactor n i s| ≤ truncationBound := by
  have h := positiveSlope_properties.2.1.choose_spec
  unfold truncationFactor
  split_ifs
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans h.1
  · exact h.2 _

/-- The regularized gradient and value factors converge to the indicator of strict positivity. -/
theorem truncationFactor_limit (i : Fin 3) (s : ℝ) :
    Tendsto (fun n => truncationFactor n i s) atTop (𝓝 (if 0 < s then (1 : ℝ) else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hs : 0 < s
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/s)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : 1 < (n : ℝ)*s := (div_lt_iff₀ hs).mp (hN.trans_le (by exact_mod_cast hn))
    simp [truncationFactor,hs,Real.smoothTransition.one_of_one_le h.le,positiveSlope_properties.2.2.2 _ h]
  · filter_upwards with n
    have h : (n : ℝ)*s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hs)
    simp [truncationFactor,hs,Real.smoothTransition.zero_of_nonpos h,positiveSlope_properties.2.2.1 _ h]

def regularizedPoloidalJet (n : ℕ) (u : PoloidalJet) : PoloidalJet := fun i =>
  multiplyL2 (fun x => truncationFactor n i (poloidalValue u x)) (u i)
    ((truncationFactor_continuous n i).comp_aestronglyMeasurable (poloidalValue_measurable u))
    (ae_of_all _ (fun _ => truncationFactor_bound n i _))

theorem regularizedPoloidalJet_ae (n : ℕ) (u : PoloidalJet) (i : Fin 3) :
    regularizedPoloidalJet n u i =ᵐ[volume.restrict meridianHalf]
      fun x => truncationFactor n i (poloidalValue u x)*u i x := multiplyL2_ae ..

def positiveIndicator (s : ℝ) : ℝ := if 0 < s then 1 else 0

theorem positiveIndicator_measurable : Measurable positiveIndicator :=
  measurable_const.ite measurableSet_Ioi measurable_const

theorem positiveIndicator_abs (s : ℝ) : |positiveIndicator s| ≤ 1 := by
  unfold positiveIndicator; split_ifs <;> norm_num

/-- This jet represents the positive part. Its gradient is set to zero on the
zero level of the scalar and agrees with the original gradient on its positive set. -/
def positivePoloidalJet (u : PoloidalJet) : PoloidalJet := fun i =>
  multiplyL2 (fun x => positiveIndicator (poloidalValue u x)) (u i)
    (positiveIndicator_measurable.comp_aemeasurable (poloidalValue_measurable u).aemeasurable).aestronglyMeasurable
    (ae_of_all _ (fun _ => positiveIndicator_abs _))

theorem positivePoloidalJet_ae (u : PoloidalJet) (i : Fin 3) :
    positivePoloidalJet u i =ᵐ[volume.restrict meridianHalf]
      fun x => positiveIndicator (poloidalValue u x)*u i x := multiplyL2_ae ..

theorem positivePoloidalJet_value (u : PoloidalJet) :
    poloidalValue (positivePoloidalJet u) =ᵐ[volume.restrict meridianHalf] fun x => max (poloidalValue u x) 0 := by
  filter_upwards [positivePoloidalJet_ae u 2] with x hx
  change Real.sqrt x.1*(positivePoloidalJet u 2 x) = _
  rw [hx, mul_left_comm]
  change positiveIndicator (poloidalValue u x)*poloidalValue u x = _
  by_cases h : 0 < poloidalValue u x
  · simp [positiveIndicator,h,max_eq_left h.le]
  · simp [positiveIndicator,h,max_eq_right (le_of_not_gt h)]

theorem regularizedPoloidalJet_tendsto (u : PoloidalJet) :
    Tendsto (fun n => regularizedPoloidalJet n u) atTop (𝓝 (positivePoloidalJet u)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hM := positiveSlope_properties.2.1.choose_spec.1
  have hab : ∀ᵐ x ∂volume.restrict meridianHalf, |positiveIndicator (poloidalValue u x)| ≤ truncationBound :=
    ae_of_all _ (fun _ => (positiveIndicator_abs _).trans hM)
  apply multiplyL2_tendsto (zero_le_one.trans hM) (fun n =>
    (truncationFactor_continuous n i).comp_aestronglyMeasurable (poloidalValue_measurable u))
    (fun n => ae_of_all _ (fun _ => truncationFactor_bound n i _))
    (positiveIndicator_measurable.comp_aemeasurable (poloidalValue_measurable u).aemeasurable).aestronglyMeasurable hab
    (ae_of_all _ (fun x => truncationFactor_limit i (poloidalValue u x))) tendsto_const_nhds

theorem regularizedPoloidalJet_core {φ : ℝ × ℝ → ℝ} {u : PoloidalJet}
    (hf : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ meridianHalf)
    (hu : RepresentsPoloidalJet φ u) (n : ℕ) :
    regularizedPoloidalJet n u ∈ positivePoloidalTests := by
  let F := fun x => smoothPositive n (φ x)
  have hF : ContDiff ℝ 1 F := by
    unfold F smoothPositive
    exact hf.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul hf))
  have hsub : tsupport F ⊆ tsupport φ := tsupport_comp_subset (g := smoothPositive n) (by simp [smoothPositive]) _
  refine subset_closure ⟨F,hF,hk.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans hs,
    (fun x => smoothPositive_nonneg n (φ x)),?_⟩
  intro i
  filter_upwards [regularizedPoloidalJet_ae n u i,hu 2, hu i,ae_restrict_mem isOpen_meridianHalf.measurableSet]
    with x hx h₂ hi hr
  have hp : 0 < x.1 := hr
  have hre : poloidalValue u x = φ x := by
    change u 2 x = φ x/Real.sqrt x.1 at h₂
    rw [poloidalValue,h₂]; field_simp [Real.sqrt_ne_zero'.mpr hp]
  have hd := (smoothPositive_hasDerivAt n (φ x)).comp_hasFDerivAt x ((hf.differentiable (by norm_num)) x).hasFDerivAt
  have hder (v : ℝ × ℝ) : meridianD v F x = positiveSlope ((n:ℝ)*φ x)*meridianD v φ x := by
    change fderiv ℝ (smoothPositive n ∘ φ) x v = _
    rw [hd.fderiv]
    rfl
  rw [hx,hre,hi]
  fin_cases i
  · change positiveSlope _*(Real.sqrt x.1*meridianD (1,0) φ x) = Real.sqrt x.1*meridianD (1,0) F x
    rw [hder]; ring
  · change positiveSlope _*(Real.sqrt x.1*meridianD (0,1) φ x) = Real.sqrt x.1*meridianD (0,1) F x
    rw [hder]; ring
  · change Real.smoothTransition _*(φ x/Real.sqrt x.1) = φ x*Real.smoothTransition _/Real.sqrt x.1
    ring

/-- The positive part of every signed energy jet is admissible in the global
comparison inequality, with no regularity requirement on its zero level set. -/
theorem positive_part_admissible {u : PoloidalJet} (hu : u ∈ signedPoloidalTests) :
    positivePoloidalJet u ∈ positivePoloidalTests := by
  obtain ⟨v,hcore,hv⟩ := mem_closure_iff_seq_limit.mp hu
  have h₂ := (tendsto_pi_nhds.mp hv) (2 : Fin 3)
  obtain ⟨j,hj,hpt⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  have hvalue : ∀ᵐ x ∂volume.restrict meridianHalf,
      Tendsto (fun l => poloidalValue (v (j l)) x) atTop (𝓝 (poloidalValue u x)) :=
    hpt.mono (fun x hx => (tendsto_const_nhds (x := Real.sqrt x.1)).mul hx)
  have hclosed : IsClosed positivePoloidalTests := isClosed_closure
  apply hclosed.mem_of_tendsto (regularizedPoloidalJet_tendsto u)
  apply Eventually.of_forall
  intro n
  have hreg : Tendsto (fun l => regularizedPoloidalJet n (v (j l))) atTop (𝓝 (regularizedPoloidalJet n u)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply multiplyL2_tendsto (zero_le_one.trans positiveSlope_properties.2.1.choose_spec.1)
    · exact hvalue.mono (fun _ hx => (truncationFactor_continuous n i).continuousAt.tendsto.comp hx)
    · exact ((tendsto_pi_nhds.mp hv) i).comp hj.tendsto_atTop
  apply hclosed.mem_of_tendsto hreg
  apply Eventually.of_forall
  intro l
  obtain ⟨φ,hf,hk,hs,hrep⟩ := hcore (j l)
  exact regularizedPoloidalJet_core hf hk hs hrep n

/-- Testing the signed jet with its positive part yields exactly the energy
of the positive part, including its angular contribution. -/
theorem positive_part_test_energy (u : PoloidalJet) :
    poloidalJetPair u (positivePoloidalJet u) = poloidalJetPair (positivePoloidalJet u) (positivePoloidalJet u) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positivePoloidalJet_ae u i] with x hx
  rw [hx,Real.inner_apply,Real.inner_apply]
  unfold positiveIndicator
  split_ifs <;> ring

end Cowling.Weak
