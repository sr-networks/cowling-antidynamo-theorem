module

public import Cowling.ClassicalLiftedVolume
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Cowling

/-- The five-dimensional parabolic Sobolev step multiplies each exponent by seven fifths. -/
def moserExponent (n : ℕ) : ℝ := 2*(7/5:ℝ)^n

/-- The time windows shrink from length one to length one half. -/
def moserRadius (n : ℕ) : ℝ := 1/2+(1/2:ℝ)^(n+1)

theorem moserExponent_pos (n : ℕ) : 0 < moserExponent n := by unfold moserExponent; positivity

theorem moserExponent_inv (n : ℕ) : (moserExponent n)⁻¹ = (1/2:ℝ)*(5/7:ℝ)^n := by
  simp [moserExponent,←inv_pow]
  ring

theorem moserRadius_gap (n : ℕ) : (moserRadius n-moserRadius (n+1))⁻¹ = (2:ℝ)^(n+2) := by
  have h : moserRadius n-moserRadius (n+1) = (1/2:ℝ)^(n+2) := by
    simp only [moserRadius,pow_succ]
    ring
  rw [h,←inv_pow]
  norm_num

/-- The infinite sequence of Moser factors has one finite upper bound, uniform
in the starting time and in the nonnegative norm sequence being estimated. -/
theorem moser_sequence_bound (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ → ℝ, (∀ n, 0 ≤ Y n) →
      (∀ n, Y (n+1) ≤ (C*((moserExponent n)^8+(moserRadius n-moserRadius (n+1))⁻¹))^
        ((moserExponent n)⁻¹)*Y n) → ∀ n, Y n ≤ K*Y 0 := by
  let A := 260*C
  let a := fun n : ℕ => (A+(n:ℝ)*256)*(moserExponent n)⁻¹
  have ha n : 0 ≤ a n := by
    dsimp only [a,A]
    exact mul_nonneg (by positivity) (inv_nonneg.mpr (moserExponent_pos n).le)
  have hs₀ := summable_geometric_of_lt_one (by norm_num : 0 ≤ (5/7:ℝ)) (by norm_num : (5/7:ℝ)<1)
  have hs₁ := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (5/7:ℝ)) (by norm_num)
  have hsum : Summable a := ((hs₀.mul_left (A/2)).add (hs₁.mul_left 128)).congr (fun n => by
    simp only [pow_one,a,moserExponent_inv]
    ring)
  have hstep n : (C*((moserExponent n)^8+(moserRadius n-moserRadius (n+1))⁻¹))^((moserExponent n)⁻¹) ≤ Real.exp (a n) := by
    rw [moserRadius_gap]
    have hp : (moserExponent n)^8 ≤ (256:ℝ)*256^n := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (7/5:ℝ)) (by norm_num : (7/5:ℝ) ≤ 2) n
      calc _ ≤ ((2:ℝ)*2^n)^8 := pow_le_pow_left₀ (moserExponent_pos n).le (mul_le_mul_of_nonneg_left h (by norm_num)) 8
           _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_comm n 8,pow_mul]; norm_num
    have hg : (2:ℝ)^(n+2) ≤ 4*256^n := by
      rw [pow_add]
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) (by norm_num : (2:ℝ) ≤ 256) n
      linarith only [h]
    have h₁ : C*((moserExponent n)^8+(2:ℝ)^(n+2)) ≤ A*256^n := by
      dsimp only [A]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hp hg) hC.le]
    have hA : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
    have hE : (256:ℝ) ≤ Real.exp 256 := by linarith only [Real.add_one_le_exp 256]
    have h₂ : A*256^n ≤ Real.exp (A+(n:ℝ)*256) := by
      rw [Real.exp_add,Real.exp_nat_mul]
      exact mul_le_mul hA (pow_le_pow_left₀ (by norm_num) hE n) (by positivity) (Real.exp_pos _).le
    dsimp only [a]
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) (h₁.trans h₂) (inv_nonneg.mpr (moserExponent_pos n).le)
  refine ⟨Real.exp (∑' n, a n),Real.exp_pos _,?_⟩
  intro Y hY hy
  have hfinite n : Y n ≤ Real.exp (∑ k ∈ Finset.range n, a k)*Y 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ Real.exp (a n)*Y n := (hy n).trans (mul_le_mul_of_nonneg_right (hstep n) (hY n))
           _ ≤ Real.exp (a n)*(Real.exp (∑ k ∈ Finset.range n, a k)*Y 0) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
           _ = _ := by rw [Finset.sum_range_succ,Real.exp_add]; ring
  intro n
  exact (hfinite n).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsum.sum_le_tsum _ (fun k _ => ha k))) (hY 0))


/-- Bounds for the increasing finite exponents on domains containing an open
cylinder imply the same pointwise bound there. The lower estimate on a ball
of positive volume records why pointwise time and space continuity suffices. -/
theorem pointwise_of_moser_norms {S : Set (ℝ × E 5)} (hS : IsOpen S) {D : ℕ → Set (ℝ × E 5)}
    (hD : ∀ n, S ⊆ D n) {z : ℝ × E 5 → ℝ} (hc : ContinuousOn z S)
    (hm : ∀ n, MemLp z (ENNReal.ofReal (moserExponent n)) (volume.restrict (D n)))
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ n, lpNorm z (ENNReal.ofReal (moserExponent n)) (volume.restrict (D n)) ≤ A) :
    ∀ x ∈ S, |z x| ≤ A := by
  intro x hx
  by_contra! h
  obtain ⟨b,hAb,hbx⟩ := exists_between h
  have hb₀ := hA.trans_lt hAb
  have hn : {y | b < |z y|} ∈ 𝓝 x := ((hc x hx).continuousAt (hS.mem_nhds hx)).abs (Ioi_mem_nhds hbx)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hS.mem_nhds hx) hn)
  let U := Metric.ball x r
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hμ₀ : 0 < (volume : Measure (ℝ × E 5)).real U := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hr⟩).ne' measure_ball_lt_top.ne
  have hlow n : b*volume.real U^((moserExponent n)⁻¹) ≤ A := by
    let μ := volume.restrict (D n)
    let p := ENNReal.ofReal (moserExponent n)
    have hcmp : ∀ᵐ y ∂μ, ‖U.indicator (fun _ => b) y‖ ≤ ‖z y‖ := by
      filter_upwards with y
      by_cases hy : y ∈ U
      · simp only [indicator_of_mem hy,Real.norm_eq_abs,abs_of_nonneg hb₀.le]
        exact (hball hy).2.le
      · simp [hy]
    have he := eLpNorm_mono_ae (p := p) (aestronglyMeasurable_const.indicator hU) hcmp
    have h := ENNReal.toReal_mono (hm n).eLpNorm_ne_top he
    have hμ : μ U = volume U := (Measure.restrict_apply hU).trans (congrArg volume
      (inter_eq_left.mpr (fun y hy => hD n (hball hy).1)))
    have hp₀ : p ≠ 0 := (ENNReal.ofReal_pos.mpr (moserExponent_pos n)).ne'
    rw [eLpNorm_indicator_const₀ hU.nullMeasurableSet hp₀ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
      hμ,←ENNReal.toReal_rpow,toReal_enorm,Real.norm_eq_abs,abs_of_nonneg hb₀.le] at h
    simpa only [p,one_div,ENNReal.toReal_ofReal (moserExponent_pos n).le,measureReal_def] using h.trans (hb n)
  have hsmall : Tendsto (fun n => (moserExponent n)⁻¹) atTop (𝓝 0) := by
    simp only [moserExponent_inv]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (5/7:ℝ))
      (by norm_num : (5/7:ℝ)<1)).const_mul (1/2:ℝ)
  have hlim : Tendsto (fun n => b*volume.real U^((moserExponent n)⁻¹)) atTop (𝓝 b) := by
    simpa only [Function.comp_def,Real.rpow_zero,mul_one] using
      ((Real.continuousAt_const_rpow (b := (0:ℝ)) hμ₀.ne').tendsto.comp hsmall).const_mul b
  exact hAb.not_ge (le_of_tendsto' hlim hlow)

/-- These cylinders use ordinary physical time and five-dimensional spatial volume. -/
def moserCylinder (G : Set (E 5)) (t r : ℝ) : Set (ℝ × E 5) := Ioo (t-r) t ×ˢ G

/-- The polynomial one-step estimates give a pointwise bound on the last
half of a unit cylinder and on its entire closure, including the walls
and final time. The constant is independent of the position of the cylinder. -/
theorem moser_endpoint_bound (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G : Set (E 5)}, IsOpen G → ∀ (t : ℝ) (z : ℝ × E 5 → ℝ),
      ContinuousOn z (Icc (t-1) t ×ˢ closure G) →
      (∀ n, MemLp z (ENNReal.ofReal (moserExponent n)) (volume.restrict (moserCylinder G t (moserRadius n)))) →
      (let Y := fun n => lpNorm z (ENNReal.ofReal (moserExponent n)) (volume.restrict (moserCylinder G t (moserRadius n)))
       ∀ n, Y (n+1) ≤ (C*((moserExponent n)^8+(moserRadius n-moserRadius (n+1))⁻¹))^((moserExponent n)⁻¹)*Y n) →
      ∀ q ∈ Icc (t-1/2) t ×ˢ closure G, |z q| ≤ K*lpNorm z 2 (volume.restrict (moserCylinder G t 1)) := by
  obtain ⟨K,hK,hseq⟩ := moser_sequence_bound C hC
  refine ⟨K,hK,?_⟩
  intro G hG t z hc hm hest
  let D := fun n => moserCylinder G t (moserRadius n)
  let S := moserCylinder G t (1/2)
  let Y := fun n => lpNorm z (ENNReal.ofReal (moserExponent n)) (volume.restrict (D n))
  have hsub : ∀ n, S ⊆ D n := by
    intro n q hq
    have hr : (1/2:ℝ) ≤ moserRadius n := le_add_of_nonneg_right (by positivity)
    exact ⟨⟨lt_of_le_of_lt (sub_le_sub_left hr t) hq.1.1,hq.1.2⟩,hq.2⟩
  have hcl : closure S = Icc (t-1/2) t ×ˢ closure G := by
    rw [show S = Ioo (t-1/2) t ×ˢ G from rfl,closure_prod_eq,closure_Ioo (by linarith : t-1/2 ≠ t)]
  have hsmall : closure S ⊆ Icc (t-1) t ×ˢ closure G := by
    rw [hcl]
    intro q hq
    exact ⟨⟨by linarith only [hq.1.1],hq.1.2⟩,hq.2⟩
  have hopen : IsOpen S := isOpen_Ioo.prod hG
  have hh := pointwise_of_moser_norms hopen hsub (hc.mono (subset_closure.trans hsmall)) hm
    (A := K*Y 0) (mul_nonneg hK.le lpNorm_nonneg) (hseq Y (fun _ => lpNorm_nonneg) hest)
  have he := le_on_closure hh (hc.mono hsmall).abs continuousOn_const
  intro q hq
  have hq' := he (hcl ▸ hq)
  norm_num [Y,D,moserExponent,moserRadius] at hq'
  exact hq'


theorem moserCylinder_subset {G : Set (E 5)} (t : ℝ) {r : ℝ} (hr : r ≤ 1) :
    moserCylinder G t r ⊆ Icc (t-1) t ×ˢ closure G := by
  intro q hq
  exact ⟨⟨(sub_le_sub_left hr t).trans hq.1.1.le,hq.1.2.le⟩,subset_closure hq.2⟩

theorem moser_slab_memLp {G : Set (E 5)} (hG : Bornology.IsBounded G) {t r : ℝ} (hr : r ≤ 1)
    {z : ℝ × E 5 → ℝ} (hc : ContinuousOn z (Icc (t-1) t ×ˢ closure G)) (p : ℝ≥0∞) :
    MemLp z p (volume.restrict (moserCylinder G t r)) := by
  let S := Icc (t-1) t ×ˢ closure G
  have hS : IsCompact S := isCompact_Icc.prod hG.isCompact_closure
  let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top (μ := volume)⟩
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  have hm : MemLp z p (volume.restrict S) := MemLp.of_bound (hc.aestronglyMeasurable hS.measurableSet) M
    (ae_restrict_of_forall_mem hS.measurableSet hM)
  exact hm.mono_measure (Measure.restrict_mono (moserCylinder_subset t hr) (le_refl volume))

/-- The regularized magnitude is smooth in the scalar variable when epsilon is positive. -/
def moserMagnitude (ε z : ℝ) := Real.sqrt (z^2+ε^2)

theorem moserMagnitude_bounds (z : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |z| ≤ moserMagnitude ε z ∧ moserMagnitude ε z ≤ |z|+ε := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ z^2+ε^2)
  have hn := Real.sqrt_nonneg (z^2+ε^2)
  dsimp only [moserMagnitude]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hn).mp
    nlinarith only [sq_abs z,h,sq_nonneg ε]
  · apply (sq_le_sq₀ hn (add_nonneg (abs_nonneg z) hε)).mp
    nlinarith only [sq_abs z,h,mul_nonneg (abs_nonneg z) hε]

/-- This is the finite-exponent inequality on consecutive nested cylinders in
the manuscript. The scalar function is evaluated at every point of the cylinder. -/
def MoserStepOn (G : Set (E 5)) (t C : ℝ) (z : ℝ × E 5 → ℝ) : Prop :=
  let Y := fun n => lpNorm z (ENNReal.ofReal (moserExponent n)) (volume.restrict (moserCylinder G t (moserRadius n)))
  ∀ n, Y (n+1) ≤ (C*((moserExponent n)^8+(moserRadius n-moserRadius (n+1))⁻¹))^((moserExponent n)⁻¹)*Y n

/-- The time cutoff, exponent iteration and removal of the regularization cost
one constant independent of the cylinder. Only the original squared magnitude
is needed on the initial unit window. -/
theorem moser_smoothing_of_regularized_steps (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G : Set (E 5)}, IsOpen G → Bornology.IsBounded G →
      ∀ (t : ℝ) (z : ℝ × E 5 → ℝ), ContinuousOn z (Icc (t-1) t ×ˢ closure G) →
      (∀ ε > (0:ℝ), MoserStepOn G t C (fun q => moserMagnitude ε (z q))) →
      ∀ q ∈ Icc (t-1/2) t ×ˢ closure G, |z q| ≤ K*lpNorm z 2 (volume.restrict (moserCylinder G t 1)) := by
  obtain ⟨K,hK,hbound⟩ := moser_endpoint_bound C hC
  refine ⟨K,hK,?_⟩
  intro G hG hb t z hc hstep q hq
  let μ := volume.restrict (moserCylinder G t 1)
  let Y := lpNorm z 2 μ
  let W := μ.real univ ^ ((2:ℝ)⁻¹)
  have hcap := (isCompact_Icc (a := t-1) (b := t)).prod hb.isCompact_closure
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict (moserCylinder G t 1) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (moserCylinder_subset t le_rfl)).trans_lt (hcap.measure_lt_top (μ := volume))⟩
  have hY : MemLp z 2 μ := moser_slab_memLp hb le_rfl hc _
  have he (ε : ℝ) (hε : 0 < ε) : |z q| ≤ K*(Y+ε*W) := by
    let Z := fun x => moserMagnitude ε (z x)
    have hZ : ContinuousOn Z (Icc (t-1) t ×ˢ closure G) := Real.continuous_sqrt.comp_continuousOn ((hc.pow 2).add continuousOn_const)
    have hr (n : ℕ) : moserRadius n ≤ 1 := by
      have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [moserRadius,pow_succ]
      linarith only [h]
    have hpt := hbound hG t Z hZ (fun n => moser_slab_memLp hb (hr n) hZ _) (hstep ε hε) q hq
    have hab : MemLp (fun x => |z x|) 2 μ := hY.norm
    have hm := lpNorm_mono_real (f := Z) (hab.add (memLp_const ε)) (fun x => by
      simpa only [Z,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),moserMagnitude,Pi.add_apply] using
        (moserMagnitude_bounds (z x) hε.le).2)
    have htri := lpNorm_add_le hab (g := fun _ => ε) (by norm_num)
    rw [lpNorm_fun_abs hY.aestronglyMeasurable,lpNorm_const' (by norm_num) (by simp),Real.norm_eq_abs,abs_of_pos hε] at htri
    have hl : lpNorm Z 2 μ ≤ Y+ε*W := by simpa only [Y,W,ENNReal.toReal_ofNat] using hm.trans htri
    exact (moserMagnitude_bounds (z q) hε.le).1.trans
      ((le_abs_self (Z q)).trans (hpt.trans (mul_le_mul_of_nonneg_left hl hK.le)))
  have hlim : Tendsto (fun ε => K*(Y+ε*W)) (𝓝[>] (0:ℝ)) (𝓝 (K*Y)) := by
    have hid : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h := ((tendsto_const_nhds (x := Y)).add (hid.mul_const W)).const_mul K
    simpa only [zero_mul,add_zero] using h
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact he ε hε


/-- Fubini identifies the initial cylinder norm in the iteration with the
sliding integral of the actual squared scalar. Time endpoints have zero volume. -/
theorem cylinder_two_norm_sq {G : Set (E 5)} {t : ℝ} {z : ℝ × E 5 → ℝ}
    (hm : MemLp z 2 (volume.restrict (moserCylinder G t 1))) :
    lpNorm z 2 (volume.restrict (moserCylinder G t 1))^2 = ∫ s in Ioc (t-1) t, ∫ y in G, (z (s,y))^2 := by
  let f := fun q : ℝ × E 5 => (z q)^2
  have hi : IntegrableOn f (moserCylinder G t 1) := by
    simpa only [IntegrableOn,f,Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hsq : lpNorm z 2 (volume.restrict (moserCylinder G t 1)) = Real.sqrt (∫ q in moserCylinder G t 1, f q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm.aestronglyMeasurable,Real.sqrt_eq_rpow]
    norm_num [f,one_div,Real.norm_eq_abs]
  rw [hsq,Real.sq_sqrt (integral_nonneg (fun q => sq_nonneg _)),integral_Ioc_eq_integral_Ioo]
  change (∫ q in Ioo (t-1) t ×ˢ G, f q) = _
  rw [Measure.volume_eq_prod]
  apply setIntegral_prod f
  change Integrable f ((volume : Measure ℝ).prod (volume : Measure (E 5)) |>.restrict (Ioo (t-1) t ×ˢ G))
  exact hi

/-- The regularized Moser estimates and an exponentially decaying squared
unit-window integral give pointwise exponential decay all the way to the wall.
The passage from squared energy to the field divides the exponent by two. -/
theorem exponential_of_moser_windows_from {G : Set (E 5)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    {T : ℝ} (hT : 1 ≤ T) {z : ℝ × E 5 → ℝ} {C A γ : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hc : ∀ t ≥ T, ContinuousOn z (Icc (t-1) t ×ˢ closure G))
    (hsteps : ∀ t ≥ T, ∀ ε > (0:ℝ), MoserStepOn G t C (fun q => moserMagnitude ε (z q)))
    (hwin : ∀ s ≥ (0:ℝ), (∫ r in Ioc s (s+1), ∫ y in G, (z (r,y))^2) ≤ A*Real.exp (-γ*s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ T, ∀ x ∈ closure G, |z (t,x)| ≤ K*Real.exp (-(γ/2)*t) := by
  obtain ⟨K,hK,hbound⟩ := moser_smoothing_of_regularized_steps C hC
  refine ⟨K*Real.sqrt (A*Real.exp γ),by positivity,?_⟩
  intro t ht x hx
  have h := hbound hG hb t z (hc t ht) (hsteps t ht) (t,x) ⟨⟨by linarith,le_rfl⟩,hx⟩
  have hm := moser_slab_memLp hb le_rfl (hc t ht) 2
  have hi := hwin (t-1) (by linarith)
  rw [sub_add_cancel] at hi
  have hy : lpNorm z 2 (volume.restrict (moserCylinder G t 1)) ≤
      Real.sqrt (A*Real.exp γ)*Real.exp (-(γ/2)*t) := by
    apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
    rw [cylinder_two_norm_sq hm,mul_pow,Real.sq_sqrt (by positivity),sq,←Real.exp_add,mul_assoc,←Real.exp_add]
    exact hi.trans_eq (by congr 2; ring)
  exact h.trans ((mul_le_mul_of_nonneg_left hy hK.le).trans_eq (mul_assoc ..).symm)

/-- If the initial unit window is regular up to time zero, the pointwise decay
estimate starts at time one. -/
theorem exponential_of_moser_windows {G : Set (E 5)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    {z : ℝ × E 5 → ℝ} {C A γ : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hc : ∀ t ≥ (1:ℝ), ContinuousOn z (Icc (t-1) t ×ˢ closure G))
    (hsteps : ∀ t ≥ (1:ℝ), ∀ ε > (0:ℝ), MoserStepOn G t C (fun q => moserMagnitude ε (z q)))
    (hwin : ∀ s ≥ (0:ℝ), (∫ r in Ioc s (s+1), ∫ y in G, (z (r,y))^2) ≤ A*Real.exp (-γ*s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ (1:ℝ), ∀ x ∈ closure G, |z (t,x)| ≤ K*Real.exp (-(γ/2)*t) :=
  exponential_of_moser_windows_from hG hb le_rfl hC hA hc hsteps hwin

/-- For the poloidal Laplacian the verified current estimate furnishes the
initial window. This leaves the finite-exponent Moser step as a spatial PDE
estimate, with no hypothesis of pointwise decay. -/
theorem poloidal_laplacian_decay_of_moser_steps (d : PhysicalData) (geo : Weak.Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Weak.Coefficients}
    (hc : Weak.Admissible d.conductor c a M L) {B J : ℝ → Weak.Field}
    (sol : Weak.Solution d.conductor c B J) (hs : Weak.Axisymmetric (B 0)) (hrot : d.AxisymmetricData)
    (hJ : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), J t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t))
    (hw : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (hq : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ x ∈ d.conductor, DifferentiableAt ℝ (d.qInterior t) (liftPhysical x))
    {C : ℝ} (hC : 0 < C)
    (hcont : ∀ t ≥ (1:ℝ), ContinuousOn (fun q : ℝ × E 5 => laplacian (d.wInterior q.1) q.2)
      (Icc (t-1) t ×ˢ closure d.conductor5))
    (hsteps : ∀ t ≥ (1:ℝ), ∀ ε > (0:ℝ),
      MoserStepOn d.conductor5 t C (fun q => moserMagnitude ε (laplacian (d.wInterior q.1) q.2))) :
    UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 1 := by
  obtain ⟨P,γ,hP,hγ,hwins⟩ := lifted_laplacian_window_decay d geo ha hM hL hc sol hs hrot hJ hw hq
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨K,hK,hbound⟩ := exponential_of_moser_windows ho hb hC (A := P*‖B 0‖^2) (γ := γ) (by positivity) hcont hsteps
    (fun s h => (hwins s h).trans_eq (by ring))
  exact ⟨K,γ/2,hK,half_pos hγ,hbound⟩

end Cowling
