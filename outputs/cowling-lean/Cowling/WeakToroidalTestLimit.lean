module

public import Cowling.WeakToroidalTestCalculus

@[expose] public section

/-! Bounded continuous functions of the circulation multiply physical fields continuously
in L². This permits passage to the closed whole-space curl graph. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

theorem boundedFieldProduct_memLp (g : E 3 → ℝ) (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) (v : Field) :
    MemLp (fun x => g x • v x) 2 volume := by
  apply ((Lp.memLp v).norm.const_mul C).mono' (hg.aestronglyMeasurable.smul (Lp.memLp v).aestronglyMeasurable)
  filter_upwards with x
  change ‖g x • v x‖ ≤ C*‖v x‖
  rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

def boundedFieldProduct (g : E 3 → ℝ) (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) (v : Field) : Field :=
  (boundedFieldProduct_memLp g hg hb v).toLp _

theorem boundedFieldProduct_ae (g : E 3 → ℝ) (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) (v : Field) :
    boundedFieldProduct g hg hb v =ᵐ[volume] fun x => g x • v x := (boundedFieldProduct_memLp g hg hb v).coeFn_toLp

theorem boundedFieldProduct_diff (g : E 3 → ℝ) (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) (u v : Field) :
    ‖boundedFieldProduct g hg hb u-boundedFieldProduct g hg hb v‖ ≤ C*‖u-v‖ := by
  have hC := (abs_nonneg _).trans (hb 0)
  calc
   _ ≤ ‖C • (u-v)‖ := ?_
   _ = _ := by rw [norm_smul,Real.norm_of_nonneg hC]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (boundedFieldProduct g hg hb u) (boundedFieldProduct g hg hb v),
    boundedFieldProduct_ae g hg hb u,boundedFieldProduct_ae g hg hb v,Lp.coeFn_smul C (u-v),Lp.coeFn_sub u v]
    with x hx hu hv hy hsub
  simp only [hx,Pi.sub_apply,hu,hv,←smul_sub,hy,Pi.smul_apply,hsub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- Almost everywhere convergence of uniformly bounded multipliers and strong convergence
of the fields give strong L² convergence of their products. -/
theorem boundedFieldProduct_limit {g : ℕ → E 3 → ℝ} {g₀ : E 3 → ℝ} (hm : ∀ n, Measurable (g n))
    (hm₀ : Measurable g₀) {C : ℝ} (hb : ∀ n x, |g n x| ≤ C) (hb₀ : ∀ x, |g₀ x| ≤ C)
    (hg : ∀ᵐ x ∂volume, Tendsto (fun n => g n x) atTop (𝓝 (g₀ x)))
    {v : ℕ → Field} {v₀ : Field} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => boundedFieldProduct (g n) (hm n) (hb n) (v n)) atTop (𝓝 (boundedFieldProduct g₀ hm₀ hb₀ v₀)) := by
  let P := fun n => boundedFieldProduct (g n) (hm n) (hb n)
  let q := boundedFieldProduct g₀ hm₀ hb₀ v₀
  have hC := (abs_nonneg _).trans (hb₀ 0)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp v₀).aestronglyMeasurable).mp (Lp.memLp v₀)
  have hD : Tendsto (fun n => ∫ x, ((g n x-g₀ x)^2*‖v₀ x‖^2)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => (2*C)^2*‖v₀ x‖^2)
      (F := fun n x => (g n x-g₀ x)^2*‖v₀ x‖^2) (f := fun _ => (0:ℝ))
      (fun n => (((hm n).sub hm₀).pow_const 2 |>.mul ((Lp.stronglyMeasurable v₀).measurable.norm.pow_const 2)).aestronglyMeasurable)
      (hi.const_mul _) (fun n => ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have h := (abs_sub _ _).trans (add_le_add (hb n x) (hb₀ x))
        rw [←sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (by linarith)))
      (hg.mono (fun x hx => by simpa using ((hx.sub_const (g₀ x)).pow 2).mul_const (‖v₀ x‖^2)))
    simpa using h
  have hEq (n) : ‖P n v₀-q‖^2 = ∫ x, (g n x-g₀ x)^2*‖v₀ x‖^2 := by
    rw [←field_energy_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P n v₀) q,boundedFieldProduct_ae (g n) (hm n) (hb n) v₀,
      boundedFieldProduct_ae g₀ hm₀ hb₀ v₀] with x h ha hb'
    change P n v₀ x = _ at ha
    change q x = _ at hb'
    rw [h,Pi.sub_apply,ha,hb',←sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hn : Tendsto (fun n => ‖P n v₀-q‖) atTop (𝓝 0) := by
    have hs := hD.congr (fun n => (hEq n).symm)
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  have hbound (n) : ‖P n (v n)-q‖ ≤ C*‖v n-v₀‖+‖P n v₀-q‖ := by
    calc
      _ ≤ ‖P n (v n)-P n v₀‖+‖P n v₀-q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add_left (boundedFieldProduct_diff (g n) (hm n) (hb n) (v n) v₀) _
  have ht : Tendsto (fun n => C*‖v n-v₀‖+‖P n v₀-q‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using ((tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C).add hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg (P n (v n)-q)) hbound ht)

def circulationProduct (a : ℝ → ℝ) (ha : Continuous a) {C : ℝ} (hb : ∀ r, |a r| ≤ C) (b v : Field) :=
  boundedFieldProduct _ (ha.measurable.comp (toroidalAmplitude_measurable b)) (fun x => hb (toroidalAmplitude x (b x))) v

theorem circulationProduct_continuous (a : ℝ → ℝ) (ha : Continuous a) {C : ℝ} (hb : ∀ r, |a r| ≤ C) :
    Continuous (fun p : Field × Field => circulationProduct a ha hb p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro v q hv
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp (((continuous_fst.tendsto q).comp hv).comp hns)).exists_seq_tendsto_ae
  refine ⟨k,boundedFieldProduct_limit (fun n => ha.measurable.comp (toroidalAmplitude_measurable (v (ns (k n))).1))
    (ha.measurable.comp (toroidalAmplitude_measurable q.1)) (fun n x => hb (toroidalAmplitude x ((v (ns (k n))).1 x)))
    (fun x => hb (toroidalAmplitude x (q.1 x))) ?_ (((continuous_snd.tendsto q).comp hv).comp (hns.comp hk.tendsto_atTop))⟩
  filter_upwards [hpoint] with x hx
  have h : Continuous (toroidalAmplitude x) := by unfold toroidalAmplitude; fun_prop
  exact ((ha.comp h).tendsto _).comp hx

def massFactor (ε a : ℝ) := (Real.sqrt (a^2+ε^2))⁻¹

theorem mass_multipliers {ε : ℝ} (he : 0 < ε) :
    (Continuous (massFactor ε) ∧ ∀ a, |massFactor ε a| ≤ ε⁻¹) ∧
    (Continuous (massCurvature ε) ∧ ∀ a, |massCurvature ε a| ≤ ε⁻¹) := by
  have hpos (a : ℝ) : 0 < a^2+ε^2 := by positivity
  have hs (a : ℝ) : ε ≤ Real.sqrt (a^2+ε^2) := by
    rw [Real.le_sqrt he.le (hpos _).le]; nlinarith only [sq_nonneg a]
  have hc : Continuous (fun a : ℝ => Real.sqrt (a^2+ε^2)) := by fun_prop
  have hn (a : ℝ) := (Real.sqrt_pos.mpr (hpos a)).ne'
  refine ⟨⟨hc.inv₀ hn,fun a => ?_⟩,⟨continuous_const.div (hc.pow 3) (fun x => pow_ne_zero _ (hn x)),fun a => ?_⟩⟩
  · simpa only [massFactor,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using inv_anti₀ he (hs a)
  · rw [massCurvature,abs_of_nonneg (by positivity),le_inv_comm₀ (by positivity) he]
    field_simp
    nlinarith only [pow_le_pow_left₀ he.le (hs a) 3]

end Cowling.Weak
