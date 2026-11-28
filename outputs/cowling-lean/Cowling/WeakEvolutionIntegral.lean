module

public import Cowling.WeakPotential
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cowling.Weak

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Integrating a square-integrable time source over a measurable window gives a linear endpoint map. -/
def timeSetIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set ℝ) :
    Lp V 2 μ →ₗ[ℝ] V where
  toFun f := ∫ s in S, f s ∂μ
  map_add' f g := (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))).trans
    (integral_add ((Lp.memLp f).integrable (by norm_num)).integrableOn
      ((Lp.memLp g).integrable (by norm_num)).integrableOn)
  map_smul' c f := (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans (integral_smul c _)

theorem timePast_memLp (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Lp V 2 μ) :
    MemLp (fun t => timeSetIntegral μ (Iic t) f) 2 μ := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hi := (Lp.memLp f).integrable (by norm_num)
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let F := S.indicator (fun p : ℝ × ℝ => f p.2)
  have hF : StronglyMeasurable F :=
    ((Lp.stronglyMeasurable f).comp_measurable measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have he (t : ℝ) : (∫ s, F (t,s) ∂μ) = timeSetIntegral μ (Iic t) f := by
    change (∫ s, (Iic t).indicator (fun r => f r) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic]; rfl
  apply (memLp_const (μ := μ) (∫ s, ‖f s‖ ∂μ)).mono'
  · simpa only [←he] using (hF.integral_prod_right' (ν := μ)).aestronglyMeasurable
  · filter_upwards with t
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hi.norm (ae_of_all _ (fun _ => norm_nonneg _)))

/-- The forward time integral acts on the Hilbert space of square-integrable sources. -/
def timePast (μ : Measure ℝ) [IsFiniteMeasure μ] : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ where
  toFun f := (timePast_memLp μ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(timePast_memLp μ (f+g)).coeFn_toLp,(timePast_memLp μ f).coeFn_toLp,
      (timePast_memLp μ g).coeFn_toLp,Lp.coeFn_add ((timePast_memLp μ f).toLp _) ((timePast_memLp μ g).toLp _)]
      with t h h₁ h₂ h₃
    simpa only [h,h₃,Pi.add_apply,h₁,h₂] using (timeSetIntegral μ (Iic t)).map_add f g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(timePast_memLp μ (c • f)).coeFn_toLp,(timePast_memLp μ f).coeFn_toLp,
      Lp.coeFn_smul c ((timePast_memLp μ f).toLp _)] with t h h₁ h₂
    simpa only [RingHom.id_apply,h,h₂,Pi.smul_apply,h₁] using (timeSetIntegral μ (Iic t)).map_smul c f

theorem timePast_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Lp V 2 μ) :
    timePast μ f =ᵐ[μ] fun t => ∫ s in Iic t, f s ∂μ := (timePast_memLp μ f).coeFn_toLp

/-- The backward integral gives a time test whose final value vanishes. -/
def timeFuture (μ : Measure ℝ) [IsFiniteMeasure μ] : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ :=
  (Lp.constL 2 μ ℝ).toLinearMap.comp (timeSetIntegral μ univ) - timePast μ

theorem timeFuture_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Lp V 2 μ) :
    timeFuture μ f =ᵐ[μ] fun t => ∫ s in Ioi t, f s ∂μ := by
  let b := timeSetIntegral μ univ f
  have hb : Lp.constL 2 μ ℝ b =ᵐ[μ] fun _ => b := Lp.coeFn_const 2 μ b
  filter_upwards [Lp.coeFn_sub (Lp.constL 2 μ ℝ b) (timePast μ f),hb,timePast_ae μ f] with t h hc hp
  change (Lp.constL 2 μ ℝ b-timePast μ f) t = _
  rw [h,Pi.sub_apply,hc,hp]
  have hi := integral_add_compl (μ := μ) (s := Iic t) measurableSet_Iic ((Lp.memLp f).integrable (by norm_num))
  dsimp [b,timeSetIntegral]
  rw [setIntegral_univ]
  rw [compl_Iic] at hi
  exact sub_eq_iff_eq_add.mpr (hi.symm.trans (add_comm ..))

variable [CompleteSpace V]

/-- Fubini's theorem interchanges a forward primitive in one argument with a backward
primitive in the other. The identity is valid for Hilbert-valued sources. -/
theorem time_past_future_pair (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (f g : Lp V 2 μ) : inner ℝ (timePast μ f) g = inner ℝ f (timeFuture μ g) := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hg := (Lp.memLp g).integrable (by norm_num)
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let F := S.indicator (fun p : ℝ × ℝ => inner ℝ (f p.2) (g p.1))
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => inner ℝ (f p.2) (g p.1)) := ((Lp.stronglyMeasurable f).comp_measurable measurable_snd).inner
    ((Lp.stronglyMeasurable g).comp_measurable measurable_fst)
  have hprod : Integrable F (μ.prod μ) := by
    apply Integrable.indicator _ (measurableSet_le measurable_snd measurable_fst)
    apply (hg.norm.mul_prod hf.norm).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun p => (abs_real_inner_le_norm _ _).trans_eq (mul_comm ..))
  have left (t : ℝ) : (∫ s, F (t,s) ∂μ) = inner ℝ (∫ s in Iic t, f s ∂μ) (g t) := by
    change (∫ s, (Iic t).indicator (fun r => inner ℝ (f r) (g t)) s ∂μ) = _
    rw [integral_indicator measurableSet_Iic,real_inner_comm (g t) (∫ s in Iic t, f s ∂μ)]
    simp_rw [real_inner_comm (g t) (f _)]
    exact (innerSL ℝ (g t)).integral_comp_comm hf.integrableOn
  have right (s : ℝ) : (∫ t, F (t,s) ∂μ) = inner ℝ (f s) (∫ t in Ioi s, g t ∂μ) := by
    change (∫ t, (Ici s).indicator (fun r => inner ℝ (f s) (g r)) t ∂μ) = _
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
    exact (innerSL ℝ (f s)).integral_comp_comm hg.integrableOn
  simp only [L2.inner_def]
  calc
    _ = ∫ t, ∫ s, F (t,s) ∂μ ∂μ := integral_congr_ae ((timePast_ae μ f).mono
      (fun t ht => (congrArg (fun v => inner ℝ v (g t)) ht).trans (left t).symm))
    _ = ∫ s, ∫ t, F (t,s) ∂μ ∂μ := integral_integral_swap hprod
    _ = _ := integral_congr_ae ((timeFuture_ae μ g).mono (fun s hs => (right s).trans (congrArg (fun v => inner ℝ (f s) v) hs.symm)))

theorem time_constant_pair (μ : Measure ℝ) [IsFiniteMeasure μ] (b : V) (f : Lp V 2 μ) :
    inner ℝ (Lp.constL 2 μ ℝ b) f = inner ℝ b (timeSetIntegral μ univ f) := by
  rw [L2.inner_def]
  change _ = inner ℝ b (∫ s in univ, f s ∂μ)
  rw [setIntegral_univ]
  exact (integral_congr_ae ((Lp.coeFn_const 2 μ b).mono (fun t h => congrArg (fun v => inner ℝ v (f t)) h))).trans
    ((innerSL ℝ b).integral_comp_comm ((Lp.memLp f).integrable (by norm_num)))

/-- Pairing a backward primitive with its derivative recovers half the squared initial norm. -/
theorem time_endpoint_energy (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (f : Lp V 2 μ) : 2*inner ℝ (timeFuture μ f) f = ‖timeSetIntegral μ univ f‖^2 := by
  have h := time_past_future_pair μ f f
  rw [real_inner_comm (timeFuture μ f) f] at h
  have hs : inner ℝ (timeFuture μ f) f =
      inner ℝ (Lp.constL 2 μ ℝ (timeSetIntegral μ univ f)) f - inner ℝ (timePast μ f) f := inner_sub_left ..
  rw [time_constant_pair,real_inner_self_eq_norm_sq] at hs
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem timeFuture_compLp (μ : Measure ℝ) [IsFiniteMeasure μ] (j : V →L[ℝ] H) (f : Lp V 2 μ) :
    timeFuture μ (j.compLpL 2 μ f) = j.compLpL 2 μ (timeFuture μ f) := by
  apply Lp.ext
  filter_upwards [timeFuture_ae μ (j.compLpL 2 μ f),j.coeFn_compLpL (timeFuture μ f),timeFuture_ae μ f]
    with t hl hr hf
  rw [hl,hr,hf]
  exact (integral_congr_ae (ae_restrict_of_ae (j.coeFn_compLpL f))).trans
    (j.integral_comp_comm ((Lp.memLp f).integrable (by norm_num)).integrableOn)

theorem time_comp_adjoint (μ : Measure ℝ) (j : V →L[ℝ] H) (g : Lp H 2 μ) :
    (j.compLpL 2 μ).adjoint g = j.adjoint.compLpL 2 μ g := by
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [j.coeFn_compLpL f,j.adjoint.coeFn_compLpL g] with t h k
  rw [h,k,ContinuousLinearMap.adjoint_inner_left]

end Cowling.Weak
