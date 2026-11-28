module

public import Cowling.WeakEvolutionGraph
public import Cowling.WeakEvolutionMultiplier
public import Cowling.WeakPoloidalTimeEquation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Fixing the velocity makes its cross product a bounded linear function of the field. -/
def crossFieldMap (v : E 3) : E 3 →L[ℝ] E 3 := by
  let A : E 3 →ₗ[ℝ] E 3 :=
    { toFun := cross3 v
      map_add' := fun b k => by ext i; fin_cases i <;> simp [cross3] <;> ring
      map_smul' := fun c b => by ext i; fin_cases i <;> simp [cross3] <;> ring }
  exact A.mkContinuous ‖v‖ (norm_cross3_le v)

set_option maxHeartbeats 400000 in
/-- Extending the electromotive term by zero in every vacuum produces a bounded operator
on the full graph at a fixed time. Its field representative is the physical integrand. -/
theorem physical_emf_slice {G : Set (E 3)} (hG : MeasurableSet G) {v : E 3 → E 3} {d : E 3 → ℝ}
    {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hv : AEStronglyMeasurable v (volume.restrict G)) (hd : AEStronglyMeasurable d (volume.restrict G))
    (hnv : ∀ᵐ x ∂volume.restrict G, ‖v x‖ ≤ V) (hnd : ∀ᵐ x ∂volume.restrict G, |d x| ≤ M) :
    ∃ P : faradayGraph G →L[ℝ] Field, ‖P‖ ≤ V+M ∧ ∀ q, P q =ᵐ[volume]
      G.indicator (fun x => cross3 (v x) (graphMagnetic G q x) - d x • graphCurrent G q x) := by
  classical
  let w := G.indicator v
  let e := G.indicator d
  have hw : AEStronglyMeasurable w volume := (aestronglyMeasurable_indicator_iff hG).mpr hv
  have he : AEStronglyMeasurable e volume := (aestronglyMeasurable_indicator_iff hG).mpr hd
  have hbw : ∀ᵐ x ∂volume, ‖w x‖ ≤ V := by
    filter_upwards [(ae_restrict_iff' hG).mp hnv] with x hx
    by_cases h : x ∈ G <;> simp [w,h,hx,hV]
  have hbe : ∀ᵐ x ∂volume, |e x| ≤ M := by
    filter_upwards [(ae_restrict_iff' hG).mp hnd] with x hx
    by_cases h : x ∈ G <;> simp [e,h,hx,hM]
  have hcross (b : E 3) : Continuous (fun y : E 3 => cross3 y b) := by unfold cross3; fun_prop
  have hVel := bounded_evolution_multiplier (μ := (volume : Measure (E 3))) (fun x => crossFieldMap (w x)) hV
    (fun b => (hcross b).comp_aestronglyMeasurable hw)
    (hbw.mono (fun x hx b => (norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg b))))
  let A := hVel.choose
  have hA := hVel.choose_spec.1
  have hrep := hVel.choose_spec.2
  let D := fun x => e x • ContinuousLinearMap.id ℝ (E 3)
  have hDiff := bounded_evolution_multiplier (μ := (volume : Measure (E 3))) D hM (fun b => he.smul aestronglyMeasurable_const)
    (hbe.mono (fun x hx b => by
      change ‖e x • b‖ ≤ _; rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg b)))
  let K := hDiff.choose
  have hK := hDiff.choose_spec.1
  have hrep' := hDiff.choose_spec.2
  let P := A.comp (graphMagnetic G) - K.comp (graphCurrent G)
  refine ⟨P,ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hV hM) (fun q => ?_),?_⟩
  · have hn := faradayGraph_norms q
    have h₁ : ‖A (graphMagnetic G q)‖ ≤ V*‖q‖ := (A.le_opNorm _).trans (mul_le_mul hA hn.1 (norm_nonneg _) hV)
    have h₂ : ‖K (graphCurrent G q)‖ ≤ M*‖q‖ := (K.le_opNorm _).trans (mul_le_mul hK hn.2 (norm_nonneg _) hM)
    exact (norm_sub_le (A (graphMagnetic G q)) (K (graphCurrent G q))).trans
      ((add_le_add h₁ h₂).trans_eq (add_mul V M ‖q‖).symm)
  · intro q
    filter_upwards [Lp.coeFn_sub (A (graphMagnetic G q)) (K (graphCurrent G q)),hrep (graphMagnetic G q),
      hrep' (graphCurrent G q)] with x hs h₁ h₂
    change (A (graphMagnetic G q)-K (graphCurrent G q)) x = _
    refine hs.trans ((congrArg₂ (fun b j : E 3 => b-j) h₁ h₂).trans ?_)
    change cross3 (w x) (graphMagnetic G q x) - e x • graphCurrent G q x = _
    by_cases h : x ∈ G
    · simp only [w,e,indicator_of_mem h]
    · simp only [w,e,indicator_of_notMem h,zero_smul,sub_zero]
      ext i; fin_cases i <;> simp [cross3]

theorem constant_emfPair_measurable {G : Set (E 3)} {c : Coefficients} {a M L : ℝ}
    (hc : Admissible G c a M L) (b j k : Field) :
    AEStronglyMeasurable (emfPair G c (fun _ => b) (fun _ => j) k) (volume.restrict (Ici (0:ℝ))) := by
  let μ := (volume.restrict (Ici (0:ℝ))).prod (volume.restrict G)
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hv : AEStronglyMeasurable (fun p : ℝ × E 3 => c.velocity p.1 p.2) μ := by
    have ha := hc.2.1.1.aemeasurable
    have hz := hc.2.2.1.1.aemeasurable
    have ho := hc.2.2.2.1.1.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    unfold Coefficients.velocity
    dsimp only [μ]
    fun_prop
  have hs (f : Field) : AEStronglyMeasurable (fun p : ℝ × E 3 => f p.2) μ :=
    ((Lp.stronglyMeasurable f).comp_measurable measurable_snd).aestronglyMeasurable
  have hx : Continuous (fun p : E 3 × E 3 => cross3 p.1 p.2) := by unfold cross3; fun_prop
  have h : AEStronglyMeasurable (fun p : ℝ × E 3 =>
      inner ℝ (cross3 (c.velocity p.1 p.2) (b p.2)-c.eta p • j p.2) (k p.2)) μ :=
    ((hx.comp_aestronglyMeasurable (hv.prodMk (hs b))).sub (hc.1.1.smul (hs j))).inner (hs k)
  exact h.integral_prod_right'

set_option maxHeartbeats 450000 in
/-- The actual conductor coefficients determine a uniformly bounded, strongly measurable
electromotive operator on each finite interval for arbitrary square-integrable graph trajectories. -/
theorem faraday_space_time_emf {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    (s T : ℝ) (hs : 0 ≤ s) : let μ := volume.restrict (Ioc s T)
    ∃ A : Lp (faradayGraph G) 2 μ →L[ℝ] Lp Field 2 μ, ∀ u, ∀ᵐ t ∂μ, ∀ k : Field,
      inner ℝ k (A u t) = emfPair G c (fun s => graphMagnetic G (u s)) (fun s => graphCurrent G (u s)) k t := by
  classical
  let μ := volume.restrict (Ioc s T)
  let ν := volume.restrict (Ici (0:ℝ))
  have hμ : μ ≤ ν := Measure.restrict_mono (fun _ h => hs.trans h.1.le) (le_refl volume)
  have hspeed := uniform_velocity_bound (η₀ := a) (η₁ := M) geo.isOpen.measurableSet geo.bounded hL
  let V := hspeed.choose
  have hV : 0 ≤ V := hspeed.choose_spec.1
  have hv := hspeed.choose_spec.2 c hc
  let P := fun (t : ℝ) (F : faradayGraph G →L[ℝ] Field) => ‖F‖ ≤ V+M ∧ ∀ q : faradayGraph G, F q =ᵐ[volume]
    conductorEmfFun G c (fun _ => graphMagnetic G q) (fun _ => graphCurrent G q) t
  have hex : ∀ᵐ t ∂ν, ∃ F, P t F := by
    filter_upwards [hv,hc.1.1.prodMk_left,hc.2.1.1.prodMk_left,hc.2.2.1.1.prodMk_left,
      hc.2.2.2.1.1.prodMk_left,hc.2.2.2.2.2.2] with t hvt hm hrad hz ho hb
    have hvm : AEStronglyMeasurable (c.velocity t) (volume.restrict G) := by
      have h₁ := hrad.aemeasurable
      have h₂ := hz.aemeasurable
      have h₃ := ho.aemeasurable
      apply AEMeasurable.aestronglyMeasurable
      unfold Coefficients.velocity
      fun_prop
    exact physical_emf_slice geo.isOpen.measurableSet hV (ha.le.trans hM) hvm hm hvt
      (hb.mono (fun _ h => (abs_of_nonneg (ha.le.trans h.1)).symm ▸ h.2.1))
  let F := fun t => if h : ∃ A, P t A then h.choose else 0
  have hF : ∀ᵐ t ∂ν, P t (F t) := hex.mono (fun t ht => by simpa only [F,dite_eq_left ht] using ht.choose_spec)
  have hpair (q : ℝ → faradayGraph G) : ∀ᵐ t ∂ν, ∀ k : Field, inner ℝ k (F t (q t)) =
      emfPair G c (fun s => graphMagnetic G (q s)) (fun s => graphCurrent G (q s)) k t := by
    filter_upwards [hF,conductorEmf_ae geo ha hL hc (fun s => graphMagnetic G (q s)) (fun s => graphCurrent G (q s)),
      conductorEmf_pair geo ha hL hc (fun s => graphMagnetic G (q s)) (fun s => graphCurrent G (q s))] with t ht he hp
    have eq : F t (q t) = conductorEmf G c (fun s => graphMagnetic G (q s)) (fun s => graphCurrent G (q s)) t :=
      Lp.ext ((ht.2 (q t)).trans he.symm)
    exact fun k => (congrArg (inner ℝ k) eq).trans (hp k)
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hm (q : faradayGraph G) : AEStronglyMeasurable (fun t => F t q) μ := by
    apply stronglyMeasurable_of_dense_inner (S := univ) dense_univ
    intro k _
    exact ((constant_emfPair_measurable hc (graphMagnetic G q) (graphCurrent G q) k).mono_measure hμ).congr
      (ae_mono hμ ((hpair (fun _ => q)).mono (fun t h => (h k).symm)))
  have hopp := bounded_evolution_multiplier (μ := μ) F (add_nonneg hV (ha.le.trans hM)) hm
    (ae_mono hμ (hF.mono (fun t ht q => ((F t).le_opNorm q).trans (mul_le_mul_of_nonneg_right ht.1 (norm_nonneg q)))))
  refine ⟨hopp.choose,fun u => ?_⟩
  filter_upwards [hopp.choose_spec.2 u,ae_mono hμ (hpair u)] with t ht h
  exact fun k => (congrArg (inner ℝ k) ht).trans (h k)

end Cowling.Weak
