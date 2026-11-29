module

public import Cowling.WeakLocalCurl
public import Cowling.WeakRotationExtension
public import Cowling.WeakEnergyTheorem
public import Cowling.Reduction

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The distributional curl of a whole-space electric field is specified by
compactly supported smooth vector probes. This definition imposes no vacuum
restriction on the electric field or on its curl. -/
def HasGlobalCurl (e h : Field) : Prop :=
  ∀ φ : Test (E 3), (∫ x, inner ℝ (e x) (curl3 φ x)) = ∫ x, inner ℝ (h x) (φ x)

/-- These smooth cutoffs have a common gradient bound and are eventually
constant in a neighbourhood of each point of physical space. -/
theorem expanding_maxwell_cutoffs :
    ∃ χ : ℕ → Test ℝ, ∃ L : ℝ, 0 ≤ L ∧ (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n x, ‖gradient (χ n) x‖ ≤ L) ∧
      ∀ x, ∀ᶠ n in atTop, χ n x = 1 ∧ gradient (χ n) x = 0 := by
  obtain ⟨β,L,hL,hβ,hone,_,hgrad⟩ := radial_field_cutoff 1 zero_lt_one
  let a := fun n : ℕ => (1+(n:ℝ))⁻¹
  have ha n : 0 < a n := inv_pos.mpr (by positivity)
  have ha₁ n : a n ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n] : (1:ℝ) ≤ 1+(n:ℝ))
  let χ (n : ℕ) : Test ℝ :=
    ⟨fun x => β (a n • x),β.contDiff.comp (show ContDiff ℝ ∞ (fun x : E 3 => a n • x) by fun_prop),
      β.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (a n) (ha n).ne'),subset_univ _⟩
  have hD n x : gradient (χ n) x = a n • gradient β (a n • x) := by
    ext i
    change fderiv ℝ (fun y : E 3 => β (a n • y)) x _ = a n * (fderiv ℝ (β : E 3 → ℝ) (a n • x) _)
    rw [fderiv_comp_smul]; rfl
  refine ⟨χ,L,hL,fun n x => hβ _,fun n x => ?_,?_⟩
  · rw [hD,norm_smul,Real.norm_of_nonneg (ha n).le]
    exact (mul_le_mul_of_nonneg_left (hgrad _) (ha n).le).trans (mul_le_of_le_one_left hL (ha₁ n))
  · intro x
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnorm : ‖a n • x‖ < 1 := by
      rw [norm_smul,Real.norm_of_nonneg (ha n).le]
      change (1+(n:ℝ))⁻¹*‖x‖ < 1
      rw [inv_mul_lt_iff₀ (by positivity : 0 < 1+(n:ℝ))]
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hloc : (β : E 3 → ℝ) =ᶠ[𝓝 (a n • x)] (fun _ => 1) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hnorm] with y hy
      exact hone y hy.le
    refine ⟨hone _ hnorm.le,?_⟩
    rw [hD]
    have hz : gradient β (a n • x) = 0 := by
      ext i
      change (fderiv ℝ (β : E 3 → ℝ) (a n • x)) _ = 0
      rw [hloc.fderiv_eq]; simp
    rw [hz,smul_zero]

/-- The distributional Maxwell identity extends to smooth fields of finite
field and curl norm, even if their support reaches spatial infinity. -/
theorem global_curl_smooth_pair {e h : Field} (he : HasGlobalCurl e h) {f j : E 3 → E 3}
    (hf : ContDiff ℝ ∞ f) (hj : ∀ x, curl3 f x = j x)
    (hf₂ : MemLp f 2 volume) (hj₂ : MemLp j 2 volume) :
    (∫ x, inner ℝ (e x) (j x)) = ∫ x, inner ℝ (h x) (f x) := by
  obtain ⟨χ,L,hL,hχ,hgrad,hevent⟩ := expanding_maxwell_cutoffs
  let F := fun n => cutoffTest (χ n) hf
  have hbound n x : ‖F n x‖ ≤ ‖f x‖ := by
    change ‖χ n x • f x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (hχ n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ n x).2
  have hcurl n x : ‖curl3 (F n) x‖ ≤ L*‖f x‖+‖j x‖ := by
    rw [show curl3 (F n) x = _ from cutoffTest_curl (χ n) hf x,hj]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_of_nonneg (hχ n x).1]
    exact add_le_add ((norm_cross3_le ..).trans (mul_le_mul_of_nonneg_right (hgrad n x) (norm_nonneg _)))
      (mul_le_of_le_one_left (norm_nonneg _) (hχ n x).2)
  have hlim x : ∀ᶠ n in atTop, F n x = f x ∧ curl3 (F n) x = j x := by
    filter_upwards [hevent x] with n hn
    change χ n x • f x = _ ∧ _
    simp only [hn.1,one_smul,true_and]
    rw [show curl3 (F n) x = _ from cutoffTest_curl (χ n) hf x,hn.1,hn.2,one_smul,hj]
    simp [cross3]
  have hleft : Tendsto (fun n => ∫ x, inner ℝ (e x) (curl3 (F n) x)) atTop
      (𝓝 (∫ x, inner ℝ (e x) (j x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖e x‖*(L*‖f x‖+‖j x‖))
    · intro n
      simp_rw [←curlTest_apply]
      exact (Lp.memLp e).aestronglyMeasurable.inner (curlTest (F n)).continuous.aestronglyMeasurable
    · exact (Lp.memLp e).norm.integrable_mul ((hf₂.norm.const_mul L).add hj₂.norm)
    · intro n
      exact ae_of_all _ (fun x => (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hcurl n x) (norm_nonneg _)))
    · exact ae_of_all _ (fun x => tendsto_const_nhds.congr' ((hlim x).mono (fun n hn => (congrArg (inner ℝ (e x)) hn.2).symm)))
  have hright : Tendsto (fun n => ∫ x, inner ℝ (h x) (F n x)) atTop
      (𝓝 (∫ x, inner ℝ (h x) (f x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖*‖f x‖)
    · exact fun n => (Lp.memLp h).aestronglyMeasurable.inner (F n).continuous.aestronglyMeasurable
    · exact (Lp.memLp h).norm.integrable_mul hf₂.norm
    · exact fun n => ae_of_all _ (fun x => (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hbound n x) (norm_nonneg _)))
    · exact ae_of_all _ (fun x => tendsto_const_nhds.congr' ((hlim x).mono (fun n hn => (congrArg (inner ℝ (h x)) hn.1).symm)))
  exact tendsto_nhds_unique (hleft.congr (fun n => he (F n))) hright

set_option maxHeartbeats 600000 in
/-- The global Maxwell curl identity extends from compact smooth probes to
every Faraday graph test. The magnetic side of the pairing includes the
exterior and the harmonic flux modes of all cavities. -/
theorem global_curl_graph_pair {G : Set (E 3)} {e h f k : Field} (he : HasGlobalCurl e h)
    (hg : CurlGraph G f k) : inner ℝ h f = inner ℝ e k := by
  let S := {p : Field × Field | inner ℝ h p.1 = inner ℝ e p.2}
  have hclosed : IsClosed S := isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  change (f,k) ∈ S
  apply hclosed.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a,ha,hf⟩ := smoothField_approximation_radius f (half_pos hε)
  obtain ⟨b,hb,hk⟩ := smoothField_approximation_radius k (half_pos hε)
  obtain ⟨κ,hs,hK,hpos,hunit,hS,_⟩ := exists_radial_kernel _ (lt_min ha hb)
  obtain ⟨hm,hm'⟩ := hf κ hs hK hpos hunit (hS.trans (ball_subset_ball (min_le_left ..)))
  obtain ⟨hn,hn'⟩ := hk κ hs hK hpos hunit (hS.trans (ball_subset_ball (min_le_right ..)))
  have hsm : ContDiff ℝ ∞ (smoothField κ f) := hK.contDiff_convolution_right _
    ((Lp.memLp f).locallyIntegrable (by norm_num)) hs
  have hpair := global_curl_smooth_pair he hsm (smoothField_curl hg hs hK) hm hn
  refine ⟨(hm.toLp _,hn.toLp _),?_,?_⟩
  · change inner ℝ h (hm.toLp _) = inner ℝ e (hn.toLp _)
    rw [L2.inner_def,L2.inner_def]
    calc _ = ∫ x, inner ℝ (h x) (smoothField κ f x) :=
           integral_congr_ae (hm.coeFn_toLp.mono (fun x hx => by rw [hx]))
         _ = ∫ x, inner ℝ (e x) (smoothField κ k x) := hpair.symm
         _ = _ := integral_congr_ae (hn.coeFn_toLp.mono (fun x hx => by rw [hx]))
  · rw [dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt (hm'.trans_lt (half_lt_self hε)) (hn'.trans_lt (half_lt_self hε))

end Cowling.Weak
