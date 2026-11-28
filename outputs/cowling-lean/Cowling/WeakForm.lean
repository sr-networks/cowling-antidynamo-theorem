module

public import Cowling.Weak
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! The physical Faraday form is bounded and satisfies a Gårding inequality. The
dissipation controls the whole-space current because a graph current vanishes in vacuum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cowling.Weak

theorem norm3_sq (v : E 3) : ‖v‖^2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp [dot, Fin.sum_univ_succ]
  ring

/-- The Cartesian cross product used by the weak equation has operator bound one. -/
theorem norm_cross3_le (v b : E 3) : ‖cross3 v b‖ ≤ ‖v‖ * ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have h : ‖cross3 v b‖^2 + (dot v b)^2 = (‖v‖ * ‖b‖)^2 := by
    simp [mul_pow, norm3_sq, cross3, dot, Fin.sum_univ_succ]
    ring
  linarith only [h, sq_nonneg (dot v b)]

/-- A single bound on physical velocity works for every admissible coefficient family. -/
theorem uniform_velocity_bound {G : Set (E 3)} (hm : MeasurableSet G) (hb : Bornology.IsBounded G)
    {η₀ η₁ L : ℝ} (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ᵐ x ∂volume.restrict G, ‖c.velocity t x‖ ≤ V := by
  obtain ⟨R, hR, hRx⟩ := hb.exists_pos_norm_le
  refine ⟨L * (2*R+1), by positivity, ?_⟩
  intro c hc
  filter_upwards [hc.2.2.2.2.2.2] with t ht
  have hrad : ∀ᵐ x ∂volume.restrict G, ‖x‖ ≤ R := ae_restrict_of_forall_mem hm hRx
  filter_upwards [ht, hrad] with x hx hxR
  obtain ⟨_, _, ha, hz, hw⟩ := hx
  have hρ : rhoSquared3 x ≤ R^2 := by
    have h := (sq_le_sq₀ (norm_nonneg x) hR.le).2 hxR
    rw [norm3_sq] at h
    unfold rhoSquared3
    linarith only [h, sq_nonneg (x 2)]
  have hs {a : ℝ} (h : |a| ≤ L) : a^2 ≤ L^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hL).2 h
  have hvel : ‖c.velocity t x‖^2 =
      (c.a (t,x)^2 + c.omega (t,x)^2) * rhoSquared3 x + c.vz (t,x)^2 := by
    simp [norm3_sq, Coefficients.velocity, rhoSquared3]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hmul := mul_le_mul (add_le_add (hs ha) (hs hw)) hρ
    (show 0 ≤ rhoSquared3 x by unfold rhoSquared3; positivity) (by positivity)
  rw [hvel]
  nlinarith only [hmul, hs hz, mul_nonneg (sq_nonneg L) hR.le, sq_nonneg (L*R)]

/-- The local current dissipation dominates the electromotive work up to a multiple
of magnetic energy. The factor one half leaves positive diffusion after Young's inequality. -/
theorem pointwise_emf_garding (v b j : E 3) {V η η₀ : ℝ}
    (hη : 0 < η₀) (he : η₀ ≤ η) (hv : ‖v‖ ≤ V) :
    inner ℝ (cross3 v b - η • j) j ≤
      V^2 / (2*η₀) * ‖b‖^2 - η₀ / 2 * ‖j‖^2 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h := (real_inner_le_norm (cross3 v b) j).trans (mul_le_mul_of_nonneg_right
    ((norm_cross3_le v b).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg b))) (norm_nonneg j))
  have hy : V * ‖b‖ * ‖j‖ ≤ V^2 / (2*η₀) * ‖b‖^2 + η₀/2*‖j‖^2 := by
    field_simp
    nlinarith only [sq_nonneg (V*‖b‖ - η₀*‖j‖)]
  linarith only [h, hy, mul_le_mul_of_nonneg_right he (sq_nonneg ‖j‖)]

/-- The whole-space L² norm is the volume integral of the squared field. -/
theorem field_energy_integral (B : Field) : (∫ x, ‖B x‖^2) = ‖B‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (L2.inner_def B B).symm

/-- The graph vacuum condition identifies bulk Joule dissipation with the global current norm. -/
theorem conductor_current_integral {G : Set (E 3)} (hm : MeasurableSet G)
    {B J : Field} (hg : CurlGraph G B J) : (∫ x in G, ‖J x‖^2) = ‖J‖^2 := by
  classical
  rw [← field_energy_integral, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hm.compl).1 hg.vacuum] with x hx
  by_cases h : x ∈ G <;> simp [h, hx]

/-- The physical electromotive field belongs to L² in the conductor at each time
with measurable, bounded coefficients. This gives integrability against every L² test current. -/
theorem conductor_emf_memLp {G : Set (E 3)} {v : E 3 → E 3} {η : E 3 → ℝ}
    {V η₁ : ℝ} (vmeas : AEStronglyMeasurable v (volume.restrict G))
    (emeas : AEStronglyMeasurable η (volume.restrict G))
    (hv : ∀ᵐ x ∂volume.restrict G, ‖v x‖ ≤ V) (he : ∀ᵐ x ∂volume.restrict G, |η x| ≤ η₁)
    (b j : Field) :
    MemLp (fun x => cross3 (v x) (b x) - η x • j x) 2 (volume.restrict G) := by
  have hb := (Lp.memLp b).restrict G
  have hj := (Lp.memLp j).restrict G
  have hcross : Continuous (fun p : E 3 × E 3 => cross3 p.1 p.2) := by unfold cross3; fun_prop
  apply ((hb.norm.const_mul V).add (hj.norm.const_mul η₁)).mono'
  · exact ((hcross.comp_aestronglyMeasurable (vmeas.prodMk hb.aestronglyMeasurable)).sub (emeas.smul hj.aestronglyMeasurable))
  filter_upwards [hv, he] with x hx hy
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
    (by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)))

/-- The physical power satisfies a uniform Gårding inequality at graph times for
arbitrary field and current trajectories. -/
theorem graph_faraday_garding {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ B J : ℝ → Field, (∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (B t) (J t)) →
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), emfPair G c B J (J t) t ≤
          M * ‖B t‖^2 - η₀/2 * ‖J t‖^2 := by
  obtain ⟨V, _, hV⟩ := uniform_velocity_bound (η₀ := η₀) (η₁ := η₁) geo.isOpen.measurableSet geo.bounded hL
  let M := V^2/(2*η₀)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro c hc B J hgraph
  filter_upwards [hV c hc, hc.2.2.2.2.2.2, hgraph, hc.1.1.prodMk_left,
    hc.2.1.1.prodMk_left, hc.2.2.1.1.prodMk_left, hc.2.2.2.1.1.prodMk_left]
    with t hv hbounds hg hηm ham hzm hωm
  have hvm : AEStronglyMeasurable (c.velocity t) (volume.restrict G) := by
    have ha := ham.aemeasurable
    have hz := hzm.aemeasurable
    have hw := hωm.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    unfold Coefficients.velocity
    fun_prop
  have he : ∀ᵐ x ∂volume.restrict G, |c.eta (t,x)| ≤ η₁ := hbounds.mono
    (fun _ h => (abs_of_pos (hη.trans_le h.1)).symm ▸ h.2.1)
  have hE := conductor_emf_memLp hvm hηm hv he (B t) (J t)
  have hj := (Lp.memLp (J t)).restrict G
  have hprod : Integrable (fun x => inner ℝ
      (cross3 (c.velocity t x) (B t x) - c.eta (t,x) • J t x) (J t x)) (volume.restrict G) := by
    apply (hE.norm.integrable_mul hj.norm).mono' (hE.aestronglyMeasurable.inner hj.aestronglyMeasurable)
    exact Eventually.of_forall fun x => abs_real_inner_le_norm _ _
  have hbi := (memLp_two_iff_integrable_sq_norm (Lp.memLp (B t)).aestronglyMeasurable).1 (Lp.memLp (B t))
  have hji := (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).1 hj
  calc
    _ ≤ ∫ x in G, M*‖B t x‖^2 - η₀/2*‖J t x‖^2 := by
      apply integral_mono_ae hprod ((hbi.integrableOn.const_mul M).sub (hji.const_mul _))
      filter_upwards [hv, hbounds] with x hx he'
      exact pointwise_emf_garding _ _ _ hη he'.1 hx
    _ = M*(∫ x in G, ‖B t x‖^2) - η₀/2*‖J t‖^2 := by
      rw [integral_sub (hbi.integrableOn.const_mul M) (hji.const_mul _), integral_const_mul,
        integral_const_mul, conductor_current_integral geo.isOpen.measurableSet hg]
    _ ≤ _ := by
      apply sub_le_sub_right
      apply mul_le_mul_of_nonneg_left _ hM
      rw [← field_energy_integral]
      exact setIntegral_le_integral hbi (Eventually.of_forall fun x => sq_nonneg _)

/-- The Gårding estimate for the actual Faraday form holds for almost every time of
every finite-energy weak solution. Its constants depend only on geometry and coefficient bounds. -/
theorem uniform_faraday_garding {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ B J : ℝ → Field, Solution G c B J →
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), emfPair G c B J (J t) t ≤
          M * ‖B t‖^2 - η₀/2 * ‖J t‖^2 := by
  obtain ⟨M,hM,h⟩ := graph_faraday_garding geo hη hL (η₁ := η₁)
  exact ⟨M,hM,fun c hc B J sol => h c hc B J sol.graph⟩

/-- Testing with the field at the final time gives an exact finite-increment energy
identity for every earlier time, with a nonnegative squared-increment remainder.
The endpoint field is admissible for almost every final time. -/
theorem backward_energy_increment {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ s : ℝ, 0 ≤ s → s ≤ t →
      ‖B t‖^2 - ‖B s‖^2 + ‖B t - B s‖^2 = 2 * ∫ τ in Ioc s t, emfPair G c B J (J t) τ := by
  filter_upwards [sol.graph] with t ht
  intro s hs hst
  have he := (sol.faraday (B t) (J t) ht s t hs hst).2
  rw [real_inner_self_eq_norm_sq, real_inner_comm (B t) (B s)] at he
  rw [norm_sub_sq_real]
  linarith only [he]

/-- At two graph times, testing with both endpoint fields gives the polarized energy
balance. Both electromotive terms are evaluated along the actual weak solution. -/
theorem polarized_energy_increment {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) :
    ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), s ≤ t →
      ‖B t‖^2 - ‖B s‖^2 =
        ∫ τ in Ioc s t, (emfPair G c B J (J s) τ + emfPair G c B J (J t) τ) := by
  filter_upwards [sol.graph, ae_restrict_mem measurableSet_Ici] with s hₛ hs
  filter_upwards [sol.graph] with t hₜ
  intro hst
  obtain ⟨iₛ, eₛ⟩ := sol.faraday (B s) (J s) hₛ s t hs hst
  obtain ⟨iₜ, eₜ⟩ := sol.faraday (B t) (J t) hₜ s t hs hst
  rw [integral_add iₛ iₜ, ← eₛ, ← eₜ, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (B s) (B t)]
  ring

end Cowling.Weak
