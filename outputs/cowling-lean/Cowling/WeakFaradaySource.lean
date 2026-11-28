module

public import Cowling.WeakPoloidalTimeEquation

@[expose] public section

/-! Projecting the physical electromotive field onto the closure of the admissible
currents gives a single Bochner L² time source for all physical graph tests. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

/-- Every original weak solution has a square-integrable representative of its Faraday
source on the space of test currents. Its pairings are the actual conductor integrals. -/
theorem solution_faraday_source {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c η₀ η₁ L) {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ E : ℝ → Field, (∀ T > (0:ℝ), MemLp E 2 (volume.restrict (Ioc 0 T))) ∧
      ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ F K : Field, CurlGraph G F K →
        inner ℝ K (E r) = emfPair G c B J K r := by
  let S := (curlGraphSubmodule G).map (LinearMap.snd ℝ Field Field)
  let H := S.topologicalClosure
  have : CompleteSpace H := S.isClosed_topologicalClosure.completeSpace_coe
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let E := fun r => H.orthogonalProjectionOnto (conductorEmf G c B J r)
  have hp (r) (q : H) : inner ℝ q (E r) = inner ℝ q.val (conductorEmf G c B J r) := by
    change inner ℝ q.val (H.starProjection _) = _
    rw [←H.inner_starProjection_left_eq_right,H.starProjection_eq_self_iff.mpr q.property]
  have hS : Dense {q : H | q.val ∈ S} := by
    intro q
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k,hk,hd⟩ := Metric.mem_closure_iff.mp (show q.val ∈ closure (S : Set Field) from q.property) ε hε
    exact ⟨⟨k,S.le_topologicalClosure hk⟩,hk,hd⟩
  have hpair := conductorEmf_pair geo hη hL hc B J
  obtain ⟨V,hV₀,hV⟩ := solution_emf_dual_bound geo hη hη₁ hL
  obtain ⟨hM,hb⟩ := hV c hc B J sol
  refine ⟨fun r => (E r).val,?_,?_⟩
  · intro T hT
    let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
    have hμ := Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ hx => hx.1.le) (le_refl volume)
    have he : AEStronglyMeasurable E μ := by
      apply stronglyMeasurable_of_dense_inner hS
      intro q hq
      obtain ⟨⟨F,K⟩,hgraph,heq⟩ := hq
      change K = q.val at heq
      have hi := (sol.faraday F K hgraph 0 T le_rfl hT.le).1.aestronglyMeasurable
      apply hi.congr
      filter_upwards [ae_mono hμ hpair] with r hr
      rw [hp,←heq,hr]
    have hm := (hM T hT).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
    apply hm.mono' (H.subtypeL.continuous.comp_aestronglyMeasurable he)
    filter_upwards [ae_mono hμ hpair,ae_mono hμ hb] with r hp' hr
    let v := conductorEmf G c B J r
    have hv := hr v
    rw [←hp',real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hv
    calc
      ‖(E r).val‖ ≤ ‖v‖ := (H.orthogonalProjectionOnto.le_opNorm v).trans
        ((mul_le_mul_of_nonneg_right H.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ _ := by
        by_cases hz : ‖v‖ = 0
        · rw [hz]
          exact add_nonneg (mul_nonneg hV₀ (norm_nonneg _)) (mul_nonneg (hη.le.trans hη₁) (norm_nonneg _))
        · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hv) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  · filter_upwards [hpair] with r hr
    intro F K hgraph
    let q : H := ⟨K,S.le_topologicalClosure (show K ∈ S from ⟨(F,K),hgraph,rfl⟩)⟩
    exact (hp r q).trans (hr K)

end Cowling.Weak
