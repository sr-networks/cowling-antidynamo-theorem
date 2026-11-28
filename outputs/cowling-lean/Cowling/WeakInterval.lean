module

public import Cowling.WeakEvolutionGraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- On a closed time interval a magnetic field is energy-continuous, its current
is square integrable, and all global curl tests obey the integrated Faraday law. -/
structure IntervalSolution (G : Set (E 3)) (c : Coefficients) (s T : ℝ) (B J : ℝ → Field) : Prop where
  continuous : ContinuousOn B (Icc s T)
  currentL2 : MemLp J 2 (volume.restrict (Ioc s T))
  graph : ∀ᵐ r ∂volume.restrict (Ioc s T), CurlGraph G (B r) (J r)
  faraday : ∀ b k, CurlGraph G b k → ∀ l r : ℝ, s ≤ l → l ≤ r → r ≤ T →
    IntegrableOn (emfPair G c B J k) (Ioc l r) ∧
      inner ℝ (B r) b - inner ℝ (B l) b = ∫ t in Ioc l r, emfPair G c B J k t

/-- Both endpoints of a positive-length solution interval admit magnetic graph approximation. -/
theorem IntervalSolution.field_in_graph_closure {G c s T B J} (sol : IntervalSolution G c s T B J)
    (hs : s < T) {t : ℝ} (ht : t ∈ Icc s T) : B t ∈ closure (range (graphMagnetic G)) := by
  let S := (graphMagnetic G).range.topologicalClosure
  have : CompleteSpace S := (graphMagnetic G).range.isClosed_topologicalClosure.completeSpace_coe
  have h : ∀ᵐ r ∂volume.restrict (Icc s T), S.starProjection (B r) = B r := by
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [sol.graph] with r hr
    exact S.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨faradayGraphTest hr,rfl⟩)
  exact S.starProjection_eq_self_iff.mp (Measure.eqOn_of_ae_eq h
    (S.starProjection.continuous.comp_continuousOn sol.continuous) sol.continuous (by rw [interior_Icc,closure_Ioo hs.ne]) ht)

theorem IntervalSolution.congr {G c s T B J F K} (sol : IntervalSolution G c s T B J)
    (hb : EqOn F B (Icc s T)) (hj : K =ᵐ[volume.restrict (Ioc s T)] J) : IntervalSolution G c s T F K := by
  have hB := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioc (fun t ht => hb (Ioc_subset_Icc_self ht))
  refine ⟨sol.continuous.congr hb,(memLp_congr_ae hj).mpr sol.currentL2,?_,?_⟩
  · filter_upwards [sol.graph,hB,hj] with t hg he he'
    rwa [he,he']
  · intro b k hg l r hl hlr hr
    have hp := sol.faraday b k hg l r hl hlr hr
    have he : emfPair G c F K k =ᵐ[volume.restrict (Ioc l r)] emfPair G c B J k := by
      apply ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hl hr) (le_refl volume))
      filter_upwards [hB,hj] with t h h'
      simp only [emfPair,h,h']
    refine ⟨hp.1.congr he.symm,?_⟩
    rw [hb ⟨hl.trans hlr,hr⟩,hb ⟨hl,hlr.trans hr⟩]
    exact hp.2.trans (integral_congr_ae he.symm)

theorem IntervalSolution.join {G c s q T B J} (hs : s ≤ q) (hT : q ≤ T)
    (h₁ : IntervalSolution G c s q B J) (h₂ : IntervalSolution G c q T B J) : IntervalSolution G c s T B J := by
  have hclosed := Icc_union_Icc_eq_Icc hs hT
  have hopen := Ioc_union_Ioc_eq_Ioc hs hT
  constructor
  · rw [←hclosed,continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨h₁.continuous,h₂.continuous⟩
  · rw [←hopen]
    exact (h₁.currentL2.add_measure h₂.currentL2).mono_measure (Measure.restrict_union_le _ _)
  · rw [←hopen,ae_restrict_union_iff]
    exact ⟨h₁.graph,h₂.graph⟩
  · intro F K hg l r hl hlr hr
    by_cases h : r ≤ q
    · exact h₁.faraday F K hg l r hl hlr h
    by_cases h' : q ≤ l
    · exact h₂.faraday F K hg l r h' hlr hr
    have hlq := le_of_lt (lt_of_not_ge h')
    have hqr := le_of_lt (lt_of_not_ge h)
    obtain ⟨hi,he⟩ := h₁.faraday F K hg l q hl hlq le_rfl
    obtain ⟨hj,hf⟩ := h₂.faraday F K hg q r le_rfl hqr hr
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mpr hi) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hqr).mpr hj)
    rw [intervalIntegral.integral_of_le hlq,intervalIntegral.integral_of_le hqr,intervalIntegral.integral_of_le hlr] at hsum
    refine ⟨Ioc_union_Ioc_eq_Ioc hlq hqr ▸ hi.union hj,?_⟩
    linarith only [he,hf,hsum]

/-- Consecutive unit intervals cover the complete physical time domain, including the
Faraday identity for tests whose time interval crosses several joining times. -/
theorem solution_of_unit_intervals {G c B J} (h : ∀ n : ℕ, IntervalSolution G c n (n+1) B J) :
    Solution G c B J := by
  have hN (n : ℕ) : IntervalSolution G c 0 (n+1) B J := by
    induction n with
    | zero => simpa using h 0
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ)+1 := by positivity
      simpa only [Nat.cast_succ] using ih.join hn (by linarith : (n:ℝ)+1 ≤ n+1+1) (by simpa only [Nat.cast_succ] using h (n+1))
  constructor
  · intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt t
    have hn' : t < (n:ℝ)+1 := by linarith only [hn]
    apply ((hN n).continuous t ⟨ht,hn'.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hn'))
  · intro T hT
    obtain ⟨n,hn⟩ := exists_nat_gt T
    rw [←restrict_Ioc_eq_restrict_Icc]
    exact (hN n).currentL2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right (by linarith only [hn])) (le_refl volume))
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hgraph (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) ((n:ℝ)+1) → CurlGraph G (B t) (J t) := by
      apply (ae_restrict_iff' measurableSet_Icc).mp
      rw [←restrict_Ioc_eq_restrict_Icc]
      exact (hN n).graph
    filter_upwards [ae_all_iff.mpr hgraph] with t ht
    intro h₀
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ht n ⟨h₀,by linarith only [hn]⟩
  · intro F K hg s t hs hst
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact (hN n).faraday F K hg s t hs hst (by linarith only [hn])

end Cowling.Weak
