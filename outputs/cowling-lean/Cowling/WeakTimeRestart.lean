module

public import Cowling.WeakTimeCorrelation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Restarting the evolution uses the original coefficients at the translated time. -/
def Coefficients.after (c : Coefficients) (s : ℝ) : Coefficients :=
  ⟨fun z => c.eta (z.1+s,z.2),fun z => c.a (z.1+s,z.2),fun z => c.vz (z.1+s,z.2),fun z => c.omega (z.1+s,z.2)⟩

theorem positive_time_translation {s : ℝ} (hs : 0 ≤ s) : QuasiMeasurePreserving
    (fun r : ℝ => r+s) (volume.restrict (Ici 0)) (volume.restrict (Ici 0)) := by
  have h : MeasurePreserving (fun r : ℝ => r+s) (volume.restrict (Ici 0)) (volume.restrict (Ici s)) := by
    simpa only [preimage_add_const_Ici,sub_self] using
      (measurePreserving_add_right volume s).restrict_preimage (measurableSet_Ici (a := s))
  exact h.quasiMeasurePreserving.mono_right (Measure.restrict_mono (Ici_subset_Ici.mpr hs) (le_refl volume)).absolutelyContinuous

/-- Translation by a nonnegative time preserves the original admissibility bounds. -/
theorem admissible_after {G : Set (E 3)} {a M L s : ℝ} {c : Coefficients}
    (hc : Admissible G c a M L) (hs : 0 ≤ s) : Admissible G (c.after s) a M L := by
  have h := positive_time_translation hs
  have hp := h.prodMap (MeasurePreserving.id (volume.restrict G)).quasiMeasurePreserving
  have hscalar (f : ℝ × E 3 → ℝ) (hf : MeasurableAxisScalar G f) :
      MeasurableAxisScalar G (fun z => f (z.1+s,z.2)) :=
    ⟨hf.1.comp_quasiMeasurePreserving hp,h.ae hf.2⟩
  exact ⟨hscalar _ hc.1,hscalar _ hc.2.1,hscalar _ hc.2.2.1,hscalar _ hc.2.2.2.1,
    h.ae hc.2.2.2.2.1,h.ae hc.2.2.2.2.2.1,h.ae hc.2.2.2.2.2.2⟩

/-- A weak solution restarted at any nonnegative time satisfies the complete global
Faraday law, with the same tests and with translated coefficients. -/
theorem Solution.after {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {s : ℝ} (hs : 0 ≤ s) :
    Solution G (c.after s) (fun r => B (r+s)) (fun r => J (r+s)) := by
  refine ⟨sol.continuous.comp (continuous_id.add_const s).continuousOn (fun r hr => add_nonneg hr hs),
    ?_,(positive_time_translation hs).ae sol.graph,?_⟩
  · intro T hT
    have h : MeasurePreserving (fun r : ℝ => r+s) (volume.restrict (Icc 0 T)) (volume.restrict (Icc s (T+s))) := by
      simpa only [preimage_add_const_Icc,sub_self,add_sub_cancel_right] using
        (measurePreserving_add_right volume s).restrict_preimage (measurableSet_Icc (a := s) (b := T+s))
    exact ((sol.currentL2 (T+s) (by linarith)).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc_left hs) (le_refl volume))).comp_measurePreserving h
  · intro F K hg l r hl hlr
    have h : MeasurePreserving (fun u : ℝ => u+s) (volume.restrict (Ioc l r)) (volume.restrict (Ioc (l+s) (r+s))) := by
      simpa only [preimage_add_const_Ioc,add_sub_cancel_right] using
        (measurePreserving_add_right volume s).restrict_preimage (measurableSet_Ioc (a := l+s) (b := r+s))
    have he : MeasurableEmbedding (fun u : ℝ => u+s) := (MeasurableEquiv.addRight s).measurableEmbedding
    obtain ⟨hi,hp⟩ := sol.faraday F K hg (l+s) (r+s) (add_nonneg hl hs) (by linarith)
    exact ⟨(h.integrable_comp_emb he).mpr hi,hp.trans (h.integral_comp he (emfPair G c B J K)).symm⟩

end Cowling.Weak
