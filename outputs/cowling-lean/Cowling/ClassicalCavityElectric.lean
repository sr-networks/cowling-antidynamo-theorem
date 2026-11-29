module

public import Cowling.ClassicalCavityCorrection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- This clockwise quarter turn converts a planar divergence correction into
an electric field with the prescribed scalar curl. -/
def cavityRotation : E 2 →L[ℝ] E 2 :=
  (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) -
  (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

theorem cavity_rotation_apply (v : E 2) : cavityRotation v = !₂[v 1,-v 0] := by
  ext i
  fin_cases i <;> simp [cavityRotation]

theorem cavity_rotation_inner (u v : E 2) :
    inner ℝ (cavityRotation u) (cavityRotation v) = inner ℝ u v := by
  simp [cavity_rotation_apply,inner_eq_dot,dot,Fin.sum_univ_two,add_comm]

theorem cavity_rotation_norm (v : E 2) : ‖cavityRotation v‖ = ‖v‖ := by
  have h := cavity_rotation_inner v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Extending the correction by zero gives a whole-plane square-integrable
field. Its distributional curl is exactly the prescribed source in the cavity.
The identity for tests crossing the wall rules out a boundary distribution. -/
theorem smooth_cavity_curl_correction {D : Set (E 2)} (ho : IsOpen D) (hbd : Bornology.IsBounded D)
    (hc : IsConnected D) (hw : Weak.SmoothBoundary D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E 2 → ℝ) (M : ℝ), 0 ≤ M → IntegrableOn f D →
      (∀ᵐ x ∂volume.restrict D, |f x| ≤ M) → (∫ x in D, f x) = 0 →
      ∃ W : E 2 → E 2, MemLp W 2 volume ∧ (∀ x ∉ D, W x = 0) ∧
        (eLpNorm W 2 volume).toReal ≤ C*M ∧ ∀ φ : CavityProbe,
          (∫ x in D, inner ℝ (W x) (cavityRotation (gradient φ x))) = (∫ x in D, f x*φ x) ∧
          (∫ x, inner ℝ (W x) (cavityRotation (gradient φ x))) = ∫ x in D, f x*φ x := by
  obtain ⟨C,hC,h⟩ := smooth_cavity_divergence_correction ho hbd hc hw
  refine ⟨C,hC,?_⟩
  intro f M hM hf hb hz
  obtain ⟨V,hV,hp⟩ := h f M hM hf hb hz
  let U := fun x => cavityRotation (V x)
  let W := D.indicator U
  have hU : MemLp U 2 (volume.restrict D) :=
    (Lp.memLp V).mono (cavityRotation.continuous.comp_aestronglyMeasurable (Lp.memLp V).aestronglyMeasurable)
      (ae_of_all _ (fun x => (cavity_rotation_norm (V x)).le))
  have hW : MemLp W 2 volume := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hU
  have hn : eLpNorm U 2 (volume.restrict D) = eLpNorm (fun x => V x) 2 (volume.restrict D) :=
    eLpNorm_congr_norm_ae hU.aestronglyMeasurable (Lp.memLp V).aestronglyMeasurable (ae_of_all _ (fun x => cavity_rotation_norm (V x)))
  refine ⟨W,hW,fun x hx => indicator_of_notMem hx U,?_,?_⟩
  · change (eLpNorm (D.indicator U) 2 volume).toReal ≤ _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet,hn,←Lp.norm_def]
    exact hV
  intro φ
  have hpair : (fun x => inner ℝ (W x) (cavityRotation (gradient φ x))) =
      D.indicator (fun x => inner ℝ (V x) (gradient φ x)) := by
    funext x
    by_cases hx : x ∈ D
    · simp only [W,U,indicator_of_mem hx,cavity_rotation_inner]
    · simp [W,hx]
  constructor
  · refine (setIntegral_congr_fun ho.measurableSet (fun x hx => ?_)).trans (hp φ)
    exact (congrFun hpair x).trans (indicator_of_mem hx _)
  · rw [hpair,integral_indicator ho.measurableSet]
    exact hp φ

end Cowling
