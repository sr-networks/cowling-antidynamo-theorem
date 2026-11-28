module

public import Cowling.WeakMagneticPullback
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Cowling.Weak

/-- Small Lipschitz perturbations of the identity have a uniform bound on
the volume of preimages, independent of the particular displacement. -/
theorem near_identity_volume_bound :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ {V : E 3 → E 3}, LipschitzWith d V →
      Measure.map (fun x => x+V x) volume ≤ (2 : ℝ≥0∞) • volume := by
  let A := ContinuousLinearMap.id ℝ (E 3)
  have hm : ((1/2 : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal |A.det| := by norm_num [A,ContinuousLinearMap.det]
  obtain ⟨d,h,hd⟩ := ((mul_le_addHaar_image_of_lt_det (volume : Measure (E 3)) A hm).and self_mem_nhdsWithin).exists
  refine ⟨d,hd,?_⟩
  intro V hV
  let g := fun x : E 3 => x+V x
  have hg : Continuous g := continuous_id.add hV.continuous
  apply Measure.le_iff.mpr
  intro s hs
  have ha : ApproximatesLinearOn g A (g ⁻¹' s) d := by
    intro x _ y _
    have he : g x-g y-A (x-y) = V x-V y := by dsimp [g,A]; abel
    rw [he]
    exact lipschitzWith_iff_norm_sub_le.mp hV _ _
  have hhalf := (h _ _ ha).trans (measure_mono (image_preimage_subset g s))
  rw [Measure.map_apply hg.measurable hs,Measure.smul_apply,smul_eq_mul]
  calc
    volume (g ⁻¹' s) = 2*(((1/2 : ℝ≥0) : ℝ≥0∞)*volume (g ⁻¹' s)) := by
      rw [←mul_assoc]
      norm_num [ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    _ ≤ _ := mul_le_mul_right hhalf (2:ℝ≥0∞)

theorem field_toLp_energy {f : E 3 → E 3} (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖^2) = ‖hf.toLp f‖^2 := by
  rw [←field_energy_integral]
  exact integral_congr_ae (hf.coeFn_toLp.symm.mono (fun x hx => congrArg (fun v : E 3 => ‖v‖^2) hx))

/-- Composition with a map of uniformly bounded volume distortion is bounded
in the physical magnetic norm. The constant here suffices for approximation. -/
theorem deformed_field_norm {g f : E 3 → E 3} (hg : Continuous g)
    (hvol : Measure.map g volume ≤ (2:ℝ≥0∞) • volume) (hf : MemLp f 2 volume) :
    ∃ h : MemLp (f ∘ g) 2 volume, ‖h.toLp _‖ ≤ 2*‖hf.toLp _‖ := by
  have hm := hf.of_measure_le_smul (by norm_num : (2:ℝ≥0∞) ≠ ∞) hvol
  have h := hm.comp_of_map hg.measurable.aemeasurable
  refine ⟨h,?_⟩
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have htwo := hi.smul_measure (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  have he : (∫ x, ‖(f ∘ g) x‖^2) = ∫ x, ‖f x‖^2 ∂Measure.map g volume :=
    (integral_map hg.measurable.aemeasurable ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).aestronglyMeasurable).symm
  have hsq := integral_mono_measure hvol (ae_of_all _ (fun x => sq_nonneg ‖f x‖)) htwo
  rw [integral_smul_measure,←he,field_toLp_energy h,field_toLp_energy hf] at hsq
  norm_num only [ENNReal.toReal_ofNat,smul_eq_mul] at hsq
  nlinarith only [hsq,sq_nonneg ‖hf.toLp f‖,norm_nonneg (h.toLp (f ∘ g)),norm_nonneg (hf.toLp f)]

/-- Compactly supported continuous reference fields change by arbitrarily
little in the magnetic norm when every point is moved by a sufficiently small distance. -/
theorem compact_field_displacement {f : E 3 → E 3} (hk : HasCompactSupport f) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {V : E 3 → E 3}, Continuous V → (∀ x, ‖V x‖ ≤ δ) →
      ∃ h : MemLp (fun x => f (x+V x)-f x) 2 volume, ‖h.toLp _‖ ≤ ε := by
  classical
  obtain ⟨R,hR,hball⟩ := hk.isBounded.exists_pos_norm_le
  let S := closedBall (0:E 3) (R+1)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hI : MemLp (S.indicator (fun _ => (1:ℝ))) 2 volume := memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr (measure_closedBall_lt_top.ne))
  let I := hI.toLp (S.indicator (fun _ => (1:ℝ)))
  let a := ε/(‖I‖+1)
  have ha : 0 < a := div_pos hε (by positivity)
  obtain ⟨q,hq,hclose⟩ := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hf) a ha
  refine ⟨min (q/2) 1,lt_min (half_pos hq) zero_lt_one,?_⟩
  intro V hV hn
  let F := fun x => f (x+V x)-f x
  have hF : Continuous F := (hf.comp (continuous_id.add hV)).sub hf
  have hb (x) : ‖F x‖ ≤ a*‖S.indicator (fun _ => (1:ℝ)) x‖ := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,norm_one,mul_one]
      apply le_of_lt
      change ‖f (x+V x)-f x‖ < a
      rw [←dist_eq_norm]
      apply hclose
      rw [dist_eq_norm,add_sub_cancel_left]
      exact ((hn x).trans (min_le_left ..)).trans_lt (half_lt_self hq)
    · have hnx : R+1 < ‖x‖ := by simpa [S,mem_closedBall,dist_zero_right,not_le] using hx
      have hx₀ : f x = 0 := by
        by_contra h
        linarith only [hball x (subset_tsupport _ h),hnx]
      have hy₀ : f (x+V x) = 0 := by
        by_contra h
        have hsum := norm_sub_le (x+V x) (V x)
        rw [add_sub_cancel_right] at hsum
        linarith only [hball (x+V x) (subset_tsupport _ h),hsum,hnx,(hn x).trans (min_le_right ..)]
      simp [F,hx₀,hy₀,indicator_of_notMem hx]
  have hmem : MemLp F 2 volume := (hI.norm.const_mul a).mono' hF.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hmem,?_⟩
  have hnorm : ‖hmem.toLp F‖ ≤ a*‖I‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hmem.coeFn_toLp,hI.coeFn_toLp] with x hx hi
    change ‖hmem.toLp F x‖ ≤ a*‖hI.toLp _ x‖
    rw [hx,hi]
    exact hb x
  have heq : a*(‖I‖+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hnorm,heq,ha,show a*(‖I‖+1) = a*‖I‖+a by ring]

end Cowling.Weak
