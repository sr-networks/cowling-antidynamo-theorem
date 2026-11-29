module

public import Cowling.ClassicalVacuumSmoothingDecay
public import Cowling.SpatialSmoothing
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Classical ENNReal
namespace Cowling

/-- The approximation radius in the whole-space Hilbert norm also controls
the error measured on any designated subregion. -/
theorem spatial_smoothing_restricted_error {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Lp F 2 (volume : Measure (E n))) {g : E n → F} (hg : MemLp g 2 volume) {ε : ℝ}
    (h : ‖hg.toLp g-f‖ ≤ ε) (G : Set (E n)) :
    eLpNorm (fun x => g x-f x) 2 (volume.restrict G) ≤ ENNReal.ofReal ε := by
  have he : (hg.toLp g-f : Lp F 2 volume) =ᵐ[volume] fun x => g x-f x := by
    filter_upwards [Lp.coeFn_sub (hg.toLp g) f,hg.coeFn_toLp] with x hx hy; rw [hx,Pi.sub_apply,hy]
  calc _ ≤ eLpNorm (fun x => g x-f x) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
       _ = ‖hg.toLp g-f‖ₑ := (eLpNorm_congr_ae he.symm).trans (Lp.enorm_def _).symm
       _ ≤ _ := by rw [←ofReal_norm]; exact ENNReal.ofReal_le_ofReal h

/-- A compact Dirichlet core lies at a positive distance from the vacuum.
Convolving its variational extension therefore gives globally smooth
harmonic profiles with arbitrarily small local errors in both value and
gradient. The value error can be measured on any bounded measurable set,
and the gradient error is measured over all of space. -/
theorem vacuum_smoothing_from_inner_core {G K : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hK : IsCompact K) (hKG : K ⊆ G) {T : Set (E 5)} (hT : MeasurableSet T) (hbT : Bornology.IsBounded T)
    {f u J} (h : VacuumEnergyExtension ⟨Kᶜ,hK.isClosed.isOpen_compl⟩ f u J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E 5 → ℝ, ContDiff ℝ ∞ v ∧ VacuumHarmonicExtension (closure G)ᶜ v v ∧
      eLpNorm (fun x => v x-u x) 2 (volume.restrict T) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun x => gradient v x-J x) 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨R,hR,rad⟩ := hbT.exists_pos_norm_le
  let S := closedBall (0 : E 5) (R+2)
  have ms : MeasurableSet S := measurableSet_closedBall
  have hS : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ..).measure_lt_top⟩
  have p2 : (2:ℝ≥0∞) ≤ VacuumPotentialExponent := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  have inLp : MemLp (S.indicator (u : E 5 → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict ms.nullMeasurableSet).mpr ((Lp.memLp u).restrict S |>.mono_exponent p2)
  let U := inLp.toLp _
  obtain ⟨r₁,hr₁,s₁⟩ := spatial_smoothing_radius U hε
  obtain ⟨r₂,hr₂,s₂⟩ := spatial_smoothing_radius J hε
  obtain ⟨r₃,hr₃,core⟩ := hK.exists_cthickening_subset_open ho hKG
  let r := min (min 1 r₃) (min r₁ r₂)
  have hr : 0 < r := lt_min (lt_min zero_lt_one hr₃) (lt_min hr₁ hr₂)
  let β : ContDiffBump (0 : E 5) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let κ := β.normed volume
  have hs : support κ = ball 0 r := β.support_normed_eq
  have smooth : ContDiff ℝ ∞ κ := β.contDiff_normed
  have cp : HasCompactSupport κ := β.hasCompactSupport_normed
  have mass : (∫ x, κ x) = 1 := β.integral_normed
  have nonneg := β.nonneg_normed (μ := volume)
  let v := vacuumSmooth u κ
  have hv : ContDiff ℝ ∞ v := vacuum_smooth_regular ((Lp.memLp u).locallyIntegrable (Fact.out : 1 ≤ VacuumPotentialExponent)) smooth cp
  have rad₀ : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have rad₃ : r ≤ r₃ := (min_le_left ..).trans (min_le_right ..)
  have profile : VacuumHarmonicExtension (closure G)ᶜ v v := h.smooth_exterior_harmonic hb smooth cp (by
    intro x hx
    have cover : tsupport (fun y => κ (x-y)) ⊆ closedBall x r := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      have m := hs ▸ (show x-y ∈ support κ from hy)
      simpa only [mem_closedBall,dist_comm y x,dist_eq_norm] using
        (show ‖x-y‖ < r by simpa only [mem_ball,dist_zero_right] using m).le
    intro y hy hcore
    have i := Metric.mem_cthickening_of_dist_le x y r₃ K hcore (((dist_comm x y) ▸ (show dist y x ≤ r from cover hy)).trans rad₃)
    exact hx (subset_closure (core i)))
  obtain ⟨g₁,err₁⟩ := s₁ κ smooth cp nonneg mass (hs ▸ ball_subset_ball ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨g₂,err₂⟩ := s₂ κ smooth cp nonneg mass (hs ▸ ball_subset_ball ((min_le_right ..).trans (min_le_right ..)))
  have val (x) (hx : x ∈ T) : v x = spatialSmooth κ (U : E 5 → ℝ) x := by
    change (∫ y, u y*κ (x-y)) = (∫ y, κ (x-y)*U y)
    apply integral_congr_ae
    filter_upwards [inLp.coeFn_toLp] with y he
    change U y = _ at he
    by_cases hz : κ (x-y) = 0
    · simp only [hz,zero_mul,mul_zero]
    · have m := hs ▸ (show x-y ∈ support κ from hz)
      have close : ‖x-y‖ < r := by simpa only [mem_ball,dist_zero_right] using m
      have mem : y ∈ S := by
        change dist y 0 ≤ R+2
        rw [dist_zero_right]
        have bound := norm_sub_le x (x-y)
        rw [sub_sub_cancel] at bound
        linarith only [rad x hx,bound,close,rad₀]
      rw [he,indicator_of_mem mem,mul_comm]
  have gr (x) : gradient v x = spatialSmooth κ (J : E 5 → E 5) x := by
    ext i
    have int : Integrable (fun y => κ (x-y) • J y) := cp.convolutionExists_right (lsmul ℝ ℝ).flip
      ((Lp.memLp J).locallyIntegrable (by norm_num)) smooth.continuous x
    change spatialPartial i v x = (EuclideanSpace.proj i : E 5 →L[ℝ] ℝ) (∫ y, κ (x-y) • J y)
    rw [show spatialPartial i v x = _ from h.smooth_gradient smooth cp x i,
      ←(EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).integral_comp_comm int]
    rfl
  refine ⟨v,hv,profile,?_,?_⟩
  · have he : (fun x => v x-u x) =ᵐ[volume.restrict T] fun x => spatialSmooth κ (U : E 5 → ℝ) x-U x := by
      filter_upwards [ae_restrict_mem hT,ae_restrict_of_ae inLp.coeFn_toLp] with x hx he
      have mem : x ∈ S := by
        change dist x 0 ≤ R+2; rw [dist_zero_right]; linarith only [rad x hx]
      change U x = _ at he
      rw [val x hx,he,indicator_of_mem mem]
    rw [eLpNorm_congr_ae he]
    exact spatial_smoothing_restricted_error U g₁ err₁ T
  · simp_rw [gr]
    simpa only [Measure.restrict_univ] using spatial_smoothing_restricted_error J g₂ err₂ univ

end Cowling
