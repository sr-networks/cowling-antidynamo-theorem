module

public import Cowling.ClassicalPowerWindow

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Integrating a signed quantity against an interior wall cutoff is bounded
by its nonnegative majorant on the conductor. -/
theorem RegularWallFunction.cut_integral_le {G : Set (E 5)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {a : ℝ} (ha : 0 < a) {f g : E 5 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hpos : ∀ x ∈ G, 0 ≤ g x) (hfg : ∀ x ∈ G, f x ≤ g x) :
    (∫ x, wallLayerCut ρ.value a x*f x) ≤ ∫ x in G, g x := by
  have hint := (hg.continuousOn.integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set (subset_closure (s := G))
  rw [←integral_indicator ho.measurableSet]
  apply integral_mono (((wall_layer_cut_regular ρ.smooth a).continuous.mul hf).integrable_of_hasCompactSupport (ρ.layer_cut_support hb ha.le).mul_right)
    ((integrable_indicator_iff ho.measurableSet).mpr hint)
  intro x
  change wallLayerCut ρ.value a x * f x ≤ G.indicator g x
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (hfg x hx) (Real.smoothTransition.nonneg _)).trans
      (mul_le_of_le_one_left (hpos x hx) (Real.smoothTransition.le_one _))
  · have hn : 0 ≤ ρ.value x := le_of_not_gt (fun h => hx ((ρ.inside x).mpr h))
    have hz : wallLayerCut ρ.value a x = 0 := Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hn)
    rw [hz,zero_mul,indicator_of_notMem hx]

/-- The derivative falling on a cutoff in a thin wall layer costs at most the
first-order bulk norm. The constant is uniform as the layer shrinks, including
the layers on the walls of all cavities. -/
theorem RegularWallFunction.weighted_layer_gradient {G : Set (E 5)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ {a : ℝ}, 0 < a → 1 ≤ a*m →
      ∀ {f : E 5 → ℝ}, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) →
      (∫ x, wallLayerDensity ρ.value a x*f x) ≤ C*(∫ x in G, f x+‖gradient f x‖) := by
  obtain ⟨m,hm,hcollar⟩ := ρ.gradient_collar hb
  let V := gradient ρ.value
  have hV : ContDiff ℝ 1 V := (cartesian_gradient_smooth ρ.smooth).of_le (by simp)
  obtain ⟨u,hu⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hV.continuous.continuousOn
  obtain ⟨v,hv⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (cartesian_divergence_continuous hV).continuousOn
  let B := max 1 (max u v)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨m,B/m,hm,div_pos hB hm,?_⟩
  intro a ha ham f hf hpos
  let w := wallLayerDensity ρ.value a
  let X (x : E 5) := f x • V x
  have hX : ContDiff ℝ 1 X := hf.smul hV
  have hw : Continuous w := wall_layer_density_continuous ρ.smooth a
  have hk : HasCompactSupport w := hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (ρ.layer_density_support ho ha)
  have wi := (hw.mul hf.continuous).integrable_of_hasCompactSupport (μ := volume) hk.mul_right
  have hmI : m*(∫ x, w x*f x) ≤ ∫ x, wallLayerSlope ρ.value a x*inner ℝ (V x) (X x) := by
    rw [←integral_const_mul]
    have eq (x : E 5) : wallLayerSlope ρ.value a x*inner ℝ (V x) (X x) = (w x*f x)*‖V x‖ := by
      rw [show X x = _ from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
      dsimp only [w,wallLayerDensity,V]
      ring
    simp only [eq]
    apply integral_mono (wi.const_mul m) (((hw.mul hf.continuous).mul hV.continuous.norm).integrable_of_hasCompactSupport hk.mul_right.mul_right)
    intro x
    by_cases hz : wallLayerSlope ρ.value a x = 0
    · simp [w,wallLayerDensity,hz]
    · have h0 : 0 ≤ w x*f x := mul_nonneg (mul_nonneg (wall_layer_slope_nonneg _ ha.le _) (norm_nonneg _)) (hpos _)
      exact (mul_comm m _).le.trans (mul_le_mul_of_nonneg_left (ρ.active_gradient ho ha ham hcollar hz) h0)
  have normv (x : E 5) (hx : x ∈ G) : ‖V x‖ ≤ B := (hu x (subset_closure hx)).trans ((le_max_left u v).trans (le_max_right ..))
  have divv (x : E 5) (hx : x ∈ G) : divergence V x ≤ B :=
    (le_abs_self _).trans ((hv x (subset_closure hx)).trans ((le_max_right u v).trans (le_max_right ..)))
  have Xbound (x : E 5) (hx : x ∈ G) : divergence X x ≤ B*(f x+‖gradient f x‖) := by
    rw [cartesian_divergence_smul (hf.differentiable (by decide) x) (hV.differentiable (by decide) x),mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left (divv x hx) (hpos x)).trans_eq (mul_comm ..))
      ((real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (normv x hx) (norm_nonneg _)))
  have hcut := ρ.cut_integral_le ho hb ha (cartesian_divergence_continuous hX)
    (continuous_const.mul (hf.continuous.add (cartesian_gradient_continuous hf).norm))
    (fun x _ => mul_nonneg hB.le (add_nonneg (hpos x) (norm_nonneg _))) Xbound
  change (∫ x, wallLayerCut ρ.value a x * divergence X x) ≤ ∫ x in G, B * (f x + ‖gradient f x‖) at hcut
  rw [←ρ.layer_flux hb ha hX,integral_const_mul] at hcut
  have h := hmI.trans hcut
  calc _ = (m*(∫ x, w x*f x))/m := by rw [mul_comm m,mul_div_cancel_right₀ _ hm.ne']
       _ ≤ (B*(∫ x in G, f x+‖gradient f x‖))/m := div_le_div_of_nonneg_right h hm.le
       _ = _ := by ring

/-- The compactly supported cutoff of a nonnegative smooth scalar has a uniform
whole-space gradient bound in terms of its conductor data alone. -/
theorem RegularWallFunction.sobolev_cut_gradient {G : Set (E 5)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ {a : ℝ}, 0 < a → 1 ≤ a*m →
      ∀ {f : E 5 → ℝ}, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x) →
      (∫ x, ‖gradient (fun y => wallLayerCut ρ.value a y*f y) x‖) ≤ C*(∫ x in G, f x+‖gradient f x‖) := by
  obtain ⟨m,C,hm,hC,bound⟩ := ρ.weighted_layer_gradient ho hb
  refine ⟨m,1+C,hm,by linarith,?_⟩
  intro a ha ham f hf hpos
  let χ := wallLayerCut ρ.value a
  let w := wallLayerDensity ρ.value a
  let F (x : E 5) := χ x*f x
  have hχ : ContDiff ℝ 1 χ := (wall_layer_cut_regular ρ.smooth a).of_le (by simp)
  have hk := ρ.layer_cut_support hb ha.le
  have hF : ContDiff ℝ 1 F := hχ.mul hf
  have hKF : HasCompactSupport F := hk.mul_right
  have hKW : HasCompactSupport w := hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (ρ.layer_density_support ho ha)
  have hWI : Integrable (fun x => w x*f x) := ((wall_layer_density_continuous ρ.smooth a).mul hf.continuous).integrable_of_hasCompactSupport
    hKW.mul_right
  have hχI : Integrable (fun x => χ x * ‖gradient f x‖) volume := (hχ.continuous.mul (cartesian_gradient_continuous hf).norm).integrable_of_hasCompactSupport (μ := volume) hk.mul_right
  have hgI : Integrable (fun x => ‖gradient F x‖) := by
    have e (x : E 5) : ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by rw [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map]
    simp only [e]
    exact ((hF.continuous_fderiv (by decide)).integrable_of_hasCompactSupport (μ := volume) (hKF.fderiv ℝ)).norm
  have point (x : E 5) : ‖gradient F x‖ ≤ χ x*‖gradient f x‖+w x*f x := by
    have grad : gradient F x = χ x • gradient f x+f x • gradient χ x := by
      ext i
      change fderiv ℝ (fun y => χ y*f y) x _ = χ x*(fderiv ℝ f x _)+f x*(fderiv ℝ χ x _)
      simp [fderiv_fun_mul (hχ.differentiable (by decide) x) (hf.differentiable (by decide) x),add_apply]
    rw [grad]
    apply (norm_add_le ..).trans
    have hxχ : 0 ≤ χ x := Real.smoothTransition.nonneg _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hxχ,Real.norm_of_nonneg (hpos x),
      show gradient χ x = _ from wall_layer_derivative ρ.smooth a x,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (wall_layer_slope_nonneg _ ha.le _)]
    dsimp only [w,wallLayerDensity]
    exact le_of_eq (by ring)
  have h := integral_mono hgI (hχI.add hWI) point
  change (∫ x, ‖gradient F x‖) ≤ ∫ x, χ x*‖gradient f x‖+w x*f x at h
  rw [integral_add hχI hWI] at h
  have c := ρ.cut_integral_le ho hb ha (cartesian_gradient_continuous hf).norm
    (hf.continuous.add (cartesian_gradient_continuous hf).norm)
    (fun x _ => add_nonneg (hpos x) (norm_nonneg _)) (fun x _ => le_add_of_nonneg_left (hpos x))
  change (∫ x, χ x * ‖gradient f x‖) ≤ ∫ x in G, f x + ‖gradient f x‖ at c
  exact h.trans ((add_le_add c (bound ha ham hf hpos)).trans_eq (by ring))

end Cowling
