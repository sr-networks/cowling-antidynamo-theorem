module

public import Cowling.ClassicalWallDefiningFunction
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

theorem cartesian_divergence_continuous {n : ℕ} {V : E n → E n} (hV : ContDiff ℝ 1 V) :
    Continuous (divergence V) := by
  apply continuous_finsetSum
  intro i _
  have hc := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp hV
  exact (hc.continuous_fderiv (by decide)).clm_apply continuous_const

theorem cartesian_gradient_smooth {n : ℕ} {f : E n → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  apply (contDiff_piLp 2).mpr
  exact fun i => (h.fderiv_right (by simp)).clm_apply contDiff_const

/-- Whole-space integration by parts pairs the divergence of a continuously
differentiable vector field with any compactly supported scalar test. -/
theorem cartesian_divergence_pair {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    {V : E n → E n} (hV : ContDiff ℝ 1 V) :
    (∫ x, f x*divergence V x) = -(∫ x, inner ℝ (gradient f x) (V x)) := by
  let v (i : Fin n) := fun x => V x i
  have hv (i) : ContDiff ℝ 1 (v i) := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp hV
  have h₁ (i) : Integrable (fun x => f x*spatialPartial i (v i) x) volume :=
    (hf.continuous.mul (((hv i).continuous_fderiv (by decide)).clm_apply continuous_const)).integrable_of_hasCompactSupport hk.mul_right
  have h₂ (i) : Integrable (fun x => spatialPartial i f x*v i x) volume :=
    (((hf.continuous_fderiv (by decide)).clm_apply continuous_const).mul (hv i).continuous).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_right
  have he (i) : (∫ x, f x*spatialPartial i (v i) x) = -(∫ x, spatialPartial i f x*v i x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₂ i) (h₁ i)
      ((hf.continuous.mul (hv i).continuous).integrable_of_hasCompactSupport hk.mul_right)
      (fun x _ => hf.differentiable (by decide) x) (fun x _ => (hv i).differentiable (by decide) x)
  have hinner (x) : inner ℝ (gradient f x) (V x) = ∑ i, spatialPartial i f x*v i x := by
    rw [inner_eq_dot]; rfl
  simp_rw [hinner,divergence,Finset.mul_sum]
  change (∫ x, ∑ i, f x*spatialPartial i (v i) x) = _
  rw [integral_finsetSum _ (fun i _ => h₁ i),integral_finsetSum _ (fun i _ => h₂ i)]
  simp_rw [he,Finset.sum_neg_distrib]

/-- The smooth cutoff converges to the conductor indicator from the inside.
Its negative derivative produces a nonnegative density near the wall. -/
def wallLayerCut {n : ℕ} (f : E n → ℝ) (a : ℝ) (x : E n) : ℝ := Real.smoothTransition (-a*f x)

def wallLayerSlope {n : ℕ} (f : E n → ℝ) (a : ℝ) (x : E n) : ℝ :=
  a*deriv Real.smoothTransition (-a*f x)

def wallLayerDensity {n : ℕ} (f : E n → ℝ) (a : ℝ) (x : E n) : ℝ :=
  wallLayerSlope f a x*‖gradient f x‖

theorem wall_layer_cut_regular {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (wallLayerCut f a) := Real.smoothTransition.contDiff.comp (contDiff_const.mul hf)

theorem wall_layer_derivative {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : E n) :
    gradient (wallLayerCut f a) x = -wallLayerSlope f a x • gradient f x := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  rw [map_smul,cartesian_gradient_dual,cartesian_gradient_dual]
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) (-a*f x)
  have h := hs.hasDerivAt.comp_hasFDerivAt x (((hf.differentiable (by simp) x).hasFDerivAt).const_mul (-a))
  change fderiv ℝ (fun z => Real.smoothTransition (-a*f z)) x = _
  simpa only [wallLayerSlope,Function.comp_def,smul_smul,mul_neg,neg_mul,mul_comm] using h.fderiv

theorem wall_layer_slope_nonneg {n : ℕ} (f : E n → ℝ) {a : ℝ} (ha : 0 ≤ a) (x : E n) :
    0 ≤ wallLayerSlope f a x := mul_nonneg ha (Real.smoothTransition.monotone.deriv_nonneg)

theorem wall_layer_density_continuous {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    Continuous (wallLayerDensity f a) :=
  (continuous_const.mul ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by decide) |>.comp
    (continuous_const.mul hf.continuous))).mul (cartesian_gradient_smooth hf).continuous.norm

theorem wall_layer_support_strip {n : ℕ} (f : E n → ℝ) {a : ℝ} (ha : 0 < a) {x : E n}
    (h : wallLayerSlope f a x ≠ 0) : f x ≤ 0 ∧ |f x| ≤ a⁻¹ := by
  have hz : deriv Real.smoothTransition (-a*f x) ≠ 0 := fun he => h (by simp only [wallLayerSlope,he,mul_zero])
  have h₀ : 0 ≤ -a*f x := by
    by_contra! hn
    have he : Real.smoothTransition =ᶠ[𝓝 (-a*f x)] fun _ => 0 :=
      (gt_mem_nhds hn).mono (fun _ h => Real.smoothTransition.zero_of_nonpos (le_of_lt h))
    exact hz (he.deriv_eq.trans (deriv_const ..))
  have h₁ : -a*f x ≤ 1 := by
    by_contra! hn
    have he : Real.smoothTransition =ᶠ[𝓝 (-a*f x)] fun _ => 1 :=
      (lt_mem_nhds hn).mono (fun _ h => Real.smoothTransition.one_of_one_le (le_of_lt h))
    exact hz (he.deriv_eq.trans (deriv_const ..))
  have hfx := nonpos_of_mul_nonneg_right h₀ (neg_lt_zero.mpr ha)
  refine ⟨hfx,?_⟩
  rw [abs_of_nonpos hfx,←one_div,le_div_iff₀ ha]
  linarith only [h₁,mul_comm a (f x)]

theorem RegularWallFunction.closed_inside {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G) (ho : IsOpen G) (x : E n) :
    x ∈ closure G ↔ ρ.value x ≤ 0 := by
  constructor
  · intro hx
    by_cases h : x ∈ G
    · exact ((ρ.inside x).mp h).le
    · exact ((ρ.wall x).mp (ho.frontier_eq.symm ▸ ⟨hx,h⟩)).le
  · intro hx
    rcases lt_or_eq_of_le hx with h|h
    · exact subset_closure ((ρ.inside x).mpr h)
    · exact frontier_subset_closure ((ρ.wall x).mpr h)

theorem RegularWallFunction.layer_cut_support {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (hb : Bornology.IsBounded G) {a : ℝ} (ha : 0 ≤ a) : HasCompactSupport (wallLayerCut ρ.value a) := by
  apply hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hn : 0 ≤ ρ.value x := le_of_not_gt (fun he => h (subset_closure ((ρ.inside x).mpr he)))
  exact hx (Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hn))

theorem RegularWallFunction.layer_density_support {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) {a : ℝ} (ha : 0 < a) : tsupport (wallLayerDensity ρ.value a) ⊆ closure G := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply (ρ.closed_inside ho x).mpr
  exact (wall_layer_support_strip _ ha (fun hz => hx (by simp [wallLayerDensity,hz]))).1

/-- A uniformly thin inner layer has its defining gradient bounded away
from zero throughout the closure of any bounded regular conductor. -/
theorem RegularWallFunction.gradient_collar {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (hb : Bornology.IsBounded G) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ closure G, |ρ.value x| ≤ m → m ≤ ‖gradient ρ.value x‖ := by
  by_cases hne : (closure G).Nonempty
  · let v (x : E n) := |ρ.value x|+‖gradient ρ.value x‖
    have hc : Continuous v := ρ.smooth.continuous.abs.add (cartesian_gradient_smooth ρ.smooth).continuous.norm
    obtain ⟨z,hz,hmin⟩ := hb.isCompact_closure.exists_isMinOn hne hc.continuousOn
    have hp : 0 < v z := by
      by_cases hh : ρ.value z = 0
      · have hn : gradient ρ.value z ≠ 0 := fun h => ρ.regular z ((ρ.wall z).mpr hh) (by rw [←cartesian_gradient_dual,h,map_zero])
        simpa only [v,hh,abs_zero,zero_add] using norm_pos_iff.mpr hn
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hh) (norm_nonneg _)
    refine ⟨v z/2,half_pos hp,fun x hx hs => ?_⟩
    have h := hmin hx
    change v z ≤ |ρ.value x|+‖gradient ρ.value x‖ at h
    linarith
  · exact ⟨1,zero_lt_one,fun x hx => (hne ⟨x,hx⟩).elim⟩

/-- The gradient flux integrated across a smooth inner layer equals its
cutoff times the classical divergence. This identity holds for every
continuously differentiable ambient vector field. -/
theorem RegularWallFunction.layer_flux {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (hb : Bornology.IsBounded G) {a : ℝ} (ha : 0 < a) {V : E n → E n} (hV : ContDiff ℝ 1 V) :
    (∫ x, wallLayerSlope ρ.value a x*inner ℝ (gradient ρ.value x) (V x)) =
      ∫ x, wallLayerCut ρ.value a x*divergence V x := by
  rw [cartesian_divergence_pair ((wall_layer_cut_regular ρ.smooth a).of_le (by simp)) (ρ.layer_cut_support hb ha.le) hV]
  simp only [wall_layer_derivative ρ.smooth,real_inner_smul_left,neg_mul,integral_neg,neg_neg]

/-- The cutoff integrals converge to the conductor integral of the
divergence as the transition width tends to zero. -/
theorem RegularWallFunction.layer_divergence_limit {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {a : ℕ → ℝ} (hpos : ∀ k, 0 < a k) (ha : Tendsto a atTop atTop)
    {V : E n → E n} (hV : ContDiff ℝ 1 V) :
    Tendsto (fun k => ∫ x, wallLayerCut ρ.value (a k) x*divergence V x) atTop (𝓝 (∫ x in G, divergence V x)) := by
  have hc := cartesian_divergence_continuous hV
  have hbnd : Integrable (G.indicator (fun x => |divergence V x|)) volume :=
    (integrable_indicator_iff ho.measurableSet).mpr ((hc.abs.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
  rw [←integral_indicator ho.measurableSet]
  apply tendsto_integral_of_dominated_convergence _ (fun k => ((wall_layer_cut_regular ρ.smooth (a k)).continuous.mul hc).aestronglyMeasurable)
    hbnd
  · intro k
    filter_upwards with x
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx,Real.norm_eq_abs,Pi.mul_apply,abs_mul,wallLayerCut,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    · have hn := le_of_not_gt (fun h => hx ((ρ.inside x).mpr h))
      have hz : wallLayerCut ρ.value (a k) x = 0 := Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos k).le) hn)
      simp [hx,hz]
  · filter_upwards with x
    by_cases hx : x ∈ G
    · have hn := neg_pos.mpr ((ρ.inside x).mp hx)
      have hev := ha.eventually_ge_atTop ((-ρ.value x)⁻¹)
      refine tendsto_const_nhds.congr' (hev.mono (fun k hk => ?_))
      rw [indicator_of_mem hx]
      have he := mul_le_mul_of_nonneg_right hk hn.le
      rw [inv_mul_cancel₀ hn.ne'] at he
      change divergence V x = wallLayerCut ρ.value (a k) x*divergence V x
      rw [show wallLayerCut ρ.value (a k) x = 1 from Real.smoothTransition.one_of_one_le (by simpa only [mul_neg,neg_mul] using he),one_mul]
    · have hn := le_of_not_gt (fun h => hx ((ρ.inside x).mpr h))
      apply tendsto_const_nhds.congr
      intro k
      have hz : wallLayerCut ρ.value (a k) x = 0 := Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos k).le) hn)
      simp [hx,hz]

end Cowling
