module

public import Cowling.ClassicalConductorExtension
public import Cowling.ClassicalLaplacianEquation

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A common bound controls the value and every Cartesian partial
derivative through order two at the specified point. -/
def CoordinateC2BoundAt {n : ℕ} (f : E n → ℝ) (x : E n) (k : ℝ) : Prop :=
  |f x| ≤ k ∧ (∀ i, |spatialPartial i f x| ≤ k) ∧ (∀ i j, |spatialPartial i (spatialPartial j f) x| ≤ k)

theorem CoordinateC2BoundAt.mono {n : ℕ} {f : E n → ℝ} {x : E n} {k K : ℝ}
    (h : CoordinateC2BoundAt f x k) (hk : k ≤ K) : CoordinateC2BoundAt f x K :=
  ⟨h.1.trans hk,fun i => (h.2.1 i).trans hk,fun i j => (h.2.2 i j).trans hk⟩

theorem CoordinateC2BoundAt.congr_near {n : ℕ} {f g : E n → ℝ} {x : E n} {k : ℝ}
    (h : CoordinateC2BoundAt f x k) (he : g =ᶠ[𝓝 x] f) : CoordinateC2BoundAt g x k :=
  ⟨he.eq_of_nhds ▸ h.1,fun i => (cartesian_partial_congr_near he i).eq_of_nhds ▸ h.2.1 i,
    fun i j => (cartesian_partial_congr_near (cartesian_partial_congr_near he j) i).eq_of_nhds ▸ h.2.2 i j⟩

/-- Evaluation at a Cartesian unit vector costs at most the operator norm. -/
theorem cartesian_evaluation_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E n →L[ℝ] F) (i : Fin n) : ‖A (EuclideanSpace.single i 1)‖ ≤ ‖A‖ := by
  have h := A.le_opNorm (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using h

theorem cartesian_mixed_partial {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (x : E n) (i j : Fin n) :
    spatialPartial i (spatialPartial j f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold spatialPartial
  simp only [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)
    (differentiableAt_const _),fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]

/-- On a given compact set a fixed twice continuously differentiable map
has a common bound for its value, differential and Hessian. -/
theorem compact_spatial_jet_bound {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set X} (hK : IsCompact K) {r : X → F} (hr : ContDiff ℝ 2 r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K, ‖r x‖ ≤ M ∧ ‖fderiv ℝ r x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ r) x‖ ≤ M := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hr.continuous.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (hr.continuous_fderiv (by decide)).continuousOn
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn ((hr.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)).continuousOn
  refine ⟨1+|a|+|b|+|c|,by linarith only [abs_nonneg a,abs_nonneg b,abs_nonneg c],?_⟩
  intro x hx
  have A := (ha x hx).trans (le_abs_self a)
  have B := (hb x hx).trans (le_abs_self b)
  have C := (hc x hx).trans (le_abs_self c)
  exact ⟨by linarith only [A,abs_nonneg b,abs_nonneg c],by linarith only [B,abs_nonneg a,abs_nonneg c],
    by linarith only [C,abs_nonneg a,abs_nonneg b]⟩

theorem compact_coordinate_jet_bound {n : ℕ} {K : Set (E n)} (hK : IsCompact K) {f : E n → ℝ}
    (hf : ContDiff ℝ 2 f) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ K, CoordinateC2BoundAt f x M := by
  obtain ⟨M,hM,hm⟩ := compact_spatial_jet_bound hK hf
  refine ⟨M,hM,?_⟩
  intro x hx
  obtain ⟨h₀,h₁,h₂⟩ := hm x hx
  refine ⟨h₀,fun i => (cartesian_evaluation_le _ i).trans h₁,?_⟩
  intro i j
  rw [cartesian_mixed_partial hf]
  exact (cartesian_evaluation_le _ j).trans ((cartesian_evaluation_le _ i).trans h₂)

/-- A fixed smooth change of sampling point on a compact set preserves
the spatial bound up to a constant. The coefficient is sampled only at
points where its interior bound is available. -/
theorem compact_coordinate_pullback {n : ℕ} {K : Set (E n)} (hK : IsCompact K) {r : E n → E n}
    (hr : ContDiff ℝ 2 r) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : E n → ℝ} {S : Set (E n)} {k : ℝ},
    0 ≤ k → SpatialC2BoundOn f S k → ∀ x ∈ K, r x ∈ S → CoordinateC2BoundAt (f ∘ r) x (C*k) := by
  obtain ⟨M,hM,hm⟩ := compact_spatial_jet_bound hK hr
  let C := 1+(n:ℝ)*M+(n:ℝ)^2*M^2
  have hM₀ := le_trans zero_le_one hM
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg (Nat.cast_nonneg n) hM₀,mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg M)]
  refine ⟨C,hC,?_⟩
  intro f S k hk hf x hx hs
  obtain ⟨hDf,hHf⟩ := hf.derivative_bounds hk hs
  obtain ⟨_,hDr,hHr⟩ := hm x hx
  let e (i : Fin n) : E n := EuclideanSpace.single i 1
  have hd (i : Fin n) : ‖fderiv ℝ r x (e i)‖ ≤ M := (cartesian_evaluation_le _ i).trans hDr
  have hh (i j : Fin n) : ‖fderiv ℝ (fderiv ℝ r) x (e i) (e j)‖ ≤ M :=
    (cartesian_evaluation_le _ j).trans ((cartesian_evaluation_le _ i).trans hHr)
  have h₁ {v : E n} (hv : ‖v‖ ≤ M) : ‖fderiv ℝ f (r x) v‖ ≤ (n:ℝ)*k*M :=
    ((fderiv ℝ f (r x)).le_opNorm v).trans (mul_le_mul hDf hv (norm_nonneg _) (by positivity))
  have h₂ (i j : Fin n) : ‖fderiv ℝ (fderiv ℝ f) (r x) (fderiv ℝ r x (e i)) (fderiv ℝ r x (e j))‖ ≤ (n:ℝ)^2*k*M^2 := by
    let H := fderiv ℝ (fderiv ℝ f) (r x)
    let u := fderiv ℝ r x (e i)
    let v := fderiv ℝ r x (e j)
    calc ‖H u v‖ ≤ ‖H u‖*‖v‖ := (H u).le_opNorm v
         _ ≤ ((n:ℝ)^2*k*M)*M := mul_le_mul ((H.le_opNorm u).trans (mul_le_mul hHf (hd i) (norm_nonneg _) (by positivity)))
           (hd j) (norm_nonneg _) (by positivity)
         _ = _ := by ring
  have he : C*k = k+(n:ℝ)*k*M+(n:ℝ)^2*k*M^2 := by dsimp [C]; ring
  have hprod : 0 ≤ (n:ℝ)^2*k*M^2 := by positivity
  refine ⟨(hf.2 (r x) hs).1.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hk]),?_,?_⟩
  · intro i
    unfold spatialPartial
    rw [fderiv_comp x (hf.1.differentiable (by decide) _) (hr.differentiable (by decide) _)]
    exact (h₁ (hd i)).trans (by linarith only [he,hprod,hk])
  · intro i j
    rw [cartesian_mixed_partial (hf.1.comp hr),cartesian_hessian_comp hf.1 hr]
    exact (norm_add_le _ _).trans ((add_le_add (h₁ (hh i j)) (h₂ i j)).trans (by linarith only [he,hk]))

end Cowling
