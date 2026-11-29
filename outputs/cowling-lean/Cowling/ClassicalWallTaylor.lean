module

public import Cowling.ClassicalPoloidalWall

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace Cowling
open Weak

/-- Bounds on the coordinate columns of a linear map bound its operator norm
in Euclidean space by the dimension times the common column bound. -/
theorem cartesian_column_bound {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E n →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, ‖A (EuclideanSpace.single i 1)‖ ≤ K) :
    ‖A‖ ≤ (n:ℝ)*K := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have he := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] at he
  calc ‖A v‖ = ‖∑ i, v i • A (EuclideanSpace.single i 1)‖ := by
         conv_lhs => rw [←he,map_sum]
         simp only [map_smul]
       _ ≤ ∑ _i : Fin n, ‖v‖*K := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => by
         rw [norm_smul]
         exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)))
       _ = _ := by simp; ring

/-- The prescribed Cartesian first and second derivatives in the conductor
give bounds on the differential and Hessian as linear maps at the same point. -/
theorem SpatialC2BoundOn.derivative_bounds {n : ℕ} {G : Set (E n)} {f : E n → ℝ} {K : ℝ}
    (h : SpatialC2BoundOn f G K) (hK : 0 ≤ K) {x : E n} (hx : x ∈ G) :
    ‖fderiv ℝ f x‖ ≤ (n:ℝ)*K ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (n:ℝ)^2*K := by
  have H := h.2 x hx
  refine ⟨cartesian_column_bound _ hK H.2.1,?_⟩
  have hd := (h.1.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  have he (i j : Fin n) : (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) =
      spatialPartial i (spatialPartial j f) x := by
    unfold spatialPartial
    simp only [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,
      ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  calc ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (n:ℝ)*((n:ℝ)*K) := cartesian_column_bound _ (by positivity) (fun i =>
         cartesian_column_bound _ hK (fun j => by rw [he,Real.norm_eq_abs]; exact H.2.2 i j))
       _ = _ := by ring

/-- On an interior segment a Hessian bound controls the change of the
differential and the error in its first-order Taylor approximation. -/
theorem conductor_segment_taylor {n : ℕ} {G : Set (E n)} {f : E n → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : ContDiff ℝ 2 f) (hh : ∀ x ∈ G, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H)
    {x y : E n} (hseg : segment ℝ x y ⊆ G) :
    ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ H*‖y-x‖ ∧
    |f y-f x-fderiv ℝ f x (y-x)| ≤ H*‖y-x‖^2 := by
  have dA := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hLip {p q : E n} (hpq : segment ℝ p q ⊆ G) : ‖fderiv ℝ f q-fderiv ℝ f p‖ ≤ H*‖q-p‖ :=
    (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le (fun v _ => dA v) (fun v hv => hh _ (hpq hv))
      (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  refine ⟨hLip hseg,?_⟩
  have hb {w : E n} (hw : w ∈ segment ℝ x y) : ‖fderiv ℝ f w-fderiv ℝ f x‖ ≤ H*‖y-x‖ := by
    have hs := ((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hw).trans hseg
    have hdist := dist_add_dist_of_mem_segment hw
    have hn : dist x w ≤ dist x y := by linarith only [hdist,dist_nonneg (x := w) (y := y)]
    rw [dist_eq_norm',dist_eq_norm'] at hn
    exact (hLip hs).trans (mul_le_mul_of_nonneg_left hn hH)
  have he := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ f x)
    (fun w _ => hf.differentiable (by decide) w) (fun w hw => hb hw)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [Real.norm_eq_abs,sq,mul_assoc] using he

set_option maxHeartbeats 1700000 in
/-- A quadratic Taylor estimate on the entire closed wall follows from second
derivatives bounded exclusively on the conductor. Short connecting paths
supply constants depending only on its smooth bounded geometry. -/
theorem smooth_wall_taylor_bound {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hw : SmoothBoundary G)
    (hb : Bornology.IsBounded G) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {f : E n → ℝ} {K : ℝ}, 0 ≤ K → SpatialC2BoundOn f (closure G) K →
      ∀ x ∈ closure G, ∀ y ∈ closure G, dist x y < δ →
        |f y-f x-fderiv ℝ f x (y-x)| ≤ C*K*(dist x y)^2 := by
  obtain ⟨δ,L,hδ,hL,hseg⟩ := smooth_short_segments ho hw hb
  refine ⟨δ,(n:ℝ)^2*L^2,hδ,by positivity,?_⟩
  intro f K hK hf
  let A := fderiv ℝ f
  let H := (n:ℝ)^2*K
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hess (z : E n) (hz : z ∈ G) := (hf.derivative_bounds hK (subset_closure hz)).2
  let O := {p : E n × E n | dist p.1 p.2 < δ}
  let S := {p : E n × E n | |f p.2-f p.1-A p.1 (p.2-p.1)| ≤ (n:ℝ)^2*L^2*K*(dist p.1 p.2)^2}
  have hO : IsOpen O := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hcA : Continuous A := hf.1.continuous_fderiv (by decide)
  have hcR : Continuous (fun p : E n × E n => f p.2-f p.1-A p.1 (p.2-p.1)) :=
    ((hf.1.continuous.comp continuous_snd).sub (hf.1.continuous.comp continuous_fst)).sub
      ((hcA.comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst))
  have hS : IsClosed S := isClosed_le hcR.abs (continuous_const.mul ((continuous_fst.dist continuous_snd).pow 2))
  have inside : O ∩ (G ×ˢ G) ⊆ S := by
    rintro ⟨x,y⟩ ⟨hxy,hx,hy⟩
    obtain ⟨p,hp₁,hp₂,hlen⟩ := hseg x hx y hy hxy
    obtain ⟨hd,h₁⟩ := conductor_segment_taylor hH hf.1 hess hp₁
    have h₂ := (conductor_segment_taylor hH hf.1 hess (x := p) (y := y) (segment_symm ℝ p y ▸ hp₂)).2
    let a := ‖p-x‖
    let b := ‖y-p‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb' : 0 ≤ b := norm_nonneg _
    have hlin : |(A p-A x) (y-p)| ≤ H*a*b :=
      ((A p-A x).le_opNorm (y-p)).trans (mul_le_mul_of_nonneg_right hd hb')
    have he : f y-f x-A x (y-x) = (f p-f x-A x (p-x))+(f y-f p-A p (y-p))+(A p-A x) (y-p) := by
      simp [map_sub,sub_apply]
      ring
    have hnorm := (abs_add_le ((f p-f x-A x (p-x))+(f y-f p-A p (y-p))) ((A p-A x) (y-p))).trans
      (add_le_add (abs_add_le (f p-f x-A x (p-x)) (f y-f p-A p (y-p))) le_rfl)
    change |f y-f x-A x (y-x)| ≤ _
    rw [he]
    have hl : a+b ≤ L*dist x y := by simpa only [a,b,dist_eq_norm' x p,dist_eq_norm y p] using hlen
    have hs := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (add_nonneg ha hb') (mul_nonneg hL dist_nonneg)).mpr hl) hH
    calc _ ≤ H*a^2+H*b^2+H*a*b := hnorm.trans (add_le_add (add_le_add h₁ h₂) hlin)
         _ ≤ H*(a+b)^2 := by nlinarith only [mul_nonneg (mul_nonneg hH ha) hb']
         _ ≤ H*(L*dist x y)^2 := hs
         _ = _ := by dsimp only [H]; ring
  intro x hx y hy hxy
  have hpair : (x,y) ∈ O ∩ closure (G ×ˢ G) := ⟨hxy,by rw [closure_prod_eq]; exact ⟨hx,hy⟩⟩
  exact (closure_minimal inside hS) (hO.inter_closure hpair)

end Cowling
