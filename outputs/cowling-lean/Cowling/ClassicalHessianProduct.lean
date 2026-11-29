module

public import Cowling.ClassicalHessianCutoff
public import Cowling.ClassicalUniformExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

theorem hessian_square_nonneg {n : ℕ} (w : E n → ℝ) (x : E n) : 0 ≤ hessianSquare w x :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem hessian_square_measurable {n : ℕ} (w : E n → ℝ) : Measurable (hessianSquare w) := by
  exact Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ =>
    (measurable_fderiv_apply_const ℝ (spatialPartial j w) (EuclideanSpace.single i 1)).pow_const 2))

/-- Uniform bounds on a cutoff and its spatial derivatives give square
integrable majorants for the cutoff Laplacian and, once the Hessian energy
is finite, for the cutoff Hessian. -/
theorem hessian_cutoff_product_bounds {w χ : E 5 → ℝ} {x : E 5} {C : ℝ}
    (hw : ContDiffAt ℝ 2 w x) (hχ : ContDiffAt ℝ 2 χ x) (hC : CoordinateC2BoundAt χ x C) :
    let f := fun y => χ y*w y
    (laplacian f x)^2 ≤ 50*C^2*(newtonFirstOrderSize w x^2+(laplacian w x)^2) ∧
    hessianSquare f x ≤ 800*C^2*(newtonFirstOrderSize w x^2+hessianSquare w x) := by
  intro f
  let P := ∑ i, |spatialPartial i w x|
  let S := newtonFirstOrderSize w x
  let H := hessianSquare w x
  have hn : 0 ≤ C := (abs_nonneg _).trans hC.1
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hS : S = |w x|+P := rfl
  have hS₀ : 0 ≤ S := add_nonneg (abs_nonneg _) hP
  have square {z M u v : ℝ} (h : |z| ≤ M*(u+v)) : z^2 ≤ 2*M^2*(u^2+v^2) := by
    calc _ = |z|^2 := (sq_abs z).symm
         _ ≤ (M*(u+v))^2 := pow_le_pow_left₀ (abs_nonneg _) h _
         _ = M^2*(u+v)^2 := mul_pow ..
         _ ≤ M^2*(2*(u^2+v^2)) := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u-v)]) (sq_nonneg _)
         _ = _ := by ring
  have lap : |laplacian χ x| ≤ 5*C := by
    calc _ ≤ ∑ i, |spatialPartial i (spatialPartial i χ) x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : Fin 5, C := Finset.sum_le_sum (fun i _ => hC.2.2 i i)
         _ = _ := by simp
  have cross : |dot (gradient χ x) (gradient w x)| ≤ C*P := by
    calc _ ≤ ∑ i, |spatialPartial i χ x*spatialPartial i w x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ i, C*|spatialPartial i w x| := Finset.sum_le_sum (fun i _ => by
           rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC.2.1 i) (abs_nonneg _))
         _ = _ := (Finset.mul_sum ..).symm
  constructor
  · have h : |laplacian f x| ≤ (5*C)*(S+|laplacian w x|) := by
      rw [show laplacian f x = _ from cartesian_laplacian_product hχ hw]
      calc _ ≤ (|χ x*laplacian w x|+|w x*laplacian χ x|)+|2*dot (gradient χ x) (gradient w x)| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
           _ ≤ (C*|laplacian w x|+|w x| * (5*C))+2*(C*P) := by
               simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
               exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC.1 (abs_nonneg _))
                 (mul_le_mul_of_nonneg_left lap (abs_nonneg _))) (mul_le_mul_of_nonneg_left cross (by norm_num))
           _ ≤ _ := by rw [hS]; nlinarith only [mul_nonneg hn hP,mul_nonneg hn (abs_nonneg (laplacian w x))]
    simpa only [sq_abs,show 2*(5*C)^2 = 50*C^2 by ring] using square h
  · have bound : CoordinateC2BoundAt w x (S+Real.sqrt H) := by
      refine ⟨(le_add_of_nonneg_right hP).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),fun i => ?_,fun i j => ?_⟩
      · have hh : |spatialPartial i w x| ≤ P := Finset.single_le_sum (fun k _ => abs_nonneg (spatialPartial k w x)) (Finset.mem_univ i)
        exact hh.trans ((le_add_of_nonneg_left (abs_nonneg (w x))).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      · have hh : (spatialPartial i (spatialPartial j w) x)^2 ≤ H :=
          (Finset.single_le_sum (fun k _ => sq_nonneg (spatialPartial i (spatialPartial k w) x)) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (spatialPartial k (spatialPartial l w) x))) (Finset.mem_univ i))
        exact (Real.le_sqrt_of_sq_le ((sq_abs _).trans_le hh)).trans (le_add_of_nonneg_left hS₀)
    have hH : 0 ≤ H := hessian_square_nonneg w x
    have bd := coordinate_bound_product_at hχ hw hC bound
    have h (i j : Fin 5) : (spatialPartial i (spatialPartial j f) x)^2 ≤ 2*(4*C)^2*(S^2+H) := by
      simpa only [Real.sq_sqrt hH] using square (bd.2.2 i j)
    calc _ ≤ ∑ _ : Fin 5, ∑ _ : Fin 5, 2*(4*C)^2*(S^2+H) := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
         _ = _ := by simp; dsimp only [S,H]; ring

end Cowling
