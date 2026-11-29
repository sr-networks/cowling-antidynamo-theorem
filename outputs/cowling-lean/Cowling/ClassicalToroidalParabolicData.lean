module

public import Cowling.ClassicalToroidalCaccioppoli
public import Cowling.ClassicalUniformExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A coordinate bound controls the five-dimensional Euclidean norm. -/
theorem lifted_norm_of_coordinate_bound {z : E 5} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |z i| ≤ K) : ‖z‖ ≤ 5*K := by
  have H : ‖z‖^2 ≤ 5*K^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 5, (z i)^2 ≤ ∑ _ : Fin 5, K^2 := Finset.sum_le_sum (fun i _ => by
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
         _ = 5*K^2 := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hK)).mp
  nlinarith only [H,sq_nonneg K]

/-- This is the drift after the variable scalar diffusivity has been taken
outside the toroidal Laplacian. -/
def PhysicalData.toroidalParabolicDrift (d : PhysicalData) (t : ℝ) (x : E 5) : E 5 :=
  gradient (d.eta t) x-d.liftedVelocity t x

/-- The physical toroidal equation gives the scalar nondivergence-form
parabolic equation and a uniform bound on its drift, everywhere in the conductor. -/
theorem PhysicalData.toroidal_nondivergence_data (d : PhysicalData) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (reg : d.ToroidalPowerRegularity) (hq : d.ToroidalEquation)
    {t : ℝ} (ht : 0 < t) {x : E 5} (hx : x ∈ d.conductor5) :
    d.eta t x ∈ Icc η₀ |η₁| ∧ ‖d.toroidalParabolicDrift t x‖ ≤ 14*k ∧ |d.toroidalReaction t x| ≤ 9*k ∧
      deriv (fun s => d.qInterior s x) t-d.eta t x*laplacian (d.qInterior t) x-
        inner ℝ (d.toroidalParabolicDrift t x) (gradient (d.qInterior t) x) =
          d.forcing5 t x-d.toroidalReaction t x*d.qInterior t x := by
  have hz := subset_closure hx
  have hη := hc.eta_c2 t ht.le
  have tr := d.toroidal_transport_bounds hc ht.le hz
  have ell := hc.ellipticity t ht.le x hz
  have gr : ‖gradient (d.eta t) x‖ ≤ 5*k := lifted_norm_of_coordinate_bound hc.bound_nonneg ((hη.2 x hz).2.1)
  refine ⟨⟨ell.1,ell.2.trans (le_abs_self _)⟩,(norm_sub_le ..).trans ((add_le_add gr tr.1).trans_eq (by ring)),tr.2,?_⟩
  have hd := cartesian_divergence_smul (hη.1.differentiable (by decide) x)
    ((cartesian_gradient_c1_at (reg.spatial t ht x hz)).differentiableAt (by decide))
  change divergence (fun y => d.eta t y • gradient (d.qInterior t) y) x =
    d.eta t x*laplacian (d.qInterior t) x+inner ℝ (gradient (d.qInterior t) x) (gradient (d.eta t) x) at hd
  have H := hq t ht x hx
  rw [toroidalParabolicDrift,inner_sub_left,show inner ℝ (gradient (d.eta t) x) (gradient (d.qInterior t) x) = inner ℝ (gradient (d.qInterior t) x) (gradient (d.eta t) x) from real_inner_comm ..,inner_eq_dot (d.liftedVelocity t x)]
  rw [hd] at H
  linarith only [H]

/-- Smooth extension from the fixed conductor gives a Euclidean Lipschitz
bound for the square root of the diffusivity, uniformly at every time.
The segment between the two evaluated points may leave the conductor. -/
theorem PhysicalData.sqrt_diffusivity_lipschitz (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≥ (0:ℝ), ∀ x ∈ closure d.conductor5, ∀ y ∈ closure d.conductor5,
      |Real.sqrt (d.eta t x)-Real.sqrt (d.eta t y)| ≤ L*‖x-y‖ := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨T,_,C,_,hC,extend⟩ := smooth_conductor_uniform_c2_extension ho geo.liftedBoundary hb
  let B := 5*(C*k)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans hC) hc.bound_nonneg)
  let m := Real.sqrt η₀
  have hm : 0 < m := Real.sqrt_pos.mpr hc.eta0_pos
  refine ⟨B/m,div_nonneg hB hm.le,?_⟩
  intro t ht x hx y hy
  obtain ⟨eq,_,hr,jet⟩ := extend hc.bound_nonneg (hc.eta_c2 t ht)
  let g := T (d.eta t)
  have bound (z) : ‖fderiv ℝ g z‖ ≤ B := by
    rw [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map]
    exact lifted_norm_of_coordinate_bound (mul_nonneg (zero_le_one.trans hC) hc.bound_nonneg) ((jet z (mem_univ _)).2.1)
  have lip : |d.eta t x-d.eta t y| ≤ B*‖x-y‖ := by
    rw [←eq hx,←eq hy]
    exact (convex_univ : Convex ℝ (univ : Set (E 5))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hr.differentiable (by decide) z) (fun z _ => bound z) (mem_univ y) (mem_univ x)
  have hx₀ := (hc.ellipticity t ht x hx).1
  have hy₀ := (hc.ellipticity t ht y hy).1
  let a := Real.sqrt (d.eta t x)
  let b := Real.sqrt (d.eta t y)
  have he : (a-b)*(a+b) = d.eta t x-d.eta t y := by
    nlinarith only [show a^2 = d.eta t x from Real.sq_sqrt (hc.eta0_pos.le.trans hx₀),
      show b^2 = d.eta t y from Real.sq_sqrt (hc.eta0_pos.le.trans hy₀)]
  have hsum : m ≤ a+b := (Real.sqrt_le_sqrt hx₀).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (a-b))
  rw [←abs_of_nonneg (hm.le.trans hsum),←abs_mul,he] at h
  exact ((le_div_iff₀ hm).mpr (h.trans lip)).trans_eq (by ring)

end Cowling
