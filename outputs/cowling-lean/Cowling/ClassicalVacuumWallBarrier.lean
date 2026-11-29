module

public import Cowling.ClassicalPoloidalWall

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem cartesian_laplacian_add {n : ℕ} {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y+g y) x = laplacian f x+laplacian g x := by
  rw [cartesian_laplacian_eq_mathlib (hf.add hg),cartesian_laplacian_eq_mathlib hf,cartesian_laplacian_eq_mathlib hg]
  exact hf.laplacian_add hg

theorem cartesian_laplacian_distance_square {n : ℕ} (c x : E n) :
    laplacian (fun z : E n => ‖z-c‖^2) x = 2*n := by
  have hp (i : Fin n) : spatialPartial i (fun z : E n => ‖z-c‖^2) = fun z => 2*(z i-c i) := by
    funext z
    have hd := ((hasFDerivAt_id z (𝕜 := ℝ)).sub_const c).norm_sq
    simp only [id_eq] at hd
    unfold spatialPartial
    rw [hd.fderiv]
    simp [innerSL_apply_apply,EuclideanSpace.inner_single_right]
  have hpp (i : Fin n) : spatialPartial i (fun z : E n => 2*(z i-c i)) x = 2 := by
    let A := (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
    have hd := ((A.hasFDerivAt (x := x)).sub_const (c i)).const_mul (2:ℝ)
    unfold spatialPartial
    rw [show fderiv ℝ (fun z : E n => 2*(z i-c i)) x = _ from hd.fderiv]
    simp [A,EuclideanSpace.single]
  simp [laplacian,hp,hpp,mul_comm]

/-- This barrier vanishes at the chosen wall point and dominates squared
distance on the vacuum side of a sufficiently small boundary chart. -/
def vacuumChartBarrier {n : ℕ} (f : E n → ℝ) (a : ℝ) (y z : E n) : ℝ :=
  f z-a*(f z)^2+‖z-y‖^2

theorem vacuum_chart_barrier_regular {n : ℕ} {f : E n → ℝ} {z : E n} (hf : ContDiffAt ℝ 2 f z)
    (a : ℝ) (y : E n) : ContDiffAt ℝ 2 (vacuumChartBarrier f a y) z :=
  (hf.sub (contDiffAt_const.mul (hf.pow 2))).add ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)

theorem vacuum_chart_barrier_laplacian {n : ℕ} {f : E n → ℝ} {z : E n} (hf : ContDiffAt ℝ 2 f z)
    (a : ℝ) (y : E n) :
    laplacian (vacuumChartBarrier f a y) z = (1-2*a*f z)*laplacian f z-2*a*‖gradient f z‖^2+2*n := by
  have he : dot (gradient f z) (gradient f z) = ‖gradient f z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dot,sq]
  have hp : laplacian (fun q => (f q)^2) z = f z*laplacian f z+f z*laplacian f z+2*dot (gradient f z) (gradient f z) := by
    simpa only [sq] using cartesian_laplacian_product hf hf
  have hdist : ContDiffAt ℝ 2 (fun q : E n => ‖q-y‖^2) z := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  unfold vacuumChartBarrier
  rw [cartesian_laplacian_add (f := fun q => f q-a*(f q)^2) (hf.sub (contDiffAt_const.mul (hf.pow 2))) hdist,
    cartesian_laplacian_sub hf (contDiffAt_const.mul (hf.pow 2)),cartesian_laplacian_const_mul (hf.pow 2),hp,
    cartesian_laplacian_distance_square,he]
  ring

theorem vacuum_chart_barrier_derivative {n : ℕ} {f : E n → ℝ} {y : E n} (hf : DifferentiableAt ℝ f y)
    (hz : f y = 0) (a : ℝ) : fderiv ℝ (vacuumChartBarrier f a y) y = fderiv ℝ f y := by
  have hd : HasFDerivAt (fun z => (f z)^2) (0 : E n →L[ℝ] ℝ) y := by
    simpa only [sq,hz,zero_smul,add_zero,Pi.mul_def] using hf.hasFDerivAt.mul hf.hasFDerivAt
  have hn : HasFDerivAt (fun z : E n => ‖z-y‖^2) (0 : E n →L[ℝ] ℝ) y := by
    simpa using ((hasFDerivAt_id y (𝕜 := ℝ)).sub_const y).norm_sq
  change fderiv ℝ (fun z => f z-a*(f z)^2+‖z-y‖^2) y = _
  simpa only [Pi.sub_def,Pi.add_def,sub_zero,add_zero,smul_zero] using ((hf.hasFDerivAt.sub (hd.const_mul a)).add hn).fderiv

/-- A local vacuum barrier has a controlled normal slope, is superharmonic,
and dominates the square of the distance from its contact point. -/
structure VacuumWallBarrier {n : ℕ} (D : Set (E n)) (y : E n) (r M : ℝ) where
  value : E n → ℝ
  zero : value y = 0
  regular : ∀ z ∈ closedBall y r, ContDiffAt ℝ 2 value z
  derivative_bound : ‖fderiv ℝ value y‖ ≤ M
  superharmonic : ∀ z ∈ D ∩ ball y r, laplacian value z ≤ 0
  dominates : ∀ z ∈ closure D ∩ closedBall y r, ‖z-y‖^2 ≤ value z

/-- One defining chart supplies barriers with a common radius and derivative
bound at all nearby contact points. The radius can be chosen below any
prescribed positive number. -/
theorem smooth_vacuum_wall_barriers {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hs : SmoothBoundary G)
    {x : E n} (hx : x ∈ frontier G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r M : ℝ, 0 < r ∧ r < δ ∧ 0 ≤ M ∧ ∀ y ∈ frontier G ∩ ball x r,
      Nonempty (VacuumWallBarrier (closure G)ᶜ y r M) := by
  obtain ⟨U,hU,hxU,f,hf,hzero,hder,hside⟩ := hs x hx
  obtain ⟨W,hW,hxW,hWU,hpos⟩ := regular_wall_positive_side hU hf hside hxU hder
  have hf₂ {z} (hz : z ∈ U) : ContDiffAt ℝ 2 f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hd := (hf.contDiffAt (hU.mem_nhds hxU)).continuousAt_fderiv (by simp)
  have hΔ : ContinuousAt (laplacian f) x := tendsto_finsetSum _ (fun i _ =>
    (cartesian_partial_regular (cartesian_partial_regular (hf₂ hxU) (m := 1) (by decide) i) (m := 0) (by decide) i).continuousAt)
  let m := ‖fderiv ℝ f x‖/2
  let M := ‖fderiv ℝ f x‖+1
  let N := |laplacian f x|+1
  let a := (N+2*(n:ℝ)+1)/m^2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hder)
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := div_pos (by positivity) (sq_pos_of_pos hm)
  have ham : a*m^2 = N+2*(n:ℝ)+1 := div_mul_cancel₀ _ (by positivity)
  have hfsmall := (hf.continuousOn.continuousAt (hU.mem_nhds hxU)).eventually (Iio_mem_nhds
    (show f x < (2*a)⁻¹ by rw [hzero]; positivity))
  have hgradlo := hd.norm.eventually (Ioi_mem_nhds (show m < ‖fderiv ℝ f x‖ from half_lt_self (norm_pos_iff.mpr hder)))
  have hgradhi := hd.norm.eventually (Iio_mem_nhds (show ‖fderiv ℝ f x‖ < M by dsimp [M]; linarith))
  have hdelta := hΔ.abs.eventually (Iio_mem_nhds (show |laplacian f x| < N by dsimp [N]; linarith))
  have hctl' : ∀ᶠ z in 𝓝 x, z ∈ W ∧ f z < (2*a)⁻¹ ∧ m < ‖fderiv ℝ f z‖ ∧ ‖fderiv ℝ f z‖ < M ∧ |laplacian f z| < N := by
    filter_upwards [hW.mem_nhds hxW,hfsmall,hgradlo,hgradhi,hdelta] with z hw hfz hlo hhi hΔ using ⟨hw,hfz,hlo,hhi,hΔ⟩
  obtain ⟨s,hsp,hctl⟩ := Metric.eventually_nhds_iff.mp hctl'
  let r := min (s/3) (δ/2)
  have hr : 0 < r := lt_min (by linarith) (half_pos hδ)
  have hrs : r ≤ s/3 := min_le_left ..
  refine ⟨r,M,hr,lt_of_le_of_lt (min_le_right ..) (half_lt_self hδ),by dsimp [M]; positivity,?_⟩
  intro y hy
  have near {z} (hz : z ∈ closedBall y r) : dist z x < s := by
    have h₁ : dist z y ≤ r := hz
    have h₂ : dist y x < r := hy.2
    linarith only [dist_triangle z y x,h₁,h₂,hrs,hsp]
  have hcy := hctl (near (mem_closedBall_self hr.le))
  have hyU := hWU hcy.1
  have hfy : f y = 0 := by
    rw [ho.frontier_eq] at hy
    exact le_antisymm (le_of_not_gt (fun hp => (hpos y hcy.1).mpr hp hy.1.1))
      (le_of_not_gt (fun hn => hy.1.2 ((hside y hyU).mpr hn)))
  let B := vacuumChartBarrier f a y
  refine ⟨⟨B,by simp [B,vacuumChartBarrier,hfy],fun z hz =>
    vacuum_chart_barrier_regular (hf₂ (hWU (hctl (near hz)).1)) a y,?_,?_,?_⟩⟩
  · rw [show fderiv ℝ B y = _ from vacuum_chart_barrier_derivative ((hf₂ hyU).differentiableAt (by decide)) hfy a]
    exact le_of_lt hcy.2.2.2.1
  · rintro z ⟨hzD,hzr⟩
    obtain ⟨hzW,hzsmall,hzlo,_,hzΔ⟩ := hctl (near (ball_subset_closedBall hzr))
    have hfpos := (hpos z hzW).mp hzD
    have hsmall : 2*a*f z ≤ 1 := by
      have hh := (lt_div_iff₀ (show 0 < 2*a by positivity)).mp (show f z < 1/(2*a) by simpa only [one_div] using hzsmall)
      linarith only [hh,mul_comm (f z) (2*a)]
    have hcoef : 0 ≤ 1-2*a*f z := sub_nonneg.mpr hsmall
    have hle : 1-2*a*f z ≤ 1 := sub_le_self _ (by positivity)
    have hg : m ≤ ‖gradient f z‖ := by
      have he := (InnerProductSpace.toDual ℝ (E n)).norm_map (gradient f z)
      rw [cartesian_gradient_dual] at he
      exact he ▸ le_of_lt hzlo
    have hess := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hm.le (norm_nonneg _)).mpr hg) ha.le
    have hlap : (1-2*a*f z)*laplacian f z ≤ N :=
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_of_lt hzΔ)) hcoef).trans
        ((mul_le_mul_of_nonneg_right hle hN.le).trans_eq (one_mul N)))
    rw [show laplacian B z = _ from vacuum_chart_barrier_laplacian (hf₂ (hWU hzW)) a y]
    nlinarith only [hlap,hess,ham,hN]
  · rintro z ⟨hzD,hzr⟩
    obtain ⟨hzW,hzsmall,_,_,_⟩ := hctl (near hzr)
    rw [smooth_boundary_vacuum_closure ho hs] at hzD
    have hp : 0 ≤ f z := le_of_not_gt (fun h => hzD ((hside z (hWU hzW)).mpr h))
    have hh := (lt_div_iff₀ (show 0 < 2*a by positivity)).mp (show f z < 1/(2*a) by simpa only [one_div] using hzsmall)
    have hnon := mul_nonneg hp (show 0 ≤ 1-a*f z by nlinarith only [hh])
    dsimp only [B,vacuumChartBarrier]
    nlinarith only [hnon]

end Cowling
