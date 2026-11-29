module

public import Cowling.ClassicalVacuumVolumeTest
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The regularized Newton profile is smooth and equals the negative
inverse cubic in the radial variable outside its core. Its argument
is the square of the radius. -/
def newtonRadialProfile (s : ℝ) : ℝ := -Real.smoothTransition (4*s-1)*s^(-3/2:ℝ)

theorem newton_profile_smooth : ContDiff ℝ ∞ newtonRadialProfile := by
  apply contDiff_iff_contDiffAt.2
  intro s
  by_cases h : s < 1/4
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [newtonRadialProfile,Real.smoothTransition.zero_of_nonpos (by change y < 1/4 at hy; linarith only [hy] : 4*y-1 ≤ 0)]
  · have hs : s ≠ 0 := by linarith only [le_of_not_gt h]
    have hχ : ContDiffAt ℝ ∞ (fun y : ℝ => Real.smoothTransition (4*y-1)) s :=
      Real.smoothTransition.contDiffAt.comp s ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
    exact hχ.neg.mul (contDiffAt_id.rpow_const_of_ne hs)

theorem newton_profile_outside {s : ℝ} (hs : 1/2 ≤ s) : newtonRadialProfile s = -s^(-3/2:ℝ) := by
  simp only [newtonRadialProfile,Real.smoothTransition.one_of_one_le (by linarith only [hs] : 1 ≤ 4*s-1),neg_mul,one_mul]

theorem newton_profile_deriv_outside {s : ℝ} (hs : 1/2 < s) :
    deriv newtonRadialProfile s = (3/2)*s^(-5/2:ℝ) := by
  have he : newtonRadialProfile =ᶠ[𝓝 s] fun t => -t^(-3/2:ℝ) :=
    mem_of_superset (Ioi_mem_nhds hs) (fun y hy => newton_profile_outside (le_of_lt hy))
  have hd := (Real.hasDerivAt_rpow_const (p := (-3/2:ℝ)) (Or.inl (by linarith only [hs] : s ≠ 0))).neg
  have hd' : HasDerivAt (fun t : ℝ => -t^(-3/2:ℝ)) _ s := hd
  rw [he.deriv_eq,hd'.deriv]
  norm_num

theorem newton_rpow_squared (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    (r^2)^(-(m:ℝ)/2) = (r^m)⁻¹ := by
  rw [←Real.rpow_natCast r 2,←Real.rpow_mul hr,show ((2:ℕ):ℝ)*(-(m:ℝ)/2) = -(m:ℝ) by push_cast; ring,
    Real.rpow_neg hr,Real.rpow_natCast]

/-- This density is the radial Laplacian of the regularized kernel. -/
def newtonShellProfile (r : ℝ) : ℝ :=
  4*r^2*deriv (deriv newtonRadialProfile) (r^2)+10*deriv newtonRadialProfile (r^2)

/-- The radial flux is the derivative of the kernel multiplied by the
fourth power of the radius in five dimensions. -/
def newtonRadialFlux (r : ℝ) : ℝ := 2*r^5*deriv newtonRadialProfile (r^2)

theorem newton_shell_continuous : Continuous newtonShellProfile := by
  have h₁ : ContDiff ℝ ∞ (deriv newtonRadialProfile) := newton_profile_smooth.deriv' (n := ∞)
  have h₂ : Continuous (deriv (deriv newtonRadialProfile)) := (h₁.deriv' (n := ∞)).continuous
  exact ((continuous_const.mul (continuous_id.pow 2)).mul (h₂.comp (continuous_id.pow 2))).add
    (continuous_const.mul (h₁.continuous.comp (continuous_id.pow 2)))

theorem newton_flux_derivative (r : ℝ) : HasDerivAt newtonRadialFlux (r^4*newtonShellProfile r) r := by
  have h₁ := (newton_profile_smooth.deriv' (n := ∞)).differentiable (by simp)
  have h₂ := (h₁ (r^2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
  have hd := ((hasDerivAt_pow 5 r).const_mul (2:ℝ)).mul h₂
  have hd' : HasDerivAt newtonRadialFlux _ r := hd
  convert hd' using 1
  norm_num [newtonShellProfile,Function.comp_def]
  ring

theorem newton_flux_outside {r : ℝ} (hr : 3/4 < r) : newtonRadialFlux r = 3 := by
  have hr' : 1/2 < r^2 := by nlinarith only [sq_nonneg (r-3/4),hr]
  have hp : 0 < r := by linarith only [hr]
  rw [newtonRadialFlux,newton_profile_deriv_outside hr',show (-5/2:ℝ) = -((5:ℕ):ℝ)/2 by norm_num,newton_rpow_squared r hp.le]
  field_simp

theorem newton_shell_outside {r : ℝ} (hr : 1 ≤ r) : newtonShellProfile r = 0 := by
  have h : 3/4 < r := by linarith only [hr]
  have he : newtonRadialFlux =ᶠ[𝓝 r] fun _ => 3 := mem_of_superset (Ioi_mem_nhds h) (fun _ hy => newton_flux_outside hy)
  have hz := (newton_flux_derivative r).deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le hr)))

/-- The density has positive total mass equal to three times the
surface area of the unit sphere in five-dimensional space. -/
theorem newton_shell_mass :
    (∫ x : E 5, newtonShellProfile ‖x‖) = 15*volume.real (ball (0:E 5) 1) := by
  let f (r : ℝ) := r^4*newtonShellProfile r
  have hf : Continuous f := (continuous_id.pow 4).mul newton_shell_continuous
  have he : (∫ r in Ioi (0:ℝ), f r) = ∫ r in (0:ℝ)..1, f r := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro r hr
    have hr₁ : 1 ≤ r := le_of_not_ge (fun h => hr.2 ⟨hr.1,h⟩)
    simp only [f,newton_shell_outside hr₁,mul_zero]
  have hI : (∫ r in Ioi (0:ℝ), f r) = 3 := by
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => newton_flux_derivative r) (hf.intervalIntegrable _ _),
      newton_flux_outside (by norm_num : (3/4:ℝ) < 1)]
    simp [newtonRadialFlux]
  rw [integral_fun_norm_addHaar volume newtonShellProfile]
  simp only [finrank_euclideanSpace_fin,show 5-1 = 4 from rfl,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  change (5:ℝ)*(volume.real (ball (0:E 5) 1)*(∫ r in Ioi (0:ℝ), f r)) = _
  rw [hI]
  ring

theorem newton_shell_mass_pos : 0 < 15*volume.real (ball (0:E 5) 1) := by
  have h : 0 < volume.real (ball (0:E 5) 1) := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  positivity

/-- The Laplacian of a regularized radial potential is an ordinary
continuous density, including at the origin. -/
theorem newton_core_laplacian (x : E 5) :
    laplacian (fun y : E 5 => newtonRadialProfile (‖y‖^2)) x = newtonShellProfile ‖x‖ := by
  let f (y : E 5) := ‖y‖^2
  have hf : ContDiff ℝ 2 f := contDiff_id.norm_sq ℝ
  have hg : gradient f x = (2:ℝ) • x := by
    ext i
    change fderiv ℝ f x (EuclideanSpace.single i 1) = _
    rw [show fderiv ℝ f x = _ from ((hasFDerivAt_id x (𝕜 := ℝ)).norm_sq).fderiv]
    simp [innerSL_apply_apply,EuclideanSpace.inner_single_right]
  have hl : laplacian f x = 10 := by
    simpa only [sub_zero,Nat.cast_ofNat,show (2:ℝ)*5 = 10 by norm_num] using cartesian_laplacian_distance_square (0:E 5) x
  have hs := newton_profile_smooth.differentiable (by simp)
  have hs' := (newton_profile_smooth.deriv' (n := ∞)).differentiable (by simp)
  change laplacian (newtonRadialProfile ∘ f) x = _
  rw [cartesian_laplacian_scalar_comp hf.contDiffAt (fun s => (hs s).hasDerivAt) (hs' _).hasDerivAt,hg,hl,norm_smul]
  norm_num [newtonShellProfile,f]
  ring

end Cowling
