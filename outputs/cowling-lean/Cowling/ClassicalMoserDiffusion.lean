module

public import Cowling.ClassicalCurrentPowerForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Differentiating the positive regularization gives the signed scalar multiplier
used to test the current equation. -/
theorem moser_power_deriv_eq {ε : ℝ} (hε : 0 < ε) (p s : ℝ) :
    deriv (moserPower ε p) s = p*s*(s^2+ε^2)^(p/2-1) := by
  have hb : 0 < s^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hd : HasDerivAt (fun x : ℝ => x^2+ε^2) (2*s) s := by
    simpa using ((hasDerivAt_pow 2 s).add_const (ε^2))
  rw [show deriv (moserPower ε p) s = _ from (hd.rpow_const (p := p/2) (Or.inl hb.ne')).deriv]
  ring

/-- The curvature of the regularized power consists of the energy of its square
root and a nonnegative regularization term. This identity also holds at zero current. -/
theorem moser_power_curvature {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (s : ℝ) :
    deriv (deriv (moserPower ε p)) s =
      (4*(p-1)/p)*(deriv (moserPower ε (p/2)) s)^2+
        p*ε^2*(s^2+ε^2)^(p/2-2) := by
  let b (x : ℝ) := x^2+ε^2
  have hb : 0 < b s := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hp0 : 0 < p := by linarith only [hp]
  have hb' : HasDerivAt b (2*s) s := by simpa [b] using (hasDerivAt_pow 2 s).add_const (ε^2)
  have hfac : HasDerivAt (fun x : ℝ => p*x) p s := by simpa using (hasDerivAt_id s).const_mul p
  have hd := (hfac.mul (hb'.rpow_const (p := p/2-1) (Or.inl hb.ne'))).deriv
  have de : deriv (moserPower ε p) = fun x => p*x*(b x)^(p/2-1) := funext (moser_power_deriv_eq hε p)
  have b1 : (b s)^(p/2-1) = (b s)^(p/2-2)*b s := by
    rw [←Real.rpow_add_one hb.ne']; congr 1; ring
  have b2 : ((b s)^((p/2)/2-1))^2 = (b s)^(p/2-2) := by
    rw [←Real.rpow_two,←Real.rpow_mul hb.le]; congr 1; ring
  simp only [Pi.mul_def] at hd
  rw [de,hd,moser_power_deriv_eq hε]
  change p*(b s)^(p/2-1)+(p*s)*(2*s*(p/2-1)*(b s)^(p/2-1-1)) =
    (4*(p-1)/p)*((p/2)*s*(b s)^((p/2)/2-1))^2+p*ε^2*(b s)^(p/2-2)
  rw [show p/2-1-1=p/2-2 by ring,b1,mul_pow _ ((b s)^_) 2,b2]
  field_simp [hp0.ne']
  dsimp only [b]
  ring

/-- The diffusion in the regularized test controls twice the squared gradient
of the square root of the energy density, uniformly in the exponent and regularization. -/
theorem moser_power_diffusion_lower {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (s : ℝ) :
    2*(deriv (moserPower ε (p/2)) s)^2 ≤ deriv (deriv (moserPower ε p)) s := by
  rw [moser_power_curvature hε hp]
  have hp0 : 0 < p := by linarith
  have hcoef : 2 ≤ 4*(p-1)/p := (le_div_iff₀ hp0).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hp0.le (sq_nonneg _)) (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)))

/-- Both signs of the test multiplier are bounded by the regularized magnitude
raised to the conjugate power. The constant is the exponent itself. -/
theorem moser_power_slope_absolute {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (s : ℝ) :
    |deriv (moserPower ε p) s| ≤ p*(moserMagnitude ε s)^(p-1) := by
  let b := s^2+ε^2
  let r := moserMagnitude ε s
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hr : 0 < r := Real.sqrt_pos.mpr hb
  have hpow : b^(p/2-1) = r^(p-2) := by
    dsimp only [r,moserMagnitude]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hb.le]
    congr 1
    ring
  have hbound : |s| * r^(p-2) ≤ r^(p-1) := by
    calc _ ≤ r*r^(p-2) := mul_le_mul_of_nonneg_right (moserMagnitude_bounds s hε.le).1 (Real.rpow_nonneg hr.le _)
         _ = _ := by rw [mul_comm,←Real.rpow_add_one hr.ne']; congr 1; ring
  rw [moser_power_deriv_eq hε]
  change |p*s*b^(p/2-1)| ≤ p*r^(p-1)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ p by linarith),abs_of_nonneg (Real.rpow_nonneg hb.le _),hpow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by linarith)

/-- The derivative of the energy density is twice its square root times the
derivative of that square root. -/
theorem moser_power_sqrt_deriv {ε : ℝ} (hε : 0 < ε) (p s : ℝ) :
    deriv (moserPower ε p) s = 2*moserPower ε (p/2) s*deriv (moserPower ε (p/2)) s := by
  let U := moserPower ε (p/2)
  have he : moserPower ε p = U^2 := by
    ext x
    change (x^2+ε^2)^(p/2) = ((x^2+ε^2)^((p/2)/2))^2
    rw [←Real.rpow_two ((x^2+ε^2)^((p/2)/2)),←Real.rpow_mul (add_nonneg (sq_nonneg x) (sq_nonneg ε))]
    congr 1
    ring
  have hd := ((moser_power_smooth hε (p/2)).differentiable (by simp) s).hasDerivAt.pow 2
  rw [he]
  change deriv (moserPower ε (p/2) ^ 2) s = _
  simpa using hd.deriv

end Cowling
