module

public import Cowling.ClassicalToroidalMagnitude
public import Cowling.ClassicalPowerGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- Powers of the flattened toroidal magnitude have a nonnegative second
derivative and control the gradient of the square-root energy. The first
derivative vanishes everywhere that the wall data can lie. -/
theorem ToroidalThresholdMagnitude.power_test {a : ℝ} (R : ToroidalThresholdMagnitude a)
    (ha : 0 < a) {p : ℝ} (hp : 2 ≤ p) :
    let Φ (s : ℝ) := (R.value s)^p
    let U (s : ℝ) := (R.value s)^(p/2)
    ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 U ∧ ∀ s : ℝ,
      (U s)^2 = Φ s ∧ 0 ≤ U s ∧ deriv Φ s = 2*U s*deriv U s ∧
      2*(deriv U s)^2 ≤ deriv (deriv Φ) s ∧
      (|s| ≤ a → deriv Φ s = 0) ∧
      ∀ {f c B : ℝ}, |f| ≤ a → |c| ≤ B → |deriv Φ s*(f-c*s)| ≤ p*(1+2*B)*Φ s := by
  intro Φ U
  have hpos (s) := ha.trans_le (R.floor s)
  have smooth (j : ℝ) : ContDiff ℝ 2 (fun s => (R.value s)^j) := R.regular.rpow_const_of_ne (fun x => (hpos x).ne')
  have dR (s : ℝ) := (R.regular.differentiable (by decide) s).hasDerivAt
  have dR' (s : ℝ) := (R.regular.differentiable_deriv_two s).hasDerivAt
  have d (j s : ℝ) : deriv (fun v => (R.value v)^j) s = j*(R.value s)^(j-1)*deriv R.value s := by
    rw [((dR s).rpow_const (p := j) (Or.inl (hpos s).ne')).deriv]
    ring
  have sqval (s) : (U s)^2 = Φ s := by
    dsimp only [U,Φ]; rw [←Real.rpow_two,←Real.rpow_mul (hpos s).le]; congr 1; ring
  refine ⟨smooth p,smooth (p/2),?_⟩
  intro s
  have hU : 0 ≤ U s := Real.rpow_nonneg (hpos _).le _
  have hchain : deriv Φ s = 2*U s*deriv U s := by
    have E : Φ = fun x => (U x)^2 := funext (fun x => (sqval x).symm)
    have h := (((smooth (p/2)).differentiable (by decide) s).hasDerivAt.pow 2).deriv
    rw [E]; simpa only [Pi.pow_def,U,Nat.cast_ofNat,Nat.reduceSub,pow_one] using h
  have Φd : deriv Φ = fun x => p*(R.value x)^(p-1)*deriv R.value x := funext (d p)
  have curv : 2*(deriv U s)^2 ≤ deriv (deriv Φ) s := by
    let r := R.value s
    let u := deriv R.value s
    let v := deriv (deriv R.value) s
    have hp0 : 0 ≤ p := by linarith
    have hd := ((((dR s).rpow_const (p := p-1) (Or.inl (hpos s).ne')).const_mul p).mul (dR' s)).deriv
    simp only [Pi.mul_def] at hd
    rw [Φd,hd,show deriv U s = _ from d (p/2) s]
    have sqpow : (r^(p/2-1))^2 = r^(p-2) := by
      rw [←Real.rpow_two,←Real.rpow_mul (hpos s).le]; congr 1; ring
    simp only [show p-1-1=p-2 by ring]
    change 2*((p/2)*r^(p/2-1)*u)^2 ≤ (p*(u*(p-1)*r^(p-2)))*u+p*r^(p-1)*v
    rw [mul_pow,mul_pow,sqpow]
    have hh : 0 ≤ p*(p-2) := mul_nonneg hp0 (sub_nonneg.mpr hp)
    have hmain := mul_nonneg (mul_nonneg hh (Real.rpow_nonneg (hpos s).le (p-2))) (sq_nonneg u)
    have hrem := mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg (hpos s).le (p-1))) (R.curvature s)
    change 0 ≤ p*r^(p-1)*v at hrem
    nlinarith only [hmain,hrem]
  refine ⟨sqval s,hU,hchain,curv,?_,?_⟩
  · intro hwall
    rw [d p s,R.wallSlope s hwall,mul_zero]
  · intro f c B hf hc
    have hB := (abs_nonneg c).trans hc
    have hp0 : 0 ≤ p := by linarith
    have fac : |f-c*s| ≤ (1+2*B)*R.value s := by
      have H : |c*s| ≤ B*(2*R.value s) := by
        rw [abs_mul]; exact mul_le_mul hc (R.controls s) (abs_nonneg _) hB
      exact ((abs_sub _ _).trans (add_le_add (hf.trans (R.floor s)) H)).trans_eq (by ring)
    rw [abs_mul,d p s,abs_mul,abs_mul,abs_of_nonneg hp0,abs_of_nonneg (Real.rpow_nonneg (hpos s).le _)]
    have hlead := mul_le_of_le_one_right (mul_nonneg hp0 (Real.rpow_nonneg (hpos s).le (p-1))) (R.slope s)
    have he : (R.value s)^(p-1)*R.value s = (R.value s)^p := by rw [←Real.rpow_add_one (hpos s).ne',sub_add_cancel]
    calc _ ≤ (p*(R.value s)^(p-1))*((1+2*B)*R.value s) :=
           mul_le_mul hlead fac (abs_nonneg _) (mul_nonneg hp0 (Real.rpow_nonneg (hpos s).le _))
         _ = p*(1+2*B)*((R.value s)^(p-1)*R.value s) := by ring
         _ = _ := by rw [he]

end Cowling
