module

public import Cowling.ClassicalNewtonGradient
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Hölder's inequality for a finite positive kernel bounds a power
of its integral by its mass and the integral of the source power. -/
theorem newton_kernel_holder {α : Type*} [MeasurableSpace α] {μ : Measure α} {k g : α → ℝ} {p B : ℝ}
    (hp : 1 < p) (hk : Measurable k) (hk₀ : ∀ y, 0 ≤ k y) (hki : Integrable k μ)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y) (hB : ∀ y, g y ≤ B) :
    (∫ y, k y*g y ∂μ)^p ≤ (∫ y, k y*(g y)^p ∂μ)*(∫ y, k y ∂μ)^(p-1) := by
  let ν := μ.withDensity (fun y => ENNReal.ofReal (k y))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hki.2
  have hc (f : α → ℝ) : (∫ y, f y ∂ν) = ∫ y, k y*f y ∂μ := by
    rw [show ν = _ from rfl,integral_withDensity_eq_integral_toReal_smul (hk.ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
    simp only [ENNReal.toReal_ofReal (hk₀ _),smul_eq_mul]
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hg' : MemLp g (ENNReal.ofReal p) ν := MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ (fun y => by
    rw [Real.norm_of_nonneg (hg₀ y)]; exact hB y))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq (f := g) (g := fun _ => (1:ℝ))
    (ae_of_all _ hg₀) (ae_of_all _ (fun _ => zero_le_one)) hg' (memLp_const _)
  simp only [Real.one_rpow,mul_one] at h
  rw [hc,hc,hc] at h
  simp only [mul_one] at h
  have h₁ : 0 ≤ ∫ y, k y*g y ∂μ := integral_nonneg (fun y => mul_nonneg (hk₀ y) (hg₀ y))
  have h₂ : 0 ≤ ∫ y, k y*(g y)^p ∂μ := integral_nonneg (fun y => mul_nonneg (hk₀ y) (Real.rpow_nonneg (hg₀ y) _))
  have h₃ : 0 ≤ ∫ y, k y ∂μ := integral_nonneg hk₀
  have hq : (1/q)*p = p-1 := (by ring : (1/q)*p = p/q).trans hpq.div_conj_eq_sub_one
  have H := Real.rpow_le_rpow h₁ h hpq.pos.le
  rwa [Real.mul_rpow (Real.rpow_nonneg h₂ _) (Real.rpow_nonneg h₃ _),←Real.rpow_mul h₂,←Real.rpow_mul h₃,
    one_div_mul_cancel hpq.ne_zero,Real.rpow_one,hq] at H

/-- A nonnegative integrable kernel bounds translated averages in every
power norm above one by its mass, with the same constant for every
exponent. The output can be restricted to any measurable set. -/
theorem newton_local_convolution_bound {n : ℕ} {k u v : E n → ℝ} {K : Set (E n)} {p B : ℝ}
    (hp : 1 < p) (hk : Measurable k) (hk₀ : ∀ y, 0 ≤ k y) (hki : Integrable k)
    (hu : Measurable u) (hu₀ : ∀ y, 0 ≤ u y) (hB : ∀ y, u y ≤ B) (hui : Integrable (fun y => u y^p))
    (hK : MeasurableSet K) (hvi : IntegrableOn (fun x => |v x|^p) K volume)
    (hv : ∀ x ∈ K, |v x| ≤ ∫ y, k y*u (x+y)) :
    (∫ x in K, |v x|^p)^(1/p) ≤ (∫ y, k y)*(∫ y, u y^p)^(1/p) := by
  let M := ∫ y, k y
  let Z := ∫ y, u y^p
  let F (s : E n × E n) := k s.2*(u (s.1+s.2))^p
  let J (x : E n) := ∫ y, F (x,y)
  have hm : 0 ≤ M := integral_nonneg hk₀
  have hZ : 0 ≤ Z := integral_nonneg (fun y => Real.rpow_nonneg (hu₀ y) _)
  have hF (s : E n × E n) : 0 ≤ F s := mul_nonneg (hk₀ _) (Real.rpow_nonneg (hu₀ _) _)
  have hJ (x : E n) : 0 ≤ J x := integral_nonneg (fun y => hF (x,y))
  have hmeas : Measurable F := (hk.comp measurable_snd).mul ((hu.comp (measurable_fst.add measurable_snd)).pow_const p)
  have he (y : E n) : (∫ x, F (x,y)) = k y*Z := by
    change (∫ x, k y*u (x+y)^p) = k y*Z
    rw [integral_const_mul]
    exact congrArg (k y * ·) (integral_add_right_eq_self (μ := volume) (fun x => (u x)^p) y)
  have hint : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_,?_⟩
    · apply ae_of_all _ (fun y => ?_)
      exact (((measurePreserving_add_right volume y).integrable_comp_of_integrable hui).const_mul (k y))
    · have h (y : E n) : (∫ x, ‖F (x,y)‖) = k y*Z := by
        simp only [Real.norm_of_nonneg (hF _),he]
      simp_rw [h]
      exact hki.mul_const _
  have heJ : (∫ x, J x) = M*Z := by
    change (∫ x, ∫ y, F (x,y)) = _
    rw [integral_integral_swap (f := fun x y => F (x,y)) hint]
    simp_rw [he]
    exact integral_mul_const ..
  have hmain : (∫ x in K, |v x|^p) ≤ M^p*Z := by
    have hjI : Integrable (fun x => J x*M^(p-1)) := hint.integral_prod_left.mul_const _
    calc
      _ ≤ ∫ x in K, J x*M^(p-1) := setIntegral_mono_on hvi hjI.integrableOn hK (fun x hx =>
        (Real.rpow_le_rpow (abs_nonneg _) (hv x hx) (zero_lt_one.trans hp).le).trans
          (newton_kernel_holder hp hk hk₀ hki (hu.comp (measurable_const.add measurable_id)) (fun y => hu₀ (x+y)) (fun y => hB (x+y))))
      _ ≤ ∫ x, J x*M^(p-1) := setIntegral_le_integral hjI (ae_of_all _ (fun x => mul_nonneg (hJ x) (Real.rpow_nonneg hm _)))
      _ = (M*Z)*M^(p-1) := by rw [integral_mul_const,heJ]
      _ = M^(p-1)*M*Z := by ring
      _ = _ := by rw [←Real.rpow_add_one' hm (by linarith only [hp] : p-1+1 ≠ 0),sub_add_cancel]
  have hp₀ := zero_lt_one.trans hp
  calc _ ≤ (M^p*Z)^(1/p) := Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hmain (by positivity)
       _ = _ := by rw [Real.mul_rpow (Real.rpow_nonneg hm _) hZ,one_div,Real.rpow_rpow_inv hm hp₀.ne']

end Cowling
