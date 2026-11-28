module

public import Cowling.WeakMeridian
public import Cowling.WeakToroidalFlux

@[expose] public section

/-! A concave transformation of a linear meridional torsion profile gives a strict
adjoint weight for bounded drift. Its constant cavity traces and outward fluxes
transform by explicit factors. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The toroidal scalar diffusion operator includes a negative radial first derivative. -/
def toroidalStar (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  deriv (deriv (fun t => f t z)) r - deriv (fun t => f t z) r/r + deriv (deriv (f r)) z

/-- The drift coefficients include both the meridional velocity and the spatial
derivative of the scalar diffusivity. -/
def toroidalAdjoint (η b₁ b₂ : ℝ) (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  η*toroidalStar f r z + b₁*deriv (fun t => f t z) r + b₂*deriv (f r) z

def toroidalWeightTransform (k s : ℝ) := 2-Real.exp (-k*s)

theorem toroidalWeight_derivatives (k : ℝ) {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    let W := fun y => toroidalWeightTransform k (f y)
    let m := k*Real.exp (-k*f x)
    deriv W x = m*deriv f x ∧ deriv (deriv W) x = m*(deriv (deriv f) x-k*(deriv f x)^2) := by
  have hD {y} (hy : DifferentiableAt ℝ f y) :
      deriv (fun t => toroidalWeightTransform k (f t)) y = k*Real.exp (-k*f y)*deriv f y := by
    change deriv (fun t => 2-Real.exp (-k*f t)) y = _
    rw [(((hy.hasDerivAt.const_mul (-k)).exp).const_sub 2).deriv]
    ring
  refine ⟨hD (hf.differentiableAt (by norm_num)),?_⟩
  have hnear : deriv (fun y => toroidalWeightTransform k (f y)) =ᶠ[𝓝 x]
      fun y => k*Real.exp (-k*f y)*deriv f y := by
    filter_upwards [hf.eventually (by simp)] with y hy using hD (hy.differentiableAt (by norm_num))
  have h := (((hf.differentiableAt (by norm_num)).hasDerivAt.const_mul (-k)).exp).const_mul k
  have h' := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [hnear.deriv_eq,(h.fun_mul h'.hasDerivAt).deriv]
  ring

/-- The concavity correction is exactly minus the squared meridional gradient. -/
theorem toroidalAdjoint_transform (k η b₁ b₂ : ℝ) {q : ℝ → ℝ → ℝ} {r z : ℝ}
    (hr : ContDiffAt ℝ 2 (fun t => q t z) r) (hz : ContDiffAt ℝ 2 (q r) z) :
    toroidalAdjoint η b₁ b₂ (fun y s => toroidalWeightTransform k (q y s)) r z =
      k*Real.exp (-k*q r z)*(η*toroidalStar q r z + b₁*deriv (fun t => q t z) r +
      b₂*deriv (q r) z - k*η*((deriv (fun t => q t z) r)^2+(deriv (q r) z)^2)) := by
  obtain ⟨dr,drr⟩ := toroidalWeight_derivatives k hr
  obtain ⟨dz,dzz⟩ := toroidalWeight_derivatives k hz
  simp only [toroidalAdjoint,toroidalStar,dr,drr,dz,dzz]
  ring

/-- One linear torsion supersolution suffices for a uniform strict conductor
weight. The required damping depends on the drift bound and the range of the profile. -/
theorem toroidal_weight_from_torsion {η₀ L M : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) :
    ∃ k δ : ℝ, 0 < k ∧ 0 < δ ∧
      ∀ (q : ℝ → ℝ → ℝ) (r z η b₁ b₂ : ℝ), ContDiffAt ℝ 2 (fun t => q t z) r →
      ContDiffAt ℝ 2 (q r) z → 0 ≤ q r z → q r z ≤ M → toroidalStar q r z ≤ -1 →
      η₀ ≤ η → |b₁| ≤ L → |b₂| ≤ L →
      let W := fun y s => toroidalWeightTransform k (q y s)
      1 ≤ W r z ∧ W r z ≤ 2 ∧ toroidalAdjoint η b₁ b₂ W r z ≤ -δ*W r z := by
  let k := 1+L^2/η₀^2
  have hk : 0 < k := by dsimp [k]; positivity
  have hscale : L^2 ≤ k*η₀^2 := by dsimp [k]; field_simp; nlinarith only [sq_nonneg η₀]
  let δ := k*Real.exp (-k*M)*η₀/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨k,δ,hk,hδ,?_⟩
  intro q r z η b₁ b₂ hr hz hq hM hstar he hb₁ hb₂
  let X := deriv (fun t => q t z) r
  let Y := deriv (q r) z
  have hs (b x : ℝ) (hb : |b| ≤ L) : 4*k*η₀*(b*x-k*η₀*x^2) ≤ L^2 := by
    have hb' := (sq_le_sq₀ (abs_nonneg b) hL).2 hb
    rw [sq_abs] at hb'
    nlinarith only [sq_nonneg (2*k*η₀*x-b),hb']
  have hgrad : b₁*X+b₂*Y-k*η₀*(X^2+Y^2) ≤ η₀/2 := by
    have hm : 0 < 4*k*η₀ := by positivity
    apply (mul_le_mul_iff_right₀ hm).mp
    nlinarith only [hs b₁ X hb₁,hs b₂ Y hb₂,hscale]
  have hq' : η*toroidalStar q r z ≤ -η₀ := by
    nlinarith only [mul_le_mul_of_nonneg_left hstar (hη.le.trans he),he]
  have hdiff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hk.le)
    (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hrate : η*toroidalStar q r z + b₁*X+b₂*Y-k*η*(X^2+Y^2) ≤ -η₀/2 := by
    linarith only [hq',hgrad,hdiff]
  have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr hk.le))
  have hW : toroidalWeightTransform k (q r z) ≤ 2 := by unfold toroidalWeightTransform; linarith [Real.exp_pos (-k*q r z)]
  refine ⟨?_,hW,?_⟩
  · unfold toroidalWeightTransform
    linarith only [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hq)]
  · rw [toroidalAdjoint_transform k η b₁ b₂ hr hz]
    change k*Real.exp (-k*q r z)*(η*toroidalStar q r z+b₁*X+b₂*Y-k*η*(X^2+Y^2)) ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hrate (mul_pos hk (Real.exp_pos (-k*q r z))).le
    have h₂ := mul_le_mul_of_nonneg_left hE (mul_pos hk hη).le
    have h₃ := mul_le_mul_of_nonneg_left hW hδ.le
    dsimp [δ] at h₃ ⊢
    nlinarith only [h₁,h₂,h₃]

/-- On a cavity of constant base value C the normal derivative is multiplied by
one positive constant. The oriented weight flux therefore keeps its sign. -/
theorem toroidal_weight_boundary_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (k C : ℝ) {q n η : X → ℝ} (hc : ∀ᵐ x ∂μ, q x = C) :
    (∫ x, η x*(k*Real.exp (-k*q x)*n x) ∂μ) =
      k*Real.exp (-k*C)*(∫ x, η x*n x ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hc] with x hx
  rw [hx]; ring

/-- Finitely many positive cavity fluxes and one bulk rate give a common rate.
The assertion also covers a conductor with no toroidal cavity. -/
theorem exists_common_cavity_damping {n : ℕ} {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (h θ : Fin n → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 < θ j) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∀ j, δ*R*h j ≤ θ j := by
  have aux (s : Finset (Fin n)) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∀ j ∈ s, δ*R*h j ≤ θ j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨d,hd,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨d',hd',hle,hj⟩ := ih
      let δ := min d' (θ i/(R*h i))
      have hδ : 0 < δ := lt_min hd' (div_pos (hθ i) (mul_pos hR (hh i)))
      refine ⟨δ,hδ,(min_le_left _ _).trans hle,?_⟩
      intro j hj'
      rcases Finset.mem_insert.mp hj' with rfl | hjs
      · rw [mul_assoc]
        exact (le_div_iff₀ (mul_pos hR (hh _))).mp (min_le_right _ _)
      · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
          (hh _).le).trans (hj j hjs)
  obtain ⟨δ,hδ,hle,hj⟩ := aux Finset.univ
  exact ⟨δ,hδ,hle,fun j => hj j (Finset.mem_univ j)⟩

/-- Differentiating the transformed profile in the actual normal direction gives
the positive flux multiplier at a constant cavity trace. -/
theorem toroidal_weight_normal_derivative {q : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hq : DifferentiableAt ℝ q x)
    (n : ℝ × ℝ) (k C : ℝ) (hC : q x = C) :
    meridianD n (fun p => toroidalWeightTransform k (q p)) x =
      k*Real.exp (-k*C)*meridianD n q x := by
  have ht : HasDerivAt (toroidalWeightTransform k) (k*Real.exp (-k*q x)) (q x) := by
    convert! ((((hasDerivAt_id' (q x)).const_mul (-k)).exp).const_sub 2) using 1
    ring
  have hd := ht.comp_hasFDerivAt x hq.hasFDerivAt
  change fderiv ℝ (toroidalWeightTransform k ∘ q) x n = _
  rw [hd.fderiv]
  simp [hC,meridianD,mul_comm]

end Cowling.Weak
