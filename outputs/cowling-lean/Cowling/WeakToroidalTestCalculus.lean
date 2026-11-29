module

public import Cowling.WeakVacuumCirculation

@[expose] public section

/-! This calculation identifies the physical current of the regularized unsigned-mass
test. A horizontal ray integral supplies its smooth extension through the axis. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Cowling.Weak

/-- The circulation gradient of a smooth equivariant field is determined by its meridional curl. -/
theorem circulation_partials {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (x : E 3) :
    let A := fun y => toroidalAmplitude y (f y)
    let j := curl3 f x
    spatialPartial 0 A x = x 0*j 2 ∧ spatialPartial 1 A x = x 1*j 2 ∧
      spatialPartial 2 A x = -horizontalMoment x j := by
  let P (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)
  have hd (k : Fin 3) := ((P k).differentiable.comp hf x).hasFDerivAt
  have h := (((P 0).hasFDerivAt.mul (hd 1)).sub ((P 1).hasFDerivAt.mul (hd 0))).fderiv
  change fderiv ℝ (fun y => toroidalAmplitude y (f y)) x = _ at h
  have hrot := infinitesimal_rotation hf ha x
  have h₀ := hrot 0
  have h₁ := hrot 1
  have h₂ := hrot 2
  change _ = -f x 1 at h₀
  change _ = f x 0 at h₁
  change _ = 0 at h₂
  dsimp only
  simp only [spatialPartial] at *
  rw [h]
  simp [curl3,horizontalMoment,spatialPartial,P,comp_def,EuclideanSpace.single] at *
  constructor
  · linarith only [h₀]
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

def toroidalTestValue (ε : ℝ) (x b : E 3) := massSlope ε (toroidalAmplitude x b) • unitCavityField x

def toroidalTestCurrent (ε : ℝ) (x b j : E 3) := massCurvature ε (toroidalAmplitude x b) • (j-azimuthalPart x j)

/-- The ray representation removes the apparent singularity of the nonlinear physical test
at zero radius for a smooth equivariant field. -/
theorem smooth_toroidal_test {ε : ℝ} (he : 0 < ε) {f l : E 3 → E 3}
    (hf : ContDiff ℝ ∞ f) (hl : ContDiff ℝ ∞ l) (hcurl : curl3 f = l)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) :
    ContDiff ℝ ∞ (fun x => toroidalTestValue ε x (f x)) := by
  let A := fun x => toroidalAmplitude x (f x)
  let q := fun x : E 3 => ∫ a in Icc (0:ℝ) 1, a*l (horizontalDilation a x) 2
  let R := fun x : E 3 => (!₂[-x 1,x 0,0] : E 3)
  have hq : ContDiff ℝ ∞ q := by
    apply smooth_compact_parameter_average (F := fun p : E 3 × ℝ => p.2*l (horizontalDilation p.2 p.1) 2)
    have hd : ContDiff ℝ ∞ (fun p : E 3 × ℝ => horizontalDilation p.2 p.1) := by
      apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> dsimp [horizontalDilation] <;> fun_prop
    exact contDiff_snd.mul (((EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).contDiff.comp hl).comp hd)
  have hA : ContDiff ℝ ∞ A := by unfold A toroidalAmplitude; fun_prop
  have hpos (x) : 0 < (A x)^2+ε^2 := by positivity
  have hR : ContDiff ℝ ∞ R := by
    apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> dsimp [R] <;> fun_prop
  have hsm := (hq.div (((hA.pow 2).add contDiff_const).sqrt (fun x => (hpos x).ne')) (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')).smul hR
  convert! hsm using 1
  funext x
  by_cases hx : rhoSquared3 x = 0
  · have hxy : x 0 = 0 ∧ x 1 = 0 := by unfold rhoSquared3 at hx; exact ⟨by nlinarith only [hx,sq_nonneg (x 1)],by nlinarith only [hx,sq_nonneg (x 0)]⟩
    ext i; fin_cases i <;> simp [toroidalTestValue,unitCavityField,R,hxy.1,hxy.2]
  · have h := smooth_angular_coefficient hf ha x hx
    rw [hcurl] at h
    change toroidalAmplitude x (f x)/rhoSquared3 x = q x at h
    ext i; fin_cases i <;> simp [toroidalTestValue,unitCavityField,R,massSlope,←h,A,div_eq_mul_inv] <;> ring

/-- Away from the axis a differentiable change of circulation is solenoidal. Its curl
is the meridional current times the derivative of that change. -/
theorem circulation_chain_derivatives (p dp : ℝ → ℝ) (hd : ∀ s, HasDerivAt p (dp s) s) {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (x : E 3) (hx : rhoSquared3 x ≠ 0) :
    let T := fun y => p (toroidalAmplitude y (f y)) • unitCavityField y
    divergence T x = 0 ∧ curl3 T x = dp (toroidalAmplitude x (f x)) • (curl3 f x-azimuthalPart x (curl3 f x)) := by
  let A := fun y => toroidalAmplitude y (f y)
  let s := fun y => p (A y)/rhoSquared3 y
  let e (k : Fin 3) := EuclideanSpace.single (𝕜 := ℝ) k 1
  let j := curl3 f x
  have hA : Differentiable ℝ A := by unfold A toroidalAmplitude; fun_prop
  have hp (k : Fin 3) : spatialPartial k s x =
      (dp (A x)*spatialPartial k A x*rhoSquared3 x-
        p (A x)*(radiusDerivative x (e k)))/(rhoSquared3 x)^2 := by
    have h := (((hd _).comp_hasFDerivAt x (hA x).hasFDerivAt).mul
      ((hasDerivAt_inv hx).comp_hasFDerivAt x (hasFDerivAt_radiusSquared x))).fderiv
    change fderiv ℝ s x = _ at h
    simp [spatialPartial,h,e,smul_eq_mul]; field_simp [hx]; ring
  have hs : DifferentiableAt ℝ s x := by
    have hn := (hd (A x)).comp_hasFDerivAt x (hA x).hasFDerivAt
    exact (hn.mul ((hasDerivAt_inv hx).comp_hasFDerivAt x (hasFDerivAt_radiusSquared x))).differentiableAt
  let T := fun y => p (toroidalAmplitude y (f y)) • unitCavityField y
  have h₀ : (fun y => T y 0) = fun y => -(y 1)*s y := by
    funext y; change p (A y)*(-y 1/rhoSquared3 y) = _; dsimp [s]; ring
  have h₁ : (fun y => T y 1) = fun y => y 0*s y := by
    funext y; change p (A y)*(y 0/rhoSquared3 y) = _; dsimp [s]; ring
  have h₂ : (fun y => T y 2) = 0 := by funext y; change _*(0:ℝ) = 0; ring
  let P (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)
  have d₀ (i : Fin 3) : spatialPartial i (fun y => T y 0) x = -(x 1)*spatialPartial i s x+(-(e i) 1)*s x := by
    have h := ((P 1).hasFDerivAt.neg.mul hs.hasFDerivAt).fderiv
    change fderiv ℝ (fun y : E 3 => -(y 1)*s y) x = _ at h
    rw [h₀,spatialPartial,h]; simp [spatialPartial,P,e]
  have d₁ (i : Fin 3) : spatialPartial i (fun y => T y 1) x = x 0*spatialPartial i s x+((e i) 0)*s x := by
    have h := ((P 0).hasFDerivAt.mul hs.hasFDerivAt).fderiv
    change fderiv ℝ (fun y : E 3 => y 0*s y) x = _ at h
    rw [h₁,spatialPartial,h]; simp [spatialPartial,P,e]
  obtain ⟨a₀,a₁,a₂⟩ := circulation_partials hf ha x
  change spatialPartial 0 A x = x 0*j 2 at a₀
  change spatialPartial 1 A x = x 1*j 2 at a₁
  change spatialPartial 2 A x = -horizontalMoment x j at a₂
  change divergence T x = 0 ∧ curl3 T x = dp (A x) • (j-azimuthalPart x j)
  have d₂ (i : Fin 3) : spatialPartial i (fun y => T y 2) x = 0 := by rw [h₂]; simp [spatialPartial]
  constructor
  · simp [divergence,Fin.sum_univ_three,d₀,d₁,d₂,hp,a₀,a₁,e,radiusDerivative,EuclideanSpace.single]
    ring
  · ext i; fin_cases i <;> simp only [curl3,WithLp.ofLp_toLp] <;>
      simp only [d₀,d₁,d₂,hp,a₀,a₁,a₂] <;>
      simp [e,radiusDerivative,EuclideanSpace.single,azimuthalPart,unitCavityField,horizontalMoment,s,A,toroidalAmplitude] <;>
      field_simp [hx] <;> unfold rhoSquared3 <;> ring

/-- Away from the axis the nonlinear test is solenoidal and its curl is the
meridional current times the curvature of the mass regularization. -/
theorem toroidal_test_derivatives {ε : ℝ} (he : 0 < ε) {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (x : E 3) (hx : rhoSquared3 x ≠ 0) :
    let T := fun y => toroidalTestValue ε y (f y)
    divergence T x = 0 ∧ curl3 T x = toroidalTestCurrent ε x (f x) (curl3 f x) :=
  circulation_chain_derivatives _ _ (fun s => (massDensity_hasDerivAt he s).2) hf ha x hx

theorem product_test_integrable {f : E 3 → ℝ} (hf : Continuous f) (g : Test ℝ) :
    Integrable (fun x => f x*g x) volume :=
  (hf.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left

theorem smooth_partial {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (spatialPartial i f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_partial_pair {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (g : Test ℝ) :
    (∫ x, f x*partialTest i g x) = -(∫ x, spatialPartial i f x*g x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (product_test_integrable (smooth_partial hf i).continuous g) (product_test_integrable hf.continuous (partialTest i g))
    (product_test_integrable hf.continuous g) (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => g.contDiff.differentiable (by simp) x)

theorem smooth_inner_expand {f : E 3 → E 3} (hf : Continuous f) (v : Test (E 3)) :
    (∫ x, inner ℝ (f x) (v x)) = ∑ i : Fin 3, ∫ x, f x i*coordTest v i x := by
  simp_rw [inner_eq_dot,dot]
  exact integral_finsetSum _ (fun i _ => product_test_integrable
    ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp hf) (coordTest v i))

/-- Scalar integration by parts in the three Cartesian directions gives the
global distributional divergence and curl identities. The component derivatives
need only be integrable against compact smooth probes. -/
theorem cartesian_curl_div_pair {f : E 3 → E 3} (hf : Continuous f)
    (hp : ∀ (j i : Fin 3) (p : Test ℝ),
      Integrable (fun x => spatialPartial i (fun y => f y j) x*p x) volume ∧
      (∫ x, f x j*spatialPartial i p x) = -(∫ x, spatialPartial i (fun y => f y j) x*p x)) :
    (∀ p : Test ℝ, (∫ x, inner ℝ (f x) (gradient p x)) = -(∫ x, divergence f x*p x)) ∧
    ∀ v : Test (E 3), (∫ x, inner ℝ (f x) (curl3 v x)) = ∫ x, inner ℝ (curl3 f x) (v x) := by
  let fp (i : Fin 3) := fun x => f x i
  have hd (i : Fin 3) : Continuous (fp i) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp hf
  have hparts (j i : Fin 3) (p : Test ℝ) :
      (∫ x, fp j x*spatialPartial i p x) = -(∫ x, spatialPartial i (fp j) x*p x) := (hp j i p).2
  constructor
  · intro p
    change (∫ x, inner ℝ (f x) (gradTest p x)) = _
    rw [smooth_inner_expand hf]
    change _ = -(∫ x, (∑ i : Fin 3, spatialPartial i (fp i) x)*p x)
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => (hp i i p).1),←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    exact hparts i i p
  · intro v
    let P := fun i => coordTest v i
    have h1 (i a b c d : Fin 3) : (∫ x, fp i x*(partialTest a (P b) x-partialTest c (P d) x)) =
        -(∫ x, spatialPartial a (fp i) x*P b x)+(∫ x, spatialPartial c (fp i) x*P d x) := by
      simp only [mul_sub]
      rw [integral_sub (product_test_integrable (hd i) _) (product_test_integrable (hd i) _)]
      change (∫ x, fp i x*spatialPartial a (P b) x)-(∫ x, fp i x*spatialPartial c (P d) x) = _
      rw [hparts,hparts,sub_neg_eq_add]
    have h2 (i a b c d : Fin 3) : (∫ x, (spatialPartial a (fp b) x-spatialPartial c (fp d) x)*P i x) =
        (∫ x, spatialPartial a (fp b) x*P i x)-(∫ x, spatialPartial c (fp d) x*P i x) := by
      simp only [sub_mul]
      exact integral_sub (hp b a (P i)).1 (hp d c (P i)).1
    let a : Fin 3 → Fin 3 := ![1,2,0]
    let b : Fin 3 → Fin 3 := ![2,0,1]
    have hci (i : Fin 3) : Integrable (fun x => curl3 f x i*P i x) volume := by
      have hc (x) : curl3 f x i = spatialPartial (a i) (fp (b i)) x-spatialPartial (b i) (fp (a i)) x := by
        fin_cases i <;> rfl
      simp_rw [hc,sub_mul]
      exact (hp (b i) (a i) _).1.sub (hp (a i) (b i) _).1
    have he : (∫ x, inner ℝ (curl3 f x) (v x)) = ∑ i : Fin 3, ∫ x, curl3 f x i*P i x := by
      simp_rw [inner_eq_dot,dot]
      exact integral_finsetSum _ (fun i _ => hci i)
    simp_rw [←curlTest_apply v]
    rw [smooth_inner_expand hf,he,Fin.sum_univ_three,Fin.sum_univ_three]
    change (∫ x, fp 0 x*(partialTest 1 (P 2) x-partialTest 2 (P 1) x))+
      (∫ x, fp 1 x*(partialTest 2 (P 0) x-partialTest 0 (P 2) x))+
      (∫ x, fp 2 x*(partialTest 0 (P 1) x-partialTest 1 (P 0) x)) =
      (∫ x, (spatialPartial 1 (fp 2) x-spatialPartial 2 (fp 1) x)*P 0 x)+
      (∫ x, (spatialPartial 2 (fp 0) x-spatialPartial 0 (fp 2) x)*P 1 x)+
      (∫ x, (spatialPartial 0 (fp 1) x-spatialPartial 1 (fp 0) x)*P 2 x)
    simp only [h1,h2]; ring

/-- Cartesian integration by parts holds globally for a smooth field, with only the
probe required to have compact support. -/
theorem smooth_curl_div_pair {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f) :
    (∀ p : Test ℝ, (∫ x, inner ℝ (f x) (gradient p x)) = -(∫ x, divergence f x*p x)) ∧
    ∀ v : Test (E 3), (∫ x, inner ℝ (f x) (curl3 v x)) = ∫ x, inner ℝ (curl3 f x) (v x) := by
  apply cartesian_curl_div_pair hf.continuous
  intro j i p
  have hd := (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).contDiff.comp hf
  exact ⟨product_test_integrable (smooth_partial hd i).continuous p,smooth_partial_pair hd i p⟩

end Cowling.Weak
