module

public import Cowling.WeakToroidalTestLimit

@[expose] public section

/-! A global weak gradient permits a continuous weight to have different one-sided
normal derivatives at a conductor boundary. The distributional product formula
retains both the weighted physical current and the gradient contribution. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The integration-by-parts identity specifies the global weak gradient. A toroidal
test weight is constant on vacuum components in the weak sense and has no angular derivative. -/
structure ToroidalTestWeight (G : Set (E 3)) where
  value : E 3 → ℝ
  grad : E 3 → E 3
  bound : ℝ
  value_measurable : Measurable value
  grad_measurable : Measurable grad
  value_bound : ∀ x, |value x| ≤ bound
  grad_bound : ∀ x, ‖grad x‖ ≤ bound
  weakGradient : ∀ X : Test (E 3), (∫ x, value x*divergence X x) = -(∫ x, inner ℝ (grad x) (X x))
  angular : ∀ᵐ x ∂volume, inner ℝ (grad x) (unitCavityField x) = 0
  vacuum : ∀ᵐ x ∂volume.restrict Gᶜ, grad x = 0

theorem partial_mul {f g : E 3 → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    spatialPartial k (fun y => f y*g y) x = f x*spatialPartial k g x+g x*spatialPartial k f x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y*g y) x = _ at h
  simp [spatialPartial,h]

theorem partial_mul_sub {a b c d : E 3 → ℝ} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) (k : Fin 3) :
    spatialPartial k (fun y => a y*b y-c y*d y) x = a x*spatialPartial k b x+b x*spatialPartial k a x-
      (c x*spatialPartial k d x+d x*spatialPartial k c x) := by
  have h := (((ha.hasFDerivAt.mul hb.hasFDerivAt).sub (hc.hasFDerivAt.mul hd.hasFDerivAt))).fderiv
  change fderiv ℝ (fun y => a y*b y-c y*d y) x = _ at h
  simp [spatialPartial,h]

/-- Both vector identities use the standard Cartesian orientation of curl and the cross product. -/
theorem divergence_test_products {f : E 3 → E 3} (hf : Differentiable ℝ f) (p : Test ℝ) (v : Test (E 3)) (x : E 3) :
    divergence (fun y => p y • f y) x = inner ℝ (f x) (gradient p x)+p x*divergence f x ∧
    divergence (fun y => cross3 (v y) (f y)) x = inner ℝ (f x) (curl3 v x)-inner ℝ (curl3 f x) (v x) := by
  have hf' (i : Fin 3) := ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiable.comp hf) x
  have hv (i : Fin 3) : DifferentiableAt ℝ (fun y => v y i) x := (coordTest v i).contDiff.differentiable (by simp) x
  have hp := p.contDiff.differentiable (by simp) x
  have hs (i : Fin 3) : spatialPartial i (fun y => (p y • f y) i) x =
      p x*spatialPartial i (fun y => f y i) x+f x i*spatialPartial i p x := partial_mul hp (hf' i) i
  have h₀ := partial_mul_sub (hv 1) (hf' 2) (hv 2) (hf' 1) 0
  have h₁ := partial_mul_sub (hv 2) (hf' 0) (hv 0) (hf' 2) 1
  have h₂ := partial_mul_sub (hv 0) (hf' 1) (hv 1) (hf' 0) 2
  constructor
  · simp only [divergence,Fin.sum_univ_three,hs,inner_eq_dot,dot,gradient]; ring
  · simp only [divergence,Fin.sum_univ_three]
    change spatialPartial 0 (fun y => v y 1*f y 2-v y 2*f y 1) x+
      spatialPartial 1 (fun y => v y 2*f y 0-v y 0*f y 2) x+
      spatialPartial 2 (fun y => v y 0*f y 1-v y 1*f y 0) x = _
    change spatialPartial 0 (fun y => v y 1*f y 2-v y 2*f y 1) x = _ at h₀
    change spatialPartial 1 (fun y => v y 2*f y 0-v y 0*f y 2) x = _ at h₁
    change spatialPartial 2 (fun y => v y 0*f y 1-v y 1*f y 0) x = _ at h₂
    rw [h₀,h₁,h₂]
    simp [inner_eq_dot,dot,Fin.sum_univ_three,curl3,comp_def]
    ring

theorem inner_cross_cyclic (a b c : E 3) : inner ℝ a (cross3 b c) = -inner ℝ (cross3 a c) b := by
  simp [inner_eq_dot,dot,Fin.sum_univ_three,cross3]; ring

def weightProduct {G : Set (E 3)} (W : ToroidalTestWeight G) : Field → Field :=
  boundedFieldProduct W.value W.value_measurable W.value_bound

theorem weightProduct_continuous {G : Set (E 3)} (W : ToroidalTestWeight G) : Continuous (weightProduct W) := by
  apply LipschitzWith.continuous (K := ⟨W.bound,(abs_nonneg _).trans (W.value_bound 0)⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v; simp only [dist_eq_norm]; exact boundedFieldProduct_diff _ _ W.value_bound u v

theorem weightCross_memLp {G : Set (E 3)} (W : ToroidalTestWeight G) (v : Field) :
    MemLp (fun x => cross3 (W.grad x) (v x)) 2 volume := by
  have hc : Continuous (fun p : E 3 × E 3 => cross3 p.1 p.2) := by unfold cross3; fun_prop
  apply ((Lp.memLp v).norm.const_mul W.bound).mono'
    ((hc.measurable.comp (W.grad_measurable.prodMk (Lp.stronglyMeasurable v).measurable)).aestronglyMeasurable)
  filter_upwards with x
  exact (norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right (W.grad_bound x) (norm_nonneg _))

def weightCross {G : Set (E 3)} (W : ToroidalTestWeight G) (v : Field) : Field := (weightCross_memLp W v).toLp _

theorem weightCross_continuous {G : Set (E 3)} (W : ToroidalTestWeight G) : Continuous (weightCross W) := by
  have hC := (norm_nonneg _).trans (W.grad_bound 0)
  apply LipschitzWith.continuous (K := ⟨W.bound,hC⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simp only [dist_eq_norm]
  calc
   _ ≤ ‖W.bound • (u-v)‖ := ?_
   _ = _ := by rw [norm_smul,Real.norm_of_nonneg hC]; rfl
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (weightCross W u) (weightCross W v),(weightCross_memLp W u).coeFn_toLp,
    (weightCross_memLp W v).coeFn_toLp,Lp.coeFn_smul W.bound (u-v),Lp.coeFn_sub u v] with x h hu hv hy hs
  change weightCross W u x = _ at hu; change weightCross W v x = _ at hv
  have he : cross3 (W.grad x) (u x)-cross3 (W.grad x) (v x) = cross3 (W.grad x) (u x-v x) := by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  simp only [h,Pi.sub_apply,hu,hv,he,hy,Pi.smul_apply,hs,norm_smul,Real.norm_of_nonneg hC]
  exact (norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right (W.grad_bound x) (norm_nonneg _))

theorem weightProduct_ae {G : Set (E 3)} (W : ToroidalTestWeight G) (v : Field) :
    weightProduct W v =ᵐ[volume] fun x => W.value x • v x := boundedFieldProduct_ae _ _ _ v

theorem weightCross_ae {G : Set (E 3)} (W : ToroidalTestWeight G) (v : Field) :
    weightCross W v =ᵐ[volume] fun x => cross3 (W.grad x) (v x) := (weightCross_memLp W v).coeFn_toLp

theorem physical_test_pair_integrable (b : Field) (v : Test (E 3)) :
    Integrable (fun x => inner ℝ (b x) (v x)) volume :=
  (L2.integrable_inner b (testField v)).congr ((testField_eq_ae v).mono (fun x h => congrArg (inner ℝ (b x)) h))

/-- A bounded weak scalar multiplier obeys the curl product rule on a smooth
field. This identity uses its distributional gradient on all of physical space. -/
theorem weighted_smooth_curl_pair {G : Set (E 3)} (W : ToroidalTestWeight G) {F K : Field}
    {f : E 3 → E 3} (hsm : ContDiff ℝ ∞ f) (hf : F =ᵐ[volume] f) (hk : K =ᵐ[volume] curl3 f)
    (v : Test (E 3)) :
    (∫ x, inner ℝ (weightProduct W F x) (curl3 v x)) =
      ∫ x, inner ℝ ((weightProduct W K+weightCross W F) x) (v x) := by
  let B := weightProduct W F
  let J := weightProduct W K
  let Z := weightCross W F
  have hB : B =ᵐ[volume] fun x => W.value x • f x := (weightProduct_ae W F).trans (hf.mono (fun x h => congrArg (W.value x • ·) h))
  have hJ : J =ᵐ[volume] fun x => W.value x • curl3 f x := (weightProduct_ae W K).trans (hk.mono (fun x h => congrArg (W.value x • ·) h))
  have hZ : Z =ᵐ[volume] fun x => cross3 (W.grad x) (f x) := (weightCross_ae W F).trans (hf.mono (fun x h => congrArg (cross3 (W.grad x)) h))
  let X := fun x => cross3 (v x) (f x)
  have hv := v.contDiff
  have hX : ContDiff ℝ ∞ X := by
    apply (contDiff_piLp 2).mpr
    intro i; fin_cases i <;> dsimp [X,cross3] <;> fun_prop (disch := assumption)
  have hK : HasCompactSupport X := v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => subset_tsupport _ (fun he => hx (by simp [X,he,cross3]))) (isClosed_tsupport _))
  let Y : Test (E 3) := ⟨X,hX,hK,subset_univ _⟩
  have hcurl : Integrable (fun x => inner ℝ (B x) (curl3 v x)) volume := physical_test_pair_integrable B (curlTest v)
  have h : (∫ x, inner ℝ (B x) (curl3 v x))-(∫ x, inner ℝ (J x) (v x)) = ∫ x, inner ℝ (Z x) (v x) := by
    calc
      _ = ∫ x, W.value x*divergence Y x := by
        rw [←integral_sub hcurl (physical_test_pair_integrable J v)]
        apply integral_congr_ae
        filter_upwards [hB,hJ] with x hx h₁
        have hp := (divergence_test_products (hsm.differentiable (by simp)) 0 v x).2
        change divergence Y x = _ at hp
        simp only [hx,h₁,real_inner_smul_left,hp,mul_sub]
      _ = -(∫ x, inner ℝ (W.grad x) (Y x)) := W.weakGradient Y
      _ = _ := by
        rw [←integral_neg]; apply integral_congr_ae
        filter_upwards [hZ] with x hx
        change -inner ℝ (W.grad x) (cross3 (v x) (f x)) = _
        rw [inner_cross_cyclic,neg_neg,hx]
  calc
    _ = (∫ x, inner ℝ (J x) (v x))+(∫ x, inner ℝ (Z x) (v x)) := by linarith only [h]
    _ = _ := by
      rw [←integral_add (physical_test_pair_integrable J v) (physical_test_pair_integrable Z v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add J Z] with x hx
      change _ = inner ℝ ((J+Z) x) (v x)
      rw [hx,Pi.add_apply,inner_add_left]

/-- A bounded weakly differentiable weight multiplies a smooth toroidal test in
the distributional curl identity, even with a jump in its normal derivative. -/
theorem weighted_smooth_toroidal_graph {G : Set (E 3)} (W : ToroidalTestWeight G) {F K : Field}
    {f : E 3 → E 3} (hsm : ContDiff ℝ ∞ f) (hf : F =ᵐ[volume] f) (hk : K =ᵐ[volume] curl3 f)
    (hd : ∀ᵐ x ∂volume, divergence f x = 0) (hθ : ∀ x, ∃ a : ℝ, f x = a • unitCavityField x) :
    CurlGraph univ (weightProduct W F) (weightProduct W K+weightCross W F) := by
  let B := weightProduct W F
  have hB : B =ᵐ[volume] fun x => W.value x • f x := (weightProduct_ae W F).trans (hf.mono (fun x h => congrArg (W.value x • ·) h))
  refine ⟨fun p => ?_,weighted_smooth_curl_pair W hsm hf hk,by simp⟩
  · let X : Test (E 3) := ⟨fun y => p y • f y,p.contDiff.smul hsm,p.hasCompactSupport.smul_right,subset_univ _⟩
    calc
      _ = ∫ x, W.value x*divergence X x := by
        apply integral_congr_ae
        filter_upwards [hB,hd] with x hx h₁
        change inner ℝ (B x) _ = _
        rw [hx,real_inner_smul_left]
        have h := (divergence_test_products (hsm.differentiable (by simp)) p 0 x).1
        change divergence X x = _ at h
        rw [h,h₁,mul_zero,add_zero]
      _ = _ := (W.weakGradient X).trans (by
        rw [neg_eq_zero]
        apply integral_eq_zero_of_ae
        filter_upwards [W.angular] with x h
        obtain ⟨a,ha⟩ := hθ x
        change inner ℝ (W.grad x) (p x • f x) = 0
        rw [ha,real_inner_smul_right,real_inner_smul_right,h,mul_zero,mul_zero])

end Cowling.Weak
