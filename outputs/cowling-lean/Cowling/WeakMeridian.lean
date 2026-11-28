module

public import Cowling.WeakTransmission
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! The cylindrical Green identity is global on the positive meridional half-plane.
Compact tests can cross any number of conductor and cavity boundaries. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

/-- The two coordinates of the open meridional half-plane are radius and height. -/
def meridianHalf : Set (ℝ × ℝ) := {x | 0 < x.1}

theorem isOpen_meridianHalf : IsOpen meridianHalf := isOpen_lt continuous_const continuous_fst

/-- This is the directional derivative in the meridian plane. -/
def meridianD (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x v

theorem meridianD_regular {f : ℝ × ℝ → ℝ} {n m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f meridianHalf) (hm : m+1 ≤ n) (v : ℝ × ℝ) :
    ContDiffOn ℝ m (meridianD v f) meridianHalf :=
  (hf.fderiv_of_isOpen isOpen_meridianHalf hm).clm_apply contDiffOn_const

/-- The directional derivatives agree with derivatives of the two coordinate slices. -/
theorem meridianD_slices {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    meridianD (1,0) f x = deriv (fun t => f (t,x.2)) x.1 ∧
    meridianD (0,1) f x = deriv (fun t => f (x.1,t)) x.2 := by
  have hr : HasDerivAt (fun t : ℝ => (t,x.2)) (1,0) x.1 :=
    HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ _)
  have hz : HasDerivAt (fun t : ℝ => (x.1,t)) (0,1) x.2 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id' _)
  exact ⟨(hf.hasFDerivAt.comp_hasDerivAt _ hr).deriv.symm,
    (hf.hasFDerivAt.comp_hasDerivAt _ hz).deriv.symm⟩

/-- This expression is the negative cylindrical Laplacian, multiplied by the radius. -/
def meridianSource (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  -meridianD (1,0) (fun y => y.1 * meridianD (1,0) f y) x
  - meridianD (0,1) (fun y => y.1 * meridianD (0,1) f y) x + f x / x.1

theorem meridianSource_eq {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridianHalf)
    {x : ℝ × ℝ} (hx : x ∈ meridianHalf) :
    meridianSource f x = -x.1 * meridionalOp 1 0 0 (fun r z => f (r,z)) x.1 x.2 := by
  have hopen := isOpen_meridianHalf
  have hr : 0 < x.1 := hx
  have df {p : ℝ × ℝ} (hp : p ∈ meridianHalf) :=
    ((hf.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num))
  have ddir (v : ℝ × ℝ) := ((meridianD_regular hf (m := 1) (by norm_num) v).contDiffAt
    (hopen.mem_nhds hx)).differentiableAt (by norm_num)
  have dr := (meridianD_slices (df hx)).1
  have drr := (meridianD_slices (ddir (1,0))).1
  have dzz := (meridianD_slices (ddir (0,1))).2
  have hrnear : (fun t => meridianD (1,0) f (t,x.2)) =ᶠ[𝓝 x.1]
      deriv (fun t => f (t,x.2)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (meridianD_slices (df (p := (t,x.2)) ht)).1
  have hznear : (fun t => meridianD (0,1) f (x.1,t)) = deriv (fun t => f (x.1,t)) :=
    funext (fun t => (meridianD_slices (df (p := (x.1,t)) hr)).2)
  have prod (v : ℝ × ℝ) : meridianD v (fun y => y.1 * meridianD v f y) x =
      v.1 * meridianD v f x + x.1 * meridianD v (meridianD v f) x := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).mul (ddir v).hasFDerivAt
    change fderiv ℝ (Prod.fst * meridianD v f) x v = _
    rw [h.fderiv]
    simp [meridianD, mul_comm, add_comm]
  rw [meridianSource, prod, prod, drr, dzz, dr, hrnear.deriv_eq, hznear]
  simp only [meridionalOp, radialPotentialOp, one_mul, zero_mul, sub_zero]
  field_simp
  ring

/-- Multiplication by a compactly supported test localizes a coefficient that is
only continuous on the positive half-plane. -/
theorem meridian_test_product_integrable {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f meridianHalf)
    (hg : Continuous g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ meridianHalf) :
    Integrable (fun x => f x * g x) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans (subset_tsupport g))).mp
  exact ContinuousOn.integrableOn_compact hk ((hf.mono hs).mul hg.continuousOn)

theorem meridian_flux_ibp {F φ : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F meridianHalf) (hφ : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ meridianHalf) (v : ℝ × ℝ) :
    (∫ x, F x * meridianD v φ x) = -(∫ x, meridianD v F x * φ x) := by
  have hF' := (meridianD_regular hF (m := 0) (by norm_num) v).continuousOn
  have hφ' : Continuous (meridianD v φ) := ((hφ.fderiv_right (m := 0) (by norm_num)).clm_apply
    contDiff_const).continuous
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (meridian_test_product_integrable hF' hφ.continuous hk hs)
    (meridian_test_product_integrable hF.continuousOn hφ' (HasCompactSupport.fderiv_apply ℝ hk v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs))
    (meridian_test_product_integrable hF.continuousOn hφ.continuous hk hs)
    (fun x hx => (hF.contDiffAt (isOpen_meridianHalf.mem_nhds (hs hx))).differentiableAt (by norm_num))
    (fun x _ => hφ.differentiable (by norm_num) x)

/-- The normalized poloidal energy form pairs the two gradient components and the
angular term. Integration is with respect to ordinary meridional area. -/
def meridianForm (f φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x : ℝ × ℝ, (x.1 * meridianD (1,0) f x) * meridianD (1,0) φ x) +
  (∫ x : ℝ × ℝ, (x.1 * meridianD (0,1) f x) * meridianD (0,1) φ x) +
  ∫ x : ℝ × ℝ, (f x / x.1) * φ x

/-- This whole-plane integration by parts matches the two fluxes everywhere a test
crosses a material interface. No boundary condition on the test is imposed there. -/
theorem meridian_green_identity {f φ : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridianHalf)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ meridianHalf) :
    meridianForm f φ = ∫ x, meridianSource f x * φ x := by
  have hF (v : ℝ × ℝ) : ContDiffOn ℝ 1 (fun y : ℝ × ℝ => y.1 * meridianD v f y) meridianHalf :=
    contDiff_fst.contDiffOn.mul (meridianD_regular hf (by norm_num) v)
  have hI (v : ℝ × ℝ) := meridian_test_product_integrable
    (meridianD_regular (hF v) (m := 0) (by norm_num) v).continuousOn hφ.continuous hk hs
  have hA := meridian_test_product_integrable
    (hf.continuousOn.div continuous_fst.continuousOn (s := meridianHalf) (fun y hx => (show 0 < y.1 from hx).ne'))
    hφ.continuous hk hs
  rw [meridianForm, meridian_flux_ibp (hF (1,0)) hφ hk hs, meridian_flux_ibp (hF (0,1)) hφ hk hs]
  simp only [meridianSource, add_mul, sub_mul, neg_mul]
  have hsum := integral_add ((hI (1,0)).neg.sub (hI (0,1))) hA
  have hsub := integral_sub (hI (1,0)).neg (hI (0,1))
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.div_apply] at hsum hsub
  rw [hsum, hsub, integral_neg]
  ring

/-- A single global test handles the unbounded vacuum and all bounded cavities.
Removing their nonnegative source contributions gives the conductor inequality. -/
theorem meridian_transmission_inequality {f φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ 2 f meridianHalf) (hφ : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ meridianHalf)
    (hpos : ∀ x, 0 ≤ φ x) (hD : MeasurableSet D)
    (hvac : ∀ x ∈ meridianHalf \ D, meridionalOp 1 0 0 (fun r z => f (r,z)) x.1 x.2 ≤ 0) :
    (∫ x in D, meridianSource f x * φ x) ≤ meridianForm f φ := by
  have hF (v : ℝ × ℝ) : ContDiffOn ℝ 1 (fun y : ℝ × ℝ => y.1 * meridianD v f y) meridianHalf :=
    contDiff_fst.contDiffOn.mul (meridianD_regular hf (by norm_num) v)
  have hS (v : ℝ × ℝ) := (meridianD_regular (hF v) (m := 0) (by norm_num) v).continuousOn
  have hSrc : ContinuousOn (meridianSource f) meridianHalf := ((hS (1,0)).neg.sub (hS (0,1))).add
    (hf.continuousOn.div continuous_fst.continuousOn (s := meridianHalf) (fun y hx => (show 0 < y.1 from hx).ne'))
  have hI := meridian_test_product_integrable hSrc hφ.continuous hk hs
  rw [meridian_green_identity hf hφ hk hs, ← integral_indicator hD]
  apply integral_mono_ae (hI.indicator hD) hI
  filter_upwards with x
  by_cases hx : x ∈ D
  · simp [hx]
  rw [indicator_of_notMem hx]
  by_cases hx' : x ∈ tsupport φ
  · have h := hs hx'
    rw [meridianSource_eq hf h]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (show 0 < x.1 from h).le)
      (hvac x ⟨h,hx⟩)) (hpos x)
  · simp [image_eq_zero_of_notMem_tsupport hx']

end Cowling.Weak
