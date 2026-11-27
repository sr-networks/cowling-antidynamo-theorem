module

public import Cowling.Weak
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! Smooth compactly supported tests give global distributional curl graph pairs
by Cartesian integration by parts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Cowling.Weak

/-- Differentiating a scalar test in a fixed coordinate gives a scalar test. -/
def partialTest (i : Fin 3) (f : Test ℝ) : Test ℝ :=
  ⟨spatialPartial i f, (f.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    f.hasCompactSupport.fderiv_apply ℝ _, subset_univ _⟩

/-- Each Cartesian component of a vector test is a scalar test. -/
def coordTest (f : Test (E 3)) (i : Fin 3) : Test ℝ :=
  ⟨fun x => f x i, (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := fun v : E 3 => v i) rfl, subset_univ _⟩

/-- Three scalar tests define a compactly supported vector test. -/
def vectorTest (f : Fin 3 → Test ℝ) : Test (E 3) :=
  ⟨fun x => WithLp.toLp 2 (fun i => f i x), (contDiff_piLp 2).2 (fun i => (f i).contDiff),
    (isCompact_iUnion (fun i => (f i).hasCompactSupport)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (by
        intro x hx
        by_contra! hn
        apply hx
        ext i
        change f i x = 0
        exact image_eq_zero_of_notMem_tsupport (fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)))
        (isClosed_iUnion_of_finite (fun _ => isClosed_tsupport _))), subset_univ _⟩

/-- The scalar pairing is the volume integral of the product of two tests. -/
def testPair (f g : Test ℝ) : ℝ := ∫ x, f x * g x

theorem test_product_integrable (f g : Test ℝ) :
    Integrable (fun x => f x * g x) volume :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

theorem testPair_sub_left (f g h : Test ℝ) :
    testPair (f-g) h = testPair f h - testPair g h := by
  change (∫ x, (f x - g x) * h x) = _
  simp_rw [sub_mul]
  exact integral_sub (test_product_integrable f h) (test_product_integrable g h)

theorem testPair_sub_right (f g h : Test ℝ) :
    testPair f (g-h) = testPair f g - testPair f h := by
  change (∫ x, f x * (g x - h x)) = _
  simp_rw [mul_sub]
  exact integral_sub (test_product_integrable f g) (test_product_integrable f h)

/-- The distributional partial derivative has the usual integration-by-parts sign. -/
theorem testPair_partial (i : Fin 3) (f g : Test ℝ) :
    testPair f (partialTest i g) = -testPair (partialTest i f) g :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (test_product_integrable (partialTest i f) g)
    (test_product_integrable f (partialTest i g)) (test_product_integrable f g)
    (fun x _ => f.contDiff.differentiable (by simp) x)
    (fun x _ => g.contDiff.differentiable (by simp) x)

theorem integral_test_inner (f g : Test (E 3)) :
    (∫ x, inner ℝ (f x) (g x)) =
      testPair (coordTest f 0) (coordTest g 0) + testPair (coordTest f 1) (coordTest g 1) +
      testPair (coordTest f 2) (coordTest g 2) := by
  simp_rw [inner_eq_dot, dot]
  change (∫ x, ∑ i, coordTest f i x * coordTest g i x) = _
  rw [integral_finsetSum Finset.univ
    (fun i _ => test_product_integrable (coordTest f i) (coordTest g i))]
  simp [testPair, Fin.sum_univ_succ, add_assoc]

/-- The Cartesian gradient of a scalar test is a vector test. -/
def gradTest (f : Test ℝ) : Test (E 3) := vectorTest (fun i => partialTest i f)

/-- The Cartesian curl of a vector test is a vector test. -/
def curlTest (f : Test (E 3)) : Test (E 3) :=
  vectorTest ![partialTest 1 (coordTest f 2) - partialTest 2 (coordTest f 1),
    partialTest 2 (coordTest f 0) - partialTest 0 (coordTest f 2),
    partialTest 0 (coordTest f 1) - partialTest 1 (coordTest f 0)]

theorem curlTest_apply (f : Test (E 3)) (x : E 3) : curlTest f x = curl3 f x := by
  ext i
  fin_cases i <;> rfl

/-- Curl is symmetric on smooth compactly supported real vector fields. -/
theorem integral_test_curl (f g : Test (E 3)) :
    (∫ x, inner ℝ (f x) (curl3 g x)) = ∫ x, inner ℝ (curl3 f x) (g x) := by
  simp_rw [← curlTest_apply]
  rw [integral_test_inner, integral_test_inner]
  change testPair _ (_-_) + testPair _ (_-_) + testPair _ (_-_) =
    testPair (_-_) _ + testPair (_-_) _ + testPair (_-_) _
  simp only [testPair_sub_right, testPair_sub_left, testPair_partial]
  ring

/-- The horizontal curl of a scalar potential is divergence free. Mixed second
derivatives of the scalar test against which it is paired cancel exactly. -/
def horizontalCurl (p : Test ℝ) : Test (E 3) :=
  vectorTest ![partialTest 1 p, -partialTest 0 p, 0]

theorem mixed_partialTest (i j : Fin 3) (f : Test ℝ) :
    partialTest i (partialTest j f) = partialTest j (partialTest i f) := by
  ext x
  have hd := (f.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := f.contDiff.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  change (fderiv ℝ (fun y => (fderiv ℝ (f : E 3 → ℝ) y) (EuclideanSpace.single j 1)) x)
    (EuclideanSpace.single i 1) = (fderiv ℝ
      (fun y => (fderiv ℝ (f : E 3 → ℝ) y) (EuclideanSpace.single i 1)) x) (EuclideanSpace.single j 1)
  simp only [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs _ _

theorem integral_horizontalCurl_gradient (p f : Test ℝ) :
    (∫ x, inner ℝ (horizontalCurl p x) (gradient f x)) = 0 := by
  change (∫ x, inner ℝ (horizontalCurl p x) (gradTest f x)) = 0
  rw [integral_test_inner]
  change testPair (partialTest 1 p) (partialTest 0 f) +
    testPair (-(partialTest 0 p)) (partialTest 1 f) + testPair 0 (partialTest 2 f) = 0
  have hn (a b : Test ℝ) : testPair (-a) b = -testPair a b := by
    change (∫ x, -a x * b x) = -∫ x, a x * b x
    simp_rw [neg_mul]
    exact integral_neg _
  have hz (a : Test ℝ) : testPair 0 a = 0 := by simp [testPair]
  rw [hn, hz, testPair_partial, testPair_partial, mixed_partialTest]
  ring

/-- The smooth vector test is represented in the physical energy Hilbert space. -/
def testField (f : Test (E 3)) : Field :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport (μ := volume) (p := 2)).toLp f

theorem testField_eq_ae (f : Test (E 3)) : testField f =ᵐ[volume] (f : E 3 → E 3) :=
  MemLp.coeFn_toLp _

end Cowling.Weak
