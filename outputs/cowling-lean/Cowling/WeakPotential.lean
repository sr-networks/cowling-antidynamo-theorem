module

public import Cowling.WeakGraph
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Azimuthal vector potentials have the Cartesian form (-y w, x w, 0).
The horizontal dilation identity controls the physical L² norm of w. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

abbrev ScalarField := Lp ℝ 2 (volume : Measure (E 3))

/-- A scalar spatial test has a canonical class in physical L². -/
def scalarTestField (φ : Test ℝ) : ScalarField :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (μ := volume) (p := 2)).toLp φ

theorem scalarTestField_ae (φ : Test ℝ) : scalarTestField φ =ᵐ[volume] (φ : E 3 → ℝ) :=
  MemLp.coeFn_toLp _

def coordTimes (i : Fin 3) (φ : Test ℝ) : Test ℝ :=
  ⟨fun x => x i*φ x, (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, subset_univ _⟩

/-- The horizontal Euler derivative differentiates along dilations of the two horizontal coordinates. -/
def horizontalEuler (φ : Test ℝ) : Test ℝ :=
  coordTimes 0 (partialTest 0 φ) + coordTimes 1 (partialTest 1 φ)

theorem horizontalEuler_apply (φ : Test ℝ) (x : E 3) :
    horizontalEuler φ x = x 0*partialTest 0 φ x+x 1*partialTest 1 φ x := rfl

theorem partialTest_value (i : Fin 3) (φ : Test ℝ) (x : E 3) :
    partialTest i φ x = fderiv ℝ (φ : E 3 → ℝ) x (EuclideanSpace.single i 1) := rfl

def azimuthalTest (φ : Test ℝ) : Test (E 3) :=
  vectorTest ![-coordTimes 1 φ, coordTimes 0 φ, 0]

theorem partial_coordTimes (i j : Fin 3) (φ : Test ℝ) (x : E 3) :
    partialTest i (coordTimes j φ) x = (if i=j then 1 else 0)*φ x + x j*partialTest i φ x := by
  have h := (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).hasFDerivAt.fun_mul (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun y => (EuclideanSpace.proj j : E 3 →L[ℝ] ℝ) y*φ y) x (EuclideanSpace.single i 1) = _
  rw [h.fderiv]
  simp [partialTest_value, mul_comm,add_comm,eq_comm]

theorem curl_azimuthalTest (φ : Test ℝ) (x : E 3) :
    curl3 (azimuthalTest φ) x = !₂[-x 0*partialTest 2 φ x,-x 1*partialTest 2 φ x,
      2*φ x+horizontalEuler φ x] := by
  have h₀ : (fun y => azimuthalTest φ y 0) = -(coordTimes 1 φ : E 3 → ℝ) := rfl
  have h₁ : (fun y => azimuthalTest φ y 1) = (coordTimes 0 φ : E 3 → ℝ) := rfl
  have h₂ : (fun y => azimuthalTest φ y 2) = 0 := rfl
  have hn (i : Fin 3) : spatialPartial i (-(coordTimes 1 φ : E 3 → ℝ)) x = -partialTest i (coordTimes 1 φ) x := by
    unfold spatialPartial
    rw [fderiv_neg]; rfl
  have hz (i : Fin 3) : spatialPartial i (0 : E 3 → ℝ) x = 0 := by simp [spatialPartial]
  unfold curl3
  rw [h₀,h₁,h₂]
  simp only [hn,hz, show ∀ i, spatialPartial i (coordTimes 0 φ) x = partialTest i (coordTimes 0 φ) x from fun _ => rfl,
    partial_coordTimes]
  ext i
  fin_cases i <;> simp [horizontalEuler_apply]
  ring

theorem scalarTestField_inner (f g : Test ℝ) : inner ℝ (scalarTestField f) (scalarTestField g) = testPair f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarTestField_ae f, scalarTestField_ae g] with x hf hg
  simp [hf,hg,mul_comm]

/-- Integration by parts in the two horizontal coordinates gives the exact
dilation identity, including its zeroth-order term. -/
theorem horizontalEuler_pair (φ : Test ℝ) :
    testPair φ (horizontalEuler φ) = -testPair φ φ := by
  have h (i : Fin 3) : 2*testPair φ (coordTimes i (partialTest i φ)) = -testPair φ φ := by
    have h₁ := testPair_partial i φ (coordTimes i φ)
    have h₂ : testPair φ (partialTest i (coordTimes i φ)) =
        testPair φ φ + testPair φ (coordTimes i (partialTest i φ)) := by
      unfold testPair
      simp only [partial_coordTimes,ite_true,one_mul,mul_add]
      exact integral_add (test_product_integrable φ φ) (test_product_integrable φ (coordTimes i (partialTest i φ)))
    have heq : testPair (partialTest i φ) (coordTimes i φ) =
        testPair φ (coordTimes i (partialTest i φ)) := by
      apply integral_congr_ae
      filter_upwards with x
      change _ * (x i*φ x) = φ x*(x i*_)
      ring
    linarith only [h₁,h₂,heq]
  have he : testPair φ (horizontalEuler φ) = testPair φ (coordTimes 0 (partialTest 0 φ)) +
      testPair φ (coordTimes 1 (partialTest 1 φ)) := by
    unfold testPair horizontalEuler
    simp only [FunLike.coe_add, Pi.add_apply, mul_add]
    exact integral_add (test_product_integrable _ _) (test_product_integrable _ _)
  linarith only [he,h 0,h 1]

theorem horizontalEuler_norm (φ : Test ℝ) : ‖scalarTestField φ‖ ≤ ‖scalarTestField (horizontalEuler φ)‖ := by
  let f := scalarTestField φ
  let g := scalarTestField (horizontalEuler φ)
  have hi : inner ℝ f g = -‖f‖^2 := by
    rw [scalarTestField_inner, horizontalEuler_pair, ← scalarTestField_inner,real_inner_self_eq_norm_sq]
  have h := abs_real_inner_le_norm f g
  rw [hi,abs_neg,abs_of_nonneg (sq_nonneg _)] at h
  change ‖f‖ ≤ ‖g‖
  by_cases hz : ‖f‖ = 0
  · rw [hz]; exact norm_nonneg _
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hz))).mp (by nlinarith only [h])

/-- The L² representative of a scalar test depends linearly on the test. -/
def scalarTestMap : Test ℝ →ₗ[ℝ] ScalarField where
  toFun := scalarTestField
  map_add' f g := by
    apply Lp.ext
    filter_upwards [scalarTestField_ae (f+g),scalarTestField_ae f,scalarTestField_ae g,
      Lp.coeFn_add (scalarTestField f) (scalarTestField g)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [scalarTestField_ae (c • f),scalarTestField_ae f,Lp.coeFn_smul c (scalarTestField f)]
      with x h₁ h₂ h₃
    change scalarTestField (c • f) x = (c • scalarTestField f) x
    rw [h₁,h₃,Pi.smul_apply,h₂]; rfl

/-- The horizontal Euler derivative acts linearly on compact tests. -/
def horizontalEulerMap : Test ℝ →ₗ[ℝ] Test ℝ where
  toFun := horizontalEuler
  map_add' f g := by
    ext x
    have h := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.fun_add
      (g.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    change x 0*fderiv ℝ (fun y => f y+g y) x _ + x 1*fderiv ℝ (fun y => f y+g y) x _ = _
    rw [h]
    change x 0*(_+_) + x 1*(_+_) = (x 0*_+x 1*_)+(x 0*_+x 1*_)
    simp only [partialTest_value]
    ring_nf
    rfl
  map_smul' c f := by
    ext x
    have h := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
    change x 0*fderiv ℝ (c • (f : E 3 → ℝ)) x _ + x 1*fderiv ℝ (c • (f : E 3 → ℝ)) x _ = _
    rw [h]
    change x 0*(c*_) + x 1*(c*_) = c*(x 0*_+x 1*_)
    simp only [partialTest_value]
    ring_nf
    rfl

/-- A contraction on a test range extends to the closure and then to a Hilbert space
by orthogonal projection. This construction does not require the range to be dense. -/
theorem exists_test_contraction {T H F : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : T →ₗ[ℝ] H) (B : T →ₗ[ℝ] F) (h : ∀ x, ‖B x‖ ≤ ‖A x‖) :
    ∃ L : H →L[ℝ] F, ‖L‖ ≤ 1 ∧ ∀ x, L (A x) = B x := by
  let S := LinearMap.range A
  let K := S.topologicalClosure
  let i : S →ₗ[ℝ] K := Submodule.inclusion S.le_topologicalClosure
  let A' := i.comp A.rangeRestrict
  have hden : DenseRange A' :=
    ((denseRange_inclusion_iff (s := (S : Set H)) (t := (K : Set H)) S.le_topologicalClosure).2
      (by intro x hx; exact hx)).comp A.surjective_rangeRestrict.denseRange (continuous_inclusion _)
  let L := B.extendOfNorm A'
  let _ : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  have h' (x : T) : ‖B x‖ ≤ 1*‖A' x‖ := by change ‖B x‖ ≤ 1*‖A x‖; simpa using h x
  refine ⟨L.comp K.orthogonalProjectionOnto,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖L (K.orthogonalProjectionOnto x)‖ ≤ 1*‖x‖
    exact (B.norm_extendOfNorm_apply_le hden 1 h' _).trans
      (by simpa using K.norm_orthogonalProjectionOnto_apply_le x)
  · intro t
    change L (K.orthogonalProjectionOnto (A t)) = _
    have hs : K.orthogonalProjectionOnto (A t) = A' t :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self (A' t)
    rw [hs]
    exact B.extendOfNorm_eq hden ⟨1,h'⟩ t

/-- The adjoint of a test-range contraction recovers an L² coefficient w whose
azimuthal potential has precisely the prescribed vertical curl in distributions. -/
theorem exists_axial_potential_operator :
    ∃ P : ScalarField →L[ℝ] ScalarField, ‖P‖ ≤ 1 ∧ ∀ b φ,
      inner ℝ (P b) (scalarTestField (horizontalEuler φ)) = -inner ℝ b (scalarTestField φ) := by
  obtain ⟨L,hL,hr⟩ := exists_test_contraction (scalarTestMap.comp horizontalEulerMap) (-scalarTestMap)
    (fun φ => by change ‖-scalarTestField φ‖ ≤ ‖scalarTestField (horizontalEuler φ)‖; rw [norm_neg]; exact horizontalEuler_norm φ)
  refine ⟨L.adjoint,?_,?_⟩
  · simpa using hL
  · intro b φ
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h : L (scalarTestField (horizontalEuler φ)) = -scalarTestField φ := hr φ
    rw [h,inner_neg_right]

end Cowling.Weak
