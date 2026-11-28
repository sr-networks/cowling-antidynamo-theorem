module

public import Cowling.WeakUniqueness

@[expose] public section

/-! Axial rotation commutes with gradient and curl for the smooth probes in the
weak induction equation. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

abbrev rotationMap (θ : ℝ) : E 3 →L[ℝ] E 3 := (axialRotation θ).toContinuousLinearEquiv.toContinuousLinearMap

abbrev cartesianBasis (i : Fin 3) : E 3 := EuclideanSpace.single i 1

theorem rotation_basis (θ : ℝ) :
    rotationMap θ (cartesianBasis 0) = Real.cos θ • cartesianBasis 0+Real.sin θ • cartesianBasis 1 ∧
    rotationMap θ (cartesianBasis 1) = -Real.sin θ • cartesianBasis 0+Real.cos θ • cartesianBasis 1 ∧
    rotationMap θ (cartesianBasis 2) = cartesianBasis 2 := by
  constructor
  · ext i; fin_cases i <;> simp [rotationMap,axialRotation,rotate,cartesianBasis,EuclideanSpace.single]
  constructor <;> ext i <;> fin_cases i <;> simp [rotationMap,axialRotation,rotate,cartesianBasis,EuclideanSpace.single]

def rotatedScalarTest (θ : ℝ) (φ : Test ℝ) : Test ℝ :=
  ⟨φ ∘ rotate θ,φ.contDiff.comp (rotationMap θ).contDiff,
    φ.hasCompactSupport.comp_homeomorph (axialRotation θ).toHomeomorph,subset_univ _⟩

def rotatedVectorTest (θ : ℝ) (φ : Test (E 3)) : Test (E 3) :=
  ⟨rotate (-θ) ∘ φ ∘ rotate θ,(rotationMap (-θ)).contDiff.comp (φ.contDiff.comp (rotationMap θ).contDiff),
    (φ.hasCompactSupport.comp_homeomorph (axialRotation θ).toHomeomorph).comp_left (g := rotate (-θ)) ((rotationMap (-θ)).map_zero),subset_univ _⟩

theorem rotated_gradient (θ : ℝ) (φ : Test ℝ) (x : E 3) :
    gradient (rotatedScalarTest θ φ) x = rotate (-θ) (gradient φ (rotate θ x)) := by
  let L := fderiv ℝ φ (rotate θ x)
  have h : fderiv ℝ (rotatedScalarTest θ φ) x = L.comp (rotationMap θ) :=
    (((φ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp x (rotationMap θ).hasFDerivAt).fderiv
  obtain ⟨hr,hs,hz⟩ := rotation_basis θ
  change rotationMap θ (EuclideanSpace.single 0 1) = _ at hr
  change rotationMap θ (EuclideanSpace.single 1 1) = _ at hs
  change rotationMap θ (EuclideanSpace.single 2 1) = _ at hz
  ext i; fin_cases i <;> simp only [gradient,spatialPartial,h,ContinuousLinearMap.comp_apply,WithLp.ofLp_toLp]
  · change L (rotationMap θ (cartesianBasis 0)) = _
    rw [hr]; simp [rotate,L,cartesianBasis]
  · change L (rotationMap θ (cartesianBasis 1)) = _
    rw [hs]; simp [rotate,L,cartesianBasis]
  · change L (rotationMap θ (cartesianBasis 2)) = _
    rw [hz]; rfl

def curlMatrix (A : E 3 →L[ℝ] E 3) : E 3 :=
  !₂[(A (cartesianBasis 1)) 2-(A (cartesianBasis 2)) 1,
     (A (cartesianBasis 2)) 0-(A (cartesianBasis 0)) 2,
     (A (cartesianBasis 0)) 1-(A (cartesianBasis 1)) 0]

theorem curl3_fderiv {f : E 3 → E 3} {x : E 3} (hf : DifferentiableAt ℝ f x) :
    curl3 f x = curlMatrix (fderiv ℝ f x) := by
  have h (i : Fin 3) : fderiv ℝ (fun y => f y i) x = (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).comp (fderiv ℝ f x) :=
    ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [curl3,curlMatrix,spatialPartial,h,cartesianBasis,ContinuousLinearMap.comp_apply]
  rfl

theorem curlMatrix_rotate (θ : ℝ) (L : E 3 →L[ℝ] E 3) :
    curlMatrix ((rotationMap (-θ)).comp (L.comp (rotationMap θ))) = rotate (-θ) (curlMatrix L) := by
  obtain ⟨hr,hs,hz⟩ := rotation_basis θ
  ext i; fin_cases i <;>
    simp only [curlMatrix,PiLp.toLp_apply,
      ContinuousLinearMap.comp_apply,hr,hs,hz,map_add,map_smul]
  all_goals simp [rotationMap,axialRotation,rotate]
  · ring
  · ring
  · linear_combination ((L (cartesianBasis 0)) 1-(L (cartesianBasis 1)) 0)*(Real.sin_sq_add_cos_sq θ)

theorem rotated_curl (θ : ℝ) (φ : Test (E 3)) (x : E 3) :
    curl3 (rotatedVectorTest θ φ) x = rotate (-θ) (curl3 φ (rotate θ x)) := by
  let L := fderiv ℝ φ (rotate θ x)
  have h : fderiv ℝ (rotatedVectorTest θ φ) x = (rotationMap (-θ)).comp (L.comp (rotationMap θ)) :=
    ((rotationMap (-θ)).hasFDerivAt.comp x
      (((φ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp x (rotationMap θ).hasFDerivAt)).fderiv
  rw [curl3_fderiv ((rotatedVectorTest θ φ).contDiff.differentiable (by simp) x),
    curl3_fderiv (φ.contDiff.differentiable (by simp) _),h]
  exact curlMatrix_rotate θ L

/-- A rotated physical field pulls the argument back by the forward rotation and
expresses the vector components in the inverse-rotated frame. -/
def fieldRotation (θ : ℝ) : Field →L[ℝ] Field :=
  ((rotationMap (-θ)).compLpL 2 volume).comp
    ((Lp.compMeasurePreservingₗᵢ (E := E 3) (p := 2) ℝ (rotate θ) (axialRotation_preserves_volume θ)).toContinuousLinearMap)

theorem fieldRotation_ae (θ : ℝ) (b : Field) :
    fieldRotation θ b =ᵐ[volume] fun x => rotate (-θ) (b (rotate θ x)) := by
  let u := Lp.compMeasurePreserving (rotate θ) (axialRotation_preserves_volume θ) b
  filter_upwards [(rotationMap (-θ)).coeFn_compLpL (p := 2) u,Lp.coeFn_compMeasurePreserving b (axialRotation_preserves_volume θ)] with x hx hy
  change fieldRotation θ b x = rotationMap (-θ) (u x) at hx
  rw [hx]; change rotate (-θ) (u x) = _; rw [show u x = b (rotate θ x) from hy]

theorem fieldRotation_inverse (θ : ℝ) (b : Field) : fieldRotation θ (fieldRotation (-θ) b) = b := by
  apply Lp.ext
  filter_upwards [fieldRotation_ae θ (fieldRotation (-θ) b),
    (axialRotation_preserves_volume θ).quasiMeasurePreserving.ae (fieldRotation_ae (-θ) b)] with x hx hy
  simp only [hx,hy,neg_neg,rotate_inverse]

theorem fieldRotation_inner_both (θ : ℝ) (b f : Field) :
    inner ℝ (fieldRotation θ b) (fieldRotation θ f) = inner ℝ b f := by
  rw [L2.inner_def,L2.inner_def,←(axialRotation_preserves_volume θ).integral_comp
    (axialRotation θ).toHomeomorph.measurableEmbedding (fun x => inner ℝ (b x) (f x))]
  apply integral_congr_ae
  filter_upwards [fieldRotation_ae θ b,fieldRotation_ae θ f] with x hb hf
  rw [hb,hf]; exact (axialRotation (-θ)).inner_map_map _ _

theorem fieldRotation_inner (θ : ℝ) (b f : Field) :
    inner ℝ (fieldRotation θ b) f = inner ℝ b (fieldRotation (-θ) f) := by
  simpa only [fieldRotation_inverse] using fieldRotation_inner_both θ b (fieldRotation (-θ) f)

theorem fieldRotation_test (θ : ℝ) (φ : Test (E 3)) :
    fieldRotation θ (testField φ) = testField (rotatedVectorTest θ φ) := by
  apply Lp.ext
  filter_upwards [fieldRotation_ae θ (testField φ),testField_eq_ae (rotatedVectorTest θ φ),
    (axialRotation_preserves_volume θ).quasiMeasurePreserving.ae (testField_eq_ae φ)] with x h hv hφ
  rw [h,hv,hφ]; rfl

theorem rotation_curlGraph {G : Set (E 3)} (geo : Geometry G) {b j : Field} (hg : CurlGraph G b j) (θ : ℝ) :
    CurlGraph G (fieldRotation θ b) (fieldRotation θ j) := by
  obtain ⟨hd,hc,hv⟩ := curlGraph_iff_hilbert_tests.mp hg
  apply curlGraph_iff_hilbert_tests.mpr
  refine ⟨?_,?_,?_⟩
  · intro φ
    have h : rotatedVectorTest (-θ) (gradTest φ) = gradTest (rotatedScalarTest (-θ) φ) := by
      apply TestFunction.ext; intro x; exact (rotated_gradient (-θ) φ x).symm
    rw [fieldRotation_inner,fieldRotation_test,h]; exact hd _
  · intro φ
    have h : rotatedVectorTest (-θ) (curlTest φ) = curlTest (rotatedVectorTest (-θ) φ) := by
      apply TestFunction.ext; intro x
      change rotate (- -θ) ((curlTest φ) (rotate (-θ) x)) = _
      rw [curlTest_apply,curlTest_apply]; exact (rotated_curl (-θ) φ x).symm
    rw [fieldRotation_inner,fieldRotation_inner,fieldRotation_test,fieldRotation_test,h]; exact hc _
  · have hz := (axialRotation_preserves_volume θ).quasiMeasurePreserving.ae ((ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hv)
    apply (ae_restrict_iff' geo.isOpen.measurableSet.compl).mpr
    filter_upwards [hz,fieldRotation_ae θ j] with x hx hy
    intro hG; rw [hy,hx (fun h => hG ((geo.rotational θ x).mp h))]
    exact (rotationMap (-θ)).map_zero

end Cowling.Weak
