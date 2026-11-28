module

public import Cowling.WeakPotential

@[expose] public section

/-! The closure of curls of compact azimuthal potentials has an L² reconstruction
operator. Orthogonal projection onto this space extracts the part detected by every
azimuthal curl test. The identities below apply to the original physical fields. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

def physicalComponent (i : Fin 3) : Field →L[ℝ] ScalarField :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).compLpL 2 volume

theorem physicalComponent_ae (i : Fin 3) (B : Field) :
    physicalComponent i B =ᵐ[volume] fun x => B x i :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).coeFn_compLp B

theorem physicalComponent_norm (i : Fin 3) (B : Field) : ‖physicalComponent i B‖ ≤ ‖B‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [physicalComponent_ae i B] with x hx
  rw [hx]; exact PiLp.norm_apply_le (B x) i

/-- The vertical component of every weak solution admits a continuously varying
azimuthal potential coefficient at all times. The distributional identity is the
vertical curl equation for the vector field (-y w, x w, 0). -/
theorem solution_axial_potential {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, ContinuousOn w (Ici 0) ∧ ∀ t, ‖w t‖ ≤ ‖B t‖ ∧
      ∀ φ : Test ℝ, (∫ x, w t x*horizontalEuler φ x) = -(∫ x, B t x 2*φ x) := by
  obtain ⟨P,hP,h⟩ := exists_axial_potential_operator
  let b := fun t => physicalComponent 2 (B t)
  refine ⟨fun t => P (b t),P.continuous.comp_continuousOn ((physicalComponent 2).continuous.comp_continuousOn sol.continuous),
    fun t => ⟨?_,fun φ => ?_⟩⟩
  · exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans
      ((one_mul _).le.trans (physicalComponent_norm 2 _)))
  have h₁ : inner ℝ (P (b t)) (scalarTestField (horizontalEuler φ)) = ∫ x, P (b t) x*horizontalEuler φ x := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [scalarTestField_ae (horizontalEuler φ)] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  have h₂ : inner ℝ (b t) (scalarTestField φ) = ∫ x, B t x 2*φ x := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [physicalComponent_ae 2 (B t),scalarTestField_ae φ] with x hx hy
    change b t x = _ at hx
    rw [hx,hy,Real.inner_apply,mul_comm]
  rw [←h₁,←h₂,h]

theorem partialTest_add_value (i : Fin 3) (f g : Test ℝ) (x : E 3) :
    partialTest i (f+g) x = partialTest i f x+partialTest i g x := by
  have h := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.fun_add
    (g.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y+g y) x _ = _
  rw [h]; rfl

theorem partialTest_smul_value (i : Fin 3) (c : ℝ) (f : Test ℝ) (x : E 3) :
    partialTest i (c • f) x = c*partialTest i f x := by
  have h := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
  change fderiv ℝ (c • (f : E 3 → ℝ)) x _ = _
  rw [h]; rfl

def azimuthalCurlField (φ : Test ℝ) := testField (curlTest (azimuthalTest φ))

theorem azimuthalCurlField_ae (φ : Test ℝ) : azimuthalCurlField φ =ᵐ[volume] fun x =>
    !₂[-x 0*partialTest 2 φ x,-x 1*partialTest 2 φ x,2*φ x+horizontalEuler φ x] :=
  (testField_eq_ae _).mono (fun x h => h.trans ((curlTest_apply _ x).trans (curl_azimuthalTest φ x)))

def azimuthalCurlMap : Test ℝ →ₗ[ℝ] Field where
  toFun := azimuthalCurlField
  map_add' f g := by
    apply Lp.ext
    filter_upwards [azimuthalCurlField_ae (f+g),azimuthalCurlField_ae f,azimuthalCurlField_ae g,
      Lp.coeFn_add (azimuthalCurlField f) (azimuthalCurlField g)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    ext i
    fin_cases i <;> simp [horizontalEuler_apply,partialTest_add_value] <;> ring
  map_smul' c f := by
    apply Lp.ext
    change _ =ᵐ[volume] (c • azimuthalCurlField f : Field)
    filter_upwards [azimuthalCurlField_ae (c • f),azimuthalCurlField_ae f,Lp.coeFn_smul c (azimuthalCurlField f)]
      with x h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂]
    ext i
    fin_cases i <;> simp [horizontalEuler_apply,partialTest_smul_value] <;> ring

theorem azimuthalCurl_coercive (φ : Test ℝ) : ‖scalarTestField φ‖ ≤ ‖azimuthalCurlField φ‖ := by
  let Z := physicalComponent 2 (azimuthalCurlField φ)
  have hZ : Z = (2 : ℝ) • scalarTestField φ + scalarTestField (horizontalEuler φ) := by
    apply Lp.ext
    filter_upwards [physicalComponent_ae 2 (azimuthalCurlField φ), azimuthalCurlField_ae φ,
      Lp.coeFn_add ((2 : ℝ) • scalarTestField φ) (scalarTestField (horizontalEuler φ)),
      Lp.coeFn_smul (2 : ℝ) (scalarTestField φ),scalarTestField_ae φ,scalarTestField_ae (horizontalEuler φ)]
      with x hx h₁ h₂ h₃ h₄ h₅
    change Z x = _ at hx
    rw [hx,h₁,h₂,Pi.add_apply,h₃,Pi.smul_apply,h₄,h₅]; rfl
  have hpair := horizontalEuler_pair φ
  rw [←scalarTestField_inner,←scalarTestField_inner,real_inner_self_eq_norm_sq] at hpair
  have hinner : inner ℝ (scalarTestField φ) Z = ‖scalarTestField φ‖^2 := by
    rw [hZ,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hpair]; ring
  have hh := real_inner_le_norm (scalarTestField φ) Z
  rw [hinner] at hh
  by_cases hz : ‖scalarTestField φ‖ = 0
  · rw [hz]; exact norm_nonneg _
  have hle : ‖scalarTestField φ‖ ≤ ‖Z‖ :=
    (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp (by nlinarith only [hh])
  exact hle.trans (physicalComponent_norm 2 _)

def physicalPoloidalSpace : Submodule ℝ Field := (LinearMap.range azimuthalCurlMap).topologicalClosure

instance : CompleteSpace physicalPoloidalSpace := (LinearMap.range azimuthalCurlMap).isClosed_topologicalClosure.completeSpace_coe

def physicalPoloidalProjection : Field →L[ℝ] Field := physicalPoloidalSpace.starProjection

theorem azimuthalCurl_mem (φ : Test ℝ) : azimuthalCurlField φ ∈ physicalPoloidalSpace :=
  (LinearMap.range azimuthalCurlMap).le_topologicalClosure ⟨φ,rfl⟩

theorem physicalPoloidalProjection_test (B : Field) (φ : Test ℝ) :
    inner ℝ (physicalPoloidalProjection B) (azimuthalCurlField φ) = inner ℝ B (azimuthalCurlField φ) := by
  have h := physicalPoloidalSpace.starProjection_inner_eq_zero B _ (azimuthalCurl_mem φ)
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

/-- Pairing a vector test with the physical azimuthal generator gives a scalar test. -/
def angularTestMoment (τ : Test (E 3)) : Test ℝ :=
  coordTimes 0 (coordTest τ 1) - coordTimes 1 (coordTest τ 0)

theorem azimuthal_test_duality (φ : Test ℝ) (τ : Test (E 3)) :
    inner ℝ (azimuthalCurlField φ) (testField τ) =
      inner ℝ (scalarTestField φ) (scalarTestField (angularTestMoment (curlTest τ))) := by
  rw [← integral_against_test, scalarTestField_inner]
  have h : (∫ x, inner ℝ (azimuthalCurlField φ x) (τ x)) =
      ∫ x, inner ℝ (curl3 (azimuthalTest φ) x) (τ x) := by
    apply integral_congr_ae
    filter_upwards [testField_eq_ae (curlTest (azimuthalTest φ))] with x hx
    change azimuthalCurlField φ x = _ at hx
    rw [hx,curlTest_apply]
  rw [h,← integral_test_curl]
  apply integral_congr_ae
  filter_upwards with x
  rw [← curlTest_apply,inner_eq_dot]
  simp only [dot,Fin.sum_univ_three]
  change - (x 1*φ x)*(curlTest τ x 0) + (x 0*φ x)*(curlTest τ x 1) + 0*(curlTest τ x 2) =
    φ x*(x 0*curlTest τ x 1-x 1*curlTest τ x 0)
  ring

/-- Every field in the closed poloidal test space is the full distributional curl
of a physical azimuthal potential. Its coefficient is recovered by a single contraction. -/
theorem exists_physical_poloidal_potential :
    ∃ L : Field →L[ℝ] ScalarField, ‖L‖ ≤ 1 ∧
      (∀ φ, L (azimuthalCurlField φ) = scalarTestField φ) ∧
      ∀ B ∈ physicalPoloidalSpace, ∀ τ : Test (E 3), inner ℝ B (testField τ) =
        inner ℝ (L B) (scalarTestField (angularTestMoment (curlTest τ))) := by
  obtain ⟨L,hL,hφ⟩ := exists_test_contraction azimuthalCurlMap scalarTestMap azimuthalCurl_coercive
  refine ⟨L,hL,hφ,?_⟩
  intro B hB τ
  have hc : IsClosed {b : Field | inner ℝ b (testField τ) = inner ℝ (L b) (scalarTestField (angularTestMoment (curlTest τ)))} :=
    isClosed_eq (continuous_id.inner continuous_const) (L.continuous.inner continuous_const)
  apply closure_minimal _ hc hB
  rintro b ⟨φ,rfl⟩
  change inner ℝ (azimuthalCurlField φ) (testField τ) = _
  rw [hφ]
  exact azimuthal_test_duality φ τ

/-- For an original weak solution the recovered projected potential is continuous
in its L² coefficient and satisfies the full global curl identity. Its elliptic
source is the physical current tested against azimuthal potentials almost everywhere in time. -/
theorem solution_projected_poloidal_potential {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, ContinuousOn w (Ici 0) ∧
      (∀ t, ‖w t‖ ≤ ‖B t‖ ∧ ∀ τ : Test (E 3), inner ℝ (physicalPoloidalProjection (B t)) (testField τ) =
        inner ℝ (w t) (scalarTestField (angularTestMoment (curlTest τ)))) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ φ : Test ℝ,
        inner ℝ (physicalPoloidalProjection (B t)) (azimuthalCurlField φ) = inner ℝ (J t) (testField (azimuthalTest φ)) := by
  obtain ⟨L,hL,_,hrep⟩ := exists_physical_poloidal_potential
  refine ⟨fun t => L (physicalPoloidalProjection (B t)),(L.continuous.comp physicalPoloidalProjection.continuous).comp_continuousOn
    sol.continuous,fun t => ⟨?_,hrep _ (physicalPoloidalSpace.orthogonalProjectionOnto (B t)).property⟩,?_⟩
  · exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
      ((one_mul _).le.trans (physicalPoloidalSpace.norm_starProjection_apply_le _)))
  · filter_upwards [sol.graph] with t ht
    intro φ
    rw [physicalPoloidalProjection_test]
    exact (curlGraph_iff_hilbert_tests.mp ht).2.1 (azimuthalTest φ)

end Cowling.Weak
