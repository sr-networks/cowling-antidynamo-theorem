module

public import Cowling.ClassicalHessianEquation
public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Ambient.Basis

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Reading a smooth test in Euclidean coordinates preserves its smoothness
and compact support and gives exactly its Cartesian directional derivatives. -/
def hessianCoordinateTest {U : Set (PDE.Vec 5)} (p : PDE.WeakTestFunction U) :
    TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤ :=
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  ⟨fun x => p (L x),p.contDiff.comp L.contDiff,p.hasCompactSupport.comp_homeomorph L.toHomeomorph,subset_univ _⟩

theorem hessian_coordinate_test_partial {U : Set (PDE.Vec 5)} (p : PDE.WeakTestFunction U) (j : Fin 5) (x : E 5) :
    spatialPartial j (hessianCoordinateTest p) x = p.partialDeriv j (WithLp.ofLp x) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have h := ((p.contDiff.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (p.toFun ∘ L) x (EuclideanSpace.single j 1) = _
  rw [h,ContinuousLinearMap.comp_apply]
  rfl

/-- The divergence equation for a differentiated transmission potential
gives a genuine Sobolev weak solution on every Euclidean subdomain.
The external elliptic estimate uses ordinary coordinate tuples and places
the forcing with the opposite sign to the flux in the test identity. -/
theorem hessian_coordinate_weak_solution {u s : E 5 → ℝ} (i : Fin 5)
    (hu : MemLp u 2 volume) (hs : MemLp s 2 volume) (hg : ∀ j, MemLp (spatialPartial j u) 2 volume)
    (hw : ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
      (∀ j, (∫ x, u x*spatialPartial j p x) = -(∫ x, spatialPartial j u x*p x)) ∧
      (∫ x, dot (gradient u x) (gradient p x)) = ∫ x, s x*spatialPartial i p x)
    (U : Set (PDE.Vec 5)) :
    ∃ v : PDE.H1Function U, v.toFun = (fun x => u (WithLp.toLp 2 x)) ∧
      v.grad = (fun x j => spatialPartial j u (WithLp.toLp 2 x)) ∧
      PDE.IsWeakDivergenceFormSolutionOn (fun _ => (1:PDE.Mat 5)) U v (fun _ => 0)
        (fun x => (-s (WithLp.toLp 2 x)) • PDE.basisVec i) := by
  let N := PDE.Vec 5
  let a (x : N) := u (WithLp.toLp 2 x)
  let b (x : N) (j : Fin 5) := spatialPartial j u (WithLp.toLp 2 x)
  let c (x : N) := s (WithLp.toLp 2 x)
  let F (x : N) := (-c x) • PDE.basisVec i
  have vol (f : N → ℝ) : (∫ x : E 5, f (WithLp.ofLp x)) = ∫ x, f x :=
    (PiLp.volume_preserving_ofLp (Fin 5)).integral_comp (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding f
  have row (p : PDE.WeakTestFunction U) :
      (∀ j, (∫ x, a x*p.partialDeriv j x) = -(∫ x, b x j*p x)) ∧
      (∫ x, PDE.vecDot (b x) (p.grad x)) = ∫ x, c x*p.partialDeriv i x := by
    have H := hw (hessianCoordinateTest p)
    let P := hessianCoordinateTest p
    have H₁ (j : Fin 5) (x : E 5) : spatialPartial j P x = p.partialDeriv j (WithLp.ofLp x) :=
      hessian_coordinate_test_partial p j x
    have val (x : E 5) : (hessianCoordinateTest p) x = p (WithLp.ofLp x) := rfl
    refine ⟨fun j => ?_,?_⟩
    · rw [←vol (fun x => a x*p.partialDeriv j x),←vol (fun x => b x j*p x)]
      simp only [a,b,WithLp.toLp_ofLp]
      simpa only [hessian_coordinate_test_partial,val] using H.1 j
    · rw [←vol (fun x => PDE.vecDot (b x) (p.grad x)),←vol (fun x => c x*p.partialDeriv i x)]
      have h (x : E 5) : dot (gradient u x) (gradient P x) = PDE.vecDot (b (WithLp.ofLp x)) (p.grad (WithLp.ofLp x)) :=
        Finset.sum_congr rfl (fun j _ => congrArg (spatialPartial j u x * ·) (H₁ j x))
      have hrow : (∫ x, dot (gradient u x) (gradient P x)) = ∫ x, s x*spatialPartial i P x := H.2
      simpa only [h,H₁,c,WithLp.toLp_ofLp] using hrow
  have outside {p : PDE.WeakTestFunction U} {x : N} (hx : x ∉ U) :
      p x = 0 ∧ ∀ j, p.partialDeriv j x = 0 := by
    have h : x ∉ tsupport p.toFun := fun hp => hx (p.tsupport_subset hp)
    exact ⟨image_eq_zero_of_notMem_tsupport h,fun j => by simp [PDE.WeakTestFunction.partialDeriv,fderiv_of_notMem_tsupport ℝ h]⟩
  have hm := PiLp.volume_preserving_toLp (Fin 5)
  have bI (j : Fin 5) : PDE.MemL2On U (fun x => b x j) := ((hg j).comp_measurePreserving hm).restrict _
  let v : PDE.H1Function U := ⟨a,b,(hu.comp_measurePreserving hm).restrict _,bI,by
    intro j
    apply PDE.hasWeakPartialDerivOn_iff_forall_testFunction.mpr
    intro p
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => a x*p.partialDeriv j x) (fun x hx => by rw [(outside (p := p) hx).2 j,mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => b x j*p x) (fun x hx => by rw [(outside (p := p) hx).1,mul_zero])]
    exact (row p).1 j⟩
  refine ⟨v,rfl,rfl,fun p => ?_⟩
  have idmat (y : N) : PDE.matVecMul (1 : PDE.Mat 5) y = y := Matrix.one_mulVec _
  have ftest (x : N) : PDE.vecDot (F x) (p.grad x) = -c x*p.partialDeriv i x := by
    change (∑ j, (-c x*PDE.basisVec i j)*p.partialDeriv j x) = _
    simp only [mul_assoc,←Finset.mul_sum]
    exact congrArg (-c x * ·) (PDE.vecDot_basisVec_left i (p.grad x))
  have hT : PDE.DivergenceFormL2DataOn (fun _ => (1:PDE.Mat 5)) U v (fun _ => 0) F := by
    refine ⟨fun j => ?_,MemLp.zero,fun j => ?_⟩
    · simpa only [idmat] using bI j
    · exact (((hs.comp_measurePreserving hm).restrict U).neg.mul_const (PDE.basisVec i j))
  refine ⟨hT.testable p,?_⟩
  have es (x : N) (hx : x ∉ U) : PDE.vecDot (b x) (p.grad x) = 0 := by
    change (∑ j, b x j*p.partialDeriv j x) = 0
    simp only [(outside (p := p) hx).2,mul_zero,Finset.sum_const_zero]
  change (∫ x in U, PDE.vecDot (PDE.matVecMul 1 (b x)) (p.grad x)) = (∫ x in U, (0:ℝ)*p x)-(∫ x in U, PDE.vecDot (F x) (p.grad x))
  simp only [idmat,ftest,zero_mul,integral_zero,zero_sub,neg_mul,integral_neg,neg_neg]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero es,setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun x => c x*p.partialDeriv i x) (fun x hx => by rw [(outside (p := p) hx).2 i,mul_zero])]
  exact (row p).2

end Cowling
