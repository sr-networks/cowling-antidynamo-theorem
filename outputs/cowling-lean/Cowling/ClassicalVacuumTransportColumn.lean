module

public import Cowling.ClassicalWallHessianFlux
public import Cowling.ClassicalTransportRepresentative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem cartesian_gradient_product {n : ℕ} {b h : E n → ℝ} {x : E n}
    (hb : DifferentiableAt ℝ b x) (hh : DifferentiableAt ℝ h x) :
    gradient (fun y => b y*h y) x = b x • gradient h x+h x • gradient b x := by
  ext i
  exact cartesian_partial_mul hb hh i

/-- This compact vector field accounts for differentiating the coefficient and
the harmonic test in a transport column. One derivative of the unknown suffices. -/
def transportTestFlux {n : ℕ} (u b h : E n → ℝ) (x : E n) : E n :=
  (b x*u x) • gradient h x-(h x*u x) • gradient b x

theorem transport_test_flux_regular {n : ℕ} {u b h : E n → ℝ} (hu : ContDiff ℝ 1 u)
    (hb : ContDiff ℝ 2 b) (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (transportTestFlux u b h) :=
  (((hb.of_le (by decide)).mul hu).smul (cartesian_gradient_c1 hh)).sub
    (((hh.of_le (by decide)).mul hu).smul (cartesian_gradient_c1 hb))

theorem transport_test_flux_compact {n : ℕ} (u h : E n → ℝ) {b : E n → ℝ}
    (hk : HasCompactSupport b) : HasCompactSupport (transportTestFlux u b h) := by
  have kg : HasCompactSupport (gradient b) := hk.of_isClosed_subset (isClosed_tsupport _) (cartesian_gradient_support b)
  exact (hk.mul_right.smul_right (f' := gradient h)).sub (kg.smul_left (f := fun x => h x*u x))

theorem transport_test_flux_divergence {n : ℕ} {u b h : E n → ℝ} (hu : ContDiff ℝ 1 u)
    (hb : ContDiff ℝ 2 b) (hh : ContDiff ℝ 2 h) (x : E n) :
    divergence (transportTestFlux u b h) x = inner ℝ (gradient u x) (gradient (fun y => h y*b y) x)-
      h x*(u x*laplacian b x+2*inner ℝ (gradient b x) (gradient u x))+b x*u x*laplacian h x := by
  have dr := hu.differentiable (by decide) x
  have db := hb.differentiable (by decide) x
  have dh := hh.differentiable (by decide) x
  have gb := (cartesian_gradient_c1 hb).differentiable (by decide) x
  have gh := (cartesian_gradient_c1 hh).differentiable (by decide) x
  unfold transportTestFlux
  rw [cartesian_divergence_sub (v := fun y => (b y*u y) • gradient h y) (w := fun y => (h y*u y) • gradient b y)
    ((db.mul dr).smul gh) ((dh.mul dr).smul gb),
    cartesian_divergence_smul (g := fun y => b y*u y) (db.mul dr) gh,
    cartesian_divergence_smul (g := fun y => h y*u y) (dh.mul dr) gb,
    cartesian_gradient_product db dr,cartesian_gradient_product dh dr,cartesian_gradient_product dh db]
  simp only [inner_add_right,real_inner_smul_right]
  change _*(laplacian h x)+_ - (_*(laplacian b x)+_) = _
  rw [real_inner_comm (gradient u x) (gradient b x),real_inner_comm (gradient u x) (gradient h x),
    real_inner_comm (gradient b x) (gradient h x)]
  ring

theorem normal_gradient_pair {n : ℕ} (v : E n → ℝ) (x N : E n) :
    inner ℝ N (gradient v x) = fderiv ℝ v x N := by
  rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,real_inner_comm]

/-- Transport by one Cartesian component has an exterior Poisson work identity
with a signed conductor normal. The Hessian jump contributes the normal component
times the conductor Laplacian. No third exterior derivative enters the identity. -/
theorem ConductorWallArea.exterior_transport_column {n : ℕ} {G : Set (E n)} {wall : SmoothBoundary G}
    (A : ConductorWallArea G wall) (ho : IsOpen G) (bounded : Bornology.IsBounded G)
    {v w b h : E n → ℝ} (hv : ContDiff ℝ 3 v) (hw : ContDiff ℝ 2 w)
    (hb : ContDiff ℝ 2 b) (hh : ContDiff ℝ 2 h) (hk : HasCompactSupport b)
    (jet : EqOn (gradient v) (gradient w) (frontier G))
    (wVac : ∀ x ∈ (closure G)ᶜ, x ∈ tsupport b → laplacian w x = 0)
    (hVac : ∀ x ∈ (closure G)ᶜ, laplacian h x = 0) (i : Fin n) :
    let u := spatialPartial i w
    let vᵢ := spatialPartial i v
    (-(∫ x in (closure G)ᶜ, h x*(u x*laplacian b x+2*inner ℝ (gradient b x) (gradient u x))) =
      ∫ x, h x*(fderiv ℝ (fun y => b y*vᵢ y) x (A.normal x)-b x*laplacian v x*A.normal x i)-
        b x*vᵢ x*fderiv ℝ h x (A.normal x) ∂(A.measure : Measure (E n))) := by
  intro u vᵢ
  let D := (closure G)ᶜ
  let φ (x : E n) := h x*b x
  let X := transportTestFlux u b h
  let R (x : E n) := divergence (gradientPairFlux w φ i) x
  let ν : Measure (E n) := A.measure
  have hφ : ContDiff ℝ 2 φ := hh.mul hb
  have kφ : HasCompactSupport φ := hk.mul_left
  have ureg : ContDiff ℝ 1 u := (hw.fderiv_right (by decide)).clm_apply contDiff_const
  have ireg : ContDiff ℝ 1 vᵢ := (hv.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have Xreg := transport_test_flux_regular ureg hb hh
  have Xk := transport_test_flux_compact u h hk
  have gr := gradient_pair_flux_regular hw hφ i
  have gk := gradient_pair_flux_compact w kφ i
  have bulk (x : E n) (hx : x ∈ D) : h x*(u x*laplacian b x+2*inner ℝ (gradient b x) (gradient u x)) =
      R x-divergence X x := by
    have zero : spatialPartial i φ x*laplacian w x = 0 := by
      by_cases hs : x ∈ tsupport b
      · rw [wVac x hx hs,mul_zero]
      · have e : φ =ᶠ[𝓝 x] fun _ => 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hs).mono (fun y hy => by change h y*b y = 0; rw [show b y = 0 from hy,mul_zero])
        simp only [spatialPartial,e.fderiv_eq,fderiv_const_apply,zero_apply,zero_mul]
    dsimp only [R,X]
    rw [gradient_pair_flux_divergence hw hφ,transport_test_flux_divergence ureg hb hh,hVac x hx,zero]
    dsimp only [φ,u]
    ring
  have integ {Y : E n → E n} (r : ContDiff ℝ 1 Y) (k : HasCompactSupport Y) :
      IntegrableOn (divergence Y) D :=
    ((cartesian_divergence_continuous r).integrable_of_hasCompactSupport (μ := volume) (compact_cartesian_divergence r k).1).integrableOn
  have H := A.exterior_hessian_flux ho hv hw hφ kφ jet i
  have pair := A.exterior_gauss ho Xreg Xk
  have zs : ContDiff ℝ 1 (laplacian v) := contDiff_iff_contDiffAt.mpr (fun _ => cartesian_laplacian_c1_at hv.contDiffAt)
  let F (x : E n) := φ x*(fderiv ℝ vᵢ x (A.normal x)-laplacian v x*A.normal x i)
  let N (x : E n) := inner ℝ (A.normal x) (X x)
  have fI : Integrable F ν := A.integrable_continuous bounded (hφ.continuous.mul
    (((ireg.continuous_fderiv (by decide)).clm_apply A.normal_continuous).sub
      (zs.continuous.mul ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp A.normal_continuous))))
  have H' : -(∫ x in D, R x) = ∫ x, F x ∂ν := by simpa only [R,gradient_pair_flux_divergence hw hφ,F,D,vᵢ,ν] using H
  have nI : Integrable N ν := A.integrable_continuous bounded (A.normal_continuous.inner Xreg.continuous)
  rw [setIntegral_congr_fun isClosed_closure.isOpen_compl.measurableSet bulk,integral_sub (integ gr gk) (integ Xreg Xk)]
  change -(∫ x in D, R x) = ∫ x, F x ∂ν at H'
  change -(∫ x in D, divergence X x) = ∫ x, N x ∂ν at pair
  rw [show -((∫ x in D, R x)-(∫ x in D, divergence X x)) = (∫ x, F x ∂ν)-(∫ x, N x ∂ν) by linarith only [H',pair],
    ←integral_sub fI nI]
  apply integral_congr_ae (A.carried.mono _)
  intro x hx
  have eq : vᵢ x = u x := congrArg (fun a : E n => a i) (jet hx)
  dsimp only [F,N,X,φ,transportTestFlux]
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,normal_gradient_pair,normal_gradient_pair,
    fderiv_fun_mul (hb.differentiable (by decide) x) (ireg.differentiable (by decide) x),add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,eq]
  ring

end Cowling
