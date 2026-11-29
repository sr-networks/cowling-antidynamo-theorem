module

public import Cowling.ClassicalVacuumTransportColumn

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Green's identity for a compact zeroth-order coefficient also uses only
two derivatives of the exterior potential. The first derivatives of both
representatives determine its physical wall trace. -/
theorem ConductorWallArea.exterior_reaction_pair {G : Set (E 5)} {wall : SmoothBoundary G}
    (A : ConductorWallArea G wall) (ho : IsOpen G) {v w b h : E 5 → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (hb : ContDiff ℝ 2 b) (hh : ContDiff ℝ 2 h)
    (hk : HasCompactSupport b) (valG : EqOn v w (frontier G)) (jet : EqOn (gradient v) (gradient w) (frontier G))
    (wVac : ∀ x ∈ (closure G)ᶜ, x ∈ tsupport b → laplacian w x = 0)
    (hVac : ∀ x ∈ (closure G)ᶜ, laplacian h x = 0) :
    -(∫ x in (closure G)ᶜ, h x*(w x*laplacian b x+2*inner ℝ (gradient b x) (gradient w x))) =
      ∫ x, h x*fderiv ℝ (fun y => b y*v y) x (A.normal x)-b x*v x*fderiv ℝ h x (A.normal x)
        ∂(A.measure : Measure (E 5)) := by
  let F (y : E 5) := b y*w y
  let Q (x : E 5) := fderiv ℝ h x (A.normal x)
  have normal (y : ↥(frontier G)) : HasVacuumNormalTrace h y (smoothWallNormal wall y) (Q y) := by
    dsimp only [Q]; rw [A.normal_eq y]
    exact vacuum_normal_trace_of_side ho wall y (hh.differentiable (by decide) _) EventuallyEq.rfl
  have H := (A.exterior_second_green ho (U := h) (F := F) (fun _ _ => hh.contDiffAt)
    (fun _ _ => ⟨h,hh.contDiffAt,EventuallyEq.rfl⟩) normal (hb.mul hw) hk.mul_right).2
  refine (congrArg Neg.neg (setIntegral_congr_fun isClosed_closure.isOpen_compl.measurableSet (fun x hx => ?_))).trans
    (H.trans (integral_congr_ae (A.carried.mono (fun x hx => ?_))))
  · have z : b x*laplacian w x = 0 := by
      by_cases hs : x ∈ tsupport b
      · rw [wVac x hx hs,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hs,zero_mul]
    dsimp only [F]
    rw [hVac x hx,cartesian_laplacian_product hb.contDiffAt hw.contDiffAt,z,inner_eq_dot]
    ring
  · have j : fderiv ℝ v x = fderiv ℝ w x := by rw [←cartesian_gradient_dual,←cartesian_gradient_dual,jet hx]
    dsimp only [F,Q]
    rw [fderiv_fun_mul (hb.differentiable (by decide) x) (hw.differentiable (by decide) x),
      fderiv_fun_mul (hb.differentiable (by decide) x) (hv.differentiable (by decide) x),j,valG hx]

/-- The exterior forcing of compact transport coefficients pairs against a smooth
vacuum harmonic test by a single physical wall integral. The normal-velocity term
has the conductor orientation. Two spatial derivatives suffice on the vacuum side. -/
theorem ConductorWallArea.exterior_transport_pair {G : Set (E 5)} {wall : SmoothBoundary G}
    (A : ConductorWallArea G wall) (ho : IsOpen G) (bounded : Bornology.IsBounded G)
    {v w a h : E 5 → ℝ} {V : E 5 → E 5} (hv : ContDiff ℝ 3 v) (hw : ContDiff ℝ 2 w)
    (ha : ContDiff ℝ 2 a) (hV : ContDiff ℝ 2 V) (hh : ContDiff ℝ 2 h)
    {K : Set (E 5)} (hK : IsCompact K) (suppA : tsupport a ⊆ K) (suppV : ∀ i, tsupport (fun y => V y i) ⊆ K)
    (valG : EqOn v w (frontier G)) (jet : EqOn (gradient v) (gradient w) (frontier G))
    (wVac : ∀ x ∈ (closure G)ᶜ, x ∈ K → laplacian w x = 0)
    (hVac : ∀ x ∈ (closure G)ᶜ, laplacian h x = 0) :
    let P := poloidalTransport V a v
    (∫ x in (closure G)ᶜ, h x*poloidalLaplacianForcing V a w x) =
      ∫ x, h x*(fderiv ℝ P x (A.normal x)-inner ℝ (A.normal x) (V x)*laplacian v x)-
        P x*fderiv ℝ h x (A.normal x) ∂(A.measure : Measure (E 5)) := by
  intro P
  let μ := volume.restrict (closure G)ᶜ
  let ν : Measure (E 5) := A.measure
  let b (i : Fin 5) (x : E 5) := V x i
  let u (i : Fin 5) := spatialPartial i w
  let l (i : Fin 5) := spatialPartial i v
  let r (i : Fin 5) (x : E 5) := h x*(u i x*laplacian (b i) x+2*inner ℝ (gradient (b i) x) (gradient (u i) x))
  let s (x : E 5) := h x*(w x*laplacian a x+2*inner ℝ (gradient a x) (gradient w x))
  let T (i : Fin 5) (x : E 5) := b i x*l i x
  let B (x : E 5) := a x*v x
  let Q (x : E 5) := fderiv ℝ h x (A.normal x)
  let F (i : Fin 5) (x : E 5) := h x*(fderiv ℝ (T i) x (A.normal x)-b i x*laplacian v x*A.normal x i)-T i x*Q x
  let J (x : E 5) := h x*fderiv ℝ B x (A.normal x)-B x*Q x
  have bc (i : Fin 5) : ContDiff ℝ 2 (b i) := (contDiff_piLp 2).1 hV i
  have bk (i : Fin 5) : HasCompactSupport (b i) := hK.of_isClosed_subset (isClosed_tsupport _) (suppV i)
  have ac : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport _) suppA
  have lc (i : Fin 5) : ContDiff ℝ 1 (l i) := (hv.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have uc (i : Fin 5) : ContDiff ℝ 1 (u i) := (hw.fderiv_right (by decide)).clm_apply contDiff_const
  have tc (i : Fin 5) : ContDiff ℝ 1 (T i) := ((bc i).of_le (by decide)).mul (lc i)
  have Bc : ContDiff ℝ 1 B := (ha.of_le (by decide)).mul (hv.of_le (by decide))
  have lapc {f : E 5 → ℝ} (k : ContDiff ℝ 2 f) : Continuous (laplacian f) :=
    continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt k.contDiffAt)
  have productI {b u : E 5 → ℝ} (bc : ContDiff ℝ 2 b) (uc : ContDiff ℝ 1 u) (bk : HasCompactSupport b) :
      Integrable (fun x => h x*(u x*laplacian b x+2*inner ℝ (gradient b x) (gradient u x))) μ := by
    have c : Continuous (fun x => h x*(u x*laplacian b x+2*inner ℝ (gradient b x) (gradient u x))) := hh.continuous.mul ((uc.continuous.mul (lapc bc)).add
      (continuous_const.mul ((cartesian_gradient_c1 bc).continuous.inner (cartesian_gradient_continuous uc))))
    apply (c.integrable_of_hasCompactSupport (μ := volume) _).integrableOn
    apply bk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal _ (isClosed_tsupport _))
    intro x hx
    by_contra hn
    have g := image_eq_zero_of_notMem_tsupport (fun hz => hn (cartesian_gradient_support b hz))
    exact hx (by simp only [cartesian_laplacian_zero_off hn,g,inner_zero_left,mul_zero,add_zero])
  have rI (i : Fin 5) : Integrable (r i) μ := productI (bc i) (uc i) (bk i)
  have sI : Integrable s μ := productI ha (hw.of_le (by decide)) ac
  have qc : Continuous Q := (hh.continuous_fderiv (by decide)).clm_apply A.normal_continuous
  have fi (i : Fin 5) : Integrable (F i) ν := A.integrable_continuous bounded
    ((hh.continuous.mul ((((tc i).continuous_fderiv (by decide)).clm_apply A.normal_continuous).sub
      (((bc i).continuous.mul (lapc (hv.of_le (by decide)))).mul
        ((EuclideanSpace.proj i : E 5 →L[ℝ] ℝ).continuous.comp A.normal_continuous)))).sub ((tc i).continuous.mul qc))
  have ji : Integrable J ν := A.integrable_continuous bounded
    ((hh.continuous.mul ((Bc.continuous_fderiv (by decide)).clm_apply A.normal_continuous)).sub (Bc.continuous.mul qc))
  have col (i : Fin 5) : -(∫ x, r i x ∂μ) = ∫ x, F i x ∂ν :=
    A.exterior_transport_column ho bounded hv hw (bc i) hh (bk i) jet (fun x hx hx' => wVac x hx (suppV i hx')) hVac i
  have react : -(∫ x, s x ∂μ) = ∫ x, J x ∂ν :=
    A.exterior_reaction_pair ho (hv.of_le (by decide)) hw ha hh ac valG jet (fun x hx hx' => wVac x hx (suppA hx')) hVac
  have source (x : E 5) : h x*poloidalLaplacianForcing V a w x = -(∑ i, r i x)-2*s x := by
    dsimp only [r,s,b,u,poloidalLaplacianForcing]
    simp only [inner_eq_dot,mul_add,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  have pform : P = fun y => (∑ i, T i y)+2*B y := by
    funext y
    rw [show P y = _ from poloidal_transport_value V a v y]
    change (∑ i, T i y)+2*a y*v y = (∑ i, T i y)+2*(a y*v y)
    ring
  have pn (x : E 5) : fderiv ℝ P x (A.normal x) =
      (∑ i, fderiv ℝ (T i) x (A.normal x))+2*fderiv ℝ B x (A.normal x) := by
    rw [pform,fderiv_fun_add (DifferentiableAt.fun_sum (fun i _ => (tc i).differentiable (by decide) x))
      ((Bc.differentiable (by decide) x).const_mul 2),fderiv_fun_sum (fun i _ => (tc i).differentiable (by decide) x)]
    simp only [fderiv_const_mul (Bc.differentiable (by decide) x),add_apply,sum_apply,smul_apply,smul_eq_mul]
  have frame (x : E 5) : h x*(fderiv ℝ P x (A.normal x)-inner ℝ (A.normal x) (V x)*laplacian v x)-P x*Q x =
      (∑ i, F i x)+2*J x := by
    have fs (i : Fin 5) : F i x = h x*fderiv ℝ (T i) x (A.normal x)-
        h x*((A.normal x i*V x i)*laplacian v x)-T i x*Q x := by dsimp only [F,b]; ring
    rw [pn,pform,inner_eq_dot]
    simp only [fs,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,J,dot]
    ring
  change (∫ x, h x*poloidalLaplacianForcing V a w x ∂μ) = ∫ x, h x*(fderiv ℝ P x (A.normal x)-inner ℝ (A.normal x) (V x)*laplacian v x)-P x*Q x ∂ν
  simp only [source,frame]
  rw [integral_sub (f := fun x => -(∑ i, r i x)) (g := fun x => 2*s x) (integrable_finsetSum _ (fun i _ => rI i)).neg (sI.const_mul 2),
    integral_add (f := fun x => ∑ i, F i x) (g := fun x => 2*J x) (integrable_finsetSum _ (fun i _ => fi i)) (ji.const_mul 2),integral_neg,
    integral_finsetSum _ (fun i _ => rI i),integral_finsetSum _ (fun i _ => fi i),integral_const_mul,integral_const_mul,←Finset.sum_neg_distrib]
  simp only [col,←react]
  ring

end Cowling
