module

public import Cowling.ClassicalPowerGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- At a positive solution time the differentiated induction equation gives the
signed power balance for the physical poloidal current. All interface terms enter
through its actual normal flux. The spatial fourth derivatives are local on this
time slice and carry no uniform bound. -/
theorem PhysicalData.poloidal_current_balance_with_density (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {t : ℝ} (ht : 0 < t)
    (he : d.PoloidalEquation) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hw : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 4 (d.wInterior t) x)
    (hjoint : ∀ x ∈ d.conductor5, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.wInterior m.1 m.2) (t,x))
    (Hn : E 5 → ℝ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    let z := laplacian (d.wInterior t)
    let η := d.eta t
    let V := d.liftedVelocity t
    let F := poloidalLaplacianForcing V (d.a t) (d.wInterior t)
    let b (x : E 5) := F x+inner ℝ (gradient η x-V x) (gradient z x)+(laplacian η x-2*d.a t x)*z x
    let n := A.normal
    let c (x : E 5) := fderiv ℝ η x (n x)-inner ℝ (n x) (V x)
    let g (x : E 5) := η x*fderiv ℝ z x (n x)+c x*z x-Hn x
    let rate (x : E 5) := deriv (fun s => laplacian (d.wInterior s) x) t
    let L (x : E 5) := deriv Φ (z x)*rate x+η x*deriv (deriv Φ) (z x)*‖gradient z x‖^2
    let P (x : E 5) := deriv Φ (z x)*b x
    let S (x : E 5) := deriv Φ (z x)*(Hn x+g x-c x*z x)
    IntegrableOn L d.conductor5 ∧ IntegrableOn P d.conductor5 ∧ Integrable S (A.measure : Measure (E 5)) ∧
      (∫ x in d.conductor5, L x) = (∫ x in d.conductor5, P x)+(∫ x, S x ∂(A.measure : Measure (E 5))) := by
  intro z η V F b n c g rate L P S
  have hG := d.lifted_conductor_open_bounded geo
  let G := d.conductor5
  have hη : ContDiff ℝ 2 η := (hc.eta_c2 t ht.le).1
  have ha := (hc.a_c2 t ht.le).1
  have hV i := (hc.velocity_c2 t ht.le i).1
  have hVall : ContDiff ℝ 2 V := (contDiff_piLp 2).mpr hV
  have hz (x : E 5) (hx : x ∈ closure G) : ContDiffAt ℝ 2 z x := ContDiffAt.sum (fun i _ =>
    cartesian_partial_regular (cartesian_partial_regular (hw x hx) (m := 3) (by decide) i) (m := 2) (by decide) i)
  let dens (x : E 5) := η x*(deriv (deriv Φ) (z x)*‖gradient z x‖^2+deriv Φ (z x)*laplacian z x)+
    deriv Φ (z x)*inner ℝ (gradient z x) (gradient η x)
  let flux (x : E 5) := η x*deriv Φ (z x)*fderiv ℝ z x (A.normal x)
  obtain ⟨hdi,hfi,green⟩ := A.nonlinear_diffusion_green hG.1 hG.2 hz (hη.of_le (by decide)) hΦ
  have hP : ContinuousOn P (closure G) := by
    intro x hx
    have hcF := poloidal_forcing_continuousAt (fun i => (hV i).contDiffAt) ha.contDiffAt ((hw x hx).of_le (by decide))
    have eqgrad : gradient z = (InnerProductSpace.toDual ℝ (E 5)).symm ∘ fderiv ℝ z := by
      ext1 y
      exact (InnerProductSpace.toDual ℝ (E 5)).eq_symm_apply.mpr (cartesian_gradient_dual z y)
    have hdz : ContinuousAt (gradient z) x := eqgrad ▸
      (InnerProductSpace.toDual ℝ (E 5)).symm.continuous.continuousAt.comp ((hz x hx).fderiv_right (m := 1) (by decide)).continuousAt
    have hW := ((cartesian_gradient_continuous (hη.of_le (by decide))).continuousAt.sub hVall.continuous.continuousAt).inner (𝕜 := ℝ) hdz
    have hQ := ((lifted_laplacian_continuousAt hη.contDiffAt).sub ((continuousAt_const (y := (2:ℝ))).mul ha.continuous.continuousAt)).mul (hz x hx).continuousAt
    exact (((hΦ.continuous_deriv (by decide)).continuousAt.comp (hz x hx).continuousAt).mul ((hcF.add hW).add hQ)).continuousWithinAt
  have hi := (hP.integrableOn_compact (μ := volume) hG.2.isCompact_closure).mono_set (subset_closure (s := G))
  have hpt (x : E 5) (hx : x ∈ G) : L x = P x+dens x := by
    have e := d.poloidal_laplacian_equation geo he ht hx (hw x (subset_closure hx)) (hjoint x hx)
      hη.contDiffAt ha.contDiffAt (fun i => (hV i).contDiffAt)
    change rate x-η x*laplacian z x+dot (V x) (gradient z x)-2*dot (gradient η x) (gradient z x)+
      (2*d.a t x-laplacian η x)*z x = F x at e
    dsimp only [L,P,b,dens]
    have hsym : inner ℝ (gradient z x) (gradient η x) = inner ℝ (gradient η x) (gradient z x) := real_inner_comm ..
    simp only [inner_sub_left,hsym,inner_eq_dot]
    linear_combination deriv Φ (z x)*e
  have hface (x : E 5) : S x = flux x := by dsimp only [S,g,flux,n]; ring
  have heq : L =ᵐ[volume.restrict G] P+dens := ae_restrict_of_forall_mem hG.1.measurableSet hpt
  have hface' : S =ᵐ[(A.measure : Measure (E 5))] flux := ae_of_all _ hface
  refine ⟨(hi.add hdi).congr heq.symm,hi,hfi.congr hface'.symm,?_⟩
  calc (∫ x in G, L x) = ∫ x in G, P x+dens x := integral_congr_ae heq
       _ = (∫ x in G, P x)+(∫ x in G, dens x) := integral_add hi hdi
       _ = _ := congrArg ((∫ x in G, P x)+·) (green.trans (integral_congr_ae hface'.symm))

/-- The classical normal derivative is one choice of density in the signed balance. -/
theorem PhysicalData.poloidal_nonlinear_current_balance (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {t : ℝ} (ht : 0 < t)
    (he : d.PoloidalEquation) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hw : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 4 (d.wInterior t) x)
    (hjoint : ∀ x ∈ d.conductor5, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.wInterior m.1 m.2) (t,x))
    (H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    let hG := d.lifted_conductor_open_bounded geo
    let z := laplacian (d.wInterior t)
    let η := d.eta t
    let V := d.liftedVelocity t
    let F := poloidalLaplacianForcing V (d.a t) (d.wInterior t)
    let b (x : E 5) := F x+inner ℝ (gradient η x-V x) (gradient z x)+(laplacian η x-2*d.a t x)*z x
    let n := A.normal
    let Hn := H.normalDerivative A hG.1 hG.2
    let c (x : E 5) := fderiv ℝ η x (n x)-inner ℝ (n x) (V x)
    let g (x : E 5) := η x*fderiv ℝ z x (n x)+c x*z x-Hn x
    let rate (x : E 5) := deriv (fun s => laplacian (d.wInterior s) x) t
    let L (x : E 5) := deriv Φ (z x)*rate x+η x*deriv (deriv Φ) (z x)*‖gradient z x‖^2
    let P (x : E 5) := deriv Φ (z x)*b x
    let S (x : E 5) := deriv Φ (z x)*(Hn x+g x-c x*z x)
    IntegrableOn L d.conductor5 ∧ IntegrableOn P d.conductor5 ∧ Integrable S (A.measure : Measure (E 5)) ∧
      (∫ x in d.conductor5, L x) = (∫ x in d.conductor5, P x)+(∫ x, S x ∂(A.measure : Measure (E 5))) := by
  exact d.poloidal_current_balance_with_density geo A ht he hc hw hjoint
    (H.normalDerivative A (d.lifted_conductor_open_bounded geo).1 (d.lifted_conductor_open_bounded geo).2) hΦ

end Cowling
