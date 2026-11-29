module

public import Cowling.ClassicalPoloidalPowerWork

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The lifted gradient of a scalar composition obeys the ordinary one-variable
chain rule in each Cartesian direction. -/
theorem cartesian_gradient_scalar_chain {n : ℕ} {z : E n → ℝ} {ψ : ℝ → ℝ} {x : E n} {c : ℝ}
    (hz : DifferentiableAt ℝ z x) (hψ : HasDerivAt ψ c (z x)) :
    gradient (ψ ∘ z) x = c • gradient z x := by
  ext i
  change fderiv ℝ (ψ ∘ z) x _ = c*(fderiv ℝ z x _)
  rw [(hψ.comp_hasFDerivAt x hz.hasFDerivAt).fderiv,smul_apply,smul_eq_mul]

/-- The flux of the nonlinear diffusion test through every wall equals its bulk
integral. Local second-order regularity up to the conductor walls suffices, and
the surface derivative uses the conductor-side representative on each wall. -/
theorem ConductorWallArea.nonlinear_diffusion_green {n : ℕ} {G : Set (E n)} {wall : SmoothBoundary G}
    (A : ConductorWallArea G wall) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {z η : E n → ℝ} (hz : ∀ x ∈ closure G, ContDiffAt ℝ 2 z x) (hη : ContDiff ℝ 1 η)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    let dens (x : E n) := η x*(deriv (deriv Φ) (z x)*‖gradient z x‖^2+deriv Φ (z x)*laplacian z x)+
      deriv Φ (z x)*inner ℝ (gradient z x) (gradient η x)
    let flux (x : E n) := η x*deriv Φ (z x)*fderiv ℝ z x (A.normal x)
    IntegrableOn dens G ∧ Integrable flux (A.measure : Measure (E n)) ∧
      (∫ x in G, dens x) = ∫ x, flux x ∂(A.measure : Measure (E n)) := by
  intro dens flux
  obtain ⟨v,hv,hEq⟩ := compact_smooth_side_representative (S := univ) hb.isCompact_closure
    (fun x hx => (show SmoothSideAt 2 z univ x from ⟨z,hz x hx,EventuallyEq.rfl⟩))
  have ev (x : E n) (hx : x ∈ closure G) : v =ᶠ[𝓝 x] z := by simpa only [nhdsWithin_univ] using hEq x hx
  let W := Φ ∘ v
  let X (x : E n) := η x • gradient W x
  have hW : ContDiff ℝ 2 W := hΦ.comp hv
  have hX : ContDiff ℝ 1 X := hη.smul (cartesian_gradient_c1 hW)
  have hcΦ (s : ℝ) : HasDerivAt Φ (deriv Φ s) s := (hΦ.differentiable (by decide) s).hasDerivAt
  have hcc (s : ℝ) : HasDerivAt (deriv Φ) (deriv (deriv Φ) s) s :=
    (hΦ.differentiable_deriv_two s).hasDerivAt
  have grad (x : E n) (hx : x ∈ closure G) :
      gradient W x = deriv Φ (z x) • gradient z x := by
    have e := ev x hx
    have eg : gradient v x = gradient z x := (InnerProductSpace.toDual ℝ (E n)).injective (by
      rw [cartesian_gradient_dual,cartesian_gradient_dual,e.fderiv_eq])
    rw [show gradient W x = _ from cartesian_gradient_scalar_chain (hv.differentiable (by decide) x) (hcΦ _),e.eq_of_nhds,eg]
  have hd (x : E n) (hx : x ∈ closure G) : divergence X x = dens x := by
    have e := ev x hx
    have eg : gradient v x = gradient z x := (InnerProductSpace.toDual ℝ (E n)).injective (by
      rw [cartesian_gradient_dual,cartesian_gradient_dual,e.fderiv_eq])
    rw [cartesian_divergence_smul (hη.differentiable (by decide) x) ((cartesian_gradient_c1 hW).differentiable (by decide) x)]
    change η x*laplacian W x+inner ℝ (gradient W x) (gradient η x) = _
    rw [show laplacian W x = _ from cartesian_laplacian_scalar_comp hv.contDiffAt hcΦ (hcc _),grad x hx,
      real_inner_smul_left,e.eq_of_nhds,eg,cartesian_laplacian_congr_near e]
  have hf (x : E n) (hx : x ∈ frontier G) : inner ℝ (A.normal x) (X x) = flux x := by
    change inner ℝ (A.normal x) (η x • gradient W x) = _
    rw [grad x (frontier_subset_closure hx),real_inner_smul_right,real_inner_smul_right,real_inner_comm,
      ←InnerProductSpace.toDual_apply_apply,cartesian_gradient_dual]
    dsimp only [flux]
    ring
  have hvol : divergence X =ᵐ[volume.restrict G] dens := ae_restrict_of_forall_mem ho.measurableSet (fun x hx => hd x (subset_closure hx))
  have hface : (fun x => inner ℝ (A.normal x) (X x)) =ᵐ[(A.measure : Measure (E n))] flux := A.carried.mono hf
  have hI := ((cartesian_divergence_continuous hX).continuousOn.integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set (subset_closure (s := G))
  refine ⟨(show Integrable (divergence X) (volume.restrict G) from hI).congr hvol,(A.integrable_continuous hb (A.normal_continuous.inner hX.continuous)).congr hface,?_⟩
  exact (integral_congr_ae hvol).symm.trans ((A.gauss X hX).trans (integral_congr_ae hface))

end Cowling
