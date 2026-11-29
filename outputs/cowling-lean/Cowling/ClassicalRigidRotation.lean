module

public import Cowling.ClassicalCavityShearDecay
public import Cowling.ClassicalWallExtension

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Subtracting a spatially constant angular velocity describes the same
axisymmetric field in a frame with time-dependent rigid rotation. -/
def PhysicalData.removeRigidRotation (d : PhysicalData) (α : ℝ → ℝ) : PhysicalData :=
  {d with omega := fun t x => d.omega t x-α t}

/-- The rotational forcing in the conductor depends only on spatial
derivatives of angular velocity. -/
theorem PhysicalData.rigid_interior_forcing (d : PhysicalData) (α : ℝ → ℝ) (t : ℝ) (x : E 5) :
    (d.removeRigidRotation α).forcing5 t x = d.forcing5 t x := by
  simp only [PhysicalData.forcing5,PhysicalData.removeRigidRotation,radialEuler,spatialPartial,fderiv_sub_const]

/-- An exact differential on the closed cavity wall is integrable on the
given curves, and the sum of its oriented fluxes is zero. -/
theorem RepresentsCavityBoundary.local_exact_flux {D K : Set (E 2)} {n : ℕ} {γ : Fin n → ℝ → E 2}
    (P : RepresentsCavityBoundary D γ) (hK : IsCompact K) (onK : ∀ i s, s ∈ Icc (0:ℝ) 1 → γ i s ∈ K)
    {f : E 2 → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) {F : E 2 → E 2}
    (h : ∀ x ∈ K, F x 0 = -spatialPartial 1 f x ∧ F x 1 = spatialPartial 0 f x) :
    (∀ i, LoopFluxIntegrable F (γ i)) ∧ ∑ i, loopFlux F (γ i) = 0 := by
  obtain ⟨g,hg,agree⟩ := compact_smooth_side_representative (S := univ) hK
    (fun x hx => ⟨f,hf x hx,EventuallyEq.rfl⟩)
  obtain ⟨hi,stokes⟩ := P (gradient g) (by
    apply (contDiff_piLp 2).2
    intro i
    exact (hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const)
  have symm (x : E 2) : cavityPlanarCurl (gradient g) x = 0 :=
    sub_eq_zero.mpr (cartesian_mixed_partials_at hg.contDiffAt 0 1)
  have zero : (∑ i, ∫ s in Icc (0:ℝ) 1, cavityLine (gradient g) (γ i) s) = 0 :=
    stokes.symm.trans (by simp only [symm,integral_zero])
  have eq (i) : loopFluxIntegrand F (γ i) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun s => -cavityLine (gradient g) (γ i) s := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with s hs
    have z := onK i s hs
    have jet : fderiv ℝ g (γ i s) = fderiv ℝ f (γ i s) :=
      (show g =ᶠ[𝓝 (γ i s)] f by simpa using agree _ z).fderiv_eq
    unfold loopFluxIntegrand cavityLine
    rw [(h _ z).1,(h _ z).2]
    simp only [gradient,spatialPartial,jet,WithLp.ofLp_toLp]
    ring
  refine ⟨fun i => (hi i).neg.congr (eq i).symm,?_⟩
  calc ∑ i, loopFlux F (γ i) = ∑ i, -(∫ s in Icc (0:ℝ) 1, cavityLine (gradient g) (γ i) s) :=
          Finset.sum_congr rfl (fun i _ => (integral_congr_ae (eq i)).trans (integral_neg _))
       _ = 0 := by rw [Finset.sum_neg_distrib,zero,neg_zero]

/-- Rigid rotation contributes an exact differential of the physical
poloidal flux, so its contribution vanishes separately on each cavity. -/
theorem PhysicalCavityParametrization.rigid_flux_zero {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) {t : ℝ} (α : ℝ)
    (hw : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x) (j : Fin c.count) :
    let F (x : E 2) := (x 0*α) • d.meridionalB t x
    (∀ i, LoopFluxIntegrable F (c.curve j i)) ∧ c.boundaryFlux j F = 0 := by
  intro F
  let R : PhysicalData := {d with omega := fun _ _ => α}
  let f (p : E 2) := (p 0*(p 0*d.wInterior t (meridionalPoint p)))*α
  let K := frontier (c.crossSection j)
  have compactK : IsCompact K := (P.orientedMeridianVacuum.cavity j).2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have mj : ContDiff ℝ 2 meridionalPoint := by rw [←funext meridianLiftLinear_apply]; exact meridianLiftLinear.contDiff
  apply (P.oriented_boundary j).local_exact_flux compactK (P.curves_on_wall j) (f := f)
  · intro x hx
    have hw' := hw _ (frontier_subset_closure (P.lifted_wall_point j hx).2)
    have r := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff.contDiffAt (n := 2) (x := x)
    exact (r.mul (r.mul (hw'.comp x mj.contDiffAt))).mul contDiffAt_const
  · intro x hx
    have hw' := hw _ (frontier_subset_closure (P.lifted_wall_point j hx).2)
    obtain ⟨h₁,h₂⟩ := R.cavity_shear_differential t x (hw'.differentiableAt (by decide)) (differentiableAt_const α)
    change -F x 1+spatialPartial 0 f x = _ at h₁
    change F x 0+spatialPartial 1 f x = _ at h₂
    have z (i : Fin 5) : spatialPartial i (R.omega t) (meridionalPoint x) = 0 := by
      change fderiv ℝ (fun _ : E 5 => α) _ _ = 0
      simp
    rw [z,mul_zero] at h₁ h₂
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The circulation law for every physical cavity is invariant under an
arbitrary time-dependent choice of rigid angular velocity. -/
theorem PhysicalCavityParametrization.remove_rigid_faraday {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (law : c.FaradayEquation d)
    (hw : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x)
    (α : ℝ → ℝ) : c.FaradayEquation (d.removeRigidRotation α) := by
  refine ⟨law.1,?_⟩
  intro j t ht
  let F (x : E 2) := (x 0*α t) • d.meridionalB t x
  obtain ⟨hi,hzero⟩ := P.rigid_flux_zero (α t) (hw t ht) j
  obtain ⟨hd,hparts,ode⟩ := law.2 j t ht
  let C := d.removeRigidRotation α
  have sub (γ : ℝ → E 2) (s : ℝ) :
      loopFluxIntegrand (C.sourceFlux t) γ s = loopFluxIntegrand (d.sourceFlux t) γ s-loopFluxIntegrand F γ s := by
    change ((γ s 0*(d.omega t (meridionalPoint (γ s))-α t))*d.meridionalB t (γ s) 0)*_ -
      ((γ s 0*(d.omega t (meridionalPoint (γ s))-α t))*d.meridionalB t (γ s) 1)*_ = _
    simp [PhysicalData.sourceFlux,loopFluxIntegrand,F]
    ring
  refine ⟨hd,fun i => ⟨(hparts i).1,?_⟩,?_⟩
  · change IntegrableOn (loopFluxIntegrand (C.sourceFlux t) _) _
    rw [funext (sub (c.curve j i))]
    exact (hparts i).2.sub (hi i)
  · have sum : c.boundaryFlux j (C.sourceFlux t) = c.boundaryFlux j (d.sourceFlux t)-c.boundaryFlux j F := by
      simp only [CavityFamily.boundaryFlux,loopFlux,sub,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => integral_sub (hparts i).2 (hi i))
    change c.capacity j * deriv (c.amplitude j) t = c.boundaryFlux j (d.toroidalFlux t)+c.boundaryFlux j (C.sourceFlux t)
    rw [sum,show c.boundaryFlux j F = 0 from hzero,sub_zero]
    exact ode

end Cowling
