module

public import Cowling.ClassicalSurfaceFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Subtracting a uniform angular velocity changes the wall integrand
by a rotated gradient of the poloidal flux. Its signed normal flux is zero
on each physical cavity. -/
theorem PhysicalCavitySections.rigid_normal_flux_zero {d : PhysicalData} {geo : Geometry d.conductor} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) {t : ℝ} (α : ℝ) (hw : ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (j : Fin c.count) :
    (P.area j).normalFlux (fun x => (x 0*α) • d.meridionalB t x) = 0 := by
  let R : PhysicalData := {d with omega := fun _ _ => α}
  let f (p : E 2) := (p 0*(p 0*d.wInterior t (meridionalPoint p)))*α
  let K := frontier (c.crossSection j)
  have hK : IsCompact K := (P.domains.cavity j).2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have mj : ContDiff ℝ 2 meridionalPoint := by rw [←funext meridianLiftLinear_apply]; exact meridianLiftLinear.contDiff
  have hf (x) (hx : x ∈ K) : ContDiffAt ℝ 2 f x := by
    have w := hw _ (frontier_subset_closure (P.lifted_wall_point (d := d) j hx).2)
    have r := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff.contDiffAt (n := 2) (x := x)
    exact (r.mul (r.mul (w.comp x mj.contDiffAt))).mul contDiffAt_const
  have H : EqOn (fun x : E 2 => (x 0*α) • d.meridionalB t x) (fun x => -cavityRotation (gradient f x)) K := by
    intro x hx
    have w := hw _ (frontier_subset_closure (P.lifted_wall_point (d := d) j hx).2)
    obtain ⟨a,b⟩ := R.cavity_shear_differential t x (w.differentiableAt (by decide)) (differentiableAt_const α)
    change -((x 0*α) • d.meridionalB t x) 1+spatialPartial 0 f x = _ at a
    change ((x 0*α) • d.meridionalB t x) 0+spatialPartial 1 f x = _ at b
    have zero (i : Fin 5) : spatialPartial i (R.omega t) (meridionalPoint x) = 0 := by
      change fderiv ℝ (fun _ : E 5 => α) _ _ = 0; simp
    rw [zero,mul_zero] at a b
    ext i
    fin_cases i
    · change ((x 0*α) • d.meridionalB t x) 0 = -(cavityRotation (gradient f x) 0)
      rw [cavity_rotation_apply]; change _ = -spatialPartial 1 f x
      linarith only [b]
    · change ((x 0*α) • d.meridionalB t x) 1 = -(cavityRotation (gradient f x) 1)
      rw [cavity_rotation_apply]; change _ = -(-spatialPartial 0 f x)
      linarith only [a]
  have neg : (P.area j).normalFlux (fun x => -cavityRotation (gradient f x)) = -(P.area j).normalFlux (fun x => cavityRotation (gradient f x)) := by
    simp only [ConductorWallArea.normalFlux,inner_neg_right,integral_neg]
  rw [(P.area j).normalFlux_congr H,neg,(P.area j).exact_flux_zero hK hf,neg_zero]

/-- The signed surface formulation supplies all electric periods for
global Faraday testing, including after a time-dependent rigid rotation. -/
theorem PhysicalCavitySections.rotating_faraday_periods {d : PhysicalData} {geo : Geometry d.conductor} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) (law : P.SurfaceFaradayEquation (d := d)) (α : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (rot : Axisymmetric5 (d.wInterior t)) (amp : ∀ j, DifferentiableAt ℝ (c.amplitude j) t)
    (w : ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (q : ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.qInterior t) y)
    (coeff : ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y) :
    CavityFaradayPeriods (d.removeRigidRotation α) c t := by
  let C := d.removeRigidRotation α
  let F (x : E 2) := (x 0 * α t) • d.meridionalB t x
  let R : PhysicalData := {d with omega := fun _ _ => α t}
  refine ⟨P.finite_positive_capacities,amp,?_⟩
  intro j e he ematch
  let A := P.area j
  let K := frontier (c.crossSection j)
  have hK : IsCompact K := (P.domains.cavity j).2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have jets (p : E 2) (hp : p ∈ K) :=
    let loc := P.lifted_wall_point (d := d) j hp
    let hy := frontier_subset_closure loc.2
    d.cavity_wall_fluxes_c1 loc.1.ne' (w _ hy) (q _ hy) (coeff _ hy)
  have corr (p : E 2) (hp : p ∈ K) : ContDiffAt ℝ 1 F p := by
    have loc := P.lifted_wall_point (d := d) j hp
    have hy := frontier_subset_closure loc.2
    apply (R.cavity_wall_fluxes_c1 loc.1.ne' (w _ hy) (q _ hy) ?_).2
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact coeff _ hy (d.eta t) (by simp)
    · exact coeff _ hy (d.a t) (by simp)
    · exact coeff _ hy (d.vz t) (by simp)
    · exact contDiffAt_const
  have match' : EqOn (fun p => cavityRotation (e p)) (fun p => d.toroidalFlux t p+d.sourceFlux t p-F p) K := by
    intro x hx
    have loc := P.lifted_wall_point (d := d) j hx
    have hy := frontier_subset_closure loc.2
    have wall := ematch (P.domains.wall j x hx)
    have comp := cavity_flux_electric_components C loc.1.ne' rot (w _ hy |>.differentiableAt (by decide)) ((q _ hy).differentiableAt (by decide))
    have eq : C.toroidalFlux t x+C.sourceFlux t x = d.toroidalFlux t x+d.sourceFlux t x-F x := by
      simp only [C,PhysicalData.removeRigidRotation,PhysicalData.sourceFlux,F,mul_sub,sub_smul]
      abel
    change cavityRotation (e x) = d.toroidalFlux t x+d.sourceFlux t x-F x
    rw [wall,←eq,comp,cavity_rotation_apply]
    ext i
    fin_cases i <;> simp [C,PhysicalData.cavityWallElectric]
  have I := A.flux_integrable hK (fun p hp => (jets p hp).1.continuousAt.continuousWithinAt)
  have J := A.flux_integrable hK (fun p hp => (jets p hp).2.continuousAt.continuousWithinAt)
  have N := A.flux_integrable hK (fun p hp => (corr p hp).continuousAt.continuousWithinAt)
  rw [A.curl_eq_normal_flux he,A.normalFlux_congr match',law j t ht]
  change (∫ p, inner ℝ (A.normal p) (d.toroidalFlux t p+d.sourceFlux t p-F p) ∂(A.measure : Measure (E 2))) = _
  simp only [inner_sub_right,inner_add_right]
  have zero : A.normalFlux F = 0 := P.rigid_normal_flux_zero (α t) w j
  exact (integral_sub (I.add J) N).trans ((congrArg (fun v : ℝ => v-A.normalFlux F)
    (integral_add I J)).trans (by rw [zero,sub_zero]; rfl))

end Cowling
