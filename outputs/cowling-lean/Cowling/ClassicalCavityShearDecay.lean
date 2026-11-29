module

public import Cowling.ClassicalCavityFluxBound
public import Cowling.ClassicalToroidalWallLift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Every point on the planar wall of an active cavity lifts to a point on
the conductor wall at strictly positive radius. -/
theorem PhysicalCavitySections.lifted_wall_point {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (j : Fin c.count) {p : E 2} (hp : p ∈ frontier (c.crossSection j)) :
    0 < p 0 ∧ meridionalPoint p ∈ frontier d.conductor5 := by
  obtain ⟨δ,hδ,gap⟩ := P.domains.gap j
  refine ⟨hδ.trans_le (gap p (frontier_subset_closure hp)),?_⟩
  have h := (mem_toroidalCavities geo).mp (P.component j).property
  rw [P.section_eq] at hp
  have hy : meridianPhysical p ∈ frontier d.conductor := signed_section_frontier geo h.1 (off_axis_section_frontier geo h.1 h.2 hp)
  rw [geo.isOpen.frontier_eq] at hy
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure
    (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  rw [(d.lifted_conductor_open_bounded geo).1.frontier_eq,←meridian_physical_lift]
  exact ⟨lift hy.1,fun z => hy.2 ((d.mem_lift_conductor geo _).mp z)⟩

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.lifted_wall_point {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (j : Fin c.count) {p : E 2} (hp : p ∈ frontier (c.crossSection j)) :
    0 < p 0 ∧ meridionalPoint p ∈ frontier d.conductor5 :=
  P.sections.lifted_wall_point (d := d) j hp

/-- Adding the differential of magnetic flux times angular velocity to the
oriented rotation term leaves only the derivatives of angular
velocity. The signs use the orientation in the cavity Faraday equation. -/
theorem PhysicalData.cavity_shear_differential (d : PhysicalData) (t : ℝ) (p : E 2)
    (hw : DifferentiableAt ℝ (d.wInterior t) (meridionalPoint p))
    (hΩ : DifferentiableAt ℝ (d.omega t) (meridionalPoint p)) :
    let M (z : E 2) := z 0*(z 0*d.wInterior t (meridionalPoint z))
    let f (z : E 2) := M z*d.omega t (meridionalPoint z)
    (-d.sourceFlux t p 1+spatialPartial 0 f p = M p*spatialPartial 0 (d.omega t) (meridionalPoint p) ∧
      d.sourceFlux t p 0+spatialPartial 1 f p = M p*spatialPartial 4 (d.omega t) (meridionalPoint p)) := by
  intro M f
  let r := fun z : E 2 => z 0
  let W := fun z => d.wInterior t (meridionalPoint z)
  let O := fun z => d.omega t (meridionalPoint z)
  have rd : DifferentiableAt ℝ r p := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).differentiableAt
  obtain ⟨wd,wj⟩ := meridian_pullback_derivatives hw
  obtain ⟨od,oj⟩ := meridian_pullback_derivatives hΩ
  have md : DifferentiableAt ℝ M p := rd.mul (rd.mul wd)
  have rj (i : Fin 2) : spatialPartial i r p = (if (0:Fin 2)=i then 1 else 0) := by
    change fderiv ℝ (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) p _ = _
    rw [(EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).fderiv]; fin_cases i <;> simp [EuclideanSpace.single]
  have jet (i : Fin 2) : spatialPartial i f p =
      M p*spatialPartial (![0,4] i) (d.omega t) (meridionalPoint p)+O p*
        (r p*(r p*spatialPartial (![0,4] i) (d.wInterior t) (meridionalPoint p)+W p*spatialPartial i r p)+r p*W p*spatialPartial i r p) := by
    rw [show spatialPartial i f p = _ from cartesian_partial_mul md od i,oj]
    change M p*_+O p*spatialPartial i (fun z => r z*(r z*W z)) p = _
    have wd' : DifferentiableAt ℝ W p := wd
    have wp : spatialPartial i W p = spatialPartial (![0,4] i) (d.wInterior t) (meridionalPoint p) := wj i
    rw [cartesian_partial_mul (f := r) (g := fun z => r z*W z) rd (rd.mul wd'),cartesian_partial_mul (f := r) (g := W) rd wd',wp]
  rw [jet,jet,rj,rj]
  constructor <;> simp [PhysicalData.sourceFlux,PhysicalData.meridionalB,r,W,O,M] <;> ring

/-- The full signed rotational forcing on every cavity decays at the rate
of the poloidal potential. The estimate uses a uniform spatial gradient
bound for angular velocity and allows arbitrary additive solid rotation. -/
theorem PhysicalCavitySections.cavity_shear_decay_of_flux {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ)
    {V : ℝ} (hV : 0 ≤ V)
    (flux : ∀ t ≥ (2:ℝ), ∀ j (f : E 2 → ℝ) (m : ℝ), 0 ≤ m → (∀ x ∈ frontier (c.crossSection j), ContDiffAt ℝ 1 f x) →
      (∀ x ∈ frontier (c.crossSection j), |-d.sourceFlux t x 1+spatialPartial 0 f x| ≤ m ∧ |d.sourceFlux t x 0+spatialPartial 1 f x| ≤ m) →
      |g t j| ≤ m*V)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hw : ∀ t ≥ (2:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.wInterior t) y)
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (W : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2) :
    UniformExpBoundFrom g univ 2 := by
  obtain ⟨C,σ,hC,hσ,decay⟩ := W
  obtain ⟨R,hR,rad⟩ := (d.lifted_conductor_open_bounded geo).2.closure.exists_pos_norm_le
  refine ⟨R^2*C*k*V,σ,by have hk := hc.bound_nonneg; positivity,hσ,?_⟩
  intro t ht j _
  have hp : 0 < t := by linarith
  let K := frontier (c.crossSection j)
  let M (z : E 2) := z 0*(z 0*d.wInterior t (meridionalPoint z))
  let f (z : E 2) := M z*d.omega t (meridionalPoint z)
  have loc (x) (hx : x ∈ K) := (P.lifted_wall_point j hx).2
  have compactK : IsCompact K := (P.domains.cavity j).2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have mj : ContDiff ℝ 1 meridionalPoint := by rw [←funext meridianLiftLinear_apply]; exact meridianLiftLinear.contDiff
  have fj (x) (hx : x ∈ K) : ContDiffAt ℝ 1 f x := by
    have z := loc x hx
    have r := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff.contDiffAt (n := 1) (x := x)
    exact (r.mul (r.mul ((hw t ht _ (frontier_subset_closure z)).comp x mj.contDiffAt))).mul ((hΩ t ht _ z).comp x mj.contDiffAt)
  let m := R^2*(C*Real.exp (-σ*t))*k
  have bound (x) (hx : x ∈ K) : |-d.sourceFlux t x 1+spatialPartial 0 f x| ≤ m ∧ |d.sourceFlux t x 0+spatialPartial 1 f x| ≤ m := by
    have z := loc x hx
    have hz := frontier_subset_closure z
    obtain ⟨a,b⟩ := d.cavity_shear_differential t x ((hw t ht _ hz).differentiableAt (by decide)) ((hΩ t ht _ z).differentiableAt (by decide))
    change -d.sourceFlux t x 1+spatialPartial 0 f x = M x*_ at a
    change d.sourceFlux t x 0+spatialPartial 1 f x = M x*_ at b
    have rle : |x 0| ≤ R := (show |x 0| ≤ ‖meridionalPoint x‖ from PiLp.norm_apply_le (meridionalPoint x) (0:Fin 5)).trans (rad _ hz)
    have mass : |M x| ≤ R^2*(C*Real.exp (-σ*t)) := by
      rw [show M x = (x 0)^2*d.wInterior t (meridionalPoint x) by dsimp only [M]; ring,abs_mul,abs_of_nonneg (sq_nonneg (x 0))]
      exact mul_le_mul (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) rle 2) (decay t ht _ hz) (abs_nonneg _) (sq_nonneg _)
    have control (i : Fin 5) : |M x*spatialPartial i (d.omega t) (meridionalPoint x)| ≤ m := by
      rw [abs_mul]
      have part : |spatialPartial i (d.omega t) (meridionalPoint x)| ≤ k :=
        (show _ ≤ ‖gradient (d.omega t) (meridionalPoint x)‖ from PiLp.norm_apply_le _ i).trans (hc.omega_gradient t hp.le _ hz)
      exact mul_le_mul mass part (abs_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hC (Real.exp_pos _).le))
    rw [a,b]; exact ⟨control 0,control 4⟩
  have nonneg : 0 ≤ m := by dsimp only [m]; have hk := hc.bound_nonneg; positivity
  exact (flux t ht j f m nonneg fj bound).trans_eq (by dsimp only [m]; ring)

/-- The classical signed curve integral provides the physical shear flux. -/
theorem PhysicalCavityParametrization.cavity_shear_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (law : c.FaradayEquation d)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hw : ∀ t ≥ (2:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.wInterior t) y)
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (W : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2) :
    UniformExpBoundFrom (fun t j => c.boundaryFlux j (d.sourceFlux t)) univ 2 := by
  let V := ∑ j, cavityCoordinateVariation (c.curve j)
  apply P.sections.cavity_shear_decay_of_flux (fun t j => c.boundaryFlux j (d.sourceFlux t))
    (V := V) (Finset.sum_nonneg (fun _ _ => cavity_coordinate_variation_nonnegative _)) _ hc hw hΩ W
  intro t ht j f m hm hf point
  have K := (P.sections.domains.cavity j).2.1.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := c.crossSection j))
  have est := (P.oriented_boundary j).flux_bound_modulo_gradient K (P.curves_on_wall j)
    (fun i => ((law.2 j t (by linarith)).2.1 i).2) hf point
  exact est.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => cavityCoordinateVariation (c.curve j))
    (fun _ _ => cavity_coordinate_variation_nonnegative _) (Finset.mem_univ j)) hm)

end Cowling
