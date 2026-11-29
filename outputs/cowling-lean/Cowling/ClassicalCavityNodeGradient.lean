module

public import Cowling.ClassicalCavityWallValue

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Expressing the physical meridional flux using the lifted scalar cancels
the apparent inverse radius in the radial component at each active wall. -/
theorem PhysicalData.cavity_toroidal_flux_jet (d : PhysicalData) (t : ℝ) {p : E 2} (hp : 0 < p 0)
    (hq : DifferentiableAt ℝ (d.qInterior t) (meridionalPoint p)) :
    let y := meridionalPoint p
    let q := d.qInterior t
    d.toroidalFlux t p 0 = d.eta t y*p 0*spatialPartial 0 q y+(2*d.eta t y-p 0*(d.a t y*p 0))*q y ∧
      d.toroidalFlux t p 1 = d.eta t y*p 0*spatialPartial 4 q y+(-p 0*d.vz t y)*q y := by
  dsimp only [PhysicalData.toroidalFlux]
  rw [meridian_scalar_gradient d hq]
  constructor <;> simp [PhysicalData.toroidalScalar] <;> field_simp [hp.ne']
  ring

theorem loop_flux_integrand_scalar_multiple (F : E 2 → E 2) (γ : ℝ → E 2) (a s : ℝ) :
    loopFluxIntegrand (fun p => a • F p) γ s = a*loopFluxIntegrand F γ s := by
  simp [loopFluxIntegrand]; ring

/-- This estimate bounds the cavity rates from the actual toroidal wall
values, conductor gradients and signed rotational fluxes at each time. -/
def PhysicalData.CavityRateEstimate (d : PhysicalData) (c : CavityFamily) (g : ℝ → Fin c.count → ℝ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ t > (0:ℝ), ∀ χ U J F : ℝ, 0 ≤ U → 0 ≤ J → 0 ≤ F →
    (∀ y ∈ frontier d.conductor5, |χ*d.qInterior t y| ≤ U ∧ ‖χ • gradient (d.qInterior t) y‖ ≤ J) →
    (∀ j, |χ*g t j| ≤ F) → ∀ j, |χ*deriv (c.amplitude j) t| ≤ H*(U+J+F)

/-- The actual Faraday node equations bound the time derivatives of all
circulations in terms of the conductor-side gradient, the scalar wall
values and the signed rotational wall integrals. An arbitrary common
scalar multiplier allows direct testing with a smooth time cutoff. -/
theorem PhysicalCavitySections.cavity_derivative_bound_of_flux {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (caps : c.FinitePositiveCapacities)
    (g work : ℝ → Fin c.count → ℝ)
    (period : ∀ t > (0:ℝ), ∀ j, c.capacity j*deriv (c.amplitude j) t = work t j+g t j)
    {V : ℝ} (hV : 0 ≤ V)
    (flux : ∀ t > (0:ℝ), ∀ j (χ m : ℝ), 0 ≤ m → (∀ p ∈ frontier (c.crossSection j),
      |(χ • d.toroidalFlux t p) 1| ≤ m ∧ |(χ • d.toroidalFlux t p) 0| ≤ m) → |χ*work t j| ≤ m*V)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) : d.CavityRateEstimate c g := by
  obtain ⟨R,hR,rad⟩ := (d.lifted_conductor_open_bounded geo).2.closure.exists_pos_norm_le
  let A := |η₁| * R+2*|η₁|+R*k
  let N := ∑ j, (c.capacity j)⁻¹
  have hA : 0 ≤ A := by dsimp only [A]; have hk := hc.bound_nonneg; positivity
  have hN : 0 ≤ N := Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (caps j).2.le)
  let H := 1+N*(1+A*V)
  refine ⟨H,le_add_of_nonneg_right (mul_nonneg hN (by positivity)),?_⟩
  intro t ht χ U J F hU hJ hF wall shear j
  let B := fun p => χ • d.toroidalFlux t p
  let m := A*(U+J)
  have hm : 0 ≤ m := mul_nonneg hA (add_nonneg hU hJ)
  have point (p : E 2) (hp : p ∈ frontier (c.crossSection j)) : |B p 1| ≤ m ∧ |B p 0| ≤ m := by
    let y := meridionalPoint p
    have loc := P.lifted_wall_point j hp
    have hz := frontier_subset_closure loc.2
    have sz := wall y loc.2
    have hy := hc.ellipticity t ht.le y hz
    have etaBound : |d.eta t y| ≤ |η₁| := (abs_of_nonneg (hc.eta0_pos.le.trans hy.1)).le.trans (hy.2.trans (le_abs_self _))
    have rr : |p 0| ≤ R := (show |p 0| ≤ ‖y‖ from PiLp.norm_apply_le y (0:Fin 5)).trans (rad _ hz)
    have co₁ := ((abs_mul ..).le.trans (mul_le_mul etaBound rr (abs_nonneg _) (abs_nonneg _)) : |d.eta t y*p 0| ≤ |η₁| * R)
    have co₂ : |2*d.eta t y-p 0*(d.a t y*p 0)| ≤ 2*|η₁|+R*k := by
      have vel : |d.a t y*p 0| ≤ k := ((hc.velocity_c2 t ht.le 0).2 y hz).1
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left etaBound (by norm_num)) (mul_le_mul rr vel (abs_nonneg _) hR.le)
    have co₃ : |-p 0*d.vz t y| ≤ 2*|η₁|+R*k := by
      have vel : |d.vz t y| ≤ k := ((hc.velocity_c2 t ht.le 4).2 y hz).1
      rw [abs_mul,abs_neg]
      exact (mul_le_mul rr vel (abs_nonneg _) hR.le).trans (le_add_of_nonneg_left (by positivity))
    have comp (i : Fin 5) : |χ*spatialPartial i (d.qInterior t) y| ≤ J :=
      (show _ ≤ ‖χ • gradient (d.qInterior t) y‖ from PiLp.norm_apply_le _ i).trans sz.2
    have each {a b u v : ℝ} (ha : |a| ≤ |η₁| * R) (hb : |b| ≤ 2*|η₁|+R*k) (hu : |χ*u| ≤ J) (hv : |χ*v| ≤ U) :
        |χ*(a*u+b*v)| ≤ m := by
      have p₁ := mul_le_mul ha hu (abs_nonneg _) (mul_nonneg (abs_nonneg _) hR.le)
      have p₂ := mul_le_mul hb hv (abs_nonneg _) (by have hk := hc.bound_nonneg; positivity)
      rw [show χ*(a*u+b*v) = a*(χ*u)+b*(χ*v) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul a (χ*u),abs_mul b (χ*v)]
      dsimp only [m,A]
      nlinarith only [p₁,p₂,mul_nonneg (mul_nonneg (abs_nonneg η₁) hR.le) hU,
        mul_nonneg (show 0 ≤ 2*|η₁|+R*k by have hk := hc.bound_nonneg; positivity) hJ]
    obtain ⟨f₀,f₁⟩ := d.cavity_toroidal_flux_jet t loc.1 ((reg.spatial t ht y hz).differentiableAt (by decide))
    change |χ*d.toroidalFlux t p 1| ≤ m ∧ |χ*d.toroidalFlux t p 0| ≤ m
    rw [f₀,f₁]
    exact ⟨each co₁ co₃ (comp 4) sz.1,each co₁ co₂ (comp 0) sz.1⟩
  have hwork := flux t ht j χ m hm point
  have nj : (c.capacity j)⁻¹ ≤ N := Finset.single_le_sum (fun i _ => inv_nonneg.mpr (caps i).2.le) (Finset.mem_univ j)
  have cap : c.capacity j*|χ*deriv (c.amplitude j) t| ≤ m*V+F := by
    have eq' : c.capacity j*(χ*deriv (c.amplitude j) t) = χ*work t j+χ*g t j := by
      rw [←mul_add,←period t ht j]; ring
    calc _ = |c.capacity j*(χ*deriv (c.amplitude j) t)| := by rw [abs_mul (c.capacity j) _,abs_of_pos (caps j).2]
         _ ≤ _ := (congrArg abs eq').le.trans ((abs_add_le ..).trans (add_le_add hwork (shear j)))
  have scaled := (le_div_iff₀ (caps j).2).mpr ((mul_comm ..).le.trans cap)
  rw [div_eq_mul_inv] at scaled
  have rest : m*V+F ≤ (1+A*V)*(U+J+F) := by
    dsimp only [m]
    nlinarith only [hU,hJ,mul_nonneg (mul_nonneg hA hV) hF]
  have upper := scaled.trans (mul_le_mul rest nj (inv_nonneg.mpr (caps j).2.le) (by positivity))
  exact upper.trans (by dsimp only [H]; nlinarith only [hU,hJ,hF])

/-- The oriented curve law bounds each physical cavity rate. -/
theorem PhysicalCavityParametrization.cavity_derivative_wall_bound {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (law : c.FaradayEquation d)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ t > (0:ℝ), ∀ χ U J F : ℝ, 0 ≤ U → 0 ≤ J → 0 ≤ F →
      (∀ y ∈ frontier d.conductor5, |χ*d.qInterior t y| ≤ U ∧ ‖χ • gradient (d.qInterior t) y‖ ≤ J) →
      (∀ j, |χ*c.boundaryFlux j (d.sourceFlux t)| ≤ F) →
      ∀ j, |χ*deriv (c.amplitude j) t| ≤ H*(U+J+F) := by
  let V := ∑ j, cavityCoordinateVariation (c.curve j)
  apply P.sections.cavity_derivative_bound_of_flux law.1 (fun t j => c.boundaryFlux j (d.sourceFlux t))
    (fun t j => c.boundaryFlux j (d.toroidalFlux t)) (fun t ht j => (law.2 j t ht).2.2)
    (V := V) (Finset.sum_nonneg (fun _ _ => cavity_coordinate_variation_nonnegative _)) _ hc reg
  intro t ht j χ m hm point
  let B := fun p => χ • d.toroidalFlux t p
  have eq := law.2 j t ht
  have hi (i : Fin (c.curveCount j)) : LoopFluxIntegrable B (c.curve j i) := by
    have h : loopFluxIntegrand B (c.curve j i) = fun s => χ*loopFluxIntegrand (d.toroidalFlux t) (c.curve j i) s := funext (loop_flux_integrand_scalar_multiple _ _ χ)
    rw [LoopFluxIntegrable,h]; exact (eq.2.1 i).1.const_mul χ
  have prodFlux : c.boundaryFlux j B = χ*c.boundaryFlux j (d.toroidalFlux t) := by
    simp only [CavityFamily.boundaryFlux,loopFlux,B,loop_flux_integrand_scalar_multiple,integral_const_mul,Finset.mul_sum]
  have hDom := P.orientedMeridianVacuum.cavity j
  have hK := hDom.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := c.crossSection j))
  have flux := (P.oriented_boundary j).flux_bound_modulo_gradient hK (P.curves_on_wall j) hi
    (f := fun _ => 0) (fun _ _ => contDiffAt_const) (fun p hp => by simpa only [spatialPartial,fderiv_const_apply,zero_apply,add_zero,abs_neg] using point p hp)
  change |c.boundaryFlux j B| ≤ m*cavityCoordinateVariation (c.curve j) at flux
  rw [prodFlux] at flux
  have vj : cavityCoordinateVariation (c.curve j) ≤ V := Finset.single_le_sum (fun i _ => cavity_coordinate_variation_nonnegative (c.curve i)) (Finset.mem_univ j)
  exact flux.trans (mul_le_mul_of_nonneg_left vj hm)

end Cowling
