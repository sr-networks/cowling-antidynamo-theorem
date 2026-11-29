module

public import Cowling.ClassicalToroidalFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling
open Weak

/-- A meridional point has azimuth zero and physical coordinates given by its
radius and height. -/
def meridianPhysical (p : E 2) : E 3 := !₂[p 0,0,p 1]

theorem meridian_physical_lift (p : E 2) : liftPhysical (meridianPhysical p) = meridionalPoint p := by
  ext i
  fin_cases i <;> rfl

/-- The meridional section embeds linearly into the lifted space. -/
def meridianLiftLinear : E 2 →L[ℝ] E 5 :=
  (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)+
  (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 4 1)

theorem meridianLiftLinear_apply (p : E 2) : meridianLiftLinear p = meridionalPoint p := by
  ext i
  fin_cases i <;> simp [meridianLiftLinear,meridionalPoint]

/-- Restriction to the fixed meridian selects the radial and axial Cartesian
derivatives of any differentiable lifted scalar. -/
theorem meridian_pullback_derivatives {q : E 5 → ℝ} {p : E 2} (hq : DifferentiableAt ℝ q (meridionalPoint p)) :
    DifferentiableAt ℝ (fun z => q (meridionalPoint z)) p ∧ ∀ i : Fin 2,
      spatialPartial i (fun z => q (meridionalPoint z)) p = spatialPartial (![0,4] i) q (meridionalPoint p) := by
  let y := meridionalPoint p
  let I : Fin 2 → Fin 5 := ![0,4]
  have hd : DifferentiableAt ℝ q (meridianLiftLinear p) := (meridianLiftLinear_apply p) ▸ hq
  have hcomp := (hd.hasFDerivAt.comp p meridianLiftLinear.hasFDerivAt)
  have hc : DifferentiableAt ℝ (fun z => q (meridionalPoint z)) p := by
    simpa only [Function.comp_def,meridianLiftLinear_apply] using hcomp.differentiableAt
  have hsingle (i : Fin 2) : meridianLiftLinear (EuclideanSpace.single i 1) = EuclideanSpace.single (I i) 1 := by
    rw [meridianLiftLinear_apply]; ext j
    fin_cases i <;> fin_cases j <;> simp [meridionalPoint,I]
  have hp (i : Fin 2) : spatialPartial i (fun z => q (meridionalPoint z)) p = spatialPartial (I i) q y := by
    have hd' := hcomp.fderiv
    simp only [Function.comp_def,meridianLiftLinear_apply] at hd'
    unfold spatialPartial
    rw [hd',ContinuousLinearMap.comp_apply,hsingle]
  exact ⟨hc,hp⟩

theorem meridian_scalar_gradient (d : PhysicalData) {p : E 2} {t : ℝ}
    (hq : DifferentiableAt ℝ (d.qInterior t) (meridionalPoint p)) :
    let y := meridionalPoint p
    gradient (d.toroidalScalar t) p =
      !₂[d.qInterior t y+p 0*spatialPartial 0 (d.qInterior t) y,p 0*spatialPartial 4 (d.qInterior t) y] := by
  let q := d.qInterior t
  let y := meridionalPoint p
  let I : Fin 2 → Fin 5 := ![0,4]
  obtain ⟨hc,hp⟩ := meridian_pullback_derivatives hq
  have hcoord (i : Fin 2) : spatialPartial i (fun z : E 2 => z 0) p = (if (0 : Fin 2)=i then 1 else 0) := by
    change fderiv ℝ (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) p _ = _
    rw [(EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).hasFDerivAt.fderiv]
    fin_cases i <;> simp [EuclideanSpace.single]
  have h (i : Fin 2) : spatialPartial i (d.toroidalScalar t) p =
      p 0*spatialPartial (I i) q y + q y*(if (0 : Fin 2)=i then 1 else 0) := by
    have h₀ : DifferentiableAt ℝ (fun z : E 2 => z 0) p := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).differentiableAt
    change spatialPartial i (fun z => z 0*q (meridionalPoint z)) p = _
    rw [cartesian_partial_mul h₀ hc,hp,hcoord]
  ext i
  change spatialPartial i (d.toroidalScalar t) p = _
  fin_cases i <;> simp [h,I,q,y,add_comm]

/-- The radial and axial fluxes of the scalar cavity law are the rotated
components of the meridional Ohm field. The signs correspond to the outward
normal for a counterclockwise meridional boundary. -/
theorem cavity_flux_electric_components (d : PhysicalData) {p : E 2} {t : ℝ}
    (hp : p 0 ≠ 0) (hs : Axisymmetric5 (d.wInterior t))
    (hw : DifferentiableAt ℝ (d.wInterior t) (meridionalPoint p))
    (hq : DifferentiableAt ℝ (d.qInterior t) (meridionalPoint p)) :
    let x := meridianPhysical p
    d.toroidalFlux t p + d.sourceFlux t p = !₂[-(d.toroidalElectric t x 2),d.toroidalElectric t x 0] := by
  have hw' : DifferentiableAt ℝ (d.wInterior t) (liftPhysical (meridianPhysical p)) := (meridian_physical_lift p) ▸ hw
  dsimp only
  rw [PhysicalData.toroidalFlux,meridian_scalar_gradient d hq,PhysicalData.toroidalElectric,
    physical_flux_gradient hs hw',slice_euler]
  ext i
  fin_cases i <;> simp [PhysicalData.sourceFlux,PhysicalData.meridionalB,PhysicalData.poloidalFrom,
    PhysicalData.toroidalScalar,meridionalTransport,physicalFlux,meridianPhysical,liftPhysical,meridionalPoint,rhoSquared3] <;>
    field_simp [hp] <;> ring

/-- This integrand pairs a physical electric field with the oriented tangent
of a parametrized meridional curve. -/
def electricLineIntegrand (Efield : E 3 → E 3) (γ : ℝ → E 2) (s : ℝ) : ℝ :=
  Efield (meridianPhysical (γ s)) 0*deriv (fun r => γ r 0) s+
    Efield (meridianPhysical (γ s)) 2*deriv (fun r => γ r 1) s

theorem cavity_flux_electric_integrand (d : PhysicalData) {t s : ℝ} (γ : ℝ → E 2)
    (hp : γ s 0 ≠ 0) (hs : Axisymmetric5 (d.wInterior t))
    (hw : DifferentiableAt ℝ (d.wInterior t) (meridionalPoint (γ s)))
    (hq : DifferentiableAt ℝ (d.qInterior t) (meridionalPoint (γ s))) :
    loopFluxIntegrand (d.toroidalFlux t) γ s+loopFluxIntegrand (d.sourceFlux t) γ s =
      electricLineIntegrand (fun x => -d.toroidalElectric t x) γ s := by
  have h := cavity_flux_electric_components d hp hs hw hq
  have h₀ : d.toroidalFlux t (γ s) 0+d.sourceFlux t (γ s) 0 = -(d.toroidalElectric t (meridianPhysical (γ s)) 2) :=
    congrArg (fun v : E 2 => v 0) h
  have h₁ : d.toroidalFlux t (γ s) 1+d.sourceFlux t (γ s) 1 = d.toroidalElectric t (meridianPhysical (γ s)) 0 :=
    congrArg (fun v : E 2 => v 1) h
  unfold loopFluxIntegrand electricLineIntegrand
  simp only [PiLp.neg_apply]
  linear_combination deriv (fun r => γ r 1) s*h₀-deriv (fun r => γ r 0) s*h₁

/-- The scalar circulation equation gives the signed electric period on all
the oriented curves of each off-axis cavity. The sum includes the rotational
source flux and allows more than one boundary curve. -/
theorem cavity_electric_period (d : PhysicalData) (c : CavityFamily) (hlaw : c.FaradayEquation d)
    {t : ℝ} (ht : 0 < t) (j : Fin c.count) (hs : Axisymmetric5 (d.wInterior t))
    (hreg : ∀ k s, s ∈ Icc (0 : ℝ) 1 →
      let p := c.curve j k s
      p 0 ≠ 0 ∧ DifferentiableAt ℝ (d.wInterior t) (meridionalPoint p) ∧
        DifferentiableAt ℝ (d.qInterior t) (meridionalPoint p)) :
    c.capacity j*deriv (c.amplitude j) t =
      ∑ k, ∫ s in Icc (0 : ℝ) 1, electricLineIntegrand (fun x => -d.toroidalElectric t x) (c.curve j k) s := by
  obtain ⟨_,hi,h⟩ := hlaw.2 j t ht
  rw [h,CavityFamily.boundaryFlux,CavityFamily.boundaryFlux,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [loopFlux,loopFlux,←integral_add (hi k).1 (hi k).2]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs'
  obtain ⟨hp,hw,hq⟩ := hreg k s hs'
  exact cavity_flux_electric_integrand d _ hp hs hw hq


theorem meridian_lift_section {p : E 2} (hp : 0 ≤ p 0) :
    meridian5 (meridionalPoint p) = p ∧ rhoSquared5 (meridionalPoint p) = (p 0)^2 := by
  have hr : rhoSquared5 (meridionalPoint p) = (p 0)^2 := by simp [rhoSquared5,meridionalPoint,Fin.sum_univ_succ]
  refine ⟨?_,hr⟩
  ext i
  fin_cases i
  · change Real.sqrt (rhoSquared5 (meridionalPoint p)) = p 0
    rw [hr,Real.sqrt_sq hp]
  · rfl

/-- The azimuthal magnetic field in an actual off-axis cavity has time
derivative equal to the rate of its circulation amplitude divided by radius. -/
theorem cavity_azimuthal_time_derivative (d : PhysicalData) (c : CavityFamily)
    (hv : c.VacuumToroidalValues d) {j : Fin c.count} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ (c.amplitude j) t) {p : E 2} (hp : 0 < p 0)
    (hc : p ∈ c.crossSection j) (hg : meridionalPoint p ∉ closure d.conductor5) :
    HasDerivAt (fun s => d.toroidalField s (meridianPhysical p) 1) (deriv (c.amplitude j) t / p 0) t := by
  obtain ⟨hs,hr⟩ := meridian_lift_section hp.le
  apply (hd.hasDerivAt.div_const (p 0)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs'
  have hsec : meridian5 (meridionalPoint p) ∈ c.crossSection j := by rwa [hs]
  have h := (hv s (le_of_lt hs') _ hg).1 j hsec
  change p 0 * d.q s (liftPhysical (meridianPhysical p)) = c.amplitude j s / p 0
  rw [meridian_physical_lift,h,hr]
  field_simp [hp.ne']

/-- For every physical off-axis cavity the area integral of the angular
magnetic time derivative equals the signed circulation of the positive electric
field. This is the compatibility condition for the vacuum electric curl. -/
theorem physical_cavity_faraday_compatibility (d : PhysicalData) (c : CavityFamily)
    (hlaw : c.FaradayEquation d) (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t)
    (j : Fin c.count) (hs : Axisymmetric5 (d.wInterior t)) (hD : MeasurableSet (c.crossSection j))
    (hgeom : ∀ p ∈ c.crossSection j, 0 < p 0 ∧ meridionalPoint p ∉ closure d.conductor5)
    (hreg : ∀ k s, s ∈ Icc (0 : ℝ) 1 →
      let p := c.curve j k s
      p 0 ≠ 0 ∧ DifferentiableAt ℝ (d.wInterior t) (meridionalPoint p) ∧
        DifferentiableAt ℝ (d.qInterior t) (meridionalPoint p)) :
    IntegrableOn (fun p => deriv (fun s => d.toroidalField s (meridianPhysical p) 1) t) (c.crossSection j) ∧
      (∫ p in c.crossSection j, deriv (fun s => d.toroidalField s (meridianPhysical p) 1) t) =
        ∑ k, ∫ s in Icc (0 : ℝ) 1, electricLineIntegrand (fun x => -d.toroidalElectric t x) (c.curve j k) s := by
  have he (p) (hp : p ∈ c.crossSection j) :
      deriv (fun s => d.toroidalField s (meridianPhysical p) 1) t = deriv (c.amplitude j) t*(p 0)⁻¹ := by
    obtain ⟨hpos,hg⟩ := hgeom p hp
    simpa only [div_eq_mul_inv] using (cavity_azimuthal_time_derivative d c hv ht (hlaw.2 j t ht).1 hpos hp hg).deriv
  have hi := ((hlaw.1 j).1).const_mul (deriv (c.amplitude j) t)
  refine ⟨hi.congr (ae_restrict_of_forall_mem hD (fun p hp => (he p hp).symm)),?_⟩
  calc
    _ = ∫ p in c.crossSection j, deriv (c.amplitude j) t*(p 0)⁻¹ := setIntegral_congr_fun hD he
    _ = c.capacity j*deriv (c.amplitude j) t := by rw [integral_const_mul,mul_comm]; rfl
    _ = _ := cavity_electric_period d c hlaw ht j hs hreg

end Cowling
