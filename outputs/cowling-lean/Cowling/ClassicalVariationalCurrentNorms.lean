module

public import Cowling.ClassicalVariationalForcing
public import Cowling.ClassicalPowerInequality

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These are the power bounds for the physical conductor source and the signed
wall error at one time and one pair of conjugate exponents. -/
def PhysicalData.CurrentForcingNorms (d : PhysicalData) {hw : SmoothBoundary d.conductor5}
    (A : ConductorWallArea d.conductor5 hw) (B k t p q : ℝ) : Prop :=
  let z := laplacian (d.wInterior t)
  let Y := (∫ x in d.conductor5, |z x|^p)^(1/p)
  let R := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
  let c (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x)
  IntegrableOn (fun x => |R x|^p) d.conductor5 ∧ (∫ x in d.conductor5, |R x|^p)^(1/p) ≤ B*k*p*Y ∧
    ∀ {X : VacuumCoreExhaustion d.conductor5} {f v J}, X.Extension f v J →
      EqOn f (fun x => d.eta t x*z x) (frontier d.conductor5) → ∀ b : VacuumEnergyTest ⊤,
      |(∫ x, b x*(d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 J f b| ≤
      B*k*p*(∫ x, |b x|^q ∂(A.measure : Measure (E 5)))^(1/q)*Y

/-- The Newton estimates turn bulk and vacuum potential bounds into current
bounds uniform in time and in the power exponent. -/
theorem PhysicalData.current_forcing_from_vacuum_jet (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {K : Set (E 5)} {B : ℝ}
    (hK : IsCompact K) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p q η₀ η₁ k t : ℝ}, 2 ≤ p → p.HolderConjugate q → UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.VacuumHarmonicity → 0 < t →
      (∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x) → MatchedSpatialExtensions 2 d.conductor5 (d.w t) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      (∀ {X : VacuumCoreExhaustion d.conductor5} {f v J}, X.Extension f v J →
      EqOn f (fun x => d.eta t x*laplacian (d.wInterior t) x) (frontier d.conductor5) → ∀ g : VacuumEnergyTest ⊤,
      let z := laplacian (d.wInterior t)
      let c (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x)
      |(∫ x, g x*(d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 J f g| ≤
        B*k*(∫ x, |g x|^q ∂(A.measure : Measure (E 5)))^(1/q)*(∫ x in K ∩ (closure d.conductor5)ᶜ, poloidalPotentialJet (d.w t) x^p)^(1/p)) → d.CurrentForcingNorms A C k t p q := by
  have hG := d.lifted_conductor_open_bounded geo
  let T := K ∪ closure d.conductor5
  obtain ⟨D,hD,jet⟩ := d.poloidal_newton_second_order_power geo (hK.union hG.2.isCompact_closure)
  let C := max 21 B*D
  have dp := zero_lt_one.trans_le hD
  have cp : 0 < C := mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 21) (le_max_left ..)) dp
  refine ⟨C,cp,?_⟩
  intro p q η₀ η₁ k t hp hpq hc hm htr hv ht hin matchW far wall
  unfold PhysicalData.CurrentForcingNorms
  intro z Y R c
  let J := poloidalPotentialJet (d.w t)
  have hp₀ : 0 < p := by linarith only [hp]
  obtain ⟨hJ,norm⟩ := jet hp ht.le htr hm hv matchW far
  have bound {S : Set (E 5)} (hs : S ⊆ T) : (∫ x in S, J x^p)^(1/p) ≤ D*p*Y := by
    have pos (x : E 5) : 0 ≤ J x^p := Real.rpow_nonneg (poloidal_potential_jet_nonneg _ _) _
    exact (Real.rpow_le_rpow (integral_nonneg pos) (setIntegral_mono_set hJ (ae_of_all _ pos)
      (ae_of_all _ (fun _ hx => hs hx))) (one_div_pos.mpr hp₀).le).trans norm
  have eq : (∫ x in d.conductor5, poloidalPotentialJet (d.wInterior t) x^p) = ∫ x in d.conductor5, J x^p := by
    apply setIntegral_congr_fun hG.1.measurableSet
    exact fun x hx => congrArg (· ^ p) (poloidal_potential_jet_congr
      (mem_of_superset (hG.1.mem_nhds hx) (fun y hy => (hm t ht.le y (subset_closure hy)).1)))
  obtain ⟨_,bulk⟩ := d.poloidal_bulk_forcing_from_potential geo hc ht.le hp₀ hin
  rw [eq] at bulk
  have Yr : 0 ≤ Y := Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hkc := hc.bound_nonneg
  have ic : ContinuousOn (fun x => |R x|^p) (closure d.conductor5) := by
    intro x hx
    have rc := poloidal_forcing_continuousAt (fun i => (hc.velocity_c2 t ht.le i).1.contDiffAt)
      (hc.a_c2 t ht.le).1.contDiffAt (hin x hx)
    exact ((Real.continuous_rpow_const hp₀.le).continuousAt.comp rc.abs).continuousWithinAt
  refine ⟨(ic.integrableOn_compact (μ := volume) hG.2.isCompact_closure).mono_set subset_closure,?_,?_⟩
  · have b := bulk.trans (mul_le_mul_of_nonneg_left (bound (S := d.conductor5) (subset_closure.trans subset_union_right))
        (mul_nonneg (by norm_num) hkc))
    apply b.trans
    calc 21*k*(D*p*Y) = (21*D)*(k*p*Y) := by ring
         _ ≤ C*(k*p*Y) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) dp.le) (by positivity)
         _ = _ := by ring
  · intro X f v L ext data b
    let N := (∫ x, |b x|^q ∂(A.measure : Measure (E 5)))^(1/q)
    have N₀ : 0 ≤ N := Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
    have W := wall ext data b
    have b' := W.trans (mul_le_mul_of_nonneg_left (bound (S := K ∩ (closure d.conductor5)ᶜ) (inter_subset_left.trans subset_union_left))
      (mul_nonneg (mul_nonneg hB.le hkc) N₀))
    apply b'.trans
    calc B*k*N*(D*p*Y) = (B*D)*(k*p*N*Y) := by ring
         _ ≤ C*(k*p*N*Y) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) dp.le) (by positivity)
         _ = C*k*p*N*Y := by ring

/-- The actual conductor current bounds both the bulk forcing and the
residual vacuum flux against arbitrary wall tests. The constants precede
the exponent, the coefficients and the choice of test. -/
theorem PhysicalData.variational_current_forcing (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ B : ℝ, 0 < B ∧ ∀ {p q η₀ η₁ k : ℝ}, 2 ≤ p → p.HolderConjugate q → UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.InteriorClassicalRegularity → d.PoloidalEquation → d.VacuumHarmonicity →
      ∀ {t : ℝ}, d.CurrentSliceRegularity t →
      let z := laplacian (d.wInterior t)
      let Y := (∫ x in d.conductor5, |z x|^p)^(1/p)
      let R := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
      let c (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x)
      IntegrableOn (fun x => |R x|^p) d.conductor5 ∧ (∫ x in d.conductor5, |R x|^p)^(1/p) ≤ B*k*p*Y ∧
        ∀ {X : VacuumCoreExhaustion d.conductor5} {f v J}, X.Extension f v J →
          EqOn f (fun x => d.eta t x*z x) (frontier d.conductor5) → ∀ b : VacuumEnergyTest ⊤,
          |(∫ x, b x*(d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 J f b| ≤
          B*k*p*(∫ x, |b x|^q ∂(A.measure : Measure (E 5)))^(1/q)*Y := by
  obtain ⟨K,B,hK,hB,wall⟩ := d.variational_wall_forcing_jet geo A
  obtain ⟨C,hC,H⟩ := d.current_forcing_from_vacuum_jet geo A hK hB
  refine ⟨C,hC,?_⟩
  intro p q η₀ η₁ k hp pq hc hm htr hi he hv t hr
  obtain ⟨inside,matched⟩ := d.poloidal_matched_spatial_slices geo hm htr hi hr.positive hr.wall hr.vacuum
  exact H hp pq hc hm htr hv hr.positive inside matched hr.far
    (fun ext data g => wall hp pq hc hm htr he hv hr.positive hr.wall hr.vacuum hr.timeFar ext data g)

/-- The power conjugate to the test slope is the original current energy.
This bounds the wall norm of the nonlinear test with one factor of the exponent. -/
theorem moser_slope_conjugate_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} {z : α → ℝ} {ε p q : ℝ}
    (hε : 0 < ε) (hp : 2 ≤ p) (pq : p.HolderConjugate q)
    (slope : Integrable (fun x => |deriv (moserPower ε p) (z x)|^q) μ) (energy : Integrable (fun x => moserPower ε p (z x)) μ) :
    (∫ x, |deriv (moserPower ε p) (z x)|^q ∂μ)^(1/q) ≤ p*(∫ x, moserPower ε p (z x) ∂μ)^(1/q) := by
  have h (x : α) : |deriv (moserPower ε p) (z x)|^q ≤ p^q*moserPower ε p (z x) := by
    have eq := Real.rpow_le_rpow (abs_nonneg _) (moser_power_slope_absolute hε hp (z x)) pq.symm.nonneg
    have m : 0 ≤ moserMagnitude ε (z x) := Real.sqrt_nonneg _
    rw [Real.mul_rpow pq.nonneg (Real.rpow_nonneg m _),←Real.rpow_mul m,
      pq.sub_one_mul_conj,←moser_power_magnitude] at eq
    exact eq
  have upper := integral_mono slope (energy.const_mul (p^q)) h
  rw [integral_const_mul] at upper
  have bound := Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) upper pq.symm.one_div_nonneg
  have ep : 0 ≤ ∫ x, moserPower ε p (z x) ∂μ := integral_nonneg (fun _ => Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
  rwa [Real.mul_rpow (Real.rpow_nonneg pq.nonneg _) ep,←Real.rpow_mul pq.nonneg,
    show q*(1/q) = 1 from by field_simp [pq.symm.ne_zero],Real.rpow_one] at bound

end Cowling
