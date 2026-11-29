module

public import Cowling.ClassicalMoserWork

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Testing the two physical forcing terms with the derivative of the regularized
power costs at most a quadratic polynomial in the exponent. Both signed products
are integrable, and the complete wall energy includes all cavity components. -/
theorem PhysicalData.poloidal_current_power_work_from_harmonic_tests (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε p η₀ η₁ k : ℝ}, 0 < ε → 2 ≤ p → UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.InteriorClassicalRegularity →
      d.PoloidalEquation → d.VacuumHarmonicity → ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
      (∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      ∀ H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x),
        let hG := d.lifted_conductor_open_bounded geo
        let z := laplacian (d.wInterior t)
        let F := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
        let g (x : E 5) := d.eta t x*fderiv ℝ z x (A.normal x) +
          (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x
        let ν : Measure (E 5) := A.measure
        let Φ := moserPower ε p
        let E₀ := ∫ x in d.conductor5, Φ (z x)
        let EΓ := ∫ x, Φ (z x) ∂ν
        IntegrableOn (fun x => deriv Φ (z x)*F x) d.conductor5 ∧ Integrable (fun x => deriv Φ (z x)*g x) ν ∧
          |∫ x in d.conductor5, deriv Φ (z x)*F x| + |∫ x, deriv Φ (z x)*g x ∂ν| ≤
            (1+C*k)*p*((p+1)*E₀+(p-1)*EΓ) := by
  obtain ⟨C,hC,hw⟩ := d.poloidal_current_power_forcing geo A
  refine ⟨C,hC,?_⟩
  intro ε p η₀ η₁ k hε hp hc hm htr hi he hv t ht hs hr hfar hfar' H hG z F g ν Φ E₀ EΓ
  obtain ⟨hF,hg,hn⟩ := hw hp hc hm htr hi he hv ht hs hr hfar hfar' H
  obtain ⟨hin,_⟩ := d.poloidal_matched_spatial_slices geo hm htr hi ht hs hr
  have hz : ContinuousOn z (closure d.conductor5) := fun x hx => (lifted_laplacian_continuousAt (hin x hx)).continuousWithinAt
  have hfc : ContinuousOn F d.conductor5 := fun x hx =>
    (poloidal_forcing_continuousAt (fun i => (hc.velocity_c2 t ht.le i).1.contDiffAt)
      (hc.a_c2 t ht.le).1.contDiffAt (hin x (subset_closure hx))).continuousWithinAt
  have hgc : ContinuousOn g (frontier d.conductor5) := fun _ hx =>
    (d.poloidal_wall_forcing_continuousAt geo A hs H hx).continuousWithinAt
  let Γ := frontier d.conductor5
  have hΓ : IsCompact Γ := hG.2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hν : ν.restrict Γ = ν := Measure.restrict_eq_self_of_ae_mem A.carried
  have zm : AEStronglyMeasurable z (volume.restrict d.conductor5) := (hz.mono subset_closure).aestronglyMeasurable hG.1.measurableSet
  have zmΓ : AEStronglyMeasurable z ν := hν ▸ (hz.mono frontier_subset_closure).aestronglyMeasurable (μ := ν) hΓ.measurableSet
  have gmΓ : AEStronglyMeasurable g ν := hν ▸ hgc.aestronglyMeasurable (μ := ν) hΓ.measurableSet
  have hΦ : ContinuousOn (fun x => Φ (z x)) (closure d.conductor5) := (moser_power_smooth hε p).continuous.comp_continuousOn hz
  have i₀ := (hΦ.integrableOn_compact (μ := volume) hG.2.isCompact_closure).mono_set (subset_closure (s := d.conductor5))
  have iΓ := (hΦ.mono frontier_subset_closure).integrableOn_compact (μ := ν) hΓ
  rw [IntegrableOn,hν] at iΓ
  have hp0 : 0 < p := by linarith
  have hΦ0 (x : E 5) : 0 ≤ Φ (z x) := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  have hE : 0 ≤ E₀ := integral_nonneg hΦ0
  let X := (∫ x in d.conductor5, |z x|^p)^(1/p)
  let K := (1+C*k)*p
  have hK : 0 < K := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hC.le hc.bound_nonneg)) hp0
  have hzI := (((Real.continuous_rpow_const hp0.le).comp_continuousOn hz.abs).integrableOn_compact
    (μ := volume) hG.2.isCompact_closure).mono_set (subset_closure (s := d.conductor5))
  have hXE : X ≤ E₀^(1/p) := by
    exact Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
      (integral_mono hzI i₀ (fun x => by rw [show Φ (z x) = _ from moser_power_magnitude ε p (z x)]
                                         exact Real.rpow_le_rpow (abs_nonneg _) (moserMagnitude_bounds (z x) hε.le).1 hp0.le)) (by positivity)
  have nx : 0 ≤ X := Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hcoef : C*k*p ≤ K := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp0.le
  have hB := hn.trans ((mul_le_mul_of_nonneg_right hcoef nx).trans (mul_le_mul_of_nonneg_left hXE hK.le))
  have nonneg {μ : Measure (E 5)} (f : E 5 → ℝ) : 0 ≤ (∫ x, |f x|^p ∂μ)^(1/p) :=
    Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  have bulk := moser_power_signed_work hε hp hK hE zm (hfc.aestronglyMeasurable hG.1.measurableSet) i₀ hF
    ((le_add_of_nonneg_right (nonneg (μ := ν) g)).trans hB)
  have wall := moser_power_signed_work hε hp hK hE zmΓ gmΓ iΓ hg
    ((le_add_of_nonneg_left (nonneg (μ := volume.restrict d.conductor5) F)).trans hB)
  refine ⟨bulk.1,wall.1,(add_le_add bulk.2 wall.2).trans_eq ?_⟩
  change K*((p-1)*E₀+E₀)+K*((p-1)*EΓ+E₀) = K*((p+1)*E₀+(p-1)*EΓ)
  ring

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_current_power_work (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_current_power_work_from_harmonic_tests d geo A) :=
  @PhysicalData.poloidal_current_power_work_from_harmonic_tests d geo A

end Cowling
