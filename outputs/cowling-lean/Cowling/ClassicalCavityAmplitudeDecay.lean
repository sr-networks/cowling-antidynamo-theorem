module

public import Cowling.ClassicalRotationalForceDecay
public import Cowling.ClassicalGeometricVacuum

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical toroidal energy in each specified off-axis cavity equals
its squared circulation amplitude times the three-dimensional capacity.
The full magnetic energy bounds this quantity at the same time. -/
theorem PhysicalCavitySections.amplitude_energy {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    {t : ℝ} (ht : 0 ≤ t) (hB : d.HasFiniteMagneticEnergy t) (j : Fin c.count) :
    let D := (P.component j).val
    0 < cavityCapacity D ∧
      (∫ x in D, ‖d.toroidalField t x‖^2) = (c.amplitude j t)^2*cavityCapacity D ∧
      (c.amplitude j t)^2*cavityCapacity D ≤ d.magneticEnergy t := by
  intro D
  have hA : D ∈ vacuumComponents d.conductor ∧ isToroidalCavity D :=
    (mem_toroidalCavities geo).mp (P.component j).property
  have hrev : revolvedDomain (c.crossSection j) = D := by rw [P.section_eq]; exact revolved_active_section geo hA.1 hA.2
  have hD := (vacuumComponent_open_disjoint hA.1).1
  obtain ⟨mode,hcap⟩ := cavity_mode_memLp geo hA.1 hA.2.1 hA.2.2
  have mI := (memLp_two_iff_integrable_sq_norm mode.aestronglyMeasurable).mp mode
  have hmode (x : E 3) (hx : x ∈ D) : ‖d.toroidalField t x‖^2 = (c.amplitude j t)^2*‖unitCavityField x‖^2 := by
    have hh : x ∈ revolvedDomain (c.crossSection j) := hrev ▸ hx
    have hout := physical_meridian_vacuum d x (meridional_point_in_vacuum d geo (P.domains.vacuum j hh))
    have hy : meridian5 (liftPhysical x) ∈ c.crossSection j := (physical_meridian_lift_coordinates x).1.symm ▸ hh
    have hq := (vac t ht (liftPhysical x) hout).1 j hy
    rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,hq,slice_radius,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,rotationGenerator_norm_sq,unitCavityField_norm_sq]
    field_simp [hA.2.2 x hx]
  have hi : IntegrableOn (fun x => ‖d.toroidalField t x‖^2) D :=
    (mI.const_mul ((c.amplitude j t)^2)).congr (ae_restrict_of_forall_mem hD.measurableSet (fun x hx => (hmode x hx).symm))
  have eq : (∫ x in D, ‖d.toroidalField t x‖^2) = (c.amplitude j t)^2*cavityCapacity D := by
    rw [setIntegral_congr_fun hD.measurableSet hmode,integral_const_mul,cavityCapacity]
  refine ⟨hcap,eq,?_⟩
  rw [←eq]
  exact (integral_mono hi hB.integrableOn (fun x => (le_add_of_nonneg_left (sq_nonneg (‖d.poloidalField t x‖))).trans_eq
    (d.magneticField_norm_sq t x).symm)).trans (setIntegral_le_integral hB (ae_of_all _ fun x => sq_nonneg _))

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.amplitude_energy {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    {t : ℝ} (ht : 0 ≤ t) (hB : d.HasFiniteMagneticEnergy t) (j : Fin c.count) :
    let D := (P.component j).val
    0 < cavityCapacity D ∧
      (∫ x in D, ‖d.toroidalField t x‖^2) = (c.amplitude j t)^2*cavityCapacity D ∧
      (c.amplitude j t)^2*cavityCapacity D ≤ d.magneticEnergy t :=
  P.sections.amplitude_energy (d := d) vac ht hB j

/-- Exponential decay of whole-space magnetic energy gives uniform decay of
all cavity amplitudes, with half the energy exponent. The finite sum also
covers conductors with no active cavity. -/
theorem PhysicalCavitySections.amplitude_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (energy : EnergyConclusion d) :
    ∃ K σ : ℝ, 0 ≤ K ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ), ∀ j : Fin c.count, |c.amplitude j t| ≤ K*Real.exp (-σ*t) := by
  obtain ⟨C,γ,hC,hγ,hdec⟩ := energy
  let k := fun j => Real.sqrt (C/cavityCapacity (P.component j).val)
  refine ⟨∑ j, k j,γ/2,Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _),half_pos hγ,?_⟩
  intro t ht j
  obtain ⟨hc,_,hbound⟩ := P.amplitude_energy vac ht (hdec t ht).1 j
  have hh := (le_div_iff₀ hc).mpr (hbound.trans (hdec t ht).2)
  have he : Real.exp (-(γ/2)*t)^2 = Real.exp (-γ*t) := by rw [sq,←Real.exp_add]; congr 1; ring
  have h : |c.amplitude j t| ≤ k j*Real.exp (-(γ/2)*t) := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp
    rw [sq_abs,mul_pow,he,show (k j)^2 = C/cavityCapacity (P.component j).val from Real.sq_sqrt (div_nonneg hC hc.le)]
    exact hh.trans_eq (by ring)
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := k) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j))
    (Real.exp_pos _).le)

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.amplitude_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (energy : EnergyConclusion d) :
    ∃ K σ : ℝ, 0 ≤ K ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ), ∀ j : Fin c.count, |c.amplitude j t| ≤ K*Real.exp (-σ*t) :=
  P.sections.amplitude_decay (d := d) vac energy

/-- Decay of the cavity amplitudes controls the lifted toroidal scalar on
the closed vacuum, hence on every wall along which it enters the conductor. -/
theorem PhysicalCavitySections.toroidal_vacuum_bound {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (energy : EnergyConclusion d) :
    UniformExpBoundFrom d.q (closure (closure d.conductor5)ᶜ) 0 := by
  classical
  obtain ⟨K,σ,hK,hσ,amp⟩ := P.amplitude_decay vac energy
  choose δ hδ hd using P.domains.gap
  let S := ∑ j, ((δ j)^2)⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  refine ⟨S*K,σ,mul_nonneg hS hK,hσ,?_⟩
  intro t ht x hx
  have bound (y : E 5) (hy : y ∈ (closure d.conductor5)ᶜ) : |d.q t y| ≤ (S*K)*Real.exp (-σ*t) := by
    obtain ⟨H,h₀⟩ := vac t ht y hy
    by_cases h : ∃ j, meridian5 y ∈ c.crossSection j
    · obtain ⟨j,hj⟩ := h
      have hρ : δ j ≤ rho5 y := hd j _ (subset_closure hj)
      have hn : 0 ≤ rhoSquared5 y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have he : (δ j)^2 ≤ rhoSquared5 y := (pow_le_pow_left₀ (hδ j).le hρ 2).trans_eq (Real.sq_sqrt hn)
      have upper : (rhoSquared5 y)⁻¹ ≤ S := (inv_anti₀ (sq_pos_of_pos (hδ j)) he).trans
        (Finset.single_le_sum (f := fun i => ((δ i)^2)⁻¹) (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) (Finset.mem_univ j))
      rw [H j hj,abs_div,abs_of_nonneg hn,div_eq_mul_inv]
      exact (mul_le_mul (amp t ht j) upper (inv_nonneg.mpr hn) (mul_nonneg hK (Real.exp_pos _).le)).trans_eq (by ring)
    · rw [h₀ (not_exists.mp h),abs_zero]; positivity
  exact le_on_closure bound ((htr t ht).2.abs.continuousOn) continuousOn_const hx

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.toroidal_vacuum_bound {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (energy : EnergyConclusion d) :
    UniformExpBoundFrom d.q (closure (closure d.conductor5)ᶜ) 0 :=
  P.sections.toroidal_vacuum_bound (d := d) vac htr energy

end Cowling
