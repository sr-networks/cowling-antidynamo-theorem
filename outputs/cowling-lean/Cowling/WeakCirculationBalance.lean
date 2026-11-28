module

public import Cowling.WeakUnsignedCirculation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The unsigned circulation can only increase by rotational forcing from
the meridional field. Both endpoint masses include every physical cavity. -/
theorem solution_unsigned_circulation_increment {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J →
      Axisymmetric (B 0) → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → CurlGraph G (B s) (J s) → CurlGraph G (B t) (J t) →
        unsignedCirculation (B t)-unsignedCirculation (B s) ≤ C*(∫ r in Ioc s t, ‖meridionalProjection (B r)‖) := by
  let W := unitCirculationWeight G
  have hW : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x := ae_of_all _ (fun _ => zero_le_one)
  obtain ⟨C,hC,hrot⟩ := unit_weight_remainder_bound geo
  obtain ⟨k,hk,hpow⟩ := solution_spatial_toroidal_remainder geo W hW ha hL (η₁ := M)
  refine ⟨C*L,mul_nonneg hC hL,?_⟩
  intro c hc B J sol hs₀ s t hs hst hgs hgt
  rcases eq_or_lt_of_le hst with rfl|hlt
  · simp
  have hsym r (hr : 0 ≤ r) := solution_preserves_initial_symmetry geo ha hM hL hc sol hs₀ hr
  have hasym : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r) :=
    (ae_restrict_mem measurableSet_Ici).mono (fun r hr => hsym r hr)
  let ε := fun (n : ℕ) => 1/((n:ℝ)+1)
  have he n : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Z := fun n r => toroidalDriftDefect W (ε n) (B r)
  have hdef := solution_conductor_drift_defect geo W (ae_of_all _ (fun _ => zero_le_one)) ha hM hL hc sol hs₀ (hs.trans_lt hlt) he hz
  have hiZ (n) : IntegrableOn (Z n) (Icc 0 t) := hdef.1 n
  have hZ : Tendsto (fun n => ∫ r in Icc 0 t, Z n r) atTop (𝓝 0) := hdef.2
  let f := fun r => ‖meridionalProjection (B r)‖
  have hI : Ioc s t ⊆ Icc 0 t := fun _ hr => ⟨hs.trans hr.1.le,hr.2⟩
  have hi : IntegrableOn f (Ioc s t) :=
    (((meridionalProjection.continuous.comp_continuousOn (sol.continuous.mono (fun _ h => h.1))).norm).integrableOn_compact
      (K := Icc (0:ℝ) t) isCompact_Icc).mono_set hI
  have hμ := Measure.restrict_mono (show Ioc s t ⊆ Ici (0:ℝ) from fun _ h => hs.trans h.1.le) (le_refl volume)
  have hpos (n r) : 0 ≤ Z n r := integral_nonneg (fun _ => by dsimp [W,unitCirculationWeight,massCurvature]; positivity)
  have hle n : weightedMass angularMeasure (ε n) W.value (physicalCirculation (B t))-
      weightedMass angularMeasure (ε n) W.value (physicalCirculation (B s)) ≤
      C*L*(∫ r in Ioc s t, f r)+k*(∫ r in Icc 0 t, Z n r) := by
    obtain ⟨hP,hinc⟩ := solution_toroidal_mass_identity geo W (he n) hW ha hM hL hc sol hasym hs hlt.le
    rw [hinc]
    have hle := ae_mono hμ (hpow c hc B J sol _ (he n))
    have hpow' : ∀ᵐ r ∂volume.restrict (Ioc s t), emfPair G c B J (weightedToroidalCurrent W (he n) (B r) (J r)) r
        ≤ C*L*f r + k*Z n r := by
      filter_upwards [hle,ae_mono hμ (hrot ha hM hL hc sol hs₀)] with r hp hr
      have h₁ := toroidalJoule_nonneg W (he n) hW (B r) (J r)
      exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ a/2) h₁)).trans
        (hp.2.trans (add_le_add (hr _ (he n)) le_rfl))
    have hZsmall := (hiZ n).mono_set hI
    have hsub := setIntegral_mono_set (hiZ n) (ae_of_all _ (hpos n)) (ae_of_all _ hI)
    have hb := integral_mono_ae hP ((hi.const_mul (C*L)).add (hZsmall.const_mul k)) hpow'
    simp only [Pi.add_apply] at hb
    rw [integral_add (hi.const_mul ..) (hZsmall.const_mul ..),integral_const_mul,integral_const_mul] at hb
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub hk))
  have htlim := unit_weight_mass_limit geo hgt (hsym t (hs.trans hlt.le)) he hz
  have hslim := unit_weight_mass_limit geo hgs (hsym s hs) he hz
  have hright := tendsto_const_nhds (x := C*L*(∫ r in Ioc s t, f r)) |>.add (hZ.const_mul k)
  simpa only [mul_zero,add_zero] using le_of_tendsto_of_tendsto' (htlim.sub hslim) hright hle

end Cowling.Weak
