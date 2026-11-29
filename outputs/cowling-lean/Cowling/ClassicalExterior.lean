module

public import Cowling.ClassicalTime
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling
open Weak

/-- The sum of the absolute Cartesian components bounds the physical field norm. -/
theorem physical_norm_le_components (b : E 3) : ‖b‖ ≤ |b 0|+|b 1|+|b 2| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  nlinarith only [sq_abs (b 0),sq_abs (b 1),sq_abs (b 2),
    mul_nonneg (abs_nonneg (b 0)) (abs_nonneg (b 1)),mul_nonneg (abs_nonneg (b 0)) (abs_nonneg (b 2)),
    mul_nonneg (abs_nonneg (b 1)) (abs_nonneg (b 2))]

/-- The reconstructed poloidal field is bounded by the value of its potential and
the first spatial derivatives weighted by the physical radius. -/
theorem poloidal_reconstruction_bound (u : E 5 → ℝ) (x : E 3) :
    ‖PhysicalData.poloidalFrom u x‖ ≤ 2*|u (liftPhysical x)|+4*‖x‖*‖gradient u (liftPhysical x)‖ := by
  let y := liftPhysical x
  have h (i : Fin 3) (j : Fin 5) : |x i*spatialPartial j u y| ≤ ‖x‖*‖gradient u y‖ := by
    rw [abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le (gradient u y) j) (abs_nonneg _) (norm_nonneg _)
  have hb := physical_norm_le_components (PhysicalData.poloidalFrom u x)
  change ‖PhysicalData.poloidalFrom u x‖ ≤ |-(x 0)*spatialPartial 4 u y|+
    |-(x 1)*spatialPartial 4 u y|+|2*u y+x 0*spatialPartial 0 u y+x 1*spatialPartial 1 u y| at hb
  simp only [neg_mul,abs_neg] at hb
  have hA := abs_add_le (2*u y) (x 0*spatialPartial 0 u y)
  have hB := abs_add_le (2*u y+x 0*spatialPartial 0 u y) (x 1*spatialPartial 1 u y)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hA
  change _ ≤ 2*|u y|+4*‖x‖*‖gradient u y‖
  linarith only [hb,hA,hB,h 0 4,h 1 4,h 0 0,h 1 1]

/-- In three physical dimensions an inverse power is square-integrable when
its squared decay exponent exceeds three. -/
theorem exterior_power_memLp (k : ℕ) (hk : 3 < 2*k) : MemLp (fun x : E 3 => ((1+‖x‖)^k)⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi := integrable_one_add_norm (E := E 3) (μ := volume) (r := (2*k : ℕ))
    (by simpa only [finrank_euclideanSpace_fin,Nat.cast_lt] using hk)
  apply hi.congr
  filter_upwards with x
  rw [Real.rpow_neg (by positivity)]
  norm_cast
  rw [inv_pow,←pow_mul,Nat.mul_comm]

/-- The inverse cubic exterior profile is square-integrable in physical space. -/
theorem exterior_profile_memLp : MemLp (fun x : E 3 => ((1+‖x‖)^3)⁻¹) 2 volume :=
  exterior_power_memLp 3 (by decide)

/-- Uniform compact-time bounds in a ball and the far-field bounds for a lifted
poloidal potential produce one square-integrable spatial envelope for its field.
The ball can contain the conductor and all toroidal cavities. -/
theorem exterior_poloidal_envelope {S : Set ℝ} {f : ℝ → E 3 → E 3} {u : ℝ → E 5 → ℝ}
    {C K R : ℝ} (hK : 0 ≤ K)
    (hnear : ∀ t ∈ S, ∀ x : E 3, ‖x‖ ≤ R → ‖f t x‖ ≤ C)
    (hfar : ∀ t ∈ S, ∀ x : E 3, R < ‖x‖ →
      f t x = PhysicalData.poloidalFrom (u t) x ∧
      |u t (liftPhysical x)| ≤ K / (1+‖x‖)^3 ∧
      ‖gradient (u t) (liftPhysical x)‖ ≤ K / (1+‖x‖)^4) :
    ∃ U : E 3 → ℝ, MemLp U 2 volume ∧ ∀ t ∈ S, ∀ x, ‖f t x‖ ≤ U x := by
  classical
  let A := Metric.closedBall (0 : E 3) R
  let V := A.indicator (fun _ => C)
  let W := fun x : E 3 => (6*K)*((1+‖x‖)^3)⁻¹
  have hV : MemLp V 2 volume := memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet C
    (.inr measure_closedBall_lt_top.ne)
  refine ⟨V+W,hV.add (exterior_profile_memLp.const_mul _),?_⟩
  intro t ht x
  have hpos : 0 < 1+‖x‖ := by positivity
  by_cases hx : ‖x‖ ≤ R
  · have hin : x ∈ A := by simpa [A,Metric.mem_closedBall,dist_zero_right] using hx
    simp only [Pi.add_apply,V,indicator_of_mem hin,W]
    linarith only [hnear t ht x hx,mul_nonneg (by positivity : 0 ≤ 6*K) (inv_nonneg.mpr (by positivity : 0 ≤ (1+‖x‖)^3))]
  · have hout : x ∉ A := by simpa [A,Metric.mem_closedBall,dist_zero_right] using hx
    obtain ⟨hf,h₀,h₁⟩ := hfar t ht x (lt_of_not_ge hx)
    simp only [Pi.add_apply,V,indicator_of_notMem hout,zero_add,W,hf]
    have hv := poloidal_reconstruction_bound (u t) x
    have hgrad := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*‖x‖)
    have halg : 2*(K/(1+‖x‖)^3)+4*‖x‖*(K/(1+‖x‖)^4) ≤ 6*K*((1+‖x‖)^3)⁻¹ := by
      field_simp
      nlinarith only [hK]
    linarith only [hv,h₀,hgrad,halg]


/-- The magnetic trajectory is the whole-space energy representative of the
classically reconstructed field. -/
def PhysicalData.magneticTrajectory (d : PhysicalData) (t : ℝ) : Field :=
  realizedField (d.magneticField t)

/-- The current trajectory is the energy representative of the classical
conductor current extended by zero to every vacuum component. -/
def PhysicalData.currentTrajectory (d : PhysicalData) (t : ℝ) : Field :=
  realizedField (d.conductor.indicator (d.conductorCurrent t))

/-- A classical realization supplies a weak solution and identifies both
physical representatives at each nonnegative time. -/
structure ClassicalFaradayRealization (d : PhysicalData) : Prop where
  solution : Solution d.conductor d.weakCoefficients d.magneticTrajectory d.currentTrajectory
  symmetric : Axisymmetric (d.magneticTrajectory 0)
  magnetic : ∀ t ≥ (0:ℝ), d.magneticTrajectory t =ᵐ[volume] d.magneticField t
  current : ∀ t ≥ (0:ℝ), d.currentTrajectory t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t)

/-- The global weak evolution bounds the energy of the physical field. -/
theorem ClassicalFaradayRealization.energy {d : PhysicalData} (h : ClassicalFaradayRealization d)
    (geo : Geometry d.conductor) {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L) : EnergyConclusion d :=
  classical_energy_of_representative_solution d geo ha hM hL hc h.solution h.symmetric h.magnetic

section

variable (d : PhysicalData) (geo : Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hc : Admissible d.conductor d.weakCoefficients a M L) (hs : d.AxisymmetricData)
    (htr : d.TransmissionRegularity) (hagree : d.InteriorExtensionsAgree)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hm : ∀ t ≥ (0:ℝ), MatchedC1 d.conductor (d.magneticField t)) (h₀ : d.HasFiniteMagneticEnergy 0)
    {db : ℝ → E 3 → E 3} {wt : ℝ → E 5 → ℝ}
    (htime : ∀ T > (0:ℝ), ∀ᵐ x ∂volume, ContinuousOn (fun t => d.magneticField t x) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => d.magneticField s x) (db t x) t)
    (hext : ∀ T > (0:ℝ), ∃ C K R : ℝ, 0 ≤ K ∧
      (∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R → ‖db t x‖ ≤ C) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ → db t x = PhysicalData.poloidalFrom (wt t) x ∧
        |wt t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (wt t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2)
      (Icc 0 T ×ˢ closure d.conductor)) {P : ℝ → Field}
    (hfaraday : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), HasGlobalCurl (P t) (realizedField (db t)))
    (hohm : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict d.conductor,
      P t x = cross3 (d.physicalVelocity t x) (d.magneticField t x)-d.eta t (liftPhysical x) • d.conductorCurrent t x)

include geo ha hM hL hc hs htr hagree hdiv hv hm h₀ htime hext hj hfaraday hohm

/-- Finite initial energy, time regularity on compact slabs and exterior
potential estimates give the classical magnetic and current trajectories of the
global weak Faraday problem. -/
theorem classical_realization_from_profiles : ClassicalFaradayRealization d := by
  have hmeas t (ht : 0 ≤ t) := ((hm t ht).locallyLipschitz geo.isOpen).continuous.aestronglyMeasurable (μ := volume)
  have hinit := (memLp_two_iff_integrable_sq_norm (hmeas 0 le_rfl)).mpr h₀
  have hslabs T (hT : 0 < T) : ∃ U : E 3 → ℝ, MemLp U 2 volume ∧
      ∀ᵐ x ∂volume, ContinuousOn (fun t => d.magneticField t x) (Icc 0 T) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => d.magneticField s x) (db t x) t ∧ ‖db t x‖ ≤ U x := by
    obtain ⟨C,K,R,hK,hnear,hfar⟩ := hext T hT
    obtain ⟨U,hU,hu⟩ := exterior_poloidal_envelope hK hnear hfar
    exact ⟨U,hU,(htime T hT).mono (fun x h => ⟨h.1,fun t ht => ⟨h.2 t ht,hu t ht x⟩⟩)⟩
  obtain ⟨hb,hB,hd⟩ := classical_magnetic_trajectory hinit hmeas hslabs
  let J := fun t => realizedField (d.conductor.indicator (d.conductorCurrent t))
  have hcur t (ht : 0 ≤ t) : J t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t) :=
    (classical_current_slab geo (hj (t+1) (by linarith))).1 t ⟨ht,by linarith⟩
  have hsol : Solution d.conductor d.weakCoefficients d.magneticTrajectory d.currentTrajectory ∧
      Axisymmetric (d.magneticTrajectory 0) := by
    apply classical_solution_of_differential_maxwell d geo ha hM hL hc hs htr hagree hdiv hv hb
      (ae_restrict_of_forall_mem measurableSet_Ici hcur) (ae_restrict_of_forall_mem measurableSet_Ici hm)
      hB (fun T hT => (classical_current_slab geo (hj T hT)).2) hd hfaraday
    filter_upwards [hohm,ae_restrict_mem measurableSet_Ici] with t h ht
    filter_upwards [h,ae_restrict_of_ae (s := d.conductor) (hb t ht),
      ae_restrict_of_ae (s := d.conductor) (hcur t ht),ae_restrict_mem geo.isOpen.measurableSet] with x hh h₁ h₂ hx
    simpa only [h₁,h₂,indicator_of_mem hx] using hh
  exact ⟨hsol.1,hsol.2,hb,hcur⟩

/-- Classical Maxwell–Faraday profiles with the stated compact-slab and
far-field bounds have exponentially decaying whole-space energy. -/
theorem classical_energy_from_profiles : EnergyConclusion d :=
  (classical_realization_from_profiles d geo ha hM hL hc hs htr hagree hdiv hv hm h₀ htime hext hj
    hfaraday hohm).energy geo ha hM hL hc

end

end Cowling
