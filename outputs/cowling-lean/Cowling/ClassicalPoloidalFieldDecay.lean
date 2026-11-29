module

public import Cowling.ClassicalNewtonUniform

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Radius-weighted lifted gradient bounds control the reconstructed
three-dimensional poloidal field with one constant at every physical point. -/
theorem poloidal_reconstruction_weighted_bound {u : E 5 → ℝ} {x : E 3} {m : ℝ} (hm : 0 ≤ m)
    (hv : |u (liftPhysical x)| ≤ m) (hd : ∀ i : Fin 5,
      (1+‖liftPhysical x‖)*|spatialPartial i u (liftPhysical x)| ≤ m) :
    ‖PhysicalData.poloidalFrom u x‖ ≤ 6*m := by
  let y := liftPhysical x
  let B := PhysicalData.poloidalFrom u x
  have coord₀ : |x 0| ≤ 1+‖y‖ := (show |x 0| ≤ ‖y‖ from PiLp.norm_apply_le y (0:Fin 5)).trans (le_add_of_nonneg_left zero_le_one)
  have coord₁ : |x 1| ≤ 1+‖y‖ := (show |x 1| ≤ ‖y‖ from PiLp.norm_apply_le y (1:Fin 5)).trans (le_add_of_nonneg_left zero_le_one)
  have coeff {k : ℝ} (hk : |k| ≤ 1+‖y‖) (i : Fin 5) : |k*spatialPartial i u y| ≤ m := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans (hd i)
  have b₀ : |B 0| ≤ m := by
    change |(-x 0)*spatialPartial 4 u y| ≤ m
    exact coeff (by rwa [abs_neg]) 4
  have b₁ : |B 1| ≤ m := by
    change |(-x 1)*spatialPartial 4 u y| ≤ m
    exact coeff (by rwa [abs_neg]) 4
  have b₂ : |B 2| ≤ 4*m := by
    change |2*u y+x 0*spatialPartial 0 u y+x 1*spatialPartial 1 u y| ≤ 4*m
    have h₀ : |2*u y| ≤ 2*m := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; exact mul_le_mul_of_nonneg_left hv (by norm_num)
    exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₀ (coeff coord₀ 0))) (coeff coord₁ 1))).trans_eq (by ring)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hm)).mp
  change ‖B‖^2 ≤ (6*m)^2
  rw [norm3_sq]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) b₀ 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) b₁ 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) b₂ 2
  simp only [sq_abs] at h₀ h₁ h₂
  nlinarith only [h₀,h₁,h₂,sq_nonneg m]

/-- Pointwise control of the conductor Laplacian bounds the global potential
and radius-weighted first derivatives by the Newton representation. -/
theorem PhysicalData.weighted_poloidal_derivatives_from_spatial_slices (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hv : d.VacuumHarmonicity)
    (slices : ∀ t ≥ (2:ℝ), MatchedSpatialExtensions 2 d.conductor5 (d.w t) ∧
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0))
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ t ≥ (2:ℝ), ∀ x : E 5,
      |d.w t x| ≤ C*Real.exp (-σ*t) ∧
        ∀ i : Fin 5, (1+‖x‖)*|spatialPartial i (d.w t) x| ≤ C*Real.exp (-σ*t) := by
  obtain ⟨C,hC,estimate⟩ := d.poloidal_newton_uniform geo htr hm hv
  obtain ⟨K,σ,hK,hσ,decay⟩ := hz
  refine ⟨C*K,σ,mul_nonneg hC.le hK,hσ,?_⟩
  intro t ht x
  have hp : 0 < t := by linarith
  obtain ⟨wall,far⟩ := slices t ht
  have h := estimate hp.le (mul_nonneg hK (Real.exp_pos _).le) wall far
    (fun y hy => decay t ht y (subset_closure hy)) x
  simpa only [mul_assoc] using h

/-- The value and all radius-weighted derivatives of the transmission potential
inherit the exponential rate of its current scalar. -/
theorem PhysicalData.poloidal_weighted_derivatives_decay (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hi : d.InteriorClassicalRegularity)
    (hv : d.VacuumHarmonicity) (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ t ≥ (2:ℝ), ∀ x : E 5,
      |d.w t x| ≤ C*Real.exp (-σ*t) ∧
        ∀ i : Fin 5, (1+‖x‖)*|spatialPartial i (d.w t) x| ≤ C*Real.exp (-σ*t) := by
  apply d.weighted_poloidal_derivatives_from_spatial_slices geo htr hm hv _ hz
  intro t ht
  have hp : 0 < t := by linarith
  have H := hr t hp
  exact ⟨(d.poloidal_matched_spatial_slices geo hm htr hi hp H.wall H.vacuum).2,H.far⟩

/-- A uniform decay estimate for the poloidal current scalar implies the same
rate for the physical poloidal field on all of space, including each vacuum
cavity and the unbounded exterior. -/
theorem PhysicalData.poloidal_field_decay_of_current (d : PhysicalData) (geo : Geometry d.conductor)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hi : d.InteriorClassicalRegularity)
    (hv : d.VacuumHarmonicity) (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    UniformExpBoundFrom d.poloidalField univ 2 := by
  obtain ⟨C,σ,hC,hσ,H⟩ := d.poloidal_weighted_derivatives_decay geo htr hm hi hv hr hz
  refine ⟨6*C,σ,by positivity,hσ,?_⟩
  intro t ht x _
  have h := H t ht (liftPhysical x)
  exact (poloidal_reconstruction_weighted_bound (mul_nonneg hC (Real.exp_pos _).le) h.1 h.2).trans_eq (by ring)

/-- On the stated classical Faraday trajectory both the poloidal magnetic
field on all of space and its azimuthal current on the closed conductor decay
pointwise exponentially under the stated local regularity on both sides of the wall. -/
theorem PhysicalData.poloidal_field_and_curl_pointwise_decay_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) :
    UniformExpBoundFrom d.poloidalField univ 2 ∧
      UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) (closure d.conductor) 2 := by
  have h := d.poloidal_current_pointwise_decay_from_equations geo realization hs ha hM hL hweak hc hm htr hi he hv hr
  exact ⟨d.poloidal_field_decay_of_current geo htr hm hi hv hr h,d.poloidal_curl_decay_of_laplacian geo hs hr h⟩

set_option linter.unusedVariables false in
/-- The earlier formulation also allows callers to supply classical harmonic wall profiles. -/
theorem PhysicalData.poloidal_field_and_curl_pointwise_decay_of_slice_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (hprof : ∀ t > (0:ℝ), d.CurrentDirichletProfiles t) :
    type_of% (@PhysicalData.poloidal_field_and_curl_pointwise_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr) :=
  @PhysicalData.poloidal_field_and_curl_pointwise_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_field_and_curl_pointwise_decay (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_field_and_curl_pointwise_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak) :=
  @PhysicalData.poloidal_field_and_curl_pointwise_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak

end Cowling
