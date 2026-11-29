module

public import Cowling.ClassicalDifferentialMoser

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These three exterior harmonic functions have, respectively, diffusivity,
diffusivity times the poloidal current scalar, and the diffusivity-weighted
regularized test as boundary data on the entire conductor wall. -/
structure PhysicalData.CurrentDirichletProfiles (d : PhysicalData) (t : ℝ) : Prop where
  diffusivity : Nonempty (ClassicalDirichletProfile d.conductor5 (d.eta t))
  current : Nonempty (ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x))
  power : ∀ ε > (0:ℝ), ∀ p ≥ (2:ℝ), Nonempty (ClassicalDirichletProfile d.conductor5
    (fun x => d.eta t x*moserPower ε p (laplacian (d.wInterior t) x)))

/-- The joint first derivatives of the current follow from the single time
differentiation and the conductor spatial derivatives on a positive-time slab. -/
theorem PhysicalData.InteriorCurrentSlice.laplacian_c1 {d : PhysicalData} {s : ℝ} (h : d.InteriorCurrentSlice s)
    {x : E 5} (hx : x ∈ closure d.conductor5) :
    ContDiffAt ℝ 1 (fun p : ℝ × E 5 => laplacian (d.wInterior p.1) p.2) (s,x) := by
  obtain ⟨a,b,ha,hb,j⟩ := h.joint
  exact (j s ⟨ha.le,hb.le⟩ x hx).laplacian_c1

/-- The current has joint first derivatives on positive-time slabs wherever
the conductor-side potential has the local third derivatives in the hypothesis. -/
theorem PhysicalData.current_joint_regular (d : PhysicalData) {s : ℝ} (hr : d.CurrentSliceRegularity s)
    {x : E 5} (hx : x ∈ closure d.conductor5) :
    ContDiffAt ℝ 1 (fun q : ℝ × E 5 => laplacian (d.wInterior q.1) q.2) (s,x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hr.joint
  exact (h s ⟨ha.le,hb.le⟩ x hx).laplacian_c1

/-- The positive-time differential estimate yields all the exponent gains
on each unit interval. Vacuum regularity enters only through that estimate. -/
theorem PhysicalData.current_moser_from_caccioppoli (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ M : ℝ} (hη : 0 < η₀) (hM : 0 < M) (reg : ∀ s > (0:ℝ), d.InteriorCurrentSlice s)
    (estimate : ∀ {t ε p : ℝ}, 0 < t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let E₀ (s : ℝ) := ∫ x in d.conductor5, Φ (z s x)
      deriv E₀ t+(η₀/2)*(∫ x in d.conductor5, ‖gradient U x‖^2) ≤ M*p^4*E₀ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > (1:ℝ), ∀ ε > (0:ℝ), MoserStepOn d.conductor5 t C
      (fun q => moserMagnitude ε (laplacian (d.wInterior q.1) q.2)) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨C,hC,step⟩ := moser_steps_of_differential_power ho hb geo.liftedBoundary (half_pos hη) hM.le
  refine ⟨C,hC,?_⟩
  intro t ht ε hε
  let Z (q : ℝ × E 5) := laplacian (d.wInterior q.1) q.2
  let R (q : ℝ × E 5) := moserMagnitude ε (Z q)
  have hz (q) (hq : q ∈ Icc (t-1) t ×ˢ closure d.conductor5) : ContDiffAt ℝ 1 Z q :=
    (reg q.1 (lt_of_lt_of_le (sub_pos.mpr ht) hq.1.1)).laplacian_c1 hq.2
  have hp (q) : 0 < (Z q)^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have smooth (q) (hq : q ∈ Icc (t-1) t ×ˢ closure d.conductor5) : ContDiffAt ℝ 1 R q := by
    change ContDiffAt ℝ 1 (fun q => Real.sqrt ((Z q)^2+ε^2)) q
    exact (((hz _ hq).pow 2).add contDiffAt_const).sqrt (hp q).ne'
  apply step t R (fun q => Real.sqrt_pos.mpr (hp q)) smooth
  intro p hpp s hs
  have hsp : 0 < s := (sub_pos.mpr ht).trans hs.1
  obtain ⟨a,b,ha,hb',joint⟩ := (reg s hsp).joint
  have dt := (poloidal_power_integral_time_derivative ho hb ha hb' joint
    ((moser_power_smooth hε p).of_le (by simp) : ContDiff ℝ 1 _)).2.differentiableAt
  have balance := estimate hsp hε hpp
  have eq (v : ℝ) (x : E 5) (m : ℝ) : (R (v,x))^m = moserPower ε m (Z (v,x)) := by
    dsimp only [R,moserMagnitude,moserPower]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (hp _).le]
    congr 1
    ring
  change DifferentiableAt ℝ (fun v => ∫ x in d.conductor5, (R (v,x))^p) s ∧
    deriv (fun v => ∫ x in d.conductor5, (R (v,x))^p) s+(η₀/2)*(∫ x in d.conductor5,
      ‖gradient (fun y => (R (s,y))^(p/2)) x‖^2) ≤ M*p^4*(∫ x in d.conductor5, (R (s,x))^p)
  simp only [eq]
  exact ⟨dt,balance⟩

/-- The actual poloidal equation and its flux on every wall give all the
finite-exponent inequalities on every positive-time unit slab, under the stated
classical regularity. The variational vacuum flux controls each wall test. -/
theorem PhysicalData.poloidal_current_moser_steps_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > (1:ℝ), ∀ ε > (0:ℝ), MoserStepOn d.conductor5 t C
      (fun q => moserMagnitude ε (laplacian (d.wInterior q.1) q.2)) := by
  obtain ⟨M,hM,estimate⟩ := d.poloidal_current_caccioppoli_from_equations geo A hc hm htr hi he hv
  exact d.current_moser_from_caccioppoli geo hc.eta0_pos hM (fun t h => (hr t h).interiorSlice)
    (fun ht hε hp => estimate (hr _ ht) hε hp)

set_option linter.unusedVariables false in
/-- The earlier formulation also allows callers to supply classical harmonic wall profiles. -/
theorem PhysicalData.poloidal_current_moser_steps_of_slice_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s) (hprof : ∀ s > (0:ℝ), d.CurrentDirichletProfiles s) :
    type_of% (@PhysicalData.poloidal_current_moser_steps_from_equations d geo A η₀ η₁ k hc hm htr hi he hv hr) :=
  @PhysicalData.poloidal_current_moser_steps_from_equations d geo A η₀ η₁ k hc hm htr hi he hv hr

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_current_moser_steps (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_current_moser_steps_of_slice_profiles d geo A) :=
  @PhysicalData.poloidal_current_moser_steps_of_slice_profiles d geo A

end Cowling
