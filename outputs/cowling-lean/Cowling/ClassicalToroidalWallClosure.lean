module

public import Cowling.ClassicalToroidalWallFeedback

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- An improvement from every upper bound to a fixed constant plus half
that bound removes dependence on the initial upper bound. Adjoining zero
allows the indexed family to be empty. -/
theorem bounded_half_feedback {ι : Type*} {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (hb : ∃ B, ∀ i, f i ≤ B)
    (step : ∀ B ≥ (0:ℝ), (∀ i, f i ≤ B) → ∀ i, f i ≤ A+B/2) : ∀ i, f i ≤ 2*A := by
  let S := insert 0 (range f)
  obtain ⟨B,hB⟩ := hb
  have bdd : BddAbove S := ⟨max 0 B,by
    intro x hx
    rcases hx with h|⟨i,rfl⟩
    · exact h ▸ le_max_left ..
    · exact (hB i).trans (le_max_right ..)⟩
  have hz : (0:ℝ) ∈ S := mem_insert ..
  have hs := le_csSup bdd hz
  have leS (i) : f i ≤ sSup S := le_csSup bdd (mem_insert_of_mem _ (mem_range_self i))
  have absb : sSup S ≤ A+sSup S/2 := csSup_le ⟨0,hz⟩ (by
    intro x hx
    rcases hx with h|⟨i,rfl⟩
    · exact h ▸ add_nonneg hA (div_nonneg hs (by norm_num))
    · exact step _ hs leS i)
  exact fun i => (leS i).trans (by linarith only [absb])

/-- The physical cavity ODEs absorb the circulation derivatives in the
parabolic wall estimate. Only the four measured field and source bounds
on the window enter the resulting wall-gradient and node-rate bounds. -/
theorem PhysicalCavitySections.toroidal_window_wall_and_nodes {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d) (odeBound : d.CavityRateEstimate c g)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a U : ℝ}, 0 < a → 0 ≤ U → d.ToroidalWindowBounds c a U g →
      ∀ t ∈ Icc a (a+1), (∀ y ∈ frontier d.conductor5, ‖(t-a) • gradient (d.qInterior t) y‖ ≤ K*U) ∧
        ∀ j, |(t-a)*deriv (c.amplitude j) t| ≤ K*U := by
  obtain ⟨D,hD,ode⟩ := odeBound
  have hd : 0 < D := zero_lt_one.trans_le hD
  let ε := (2*D)⁻¹
  have he : 0 < ε := inv_pos.mpr (mul_pos (by norm_num) hd)
  have coeff : D*ε = 1/2 := by dsimp only [ε]; field_simp [hd.ne']
  obtain ⟨M,hM,grad⟩ := P.toroidal_wall_feedback g vac htr hm hc reg eq he
  let A := 1+D*(M+2)
  have hA : 0 < A := by dsimp only [A]; positivity
  let K := max (M+ε*(2*A)) (2*A+1)
  refine ⟨K,(by positivity : 0 < 2*A+1).trans_le (le_max_right ..),?_⟩
  intro a U ha hU data
  let I := Icc a (a+1)
  let node := fun j (t : ℝ) => (t-a)*c.amplitude j t
  let f := fun z : I × Fin c.count => |deriv (node z.2) z.1|
  have tn (t) (ht : t ∈ I) (j : Fin c.count) : ContDiffAt ℝ 1 (node j) t :=
    (contDiffAt_id.sub contDiffAt_const).mul (P.amplitude_time_c1 vac htr hm reg j (ha.trans_le ht.1))
  have cn (j : Fin c.count) : ContinuousOn (deriv (node j)) I :=
    fun t ht => ((tn t ht j).derivWithin (m := 0) (by decide)).continuousAt.continuousWithinAt
  choose C bound using fun j => isCompact_Icc.exists_bound_of_continuousOn (cn j)
  have hb : ∃ B, ∀ z, f z ≤ B := ⟨∑ j, |C j|,fun z => ((bound _ z.1 z.1.property).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ z.2))⟩
  have dn (t) (ht : t ∈ I) (j) : deriv (node j) t = c.amplitude j t+(t-a)*deriv (c.amplitude j) t := by
    have hd' := (P.amplitude_time_c1 vac htr hm reg j (ha.trans_le ht.1)).differentiableAt_one.hasDerivAt
    simpa only [node,Pi.mul_def,one_mul] using (((hasDerivAt_id' t).sub_const a).mul hd').deriv
  have scale {t} (ht : t ∈ I) {v : ℝ} (hv : |v| ≤ U) : |(t-a)*v| ≤ U := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul (by linarith only [ht.2] : t-a ≤ 1) hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have imp (X : ℝ) (hX : 0 ≤ X) (upper : ∀ z, f z ≤ X) := grad ha hU hX data
    (fun t ht j => upper (⟨t,Ioc_subset_Icc_self ht⟩,j))
  have actual (z) : f z ≤ 2*(A*U) := bounded_half_feedback (mul_nonneg hA.le hU) hb (fun X hX upper z => by
    obtain ⟨⟨t,ht⟩,j⟩ := z
    have bound := imp X hX upper t ht
    have rate := ode t (ha.trans_le ht.1) (t-a) U (M*U+ε*X) U hU (by positivity) hU
      (fun y hy => ⟨scale ht (data.scalar t ht y (frontier_subset_closure hy)),bound y hy⟩)
      (fun j => scale ht (data.shear t ht j)) j
    change |deriv (node j) t| ≤ _
    rw [dn t ht j]
    refine (abs_add_le ..).trans ((add_le_add (data.amplitude t ht j) rate).trans_eq ?_)
    dsimp only [A]; linear_combination X*coeff) z
  intro t ht
  have full := imp (2*(A*U)) (by positivity) actual t ht
  constructor
  · intro y hy
    exact (full y hy).trans ((show M*U+ε*(2*(A*U)) = (M+ε*(2*A))*U by ring).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hU))
  intro j
  have nd := actual (⟨t,ht⟩,j)
  change |deriv (node j) t| ≤ 2*(A*U) at nd
  rw [show (t-a)*deriv (c.amplitude j) t = deriv (node j) t-c.amplitude j t by rw [dn t ht j]; ring]
  exact (abs_sub ..).trans ((add_le_add nd (data.amplitude t ht j)).trans
    ((show 2*(A*U)+U = (2*A+1)*U by ring).le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hU)))

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_window_wall_and_nodes {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a U : ℝ}, 0 < a → 0 ≤ U → d.ToroidalWindowBounds c a U →
      ∀ t ∈ Icc a (a+1), (∀ y ∈ frontier d.conductor5, ‖(t-a) • gradient (d.qInterior t) y‖ ≤ K*U) ∧
        ∀ j, |(t-a)*deriv (c.amplitude j) t| ≤ K*U :=
  P.sections.toroidal_window_wall_and_nodes (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac (P.cavity_derivative_wall_bound law hc reg) htr hm hc reg eq

end Cowling
