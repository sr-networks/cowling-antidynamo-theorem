module

public import Cowling.WeakToroidalTraces
public import Cowling.WeakTime

@[expose] public section

/-! The physical flux is the time derivative of each toroidal storage observable.
Its absolute value satisfies an interval estimate with all selected cavity moments. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cowling.Weak

/-- An integrated weak scalar equation gives an absolutely continuous observation
and its actual almost-everywhere time derivative. -/
theorem faraday_observation_ac {v f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hi : IntegrableOn f (Ioc s t))
    (h : ∀ r ∈ Icc s t, v r-v s = ∫ u in Ioc s r, f u) :
    AbsolutelyContinuousOnInterval v s t ∧ ∀ᵐ r ∂volume.restrict (Ioc s t), HasDerivAt v (f r) r := by
  have hint : IntervalIntegrable f volume s t := intervalIntegrable_iff.mpr (uIoc_of_le hst ▸ hi)
  let w := fun r => v s+∫ u in s..r, f u
  have he (r) (hr : r ∈ Icc s t) : w r = v r := by
    dsimp [w]; rw [intervalIntegral.integral_of_le hr.1,←h r hr]; ring
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => v s) s t :=
    (LipschitzWith.const (v s)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hw : AbsolutelyContinuousOnInterval w s t := hconst.add
    (hint.absolutelyContinuousOnInterval_intervalIntegral hs)
  refine ⟨hw.congr (fun r hr => he r (uIcc_of_le hst ▸ hr)),?_⟩
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hint.ae_hasDerivAt_integral] with r hr hd
  have hv := (hd (uIcc_of_le hst ▸ Ioo_subset_Icc_self hr) s hs).const_add (v s)
  apply hv.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy using (he y (Ioo_subset_Icc_self hy)).symm

theorem massDensity_lipschitz {ε : ℝ} (he : 0 < ε) : LipschitzWith 1 (massDensity ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun r => ((massDensity_hasDerivAt he r).1).differentiableAt)
  intro r
  change ‖deriv (massDensity ε) r‖ ≤ (1:ℝ)
  rw [((massDensity_hasDerivAt he r).1).deriv,Real.norm_eq_abs]
  exact (massSlope_bounds he r).1

/-- For every weak solution the regularized absolute value of one joint
conductor and cavity measurement obeys an exact time-integrated chain rule. -/
theorem solution_toroidal_observation_chain {n : ℕ} {G : Set (E 3)} (geo : Geometry G)
    {D : Fin n → Set (E 3)} {k : Fin n → ℝ} {φ : Test ℝ} (tr : ToroidalTraces G D k φ)
    (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {s t ε : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (he : 0 < ε) :
    let m := fun r => toroidalStorage G D k (B r) φ
    let f := fun r => ∫ x in G, toroidalBulk c r x (B r x) (J r x) φ
    AbsolutelyContinuousOnInterval m s t ∧
      massDensity ε (m t)-massDensity ε (m s) = ∫ r in Ioc s t, massSlope ε (m r)*f r := by
  let m := fun r => toroidalStorage G D k (B r) φ
  let f := fun r => ∫ x in G, toroidalBulk c r x (B r x) (J r x) φ
  obtain ⟨hm,hd⟩ := faraday_observation_ac (v := m) (f := f) hst
    (solution_toroidal_balance geo tr hrot sol hs hst).1
    (fun r hr => (solution_toroidal_balance geo tr hrot sol hs hr.1).2)
  have hM := (massDensity_lipschitz he).comp_absolutelyContinuousOnInterval hm
  refine ⟨hm,?_⟩
  change (massDensity ε ∘ m) t-(massDensity ε ∘ m) s = _
  rw [←hM.integral_deriv_eq_sub,intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [hd] with r hr
  exact (((massDensity_hasDerivAt he _).1.comp r hr).deriv)

/-- The unsigned change of a joint toroidal observation is bounded by the
integrated absolute physical flux. The signed conductor and individual cavity
values are combined before taking the absolute value. -/
theorem solution_toroidal_observation_estimate {n : ℕ} {G : Set (E 3)} (geo : Geometry G)
    {D : Fin n → Set (E 3)} {k : Fin n → ℝ} {φ : Test ℝ} (tr : ToroidalTraces G D k φ)
    (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    |abs (toroidalStorage G D k (B t) φ)-abs (toroidalStorage G D k (B s) φ)| ≤
      ∫ r in Ioc s t, |∫ x in G, toroidalBulk c r x (B r x) (J r x) φ| := by
  have h := solution_toroidal_balance geo tr hrot sol hs hst
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [h.2]
  exact abs_integral_le_integral_abs

end Cowling.Weak
