module

public import Cowling.ClassicalNewtonTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Every scaled shell has compact support in the ball of its scale. -/
theorem newton_shell_compact (c : E 5) {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (fun y => newtonShellProfile ‖a⁻¹ • (y-c)‖) := by
  apply (isCompact_closedBall c a).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hn
  apply hy
  apply newton_shell_outside
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),←div_eq_inv_mul,one_le_div ha]
  exact le_of_not_ge (show ¬ ‖y-c‖ ≤ a from hn)

theorem newton_unit_shell_integrable : Integrable (fun y : E 5 => newtonShellProfile ‖y‖) := by
  have hc : Continuous (fun y : E 5 => newtonShellProfile ‖y‖) := newton_shell_continuous.comp continuous_norm
  apply hc.integrable_of_hasCompactSupport
  simpa only [inv_one,sub_zero,one_smul] using newton_shell_compact (0:E 5) zero_lt_one

/-- A change of variables transfers a scaled shell onto the fixed
unit shell without changing its mass. -/
theorem newton_shell_pair (w : E 5 → ℝ) (c : E 5) {a : ℝ} (ha : 0 < a) :
    (∫ y, w y*laplacian (newtonRegularization c a) y) = ∫ v, w (c+a • v)*newtonShellProfile ‖v‖ := by
  let g (y : E 5) := w (c+a • y)*newtonShellProfile ‖y‖
  have h (y : E 5) : w y*laplacian (newtonRegularization c a) y = (a^5)⁻¹*g (a⁻¹ • (y-c)) := by
    simp only [newton_regularization_laplacian c y ha,g,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,add_sub_cancel]
    ring
  calc
    _ = (a^5)⁻¹*∫ y, g (a⁻¹ • (y-c)) := by simp_rw [h]; rw [integral_const_mul]
    _ = (a^5)⁻¹*∫ y, g (a⁻¹ • y) := by
      congr 1
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) (fun y => g (a⁻¹ • y)) (-c)
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume g ha.le,finrank_euclideanSpace_fin,smul_eq_mul,←mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

/-- Pairing a continuous field against the Laplacian of the compact
difference test gives the difference of the two shell integrals. -/
theorem newton_difference_shell_integral {w : E 5 → ℝ} (hw : Continuous w)
    (c : E 5) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ v, w (c+a • v)*newtonShellProfile ‖v‖)-(∫ v, w (c+b • v)*newtonShellProfile ‖v‖) =
      ∫ y, w y*laplacian (newtonDifferenceTest c ha hb) y := by
  have hi (r : ℝ) (hr : 0 < r) : Integrable (fun y => w y*laplacian (newtonRegularization c r) y) := by
    have hmap : Continuous (fun y : E 5 => r⁻¹ • (y-c)) := (continuous_id.sub continuous_const).const_smul r⁻¹
    have hs : Continuous (fun y : E 5 => newtonShellProfile ‖r⁻¹ • (y-c)‖) := newton_shell_continuous.comp hmap.norm
    simp_rw [newton_regularization_laplacian c _ hr]
    exact (hw.mul (continuous_const.mul hs)).integrable_of_hasCompactSupport ((newton_shell_compact c hr).mul_left.mul_left)
  have h (y : E 5) : w y*laplacian (newtonDifferenceTest c ha hb) y =
      w y*laplacian (newtonRegularization c a) y-w y*laplacian (newtonRegularization c b) y := by
    change w y*laplacian (fun u => newtonRegularization c a u-newtonRegularization c b u) y = _
    rw [cartesian_laplacian_sub ((newton_regularization_smooth c a).contDiffAt.of_le (by simp))
      ((newton_regularization_smooth c b).contDiffAt.of_le (by simp)),mul_sub]
  simp_rw [h]
  rw [integral_sub (hi a ha) (hi b hb),newton_shell_pair w c ha,newton_shell_pair w c hb]

/-- Testing the physical source identity against two regularizations
pairs their difference with the conductor current alone. -/
theorem newton_difference_pair {G : Set (E 5)} {w z : E 5 → ℝ} (hw : Continuous w)
    (he : ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
      (∫ y, w y*laplacian p y) = ∫ y in G, z y*p y) (c : E 5) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ v, w (c+a • v)*newtonShellProfile ‖v‖)-(∫ v, w (c+b • v)*newtonShellProfile ‖v‖) =
      ∫ y in G, z y*(newtonRegularization c a y-newtonRegularization c b y) :=
  (newton_difference_shell_integral hw c ha hb).trans (he (newtonDifferenceTest c ha hb))

/-- Outside a bounded conductor, escape to infinity has the same meaning
as escape to infinity in the full Euclidean space. -/
theorem bounded_conductor_vacuum_infinity {n : ℕ} {G : Set (E n)} (hb : Bornology.IsBounded G) :
    vacuumInfinity (closure G)ᶜ = comap (fun y : E n => ‖y‖) atTop := by
  obtain ⟨R,_,hR⟩ := hb.closure.exists_pos_norm_le
  apply inf_eq_left.mpr
  apply le_principal_iff.mpr
  apply eventually_comap.mpr
  filter_upwards [eventually_gt_atTop R] with s hs y hy
  exact subset_closure (show y ∉ closure G from fun h => hs.not_ge (hy ▸ hR y h))

/-- A continuous potential with zero limit at infinity is bounded on
all of space. -/
theorem newton_decaying_potential_bounded {n : ℕ} {w : E n → ℝ} (hw : Continuous w)
    (hfar : Tendsto w (comap (fun y : E n => ‖y‖) atTop) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |w y| ≤ M := by
  have he : ∀ᶠ y in comap (fun y : E n => ‖y‖) atTop, |w y| < 1 :=
    hfar.eventually (show ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 from (continuous_abs.continuousAt.tendsto.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)))
  obtain ⟨R,hr⟩ := eventually_atTop.1 (eventually_comap.1 he)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E n) R).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max 1 B,zero_le_one.trans (le_max_left ..),?_⟩
  intro x
  rcases le_total R ‖x‖ with hx|hx
  · exact (hr ‖x‖ hx x rfl).le.trans (le_max_left ..)
  · exact (hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_right ..)

/-- A contracting shell samples the potential at its center. An
expanding shell samples its zero limit at infinity. -/
theorem newton_shell_pair_limits {w : E 5 → ℝ} (hw : Continuous w)
    (hfar : Tendsto w (comap (fun y : E 5 => ‖y‖) atTop) (𝓝 0)) (c : E 5) :
    let a (j : ℕ) := 1/((j:ℝ)+1)
    let b (j : ℕ) := (j:ℝ)+1
    Tendsto (fun j => (∫ v, w (c+a j • v)*newtonShellProfile ‖v‖)-
      (∫ v, w (c+b j • v)*newtonShellProfile ‖v‖)) atTop (𝓝 (w c*(15*volume.real (ball (0:E 5) 1)))) := by
  intro a b
  let S (v : E 5) := newtonShellProfile ‖v‖
  obtain ⟨M,_,hm⟩ := newton_decaying_potential_bounded hw hfar
  have hs : Continuous S := newton_shell_continuous.comp continuous_norm
  have limit (l : ℕ → ℝ) (q : ℝ) (hlim : ∀ᵐ v : E 5 ∂volume, Tendsto (fun j => w (c+l j • v)) atTop (𝓝 q)) :
      Tendsto (fun j => ∫ v, w (c+l j • v)*S v) atTop (𝓝 (q*(15*volume.real (ball (0:E 5) 1)))) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume) (f := fun v => q*S v)
      (F := fun j v => w (c+l j • v)*S v) (fun v => M*|S v|)
      (fun j => ((hw.comp (continuous_const.add (continuous_id.const_smul (l j)))).mul hs).aestronglyMeasurable)
      (newton_unit_shell_integrable.abs.const_mul M)
      (fun j => ae_of_all _ (fun v => by rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)))
      (hlim.mono (fun v hv => hv.mul_const (S v)))
    rwa [integral_const_mul,newton_shell_mass] at h
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H₁ := limit a (w c) (ae_of_all _ (fun v => by
    have h : Tendsto (fun j => c+a j • v) atTop (𝓝 (c+(0:ℝ) • v)) := tendsto_const_nhds.add (ha.smul tendsto_const_nhds)
    simpa only [zero_smul,add_zero,Function.comp_def] using (hw.continuousAt.tendsto.comp h)))
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have H₂ := limit b 0 (by
    have hn : ∀ᵐ v : E 5 ∂volume, v ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with v hv
    apply hfar.comp (tendsto_comap_iff.mpr ?_)
    have he : Tendsto (fun j => b j*‖v‖-‖c‖) atTop atTop := by
      simpa only [sub_eq_add_neg] using ((hb.atTop_mul_const (norm_pos_iff.mpr hv)).atTop_add (tendsto_const_nhds (x := -‖c‖)))
    apply tendsto_atTop_mono _ he
    intro j
    have h := norm_sub_le (c+b j • v) c
    have hp : 0 ≤ b j := by dsimp [b]; positivity
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp] at h
    change b j*‖v‖-‖c‖ ≤ ‖c+b j • v‖
    linarith only [h])
  simpa only [zero_mul,sub_zero] using H₁.sub H₂

end Cowling
