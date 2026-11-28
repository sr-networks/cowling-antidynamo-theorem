module

public import Cowling.WeakGlobalExistence
public import Cowling.WeakCoefficientLimit
public import Cowling.WeakTransportDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Meridional energy decay passes to limits of admissible coefficients with piecewise
separable diffusivity. The approximating trajectories are constructed from the original
initial field and the constants are uniform throughout the approximation. -/
theorem weak_meridional_decay_of_coefficient_approximation {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {c : ℕ → Coefficients} {d : Coefficients},
      (∀ n, Admissible G (c n) a M L) → (∀ n, PiecewiseSeparableDiffusivity G (c n) a) →
      Admissible G d a M L →
      (∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ x ∂volume.restrict G,
        Tendsto (fun n => (c n).velocity r x) atTop (𝓝 (d.velocity r x)) ∧
        Tendsto (fun n => (c n).eta (r,x)) atTop (𝓝 (d.eta (r,x)))) →
      ∀ {F K}, Solution G d F K → Axisymmetric (F 0) → ∀ t ≥ (0:ℝ),
        ‖meridionalProjection (F t)‖^2 ≤ C*Real.exp (-σ*t)*‖F 0‖^2 := by
  obtain ⟨C,σ,hC,hσ,hdec⟩ := weak_meridional_energy_decay geo ha hM hL
  refine ⟨C,σ,hC,hσ,?_⟩
  intro c d hc hsep hd he F K sol hsym t ht
  choose B J h₀ hsol using fun n => solution_change_coefficients geo ha hM hL (hc n) sol
  have hstart : Tendsto (fun n => B n 0) atTop (𝓝 (F 0)) := tendsto_const_nhds.congr (fun n => (h₀ n).symm)
  have hconv := solution_field_tendsto_of_coefficients geo ha hM hL hc hd he hsol sol hstart ht
  apply le_of_tendsto_of_tendsto' (((meridionalProjection.continuous.tendsto (F t)).comp hconv).norm.pow 2) tendsto_const_nhds
  intro n
  change ‖meridionalProjection (B n t)‖^2 ≤ C*Real.exp (-σ*t)*‖F 0‖^2
  simpa only [h₀ n] using hdec (hc n) (hsep n) (hsol n) (h₀ n ▸ hsym) t ht

end Cowling.Weak
