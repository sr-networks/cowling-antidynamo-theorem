module

public import Cowling.ClassicalSmoothGeometry
public import Cowling.WeakAllCavityFlux
public import Cowling.WeakEnergyTheorem

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical
namespace Cowling.Weak

/-- At almost every time the nonlinear test can be frozen at the actual solution.
Every choice of test weight, positive regularization and time interval then uses
the same signed flux balance, including the increment of each vacuum component. -/
def HasAllCavityFluxBalances {G : Set (E 3)} (geo : Geometry G) (c : Coefficients) (B J : ℝ → Field) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ (W : ToroidalTestWeight G) (ε : ℝ) (he : 0 < ε)
    (R : Set (E 3) → ℝ),
    (∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D) →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      let F := weightedToroidalTest W he (B r)
      let K := weightedToroidalCurrent W he (B r) (J r)
      (∫ u in Ioc s t, emfPair G c B J K u) = conductorPair G (B t) F - conductorPair G (B s) F +
        ∑ D ∈ geo.finiteVacuum.toFinset, cavityTestCoefficient ε R (B r) D *
          (cavityMoment D (B t) - cavityMoment D (B s))

/-- The physical Theorem 2 starts from a smooth bounded connected conductor of
revolution with a smooth lift. The domain determines the vacuum components.
Every compatible initial field has a unique evolution, with the current unique
almost everywhere. Every finite-energy solution with axisymmetric initial field
satisfies both the uniform energy estimate and the signed cavity balances. -/
theorem weak_theorem_two_on_smooth_conductor {G : Set (E 3)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (connected : IsConnected G) (rot : ∀ θ x, rotate θ x ∈ G ↔ x ∈ G)
    (wall : SmoothBoundary G) (liftWall : SmoothBoundary (physicalSlice ⁻¹' G))
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    let geo := geometry_of_smooth_conductor ho hb connected rot wall liftWall
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ c : Coefficients, Admissible G c a M L →
      (∀ b : Field, Axisymmetric b → VacuumInitial G b →
        ∃ B J : ℝ → Field, B 0 = b ∧ Solution G c B J ∧
          ∀ B' J', B' 0 = b → Solution G c B' J' → EqOn B B' (Ici 0) ∧
            J =ᵐ[volume.restrict (Ici (0:ℝ))] J') ∧
      (∀ B J, Solution G c B J → Axisymmetric (B 0) →
        (∀ t ≥ (0:ℝ), ‖B t‖^2 ≤ C * Real.exp (-σ*t) * ‖B 0‖^2) ∧ HasAllCavityFluxBalances geo c B J) := by
  intro geo
  obtain ⟨C,σ,hC,hσ,decay⟩ := weak_theorem_two.2 G geo a M L ha hM hL
  refine ⟨C,σ,hC,hσ,?_⟩
  intro c hc
  constructor
  · intro b hs hv
    obtain ⟨B,J,init,sol,_⟩ := weak_theorem_two.1 G geo a M L ha hM hL c hc b hs hv
    exact ⟨B,J,init,sol,fun _ _ init' sol' => solution_unique geo ha hM hL hc sol sol' (init.trans init'.symm)⟩
  · intro B J sol hs
    refine ⟨decay c hc B J sol hs,?_⟩
    filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with r graph hr
    intro W ε he R hR s t hs₀ hst
    exact solution_nonlinear_all_cavity_flux geo W he R hR sol hr graph
      (solution_preserves_initial_symmetry geo ha hM hL hc sol hs hr) hs₀ hst

end Cowling.Weak
