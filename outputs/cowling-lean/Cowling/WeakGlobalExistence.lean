module

public import Cowling.WeakIntervalExistence
public import Cowling.WeakUniqueness

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Every magnetic datum in the closure of the global curl graph gives a unique
energy-continuous Faraday solution on the entire half-line, for every allowed coefficient. -/
theorem weak_solution_of_graph_closure {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {b : Field} (hb : b ∈ closure (range (graphMagnetic G))) :
    ∃ B J : ℝ → Field, B 0 = b ∧ Solution G c B J ∧
      ∀ B' J', B' 0 = b → Solution G c B' J' → EqOn B B' (Ici 0) := by
  classical
  let P := closure (range (graphMagnetic G))
  have hlocal (n : ℕ) (x : P) : ∃ B J : ℝ → Field, B n = x.val ∧ IntervalSolution G c n (n+1) B J :=
    interval_solution_exists geo ha hM hL hc (Nat.cast_nonneg n) (by linarith : (n:ℝ) < n+1) x.property
  choose U K h₀ h using hlocal
  let nextDatum := fun (n : ℕ) (x : P) => (⟨U n x (n+1),(h n x).field_in_graph_closure (by linarith) ⟨by linarith,le_rfl⟩⟩ : P)
  let x : ℕ → P := Nat.rec (motive := fun _ => ↥P) (⟨b,hb⟩ : P) nextDatum
  let B := fun t : ℝ => U ⌊t⌋₊ (x ⌊t⌋₊) t
  let J := fun t : ℝ => K ⌊t⌋₊ (x ⌊t⌋₊) t
  have hB₀ : B 0 = b := by
    change U ⌊(0:ℝ)⌋₊ (x ⌊(0:ℝ)⌋₊) 0 = b
    rw [Nat.floor_zero]
    have hbase : (x 0).val = b := rfl
    simpa only [Nat.cast_zero,hbase] using h₀ 0 (x 0)
  have hI (n : ℕ) : IntervalSolution G c n (n+1) B J := by
    apply (h n (x n)).congr
    · intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt|heq
      · dsimp only [B]; rw [Nat.floor_eq_on_Ico n t ⟨ht.1,hlt⟩]
      · subst t
        have hn : ⌊((n:ℝ)+1)⌋₊ = n+1 := by rw [←Nat.cast_succ,Nat.floor_natCast]
        dsimp only [B]; rw [hn]
        have hstep : (x (n+1)).val = U n (x n) (n+1) := rfl
        simpa only [Nat.cast_add,Nat.cast_one,hstep] using h₀ (n+1) (x (n+1))
    · have hIoo : ∀ᵐ t ∂volume.restrict (Ioc (n:ℝ) (n+1)), t ∈ Ioo (n:ℝ) (n+1) := by
        rw [←restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hIoo] with t ht
      dsimp only [J]; rw [Nat.floor_eq_on_Ico n t ⟨ht.1.le,ht.2⟩]
  have hsol := solution_of_unit_intervals hI
  refine ⟨B,J,hB₀,hsol,?_⟩
  intro F Q hF hFsol
  exact (solution_unique geo ha hM hL hc hsol hFsol (hB₀.trans hF.symm)).1

/-- The initial field of any existing trajectory can be evolved with any other admissible
coefficients on the same conductor. This provides genuine trajectories for coefficient
approximation without imposing extra initial regularity. -/
theorem solution_change_coefficients {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c d : Coefficients} (hc : Admissible G c a M L)
    {F Q : ℝ → Field} (old : Solution G d F Q) :
    ∃ B J : ℝ → Field, B 0 = F 0 ∧ Solution G c B J := by
  obtain ⟨B,J,h₀,h,_⟩ := weak_solution_of_graph_closure geo ha hM hL hc (solution_field_in_graph_closure old le_rfl)
  exact ⟨B,J,h₀,h⟩

end Cowling.Weak
