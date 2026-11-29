module

public import Cowling.ClassicalParabolicWallEstimate
public import Cowling.ClassicalWallGradient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- For homogeneous Dirichlet data the coefficient of the source in the wall
gradient estimate can be chosen arbitrarily small. The same constants bound
the spatial increment between any wall point and any point of the conductor. -/
theorem parabolic_small_wall_gradient {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (smooth : SmoothBoundary G) {α A B ε : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b P F : ℝ} {u : ℝ → E 5 → ℝ} {η : ℝ → E 5 → ℝ} {v : ℝ → E 5 → E 5},
      0 ≤ P → 0 ≤ F → ContinuousOn (fun q : ℝ × E 5 => u q.1 q.2) (Icc a b ×ˢ closure G) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, DifferentiableAt ℝ (fun t => u t x) s ∧ ContDiffAt ℝ 2 (u s) x) →
      (∀ s ∈ Ioc a b, ∀ x ∈ G, η s x ∈ Icc α A ∧ ‖v s x‖ ≤ B ∧
        |deriv (fun t => u t x) s-η s x*laplacian (u s) x-inner ℝ (v s x) (gradient (u s) x)| ≤ F) →
      (∀ s ∈ Icc a b, ∀ x ∈ closure G, |u s x| ≤ P) →
      (∀ x ∈ closure G, u a x = 0) → (∀ s ∈ Icc a b, ∀ y ∈ frontier G, u s y = 0) →
      ∀ s ∈ Icc a b, ∀ y ∈ frontier G,
        (ContDiffAt ℝ 1 (u s) y → ‖gradient (u s) y‖ ≤ K*P+ε*F) ∧
        ∀ x ∈ closure G, |u s x| ≤ (K*P+ε*F)*‖x-y‖ := by
  obtain ⟨ρ⟩ := smooth_wall_global_defining_function ho smooth hb
  obtain ⟨δ₀,c,hδ₀,hc,wallEst⟩ := ρ.parabolic_wall_estimate ho hb hα hA hB
  obtain ⟨M,hM,lip⟩ := ρ.lipschitz_on_closure hb
  obtain ⟨N,hN⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (cartesian_gradient_smooth ρ.smooth).continuous.continuousOn
  let D := max M N
  have hD : 0 < D := hM.trans_le (le_max_left ..)
  let δ := min δ₀ (ε*c/(2*D))
  have hd : 0 < δ := lt_min hδ₀ (div_pos (mul_pos hε hc) (by positivity))
  have small := (le_div_iff₀ (by positivity : 0 < 2*D)).mp (min_le_right δ₀ (ε*c/(2*D)))
  change δ*(2*D) ≤ ε*c at small
  let K := 2*D/δ
  have hK : 0 < K := div_pos (by positivity) hd
  refine ⟨K,hK,?_⟩
  intro a b P F u η v hP hF cont reg pde size ini wall t ht y hy
  let L := 2*(P/δ+δ*F/c)
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (add_nonneg (div_nonneg hP hd.le) (div_nonneg (mul_nonneg hd.le hF) hc.le))
  have bound := wallEst δ ⟨hd,min_le_left ..⟩ hP hF cont reg pde size ini wall t ht
  have scaled : L*D ≤ K*P+ε*F := by
    have t₂ : (δ*(2*D)/c)*F ≤ ε*F := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mpr small) hF
    dsimp only [L,K]
    linarith only [show 2*(P/δ+δ*F/c)*D = 2*D/δ*P+(δ*(2*D)/c)*F by ring,t₂]
  have hcy := frontier_subset_closure hy
  constructor
  · intro hr
    have grad := ρ.gradient_of_wall_bound hL (wall t ht) (fun z hz => bound z (subset_closure hz)) ⟨y,hy⟩ hr
    exact grad.trans ((mul_le_mul_of_nonneg_left ((hN y hcy).trans (le_max_right ..)) hL).trans scaled)
  · intro x hx
    have hh := lip x hx y hcy
    rw [(ρ.wall y).mp hy,sub_zero] at hh
    exact (bound x hx).trans ((mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (le_max_left M N) (norm_nonneg _))) hL).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right scaled (norm_nonneg _))))

end Cowling
