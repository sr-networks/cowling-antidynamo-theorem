module

public import Cowling.WeakCavityWeightDamping
public import Cowling.WeakToroidalWeight

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- A height barrier has strict adjoint damping throughout every bounded conductor.
The constants are uniform over all diffusivities and drifts with the stated bounds. -/
theorem geometry_strict_bulk_weight {G : Set (E 3)} (geo : Geometry G)
    {η₀ K : ℝ} (hη : 0 < η₀) (hK : 0 ≤ K) :
    ∃ (W : ℝ → ℝ) (δ M : ℝ), ContDiff ℝ ∞ W ∧ 0 < δ ∧ 0 < M ∧
      ∀ x ∈ closure G, 1 ≤ W (x 2) ∧ W (x 2) ≤ 2 ∧ |deriv W (x 2)| ≤ M ∧
        ∀ (η b₁ b₂ r : ℝ), η₀ ≤ η → |b₂| ≤ K →
          toroidalAdjoint η b₁ b₂ (fun _ z => W z) r (x 2) ≤ -δ*W (x 2) := by
  obtain ⟨R,hR,hbound⟩ := geo.bounded.closure.exists_pos_norm_le
  let a := 1+K/η₀
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : η₀*a = η₀+K := by dsimp [a]; field_simp
  let e := fun z : ℝ => Real.exp (a*(z-R))
  let W := fun z : ℝ => 2-e z
  have de (z : ℝ) : HasDerivAt e (a*e z) z := by
    simpa [e,mul_comm] using (((hasDerivAt_id' z).sub_const R).const_mul a).exp
  have dW (z : ℝ) : deriv W z = -(a*e z) := by simpa [W] using ((de z).const_sub 2).deriv
  have ddW (z : ℝ) : deriv (deriv W) z = -(a*(a*e z)) := by
    rw [funext dW]; exact ((de z).const_mul a).neg.deriv
  let δ := η₀*a*e (-R)/2
  have hd : 0 < δ := by dsimp [δ,e]; positivity
  refine ⟨W,δ,a,by dsimp [W,e]; fun_prop,hd,ha,?_⟩
  intro x hx
  let z := x 2
  have hz : |z| ≤ R := (PiLp.norm_apply_le x 2).trans (hbound x hx)
  have hlo : e (-R) ≤ e z := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (abs_le.mp hz).1 R) ha.le)
  have hhi : e z ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (abs_le.mp hz).2))
  have he : 0 < e z := Real.exp_pos _
  have hW : W z ≤ 2 := by dsimp [W]; linarith
  refine ⟨by change 1 ≤ 2-e z; linarith,hW,?_,?_⟩
  · rw [dW,abs_neg,abs_of_nonneg (mul_nonneg ha.le he.le)]
    exact (mul_le_mul_of_nonneg_left hhi ha.le).trans_eq (mul_one _)
  · intro η b₁ b₂ r hη' hb
    have hcoef : η₀ ≤ η*a+b₂ := by linarith only [mul_le_mul_of_nonneg_right hη' ha.le,hscale,(abs_le.mp hb).1]
    have hprod := mul_le_mul_of_nonneg_left hcoef (mul_pos ha he).le
    have hr := mul_le_mul_of_nonneg_left hlo (mul_pos hη ha).le
    have hlast := mul_le_mul_of_nonneg_left hW hd.le
    change η*(deriv (deriv (fun _ : ℝ => W z)) r - deriv (fun _ : ℝ => W z) r/r + deriv (deriv W) z) +
      b₁*deriv (fun _ : ℝ => W z) r + b₂*deriv W z ≤ -δ*W z
    simp only [deriv_const',deriv_const,zero_div,sub_zero,zero_add,mul_zero,add_zero,ddW,dW]
    dsimp only [δ] at hlast ⊢
    nlinarith only [hprod,hr,hlast]

end Cowling.Weak
