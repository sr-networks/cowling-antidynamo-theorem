module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Cowling.Weak

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Adding a positive multiple of the identity makes the magnetic pairing invertible on the
form domain. The induced regularizations contract both the domain norm and the field norm. -/
theorem evolution_resolvent (j : V →L[ℝ] H) {ε : ℝ} (he : 0 < ε) :
    let D := j.adjoint.comp j
    ∃ R : V →L[ℝ] V, (∀ x, D (R x)+ε • R x = x) ∧ (∀ x, R (D x) = D (R x)) ∧
      (∀ x, ‖D (R x)‖ ≤ ‖x‖) ∧ ∀ b, ‖j (R (j.adjoint b))‖ ≤ ‖b‖ := by
  let D := j.adjoint.comp j
  let F := D + ε • ContinuousLinearMap.id ℝ V
  let A := (innerSL ℝ).comp F
  have hp (x y : V) : A x y = inner ℝ (D x + ε • x) y := rfl
  have hd (x : V) : inner ℝ (D x) x = ‖j x‖^2 := j.adjoint_inner_left x (j x) |>.trans (real_inner_self_eq_norm_sq _)
  have hco : IsCoercive A := by
    refine ⟨ε,he,fun x => ?_⟩
    rw [hp,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd]
    linarith only [sq_nonneg ‖j x‖]
  let E := hco.continuousLinearEquivOfBilin
  have hE (x : V) : E x = D x+ε • x := ext_inner_right ℝ (fun y => (hco.continuousLinearEquivOfBilin_apply x y).trans (hp x y))
  let R := E.symm.toContinuousLinearMap
  have h₁ (x : V) : D (R x)+ε • R x = x := (hE (R x)).symm.trans (E.apply_symm_apply x)
  have h₂ (x : V) : R (D x) = D (R x) := by
    have h : R (D x+ε • x) = x := (congrArg R (hE x).symm).trans (E.symm_apply_apply x)
    rw [map_add,map_smul] at h
    exact add_right_cancel (h.trans (h₁ x).symm)
  refine ⟨R,h₁,h₂,fun x => ?_,fun b => ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      _ ≤ ‖D (R x)+ε • R x‖^2 := by
        rw [norm_add_sq_real,real_inner_smul_right,hd]
        linarith only [mul_nonneg he.le (sq_nonneg ‖j (R x)‖),sq_nonneg ‖ε • R x‖]
      _ = _ := congrArg (fun y => ‖y‖^2) (h₁ x)
  · let y := R (j.adjoint b)
    have h := congrArg (fun z => inner ℝ z y) (h₁ (j.adjoint b))
    change inner ℝ (D y+ε • y) y = inner ℝ (j.adjoint b) y at h
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,ContinuousLinearMap.adjoint_inner_left] at h
    by_cases hz : ‖j y‖ = 0
    · exact hz.trans_le (norm_nonneg b)
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      nlinarith only [he.le,h,real_inner_le_norm b (j y),mul_nonneg he.le (sq_nonneg ‖y‖)]

omit [CompleteSpace V] in
theorem contractions_converge_on_closure (P : ℕ → V →L[ℝ] V) (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    {S : Set V} (h : ∀ x ∈ S, Tendsto (fun n => P n x) atTop (𝓝 x)) {x : V} (hx : x ∈ closure S) :
    Tendsto (fun n => P n x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (h y hy) (ε/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hdist : dist (P n x) (P n y) ≤ dist x y := by simpa only [dist_eq_norm,←map_sub] using hP n (x-y)
  have hsum := (dist_triangle (P n x) (P n y) x).trans (add_le_add (le_refl _) (dist_triangle (P n y) y x))
  rw [dist_comm y x] at hsum
  linarith only [hsum,hxy,hN n hn,hdist]

/-- The regularizations converge strongly on the form domain and on the magnetic closure of its
image, even when the inverse of the magnetic embedding is unbounded. -/
theorem evolution_regularizers (j : V →L[ℝ] H) (hj : Function.Injective j) :
    let D := j.adjoint.comp j
    ∃ R : ℕ → V →L[ℝ] V, (∀ n x, R n (D x) = D (R n x)) ∧
      (∀ n x, ‖D (R n x)‖ ≤ ‖x‖) ∧ (∀ x, Tendsto (fun n => D (R n x)) atTop (𝓝 x)) ∧
      ∀ b ∈ closure (range j), Tendsto (fun n => j (R n (j.adjoint b))) atTop (𝓝 b) := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n) : 0 < ε n := by dsimp [ε]; positivity
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D := j.adjoint.comp j
  choose R hinv hcom hs hp using fun n => evolution_resolvent j (he n)
  let S := fun n => D.comp (R n)
  have hden : DenseRange D := by
    change Dense (D.range : Set V)
    apply (Submodule.dense_iff_topologicalClosure_eq_top (s := D.range)).mpr
    rw [Submodule.topologicalClosure_eq_top_iff,ContinuousLinearMap.orthogonal_range]
    simp only [D,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,j.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hj
  have hconv (x : V) : Tendsto (fun n => S n x) atTop (𝓝 x) := by
    apply contractions_converge_on_closure S hs (S := range D) _ (hden x)
    rintro _ ⟨y,rfl⟩
    have hbd (n : ℕ) : dist (S n (D y)) (D y) ≤ ε n*‖y‖ := by
      have heq : D (R n (D y)) + ε n • D (R n y) = D y := by
        calc
          _ = D (D (R n y)+ε n • R n y) := by rw [map_add,map_smul,hcom n y]
          _ = D y := congrArg D (hinv n y)
      have hsub : D y - D (R n (D y)) = ε n • D (R n y) := sub_eq_iff_eq_add'.mpr heq.symm
      change dist (D (R n (D y))) (D y) ≤ _
      rw [dist_comm,dist_eq_norm,hsub,norm_smul,Real.norm_eq_abs,abs_of_pos (he n)]
      exact mul_le_mul_of_nonneg_left (hs n y) (he n).le
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hbd (by simpa using he₀.mul_const ‖y‖))
  refine ⟨R,hcom,hs,hconv,?_⟩
  intro b hb
  let P := fun n => j.comp ((R n).comp j.adjoint)
  apply contractions_converge_on_closure P hp (S := range j) _ hb
  rintro _ ⟨x,rfl⟩
  exact ((j.continuous.tendsto x).comp (hconv x)).congr (fun n => congrArg j (hcom n x).symm)

end Cowling.Weak
