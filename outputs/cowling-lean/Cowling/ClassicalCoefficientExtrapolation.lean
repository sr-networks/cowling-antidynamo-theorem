module

public import Cowling.ClassicalConductorReflection
public import Cowling.ClassicalWallTaylor

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The Hessian of a composition has one term from the curvature of
each of the two maps. The directions are applied in their specified order. -/
theorem cartesian_hessian_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Y → Z} {r : X → Y} (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r) (x u v : X) :
    fderiv ℝ (fderiv ℝ (f ∘ r)) x u v =
      fderiv ℝ f (r x) (fderiv ℝ (fderiv ℝ r) x u v) +
      fderiv ℝ (fderiv ℝ f) (r x) (fderiv ℝ r x u) (fderiv ℝ r x v) := by
  have hd : fderiv ℝ (f ∘ r) = fun y => ((fderiv ℝ f ∘ r) y).comp (fderiv ℝ r y) := funext
    (fun y => fderiv_comp y (hf.differentiable (by decide) _) (hr.differentiable (by decide) _))
  have hf' := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hr' := (hr.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  rw [hd,fderiv_clm_comp ((hf' (r x)).comp x (hr.differentiable (by decide) x)) (hr' x)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,fderiv_comp x (hf' (r x)) (hr.differentiable (by decide) x)]

/-- The sample at depth (j) follows the fixed inward displacement. -/
def wallSamplePoint {n : ℕ} (W : E n → E n) (j : ℝ) (x : E n) := x-j • W x

theorem wall_sample_smooth {n : ℕ} {W : E n → E n} (hW : ContDiff ℝ ∞ W) (j : ℝ) :
    ContDiff ℝ ∞ (wallSamplePoint W j) := contDiff_id.sub (hW.const_smul j)

theorem wall_sample_differential {n : ℕ} {W : E n → E n} (hW : ContDiff ℝ ∞ W) (j : ℝ) :
    fderiv ℝ (wallSamplePoint W j) = fun x => ContinuousLinearMap.id ℝ (E n)-j • fderiv ℝ W x := by
  funext x
  change fderiv ℝ (fun y : E n => id y-j • W y) x = _
  rw [fderiv_fun_sub (f := id) (g := fun y => j • W y) differentiableAt_id ((hW.differentiable (by simp) x).const_smul j),
    fderiv_id,fderiv_fun_const_smul (hW.differentiable (by simp) x)]

theorem wall_sample_hessian {n : ℕ} {W : E n → E n} (hW : ContDiff ℝ ∞ W) (j : ℝ) (x u v : E n) :
    fderiv ℝ (fderiv ℝ (wallSamplePoint W j)) x u v = -(j • fderiv ℝ (fderiv ℝ W) x u v) := by
  rw [wall_sample_differential hW,fderiv_const_sub,fderiv_fun_const_smul
    ((hW.fderiv_right (m := 1) (by simp)).differentiable (by decide) x)]
  rfl

/-- These extrapolation coefficients reproduce the value at zero for
every polynomial of degree at most two from its values at one, two and three. -/
def wallThreeTerm {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b c : X → F) (x : X) : F :=
  (3:ℝ) • a x-(3:ℝ) • b x+c x

theorem wall_three_term_smooth {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : WithTop ℕ∞} {a b c : X → F}
    (ha : ContDiff ℝ s a) (hb : ContDiff ℝ s b) (hc : ContDiff ℝ s c) :
    ContDiff ℝ s (wallThreeTerm a b c) := ((ha.const_smul (3:ℝ)).sub (hb.const_smul (3:ℝ))).add hc

theorem wall_three_term_differential {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b c : X → F}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hc : Differentiable ℝ c) :
    fderiv ℝ (wallThreeTerm a b c) = wallThreeTerm (fderiv ℝ a) (fderiv ℝ b) (fderiv ℝ c) := by
  funext x
  unfold wallThreeTerm
  rw [fderiv_fun_add (f := fun y => (3:ℝ) • a y-(3:ℝ) • b y) (g := c) (((ha x).const_smul (3:ℝ)).sub ((hb x).const_smul (3:ℝ))) (hc x),
    fderiv_fun_sub (f := fun y => (3:ℝ) • a y) (g := fun y => (3:ℝ) • b y) ((ha x).const_smul (3:ℝ)) ((hb x).const_smul (3:ℝ)),
    fderiv_fun_const_smul (ha x),fderiv_fun_const_smul (hb x)]

/-- The exterior formula evaluates a coefficient at three interior sampling points. -/
def wallExtrapolate {n : ℕ} (W : E n → E n) (f : E n → ℝ) :=
  wallThreeTerm (f ∘ wallSamplePoint W 1) (f ∘ wallSamplePoint W 2) (f ∘ wallSamplePoint W 3)

/-- At a wall where the displacement vanishes, the extrapolation matches
the coefficient, its differential, and its full Hessian. -/
theorem wall_extrapolate_jets {n : ℕ} {W : E n → E n} {f : E n → ℝ}
    (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ 2 f) {x : E n} (hx : W x = 0) :
    wallExtrapolate W f x = f x ∧ fderiv ℝ (wallExtrapolate W f) x = fderiv ℝ f x ∧
      fderiv ℝ (fderiv ℝ (wallExtrapolate W f)) x = fderiv ℝ (fderiv ℝ f) x := by
  let r := wallSamplePoint W
  have h₀ (j : ℝ) : r j x = x := by simp [r,wallSamplePoint,hx]
  have hr (j : ℝ) : ContDiff ℝ 2 (r j) := (wall_sample_smooth hW j).of_le (by simp)
  have hs (j : ℝ) := hf.comp (hr j)
  have h₁ (j : ℝ) (u : E n) : fderiv ℝ (f ∘ r j) x u = fderiv ℝ f x (u-j • fderiv ℝ W x u) := by
    rw [fderiv_comp x (hf.differentiable (by decide) _) ((hr j).differentiable (by decide) _),h₀,wall_sample_differential hW]
    rfl
  have h₂ (j : ℝ) (u v : E n) : fderiv ℝ (fderiv ℝ (f ∘ r j)) x u v =
      -(j*fderiv ℝ f x (fderiv ℝ (fderiv ℝ W) x u v)) +
      fderiv ℝ (fderiv ℝ f) x (u-j • fderiv ℝ W x u) (v-j • fderiv ℝ W x v) := by
    rw [cartesian_hessian_comp hf (hr j),h₀,wall_sample_hessian hW,wall_sample_differential hW,map_neg,map_smul]
    rfl
  have he := wall_three_term_differential ((hs 1).differentiable (by decide)) ((hs 2).differentiable (by decide))
    ((hs 3).differentiable (by decide))
  have he' (j : ℝ) := ((hs j).fderiv_right (m := 1) (by decide)).differentiable (by decide)
  change wallThreeTerm (f ∘ r 1) (f ∘ r 2) (f ∘ r 3) x = _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp only [wallThreeTerm,Function.comp_apply,h₀,smul_eq_mul]
    ring
  · rw [show fderiv ℝ (wallExtrapolate W f) = _ from he]
    ext u
    simp only [wallThreeTerm,add_apply,sub_apply,smul_apply,smul_eq_mul,h₁,map_sub,map_smul]
    ring
  · rw [show fderiv ℝ (wallExtrapolate W f) = _ from he,wall_three_term_differential (he' 1) (he' 2) (he' 3)]
    ext u v
    simp only [wallThreeTerm,add_apply,sub_apply,smul_apply,smul_eq_mul,h₂,map_sub,map_smul]
    ring

end Cowling
