module

public import Cowling.ClassicalCavityNormalFlux

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Twice the total wall area bounds the variation of the two signed
coordinate fluxes. The factor is independent of the magnetic field. -/
def ConductorWallArea.coordinateBound {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw) : ℝ :=
  2*(A.measure : Measure (E 2)).real univ

theorem ConductorWallArea.coordinateBound_nonneg {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw) :
    0 ≤ A.coordinateBound := mul_nonneg (by norm_num) measureReal_nonneg

/-- Pointwise bounds on both components control the signed normal flux on
the whole wall, with its intrinsic surface measure. -/
theorem ConductorWallArea.normalFlux_bound {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw)
    {F : E 2 → E 2} {m : ℝ} (hF : ∀ p ∈ frontier D, |F p 0| ≤ m ∧ |F p 1| ≤ m) :
    |A.normalFlux F| ≤ m*A.coordinateBound := by
  have H : ∀ᵐ p ∂(A.measure : Measure (E 2)), ‖inner ℝ (A.normal p) (F p)‖ ≤ 2*m := by
    filter_upwards [A.carried] with p hp
    have unit : ‖A.normal p‖ = 1 := (congrArg norm (A.normal_eq ⟨p,hp⟩)).trans (smooth_wall_normal_ray hw ⟨p,hp⟩).1
    have N (i : Fin 2) : |A.normal p i| ≤ 1 := (PiLp.norm_apply_le (A.normal p) i).trans_eq unit
    rw [Real.norm_eq_abs,inner_eq_dot,dot,Fin.sum_univ_two]
    have c₀ := mul_le_mul (N 0) (hF p hp).1 (abs_nonneg _) zero_le_one
    have c₁ := mul_le_mul (N 1) (hF p hp).2 (abs_nonneg _) zero_le_one
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    linarith only [c₀,c₁]
  exact (norm_integral_le_of_norm_le_const H).trans_eq (by dsimp [coordinateBound]; ring)

/-- An exact one-form can be added to either signed circulation estimate.
Smooth approximation on the compact wall gives the result for a potential
with one continuous derivative. -/
theorem ConductorWallArea.flux_bound_modulo_gradient {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw)
    (K : IsCompact (frontier D)) {F : E 2 → E 2} (hi : Integrable (fun x => inner ℝ (A.normal x) (F x)) (A.measure : Measure (E 2)))
    {f : E 2 → ℝ} (hf : ∀ x ∈ frontier D, ContDiffAt ℝ 1 f x) {m : ℝ}
    (hpoint : ∀ x ∈ frontier D, |-F x 1+spatialPartial 0 f x| ≤ m ∧ |F x 0+spatialPartial 1 f x| ≤ m) :
    |A.normalFlux F| ≤ m*A.coordinateBound := by
  have est (ε : ℝ) (hε : 0 < ε) : |A.normalFlux F| ≤ (m+ε)*A.coordinateBound := by
    obtain ⟨g,hg,close⟩ := compact_c1_derivative_approximation K hf hε
    let V (p : E 2) := cavityRotation (gradient g p)
    have vc : Continuous V := cavityRotation.continuous.comp (cartesian_gradient_smooth hg).continuous
    have zero : A.normalFlux V = 0 := A.exact_flux_zero K (fun _ _ => (hg.of_le (by simp)).contDiffAt)
    have add : A.normalFlux (fun x => F x+V x) = A.normalFlux F := by
      simp only [ConductorWallArea.normalFlux,inner_add_right,integral_add hi (A.flux_integrable K vc.continuousOn)]
      change A.normalFlux F+A.normalFlux V = _
      rw [zero,add_zero]
      rfl
    rw [←add]
    apply A.normalFlux_bound
    intro x hx
    have coord (i : Fin 2) : |spatialPartial i g x-spatialPartial i f x| ≤ ε := by
      have h := (fderiv ℝ g x-fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1:ℝ))
      simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,sub_apply,Real.norm_eq_abs,spatialPartial] using
        h.trans (mul_le_mul_of_nonneg_right (close x hx) (norm_nonneg _))
    have pair (a b c : ℝ) (h : |a+b| ≤ m) (d : |c-b| ≤ ε) : |a+c| ≤ m+ε :=
      (congrArg abs (show a+c = (a+b)+(c-b) by ring)).le.trans ((abs_add_le ..).trans (add_le_add h d))
    obtain ⟨h₁,h₂⟩ := hpoint x hx
    have a := pair _ _ _ h₁ (coord 0)
    have b := pair _ _ _ h₂ (coord 1)
    simp only [V,cavity_rotation_apply,PiLp.add_apply]
    refine ⟨b,?_⟩
    change |F x 1 + -spatialPartial 0 g x| ≤ m+ε
    rwa [show F x 1 + -spatialPartial 0 g x = -(-F x 1+spatialPartial 0 g x) by ring,abs_neg]
  have lim : Tendsto (fun ε : ℝ => (m+ε)*A.coordinateBound) (𝓝[>] 0) (𝓝 (m*A.coordinateBound)) := by
    simpa only [id_eq,add_zero] using ((tendsto_const_nhds (x := m)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0))).mul_const A.coordinateBound
  exact ge_of_tendsto lim (mem_of_superset self_mem_nhdsWithin (fun _ h => est _ h))

end Cowling
