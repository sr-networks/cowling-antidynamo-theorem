module

public import Cowling.ClassicalCavityGradientTests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The coordinate variation of the parametrized boundary is the sum of the
integrals of both absolute coordinate speeds over all of its curves. -/
def cavityCoordinateVariation {n : ℕ} (γ : Fin n → ℝ → E 2) : ℝ :=
  ∑ k, ∫ s in Icc (0:ℝ) 1, cavityCurveSpeed (γ k) s

theorem cavity_coordinate_variation_nonnegative {n : ℕ} (γ : Fin n → ℝ → E 2) :
    0 ≤ cavityCoordinateVariation γ := Finset.sum_nonneg (fun _ _ =>
      integral_nonneg (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- Adding an exact one-form leaves the signed cavity flux unchanged.
A continuously differentiable potential suffices for the bound, since its
derivative is uniformly approximable near the whole wall by smooth gradients. -/
theorem RepresentsCavityBoundary.flux_bound_modulo_gradient {D K : Set (E 2)} {n : ℕ} {γ : Fin n → ℝ → E 2}
    (geo : RepresentsCavityBoundary D γ) (hK : IsCompact K) (onK : ∀ k s, s ∈ Icc (0:ℝ) 1 → γ k s ∈ K)
    {F : E 2 → E 2} (hi : ∀ k, LoopFluxIntegrable F (γ k)) {f : E 2 → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    {m : ℝ} (hpoint : ∀ x ∈ K, |-F x 1+spatialPartial 0 f x| ≤ m ∧ |F x 0+spatialPartial 1 f x| ≤ m) :
    |∑ k, loopFlux F (γ k)| ≤ m*cavityCoordinateVariation γ := by
  have estimate (ε : ℝ) (hε : 0 < ε) : |∑ k, loopFlux F (γ k)| ≤ (m+ε)*cavityCoordinateVariation γ := by
    obtain ⟨g,hg,close⟩ := compact_c1_derivative_approximation hK hf hε
    obtain ⟨gi,zero⟩ := geo.smooth_potential_period hg
    have coord (x) (hx : x ∈ K) (i : Fin 2) : |spatialPartial i g x-spatialPartial i f x| ≤ ε := by
      have h := (fderiv ℝ g x-fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1:ℝ))
      simpa only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,sub_apply,Real.norm_eq_abs,spatialPartial] using h.trans
        (mul_le_mul_of_nonneg_right (close x hx) (norm_nonneg _))
    have pair (a b d : ℝ) (hab : |a+b| ≤ m) (hdb : |d-b| ≤ ε) : |a+d| ≤ m+ε :=
      (congrArg abs (show a+d = (a+b)+(d-b) by ring)).le.trans ((abs_add_le ..).trans (add_le_add hab hdb))
    have bound (k : Fin n) : |loopFlux F (γ k)+(∫ s in Icc (0:ℝ) 1, cavityLine (gradient g) (γ k) s)| ≤
        (m+ε)*(∫ s in Icc (0:ℝ) 1, cavityCurveSpeed (γ k) s) := by
      have ip := (hi k).add (gi k)
      change |(∫ s in Icc (0:ℝ) 1, loopFluxIntegrand F (γ k) s)+_| ≤ _
      rw [←integral_add (hi k) (gi k),←integral_const_mul]
      apply abs_integral_le_integral_abs.trans
      apply setIntegral_mono_on ip.abs ((geo.speed_integrable k).const_mul (m+ε)) measurableSet_Icc
      intro s hs
      let x := γ k s
      let u := deriv (fun z => γ k z 0) s
      let v := deriv (fun z => γ k z 1) s
      have h := hpoint x (onK k s hs)
      have A := pair _ _ _ h.1 (coord x (onK k s hs) 0)
      have B := pair _ _ _ h.2 (coord x (onK k s hs) 1)
      change |F x 0*v-F x 1*u+(spatialPartial 0 g x*u+spatialPartial 1 g x*v)| ≤ (m+ε)*(|u|+|v|)
      rw [show F x 0*v-F x 1*u+(spatialPartial 0 g x*u+spatialPartial 1 g x*v) =
        (-F x 1+spatialPartial 0 g x)*u+(F x 0+spatialPartial 1 g x)*v by ring,mul_add]
      exact (abs_add_le ..).trans (by rw [abs_mul,abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right A (abs_nonneg _)) (mul_le_mul_of_nonneg_right B (abs_nonneg _)))
    calc |∑ k, loopFlux F (γ k)| = |∑ k, (loopFlux F (γ k)+(∫ s in Icc (0:ℝ) 1, cavityLine (gradient g) (γ k) s))| := by rw [Finset.sum_add_distrib,zero,add_zero]
         _ ≤ ∑ k, |loopFlux F (γ k)+(∫ s in Icc (0:ℝ) 1, cavityLine (gradient g) (γ k) s)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ _ := (Finset.sum_le_sum (fun k _ => bound k)).trans_eq (Finset.mul_sum ..).symm
  have hlim : Tendsto (fun ε : ℝ => (m+ε)*cavityCoordinateVariation γ) (𝓝[>] 0) (𝓝 (m*cavityCoordinateVariation γ)) := by
    simpa only [id_eq,add_zero] using ((tendsto_const_nhds (x := m)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0))).mul_const (cavityCoordinateVariation γ)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε h using estimate ε h

end Cowling
