module

public import Cowling.ClassicalToroidalPowerTest
public import Cowling.ClassicalToroidalWindowData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The bounded lifted velocity and the bounded toroidal reaction follow
directly from the stated spatial bounds on the physical coefficients. -/
theorem PhysicalData.toroidal_transport_bounds (d : PhysicalData) {η₀ η₁ k t : ℝ}
    (hc : UniformSpatialBounds d η₀ η₁ k) (ht : 0 ≤ t) {x : E 5} (hx : x ∈ closure d.conductor5) :
    ‖d.liftedVelocity t x‖ ≤ 9*k ∧ |d.toroidalReaction t x| ≤ 9*k := by
  let V := d.liftedVelocity t
  have hw (i : Fin 5) := (hc.velocity_c2 t ht i).2 x hx
  have hsq : ‖V x‖^2 ≤ 5*k^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc _ ≤ ∑ _ : Fin 5, k^2 := Finset.sum_le_sum (fun i _ => by
      rw [←sq_abs (V x i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i).1 2)
         _ = _ := by simp
  have div : |divergence V x| ≤ 5*k := by
    calc _ ≤ ∑ i : Fin 5, |spatialPartial i (fun y => V y i) x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : Fin 5, k := Finset.sum_le_sum (fun i _ => (hw i).2.1 i)
         _ = _ := by simp
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hc.bound_nonneg)).mp
    nlinarith only [hsq,sq_nonneg k]
  · have h₁ := (hc.a_c2 t ht).2 x hx |>.1
    have h₂ := hc.eta_axis_quotient t ht x hx
    have two (s : ℝ) (h : |s| ≤ k) : |2*s| ≤ 2*k := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add div (two _ h₁))) (two _ h₂))).trans_eq (by ring)

/-- After the toroidal equation has been tested with the convex power, its
diffusion absorbs the drift. A bound on the forcing by the wall threshold
gives a volume cost linear in the exponent. -/
theorem ToroidalThresholdMagnitude.differential_density {a : ℝ} (R : ToroidalThresholdMagnitude a)
    (ha : 0 < a) {p η₀ η B c f z l vₜ : ℝ} (hp : 2 ≤ p) (hη₀ : 0 < η₀) (hη : η₀ ≤ η)
    {g h V : E 5} (hV : ‖V‖ ≤ B) (hc : |c| ≤ B) (hf : |f| ≤ a)
    (heq : vₜ = η*l+inner ℝ g h-inner ℝ V g+(f-c*z)) :
    let Φ := fun s => (R.value s)^p
    let U := fun s => (R.value s)^(p/2)
    deriv Φ z*vₜ+η₀*(deriv U z)^2*‖g‖^2 ≤
      η*(deriv (deriv Φ) z*‖g‖^2+deriv Φ z*l)+deriv Φ z*inner ℝ g h+
        (B^2/η₀+p*(1+2*B))*Φ z := by
  intro Φ U
  obtain ⟨sqU,u₀,chain,curv,_,work⟩ := (R.power_test ha hp).2.2 z
  let X := |deriv U z| * ‖g‖
  have hX : 0 ≤ X := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hB := (norm_nonneg V).trans hV
  have cost : 2*U z*B*X ≤ η₀*X^2+(B^2/η₀)*(U z)^2 := by
    apply le_of_mul_le_mul_left (a := η₀) _ hη₀
    have he : η₀*(η₀*X^2+(B^2/η₀)*(U z)^2) = (η₀*X)^2+(B*U z)^2 := by field_simp
    rw [he]
    nlinarith only [sq_nonneg (η₀*X-B*U z)]
  have hn := (abs_real_inner_le_norm V g).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have drift : -(deriv Φ z*inner ℝ V g) ≤ 2*U z*B*X := by
    apply (neg_le_abs _).trans
    rw [abs_mul,chain,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) u₀)]
    calc _ ≤ ((2*U z)*|deriv U z|)*(B*‖g‖) :=
           mul_le_mul_of_nonneg_left hn (mul_nonneg (mul_nonneg (by norm_num) u₀) (abs_nonneg _))
         _ = _ := by dsimp only [X]; ring
  have diss := mul_le_mul_of_nonneg_right
    (mul_le_mul hη curv (mul_nonneg (by norm_num) (sq_nonneg (deriv U z))) (hη₀.le.trans hη)) (sq_nonneg ‖g‖)
  change η₀*(2*(deriv U z)^2)*‖g‖^2 ≤ η*deriv (deriv Φ) z*‖g‖^2 at diss
  have cost' := drift.trans cost
  rw [sqU,show X^2 = (deriv U z)^2*‖g‖^2 by dsimp only [X]; rw [mul_pow,sq_abs]] at cost'
  have fw := (le_abs_self _).trans (work hf hc)
  change deriv Φ z*(f-c*z) ≤ p*(1+2*B)*Φ z at fw
  rw [heq]
  linarith only [diss,cost',fw]

/-- The local classical hypotheses used to test the toroidal equation
require two conductor-side spatial derivatives and a joint first derivative
at each positive time. Their size need not be uniform. -/
structure PhysicalData.ToroidalPowerRegularity (d : PhysicalData) : Prop where
  spatial : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.qInterior t) x
  joint : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 1
    (fun q : ℝ × E 5 => d.qInterior q.1 q.2) (t,x)

end Cowling
