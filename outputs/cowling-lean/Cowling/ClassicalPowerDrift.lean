module

public import Cowling.ClassicalPoloidalPowerTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical drift, reaction and normal coefficient of the differentiated
poloidal equation have bounds determined by the interior spatial coefficients. -/
theorem PhysicalData.current_drift_bounds (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {t η₀ η₁ k : ℝ} (ht : 0 ≤ t)
    (hc : UniformSpatialBounds d η₀ η₁ k) :
    let η := d.eta t
    let V := d.liftedVelocity t
    (∀ x ∈ closure d.conductor5, ‖gradient η x - V x‖ ≤ 10*k ∧ |laplacian η x-2*d.a t x| ≤ 7*k) ∧
      ∀ x ∈ frontier d.conductor5, |fderiv ℝ η x (A.normal x)-inner ℝ (A.normal x) (V x)| ≤ 10*k := by
  intro η V
  have nb (v : E 5) (h : ∀ i, |v i| ≤ k) : ‖v‖ ≤ 5*k := by
    have hsq : ‖v‖^2 ≤ 5*k^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc _ ≤ ∑ _ : Fin 5, k^2 := Finset.sum_le_sum (fun i _ => by
                                  rw [←sq_abs (v i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
           _ = _ := by simp
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hc.bound_nonneg)).mp
    nlinarith only [hsq,sq_nonneg k]
  have bound (x : E 5) (hx : x ∈ closure d.conductor5) : ‖gradient η x-V x‖ ≤ 10*k := by
    have hv := nb (V x) (fun i => ((hc.velocity_c2 t ht i).2 x hx).1)
    have hn := nb (gradient η x) ((hc.eta_c2 t ht).2 x hx).2.1
    linarith only [norm_sub_le (gradient η x) (V x),hv,hn]
  refine ⟨fun x hx => ⟨bound x hx,?_⟩,fun x hx => ?_⟩
  · have hη := (hc.eta_c2 t ht).2 x hx
    have hl : |laplacian η x| ≤ 5*k := by
      calc _ ≤ ∑ i, |spatialPartial i (spatialPartial i η) x| := Finset.abs_sum_le_sum_abs _ _
           _ ≤ ∑ _ : Fin 5, k := Finset.sum_le_sum (fun i _ => hη.2.2 i i)
           _ = _ := by simp
    have ha := ((hc.a_c2 t ht).2 x hx).1
    exact (abs_sub _ _).trans (by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; linarith only [hl,ha])
  · let y : ↥(frontier d.conductor5) := ⟨x,hx⟩
    have hn : ‖A.normal x‖ = 1 := (congrArg norm (A.normal_eq y)).trans (smooth_wall_normal_ray geo.liftedBoundary y).1
    have eq : fderiv ℝ η x (A.normal x) = inner ℝ (A.normal x) (gradient η x) := by
      rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,real_inner_comm]
    rw [eq,←inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans ((hn ▸ by simpa only [one_mul] using bound x (frontier_subset_closure hx)))

/-- The signed reaction work is bounded by the regularized volume density with
a single factor of the exponent. The same inequality applies to the wall coefficient. -/
theorem moser_power_reaction_cost {ε p c B : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (hc : |c| ≤ B) (s : ℝ) :
    |deriv (moserPower ε p) s*(c*s)| ≤ B*p*moserPower ε p s := by
  rw [show deriv (moserPower ε p) s*(c*s) = c*(s*deriv (moserPower ε p) s) by ring,abs_mul,mul_assoc]
  exact mul_le_mul hc (moser_power_slope hε hp s) (abs_nonneg _) ((abs_nonneg c).trans hc)

/-- Diffusion absorbs the signed first-order drift. The coefficient left on
the regularized density is independent of the power exponent. -/
theorem moser_power_drift_cost {n : ℕ} {ε p η η₀ B : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (hη₀ : 0 < η₀) (hη : η₀ ≤ η) (s : ℝ) (v y : E n) (hb : ‖v‖ ≤ B) :
    let Φ := moserPower ε p
    let U := moserPower ε (p/2)
    deriv Φ s*inner ℝ v y+η₀*‖deriv U s • y‖^2 ≤
      η*deriv (deriv Φ) s*‖y‖^2+(B^2/η₀)*Φ s := by
  intro Φ U
  have hU : 0 ≤ U s := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  have hΦ : Φ s = (U s)^2 := by
    dsimp only [Φ,U,moserPower]
    rw [←Real.rpow_two ((s^2+ε^2)^((p/2)/2)),←Real.rpow_mul (add_nonneg (sq_nonneg s) (sq_nonneg ε))]
    congr 1
    ring
  let X := ‖deriv U s • y‖
  have hX : X = |deriv U s| * ‖y‖ := norm_smul ..
  have hdr : deriv Φ s*inner ℝ v y ≤ 2*B*U s*X := by
    rw [show deriv Φ s = _ from moser_power_sqrt_deriv hε p s,hX]
    have hnorm := (abs_real_inner_le_norm v y).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have hh : deriv U s*inner ℝ v y ≤ |deriv U s| * (B*‖y‖) := by
      calc _ ≤ |deriv U s*inner ℝ v y| := le_abs_self _
           _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
    calc (2*U s*deriv U s)*inner ℝ v y = (2*U s)*(deriv U s*inner ℝ v y) := by ring
         _ ≤ (2*U s)*(|deriv U s| * (B*‖y‖)) := mul_le_mul_of_nonneg_left hh (by positivity)
         _ = _ := by ring
  have hsq : 2*B*U s*X ≤ η₀*X^2+(B^2/η₀)*(U s)^2 := by
    apply (le_of_mul_le_mul_left (a := η₀) _ hη₀)
    have he : η₀*(η₀*X^2+(B^2/η₀)*(U s)^2) = (η₀*X)^2+(B*U s)^2 := by field_simp
    rw [he]
    nlinarith only [sq_nonneg (η₀*X-B*U s)]
  have hdiff : 2*η₀*X^2 ≤ η*deriv (deriv Φ) s*‖y‖^2 := by
    have hh := moser_power_diffusion_lower hε hp s
    have he := mul_le_mul_of_nonneg_right (mul_le_mul hη hh (by positivity) (hη₀.le.trans hη)) (sq_nonneg ‖y‖)
    rw [hX,mul_pow,sq_abs]
    linarith only [he]
  change deriv Φ s*inner ℝ v y+η₀*X^2 ≤ _
  rw [hΦ]
  linarith only [hdr,hsq,hdiff]

end Cowling
