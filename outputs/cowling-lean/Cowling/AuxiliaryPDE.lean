module

public import Cowling.Model
public import Cowling.AuxiliaryCounterexample

@[expose] public section

/-!
# A concrete growing five-dimensional auxiliary solution

This file uses the actual spatial Fréchet derivatives and divergence from
`Cowling.Model`. The solution is spatially constant, its diffusion flux has
zero divergence, and every spatial normal derivative is zero. The reaction
coefficient is the explicit smooth extension of twice the radial diffusivity
derivative quotient checked in `Cowling.AuxiliaryCounterexample`.

The Cartesian derivative quotient and its identification with
`PhysicalData.etaRadialQuotient` are also checked. Verification of the full
geometric and regularity hypotheses of a particular published auxiliary
theorem is not claimed here.
-/

noncomputable section

namespace Cowling.AuxiliaryPDE

/-- The five-dimensional profile is constant in its spatial argument. -/
def p5 (α t : ℝ) (_x : E 5) : ℝ := auxiliaryProfile α t

/-- The lifted diffusivity is quadratic in the cylindrical radius. -/
def eta5 (η₀ α : ℝ) (x : E 5) : ℝ :=
  radialDiffusivity η₀ α (rho5 x)

/-- The reaction uses the explicit smooth extension of the radial quotient. -/
def reaction5 (α : ℝ) (x : E 5) : ℝ :=
  2 * radialDerivativeRatio α (rho5 x)

/-- The extended reaction coefficient equals `4 * α` at every spatial point. -/
theorem reaction5_eq (α : ℝ) (x : E 5) : reaction5 α x = 4 * α := by
  dsimp [reaction5, radialDerivativeRatio]
  ring

/-- Every actual Cartesian partial derivative of the profile is zero. -/
theorem partial_p5 (α t : ℝ) (i : Fin 5) (x : E 5) :
    spatialPartial i (p5 α t) x = 0 := by
  exact auxiliaryProfile_spatial_derivative_zero α t x (EuclideanSpace.single i 1)

/-- The actual spatial gradient is zero. -/
theorem gradient_p5 (α t : ℝ) (x : E 5) : gradient (p5 α t) x = 0 := by
  ext i
  exact partial_p5 α t i x

/-- The actual divergence of the zero spatial vector field is zero. -/
theorem divergence_zero (x : E 5) :
    divergence (fun _ : E 5 => (0 : E 5)) x = 0 := by
  simp [divergence, spatialPartial]

/-- The diffusivity times the actual gradient has zero actual divergence. -/
theorem divergence_eta_gradient_p5 (η₀ α t : ℝ) (x : E 5) :
    divergence (fun y => eta5 η₀ α y • gradient (p5 α t) y) x = 0 := by
  have hfield :
      (fun y => eta5 η₀ α y • gradient (p5 α t) y) =
        (fun _ : E 5 => (0 : E 5)) := by
    funext y
    rw [gradient_p5]
    simp
  rw [hfield]
  exact divergence_zero x

/-- The profile satisfies the actual divergence-form reaction diffusion equation. -/
theorem p5_solves_auxiliaryEquation (η₀ α t : ℝ) (x : E 5) :
    deriv (fun s => p5 α s x) t =
      divergence (fun y => eta5 η₀ α y • gradient (p5 α t) y) x +
        reaction5 α x * p5 α t x := by
  rw [divergence_eta_gradient_p5, reaction5_eq]
  change deriv (auxiliaryProfile α) t = 0 + 4 * α * auxiliaryProfile α t
  simpa using auxiliaryProfile_deriv α t

/-- Every actual spatial directional derivative is zero, for any proposed normal. -/
theorem p5_neumann_zero (α t : ℝ) (x n : E 5) :
    (fderiv ℝ (p5 α t) x) n = 0 := by
  exact auxiliaryProfile_spatial_derivative_zero α t x n

/-- The initial spatial profile is identically one. -/
@[simp] theorem p5_initial (α : ℝ) (x : E 5) : p5 α 0 x = 1 := by
  simp [p5]

/-- The profile is strictly positive at every space-time point. -/
theorem p5_pos (α t : ℝ) (x : E 5) : 0 < p5 α t x :=
  auxiliaryProfile_pos α t

/-- No nonempty spatial domain admits a uniform future space-time upper bound. -/
theorem p5_no_uniform_upper_bound {α : ℝ} (hα : 0 < α)
    (G : Set (E 5)) (hG : G.Nonempty) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ G, p5 α t x ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨x, hx⟩ := hG
  obtain ⟨t, ht, hCt⟩ := auxiliaryProfile_exceeds hα C
  exact (not_le_of_gt hCt) (hC t ht x hx)

/-- The lifted diffusivity is positive if its base is positive and `α` is nonnegative. -/
theorem eta5_pos {η₀ α : ℝ} (hη₀ : 0 < η₀) (hα : 0 ≤ α) (x : E 5) :
    0 < eta5 η₀ α x :=
  radialDiffusivity_pos hη₀ hα (rho5 x)

/-- The positive base is a uniform lower bound for the lifted diffusivity. -/
theorem eta5_lower_bound {η₀ α : ℝ} (hα : 0 ≤ α) (x : E 5) :
    η₀ ≤ eta5 η₀ α x :=
  le_radialDiffusivity hα (rho5 x)

/-- The squared lifted cylindrical radius is nonnegative. -/
theorem rhoSquared5_nonneg (x : E 5) : 0 ≤ rhoSquared5 x := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Squaring the lifted cylindrical radius recovers its defining quadratic sum. -/
theorem rho5_sq (x : E 5) : rho5 x ^ 2 = rhoSquared5 x := by
  exact Real.sq_sqrt (rhoSquared5_nonneg x)

/-- The apparently radial diffusivity is an actual Cartesian polynomial. -/
theorem eta5_eq_quadratic (η₀ α : ℝ) (x : E 5) :
    eta5 η₀ α x = η₀ + α * rhoSquared5 x := by
  unfold eta5 radialDiffusivity
  rw [rho5_sq]

/-- The Cartesian polynomial diffusivity is smooth even on the axis. -/
theorem eta5_contDiff (η₀ α : ℝ) : ContDiff ℝ ⊤ (eta5 η₀ α) := by
  have hfun : eta5 η₀ α = (fun x : E 5 => η₀ + α * rhoSquared5 x) := by
    funext x
    exact eta5_eq_quadratic η₀ α x
  rw [hfun]
  unfold rhoSquared5
  have hcoord (i : Fin 4) :
      ContDiff ℝ ⊤ (fun x : E 5 => x i.castSucc) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff
  have hsum : ContDiff ℝ ⊤ (fun x : E 5 =>
      ∑ i : Fin 4, x i.castSucc ^ 2) := by
    simpa using ContDiff.sum (s := Finset.univ) (fun i _ => (hcoord i).pow 2)
  exact contDiff_const.add (contDiff_const.mul hsum)

/-- This continuous linear map is the Cartesian derivative of the diffusivity. -/
def etaDerivative5 (α : ℝ) (x : E 5) : E 5 →L[ℝ] ℝ :=
  α • ∑ i : Fin 4, (2 * x i.castSucc) • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc

/-- The derivative of the Cartesian polynomial is computed using actual Fréchet derivatives. -/
theorem eta5_hasFDerivAt (η₀ α : ℝ) (x : E 5) :
    HasFDerivAt (eta5 η₀ α) (etaDerivative5 α x) x := by
  have hcoord (i : Fin 4) :
      HasFDerivAt (fun y : E 5 => y i.castSucc ^ 2)
        ((2 * x i.castSucc) • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc) x := by
    simpa [EuclideanSpace.coe_proj, two_nsmul, two_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).hasFDerivAt (x := x)).pow 2
  have hsum : HasFDerivAt (fun y : E 5 => rhoSquared5 y)
      (∑ i : Fin 4, (2 * x i.castSucc) • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc) x := by
    simpa [rhoSquared5] using HasFDerivAt.fun_sum
      (u := Finset.univ) (fun i _ => hcoord i)
  have hfun : eta5 η₀ α = (fun y : E 5 => η₀ + α * rhoSquared5 y) := by
    funext y
    exact eta5_eq_quadratic η₀ α y
  rw [hfun]
  exact (hsum.const_mul α).const_add η₀

/-- Each of the first four Cartesian partials has the expected polynomial value. -/
theorem eta5_spatialPartial (η₀ α : ℝ) (i : Fin 4) (x : E 5) :
    spatialPartial i.castSucc (eta5 η₀ α) x = 2 * α * x i.castSucc := by
  unfold spatialPartial
  rw [(eta5_hasFDerivAt η₀ α x).fderiv]
  fin_cases i <;>
    simp [etaDerivative5, Fin.sum_univ_succ, EuclideanSpace.proj,
      EuclideanSpace.single] <;> ring

/-- The Cartesian second derivative used at the axis equals the extended quotient. -/
theorem eta5_axis_second_partial (η₀ α : ℝ) (x : E 5) :
    spatialPartial 0 (spatialPartial 0 (eta5 η₀ α)) x = 2 * α := by
  have hfirst : spatialPartial 0 (eta5 η₀ α) =
      (fun y : E 5 => 2 * α * y 0) := by
    funext y
    exact eta5_spatialPartial η₀ α (0 : Fin 4) y
  rw [hfirst]
  unfold spatialPartial
  have hlinear : HasFDerivAt (fun y : E 5 => 2 * α * y 0)
      ((2 * α) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) x := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt
        (x := x)).const_mul (2 * α)
  rw [hlinear.fderiv]
  simp [EuclideanSpace.proj, EuclideanSpace.single]

/-- The radial Euler derivative is twice `α` times the squared cylindrical radius. -/
theorem radialEuler_eta5 (η₀ α : ℝ) (x : E 5) :
    radialEuler (eta5 η₀ α) x = 2 * α * rhoSquared5 x := by
  unfold radialEuler rhoSquared5
  simp_rw [eta5_spatialPartial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- This quotient uses exactly the Cartesian axis extension specified in the model. -/
def etaQuotient5 (η₀ α : ℝ) (x : E 5) : ℝ :=
  if rhoSquared5 x = 0 then
    spatialPartial 0 (spatialPartial 0 (eta5 η₀ α)) x
  else radialEuler (eta5 η₀ α) x / rhoSquared5 x

/-- The actual Cartesian quotient equals the explicit radial extension everywhere. -/
theorem etaQuotient5_eq (η₀ α : ℝ) (x : E 5) :
    etaQuotient5 η₀ α x = 2 * α := by
  by_cases hx : rhoSquared5 x = 0
  · simp [etaQuotient5, hx, eta5_axis_second_partial]
  · simp only [etaQuotient5, hx, ite_false, radialEuler_eta5]
    field_simp [hx]

/-- The computed Cartesian quotient agrees with the coefficient specified in the model. -/
theorem physicalData_etaRadialQuotient_eq (d : PhysicalData) (t η₀ α : ℝ)
    (hη : d.eta t = eta5 η₀ α) (x : E 5) :
    d.etaRadialQuotient t x = 2 * α := by
  unfold PhysicalData.etaRadialQuotient
  rw [hη]
  exact etaQuotient5_eq η₀ α x

/-- The reaction is twice the actual Cartesian derivative quotient, including the axis. -/
theorem reaction5_eq_cartesianQuotient (η₀ α : ℝ) (x : E 5) :
    reaction5 α x = 2 * etaQuotient5 η₀ α x := by
  rw [reaction5_eq, etaQuotient5_eq]
  ring

/-- The auxiliary PDE can be written with the actual Cartesian quotient coefficient. -/
theorem p5_solves_cartesianAuxiliaryEquation (η₀ α t : ℝ) (x : E 5) :
    deriv (fun s => p5 α s x) t =
      divergence (fun y => eta5 η₀ α y • gradient (p5 α t) y) x +
        2 * etaQuotient5 η₀ α x * p5 α t x := by
  rw [← reaction5_eq_cartesianQuotient]
  exact p5_solves_auxiliaryEquation η₀ α t x

/-- A cylindrical-radius bound gives a uniform upper diffusivity bound. -/
theorem eta5_upper_bound {η₀ α R : ℝ} (hα : 0 ≤ α)
    (x : E 5) (hx : rhoSquared5 x ≤ R ^ 2) :
    eta5 η₀ α x ≤ η₀ + α * R ^ 2 := by
  rw [eta5_eq_quadratic]
  linarith [mul_le_mul_of_nonneg_left hx hα]

end Cowling.AuxiliaryPDE
