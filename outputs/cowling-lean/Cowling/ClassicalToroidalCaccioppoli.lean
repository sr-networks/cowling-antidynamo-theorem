module

public import Cowling.ClassicalToroidalPowerBalance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Local second-order regularity of a scalar gives a locally continuously
differentiable Cartesian gradient. -/
theorem cartesian_gradient_c1_at {n : ℕ} {u : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (gradient u) x := by
  let e := (InnerProductSpace.toDual ℝ (E n)).symm
  have eq : gradient u = fun y => e (fderiv ℝ u y) := funext (fun y => by rw [←cartesian_gradient_dual]; exact (e.apply_symm_apply _).symm)
  rw [eq]
  exact e.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (h.fderiv_right (m := 1) (by decide))

/-- The actual toroidal evolution implies a differential power inequality
whenever the threshold bounds the prescribed wall values and the conductor
forcing at that time. The test has zero normal flux on every wall. -/
theorem PhysicalData.toroidal_power_energy_inequality (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity)
    (equation : d.ToroidalEquation) :
    ∃ M : ℝ, 0 < M ∧ ∀ {t a p : ℝ}, 0 < t → 0 < a → 2 ≤ p → ∀ R : ToroidalThresholdMagnitude a,
      (∀ x ∈ frontier d.conductor5, |d.qInterior t x| ≤ a) → (∀ x ∈ d.conductor5, |d.forcing5 t x| ≤ a) →
      let E₀ (s : ℝ) := ∫ x in d.conductor5, (R.value (d.qInterior s x))^p
      let U (x : E 5) := (R.value (d.qInterior t x))^(p/2)
      DifferentiableAt ℝ E₀ t ∧ deriv E₀ t+η₀*(∫ x in d.conductor5, ‖gradient U x‖^2) ≤ M*p^4*E₀ t := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨A⟩ := smooth_conductor_gauss_green ho geo.liftedBoundary hb
  let B := 9*k
  let M := B^2/η₀+(1+2*B)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) hc.bound_nonneg
  have hη₀ := hc.eta0_pos
  refine ⟨M,add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hη₀.le) (by positivity),?_⟩
  intro t a p ht ha hp R wall force E₀ U
  let z := d.qInterior t
  let η := d.eta t
  let Φ := fun s => (R.value s)^p
  let u := fun s => (R.value s)^(p/2)
  let v := fun x => deriv Φ (z x)*deriv (fun s => d.qInterior s x) t
  let D := fun x => η x*(deriv (deriv Φ) (z x)*‖gradient z x‖^2+deriv Φ (z x)*laplacian z x)+
    deriv Φ (z x)*inner ℝ (gradient z x) (gradient η x)
  let Γ := fun x => η x*deriv Φ (z x)*fderiv ℝ z x (A.normal x)
  obtain ⟨hΦ,hu,props⟩ := R.power_test ha hp
  have hz := reg.spatial t ht
  have hη : ContDiff ℝ 1 η := (hc.eta_c2 t ht.le).1.of_le (by decide)
  obtain ⟨vI,vtime⟩ := conductor_power_integral_time_derivative (z := d.qInterior) ho hb (a := t/2) (b := t+1)
    (by linarith : t/2 < t) (by linarith : t < t+1)
    (fun s hs x hx => reg.joint s ((half_pos ht).trans_le hs.1) x hx) (hΦ.of_le (by decide))
  change IntegrableOn v d.conductor5 at vI
  change HasDerivAt E₀ (∫ x in d.conductor5, v x) t at vtime
  obtain ⟨DI,_,green⟩ := A.nonlinear_diffusion_green ho hb hz hη hΦ
  change IntegrableOn D d.conductor5 at DI
  change (∫ x in d.conductor5, D x) = ∫ x, Γ x ∂(A.measure : Measure (E 5)) at green
  have zeroD : (∫ x in d.conductor5, D x) = 0 := green.trans (integral_eq_zero_of_ae (A.carried.mono (fun x hx => by
    change η x*deriv Φ (z x)*fderiv ℝ z x (A.normal x) = 0
    rw [show deriv Φ (z x) = 0 from (props _).2.2.2.2.1 (wall x hx),mul_zero,zero_mul])))
  have hU (x) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 U x := hu.contDiffAt.comp x (hz x hx)
  have UI : IntegrableOn (fun x => ‖gradient U x‖^2) d.conductor5 :=
    ((show ContinuousOn (fun x => ‖gradient U x‖^2) (closure d.conductor5) from fun x hx =>
      ((cartesian_gradient_c1_at (hU x hx)).continuousAt.norm.pow 2).continuousWithinAt).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have EI : IntegrableOn (fun x => Φ (z x)) d.conductor5 :=
    ((show ContinuousOn (fun x => Φ (z x)) (closure d.conductor5) from fun x hx =>
      (hΦ.continuous.continuousAt.comp (hz x hx).continuousAt).continuousWithinAt).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hp₁ : 1 ≤ p := by linarith
  have poly : B^2/η₀+p*(1+2*B) ≤ M*p^4 := by
    have pple : p ≤ p^4 := by simpa only [pow_one] using pow_le_pow_right₀ hp₁ (by decide : 1 ≤ 4)
    have p₄ := one_le_pow₀ hp₁ (n := 4)
    dsimp only [M]
    nlinarith only [mul_le_mul_of_nonneg_left p₄ (div_nonneg (sq_nonneg B) hη₀.le),
      mul_le_mul_of_nonneg_right pple (show 0 ≤ 1+2*B by positivity)]
  have point (x : E 5) (hx : x ∈ d.conductor5) : v x+η₀*‖gradient U x‖^2 ≤ D x+(M*p^4)*Φ (z x) := by
    have hx' := subset_closure hx
    have hdiv := cartesian_divergence_smul (hη.differentiable (by decide) x) ((cartesian_gradient_c1_at (hz x hx')).differentiableAt (by decide))
    change divergence (fun y => η y • gradient z y) x = η x*laplacian z x+inner ℝ (gradient z x) (gradient η x) at hdiv
    have eq := equation t ht x hx
    change deriv (fun s => d.qInterior s x) t-divergence (fun y => η y • gradient z y) x+
      dot (d.liftedVelocity t x) (gradient z x)+d.toroidalReaction t x*z x = d.forcing5 t x at eq
    rw [hdiv,←inner_eq_dot] at eq
    have data := d.toroidal_transport_bounds hc ht.le hx'
    have work := R.differential_density ha hp hη₀ ((hc.ellipticity t ht.le x hx').1) data.1 data.2 (force x hx)
      (g := gradient z x) (h := gradient η x) (z := z x) (l := laplacian z x)
      (vₜ := deriv (fun s => d.qInterior s x) t) (by change _ = η x*laplacian z x+_ - _ + _; linarith only [eq])
    have grad : gradient U x = deriv u (z x) • gradient z x :=
      cartesian_gradient_scalar_chain ((hz x hx').differentiableAt (by decide)) ((hu.differentiable (by decide) (z x)).hasDerivAt)
    rw [grad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    calc _ = (deriv Φ (z x)*deriv (fun s => d.qInterior s x) t)+η₀*(deriv u (z x))^2*‖gradient z x‖^2 := by dsimp only [v]; ring
         _ ≤ D x+(B^2/η₀+p*(1+2*B))*Φ (z x) := work
         _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right poly (Real.rpow_nonneg (ha.trans_le (R.floor _)).le p)) _
  have hi := integral_mono_ae (vI.add (UI.const_mul η₀)) (DI.add (EI.const_mul (M*p^4))) (ae_restrict_of_forall_mem ho.measurableSet point)
  change (∫ x in d.conductor5, v x+η₀*‖gradient U x‖^2) ≤ ∫ x in d.conductor5, D x+(M*p^4)*Φ (z x) at hi
  rw [integral_add vI (UI.const_mul η₀),integral_const_mul,integral_add DI (EI.const_mul (M*p^4)),integral_const_mul,zeroD,zero_add] at hi
  exact ⟨vtime.differentiableAt,vtime.deriv.symm ▸ hi⟩

end Cowling
