module

public import Cowling.ClassicalPowerDrift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These local hypotheses justify differentiating the poloidal equation twice in space
and integrating its nonlinear test at one positive time. The fourth spatial derivatives
on the conductor side and the mixed derivatives with one time differentiation carry no uniform size requirement. -/
structure PhysicalData.CurrentSliceRegularity (d : PhysicalData) (t : ℝ) : Prop where
  positive : 0 < t
  wall : d.PoloidalWallSmoothness t
  spatial : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 4 (d.wInterior t) x
  joint : ∃ a b : ℝ, a < t ∧ t < b ∧ ∀ s ∈ Icc a b, ∀ x ∈ closure d.conductor5,
    SpatialTimeThreeAt (fun m : ℝ × E 5 => d.wInterior m.1 m.2) (s,x)
  vacuum : ∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)
  far : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)
  timeFar : Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)

/-- These are the conductor-side spatial derivatives and the compact time slab
used when integrating the nonlinear current equation. -/
structure PhysicalData.InteriorCurrentSlice (d : PhysicalData) (t : ℝ) : Prop where
  positive : 0 < t
  spatial : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 4 (d.wInterior t) x
  joint : ∃ a b : ℝ, a < t ∧ t < b ∧ ∀ s ∈ Icc a b, ∀ x ∈ closure d.conductor5,
    SpatialTimeThreeAt (fun m : ℝ × E 5 => d.wInterior m.1 m.2) (s,x)

theorem PhysicalData.CurrentSliceRegularity.interiorSlice {d : PhysicalData} {t : ℝ} (h : d.CurrentSliceRegularity t) :
    d.InteriorCurrentSlice t := ⟨h.positive,h.spatial,h.joint⟩

/-- At one time and exponent, these are the integrability and signed work
bounds for the actual bulk forcing, the vacuum normal density, and the
remaining wall forcing in the differentiated current equation. -/
def PhysicalData.PoloidalTestWork (d : PhysicalData) {hw : SmoothBoundary d.conductor5}
    (A : ConductorWallArea d.conductor5 hw) (k B D t ε p : ℝ) (N : E 5 → ℝ) : Prop :=
  let z := laplacian (d.wInterior t)
  let Φ := moserPower ε p
  let R := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
  let c (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x)
  let g (x : E 5) := d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x-N x
  let bulk (x : E 5) := deriv Φ (z x)*R x
  let face (x : E 5) := deriv Φ (z x)*g x
  let vac (x : E 5) := deriv Φ (z x)*N x
  let μ := volume.restrict d.conductor5
  let ν : Measure (E 5) := A.measure
  let E₀ := ∫ x, Φ (z x) ∂μ
  let EΓ := ∫ x, Φ (z x) ∂ν
  Integrable bulk μ ∧ Integrable face ν ∧ Integrable vac ν ∧
    |∫ x, bulk x ∂μ| + |∫ x, face x ∂ν| ≤ (1+B*k)*p*((p+1)*E₀+(p-1)*EΓ) ∧
    (∫ x, vac x ∂ν) ≤ D*k*(p+1)*EΓ

/-- The bulk differential energy estimate uses the current derivatives on the conductor side. -/
theorem PhysicalData.poloidal_energy_from_interior_test_work (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (he : d.PoloidalEquation) {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t ε p : ℝ}, d.InteriorCurrentSlice t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let μ := volume.restrict d.conductor5
      let ν : Measure (E 5) := A.measure
      let E₀ (s : ℝ) := ∫ x, Φ (z s x) ∂μ
      let EΓ := ∫ x, Φ (z t x) ∂ν
      ∀ N : E 5 → ℝ, d.PoloidalTestWork A k B D t ε p N →
        deriv E₀ t+η₀*(∫ x, ‖gradient U x‖^2 ∂μ) ≤ C*p^2*(E₀ t+EΓ) := by
  let K := 1+B*k
  let T := (10*k)^2/η₀
  let C := 2*K+T+17*k+2*(D*k)
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hB.le hc.bound_nonneg)
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hc.eta0_pos.le
  have hDk := mul_nonneg hD hc.bound_nonneg
  refine ⟨C,by dsimp [C]; linarith only [hK,hT,hDk,hc.bound_nonneg],?_⟩
  intro t ε p hr hε hp z Φ U μ ν E₀ EΓ Hn work
  have ht := hr.positive
  have hG := d.lifted_conductor_open_bounded geo
  let G := d.conductor5
  let η := d.eta t
  let V := d.liftedVelocity t
  let F := poloidalLaplacianForcing V (d.a t) (d.wInterior t)
  let Z := z t
  let Bv (x : E 5) := gradient η x-V x
  let reaction (x : E 5) := laplacian η x-2*d.a t x
  let c (x : E 5) := fderiv ℝ η x (A.normal x)-inner ℝ (A.normal x) (V x)
  let g (x : E 5) := η x*fderiv ℝ Z x (A.normal x)+c x*Z x-Hn x
  let P (x : E 5) := deriv Φ (Z x)*(F x+inner ℝ (Bv x) (gradient Z x)+reaction x*Z x)
  let S (x : E 5) := deriv Φ (Z x)*(Hn x+g x-c x*Z x)
  let R (x : E 5) := deriv Φ (Z x)*deriv (fun s => z s x) t
  let J (x : E 5) := ‖gradient U x‖^2
  let Q (x : E 5) := η x*deriv (deriv Φ) (Z x)*‖gradient Z x‖^2
  let bulk (x : E 5) := deriv Φ (Z x)*F x
  let face (x : E 5) := deriv Φ (Z x)*g x
  let vac (x : E 5) := deriv Φ (Z x)*Hn x
  let density (x : E 5) := Φ (Z x)
  let U₀ := moserPower ε (p/2)
  obtain ⟨a,b,ha,hb,hjoint⟩ := hr.joint
  have htt : t ∈ Icc a b := ⟨ha.le,hb.le⟩
  have φreg : ContDiff ℝ ∞ Φ := moser_power_smooth hε p
  have ureg : ContDiff ℝ ∞ U₀ := moser_power_smooth hε (p/2)
  have hZ (x : E 5) (hx : x ∈ closure G) : ContDiffAt ℝ 2 Z x := ContDiffAt.sum (fun i _ =>
    cartesian_partial_regular (cartesian_partial_regular (hr.spatial x hx) (m := 3) (by decide) i) (m := 2) (by decide) i)
  have zc : ContinuousOn Z (closure G) := fun x hx => (hZ x hx).continuousAt.continuousWithinAt
  have dU (x : E 5) (hx : x ∈ closure G) : gradient U x = deriv U₀ (Z x) • gradient Z x :=
    cartesian_gradient_scalar_chain ((hZ x hx).differentiableAt (by decide)) ((ureg.differentiable (by simp) _).hasDerivAt)
  have hGn {f : E 5 → ℝ} {x : E 5} (hh : ContDiffAt ℝ 1 f x) : ContinuousAt (gradient f) x := by
    have eqn : gradient f = (InnerProductSpace.toDual ℝ (E 5)).symm ∘ fderiv ℝ f := funext
      (fun y => (InnerProductSpace.toDual ℝ (E 5)).eq_symm_apply.mpr (cartesian_gradient_dual f y))
    rw [eqn]
    exact (InnerProductSpace.toDual ℝ (E 5)).symm.continuous.continuousAt.comp (hh.fderiv_right (m := 0) (by decide)).continuousAt
  have intG {f : E 5 → ℝ} (hf : ContinuousOn f (closure G)) : Integrable f μ :=
    (hf.integrableOn_compact (μ := volume) hG.2.isCompact_closure).mono_set subset_closure
  have intΓ {f : E 5 → ℝ} (hf : ContinuousOn f (frontier G)) : Integrable f ν := by
    have hΓ := hG.2.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := G))
    have hν : ν.restrict (frontier G) = ν := Measure.restrict_eq_self_of_ae_mem A.carried
    exact hν ▸ hf.integrableOn_compact (μ := ν) hΓ
  have hcφ : ContinuousOn density (closure G) := φreg.continuous.comp_continuousOn zc
  have hEI := intG hcφ
  have hΓI := intΓ (hcφ.mono frontier_subset_closure)
  have hJI : Integrable J μ := intG (fun x hx => ((hGn (((ureg.of_le (by simp) : ContDiff ℝ 1 U₀).contDiffAt).comp x ((hZ x hx).of_le (by decide)))).norm.pow 2).continuousWithinAt)
  have hcc : Continuous (deriv (deriv Φ)) :=
    ((contDiff_infty_iff_deriv.mp φreg).2.continuous_deriv (by simp))
  have hQI : Integrable Q μ := intG (fun x hx => ((((hc.eta_c2 t ht.le).1.continuous.continuousAt.mul
    (hcc.continuousAt.comp (hZ x hx).continuousAt)).mul ((hGn ((hZ x hx).of_le (by decide))).norm.pow 2))).continuousWithinAt)
  obtain ⟨hRate,hdt⟩ := poloidal_power_integral_time_derivative hG.1 hG.2 ha hb hjoint (φreg.of_le (by simp))
  have hdE : deriv E₀ t = ∫ x, R x ∂μ := hdt.deriv
  obtain ⟨_,hP,hS,bal⟩ := d.poloidal_current_balance_with_density geo A ht he hc hr.spatial
    (fun x hx => hjoint t htt x (subset_closure hx)) Hn (φreg.of_le (by simp))
  change Integrable P μ at hP
  change Integrable S ν at hS
  change Integrable R μ at hRate
  change (∫ x, R x+Q x ∂μ) = (∫ x, P x ∂μ)+(∫ x, S x ∂ν) at bal
  rw [integral_add hRate hQI,←hdE] at bal
  obtain ⟨hiF,hig,hvac,hwork,hconv⟩ := work
  change Integrable bulk μ at hiF
  change Integrable face ν at hig
  change Integrable vac ν at hvac
  change |∫ x, bulk x ∂μ| + |∫ x, face x ∂ν| ≤ K*p*((p+1)*E₀ t+(p-1)*EΓ) at hwork
  change (∫ x, vac x ∂ν) ≤ D*k*(p+1)*EΓ at hconv
  obtain ⟨hco,hn⟩ := d.current_drift_bounds geo A ht.le hc
  have hbulk : (∫ x, P x ∂μ)+η₀*(∫ x, J x ∂μ) ≤
      (∫ x, Q x ∂μ)+(∫ x, bulk x ∂μ)+(T+7*k*p)*E₀ t := by
    have H' : (∫ x, P x+η₀*J x ∂μ) ≤ ∫ x, (Q x+bulk x)+(T+7*k*p)*density x ∂μ := by
      apply integral_mono_ae (hP.add (hJI.const_mul η₀)) ((hQI.add hiF).add (hEI.const_mul _))
      apply ae_restrict_of_forall_mem hG.1.measurableSet
      intro x hx
      have hcx := hco x (subset_closure hx)
      have drift := moser_power_drift_cost hε hp hc.eta0_pos (hc.ellipticity t ht.le x (subset_closure hx)).1
        (Z x) (Bv x) (gradient Z x) hcx.1
      have react := (le_abs_self _).trans (moser_power_reaction_cost hε hp hcx.2 (Z x))
      change deriv Φ (Z x)*inner ℝ (Bv x) (gradient Z x)+η₀*‖deriv U₀ (Z x) • gradient Z x‖^2 ≤ Q x+T*density x at drift
      change deriv Φ (Z x)*(reaction x*Z x) ≤ (7*k)*p*density x at react
      change P x+η₀*J x ≤ Q x+bulk x+(T+7*k*p)*density x
      dsimp only [P,J,bulk]
      rw [dU x (subset_closure hx)]
      linarith only [drift,react]
    have hplus : Integrable (fun x => Q x+bulk x) μ := hQI.add hiF
    rw [integral_add hP (hJI.const_mul η₀),integral_add hplus (hEI.const_mul (T+7*k*p)),integral_add hQI hiF,integral_const_mul,integral_const_mul] at H'
    exact H'
  have hwall : (∫ x, S x ∂ν) ≤ (∫ x, face x ∂ν)+(∫ x, vac x ∂ν)+(10*k*p)*EΓ := by
    have H' : (∫ x, S x ∂ν) ≤ ∫ x, (face x+vac x)+(10*k*p)*density x ∂ν := by
      apply integral_mono_ae hS ((hig.add hvac).add (hΓI.const_mul _))
      filter_upwards [A.carried] with x hx
      have h := moser_power_reaction_cost hε hp (hn x hx) (Z x)
      have hr' : -(deriv Φ (Z x)*(c x*Z x)) ≤ 10*k*p*density x := (neg_le_abs _).trans h
      change S x ≤ (face x+vac x)+(10*k*p)*density x
      dsimp only [S,face,vac]
      linarith only [hr']
    change (∫ x, S x ∂ν) ≤ ∫ x, (face x+vac x)+(10*k*p)*density x ∂ν at H'
    have hplus : Integrable (fun x => face x+vac x) ν := hig.add hvac
    rw [integral_add hplus (hΓI.const_mul (10*k*p)),integral_add hig hvac,integral_const_mul] at H'
    exact H'
  have epos : 0 ≤ E₀ t := integral_nonneg (fun x => Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
  have bpos : 0 ≤ EΓ := integral_nonneg (fun x => Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)
  have sumBound : deriv E₀ t+η₀*(∫ x, J x ∂μ) ≤ K*p*((p+1)*E₀ t+(p-1)*EΓ)+
      (T+7*k*p)*E₀ t+(D*k*(p+1)+10*k*p)*EΓ := by
    linarith only [bal,hbulk,hwall,hconv,hwork,le_abs_self (∫ x, bulk x ∂μ),le_abs_self (∫ x, face x ∂ν)]
  have hp1 : 1 ≤ p := by linarith
  have hpp : p ≤ p^2 := by nlinarith only [mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr hp1)]
  have h1 : 1 ≤ p^2 := hp1.trans hpp
  have h₁ : K*p*(p+1)+(T+7*k*p) ≤ C*p^2 := by
    dsimp only [C]
    nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr hpp),mul_nonneg hT (sub_nonneg.mpr h1),
      mul_nonneg hc.bound_nonneg (sub_nonneg.mpr hpp),mul_nonneg hc.bound_nonneg (sq_nonneg p),mul_nonneg hDk (sq_nonneg p)]
  have h₂ : K*p*(p-1)+(D*k*(p+1)+10*k*p) ≤ C*p^2 := by
    dsimp only [C]
    nlinarith only [mul_nonneg hK.le (sq_nonneg p),mul_nonneg hK.le (show 0 ≤ p by linarith),
      mul_nonneg hT (sq_nonneg p),mul_nonneg hc.bound_nonneg (sub_nonneg.mpr hpp),mul_nonneg hc.bound_nonneg (sq_nonneg p),
      mul_nonneg hDk (sub_nonneg.mpr hpp),mul_nonneg hDk (sub_nonneg.mpr h1)]
  exact sumBound.trans (by linarith only [mul_le_mul_of_nonneg_right h₁ epos,mul_le_mul_of_nonneg_right h₂ bpos])

/-- Before applying the geometric trace inequality, the nonlinear current-energy
derivative and its positive bulk dissipation are controlled by the sum of the
conductor and wall energies. The coefficient grows quadratically in the exponent
and is uniform over positive times and regularizations. -/
theorem PhysicalData.poloidal_energy_from_test_work (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (he : d.PoloidalEquation) {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t ε p : ℝ}, d.CurrentSliceRegularity t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let μ := volume.restrict d.conductor5
      let ν : Measure (E 5) := A.measure
      let E₀ (s : ℝ) := ∫ x, Φ (z s x) ∂μ
      let EΓ := ∫ x, Φ (z t x) ∂ν
      ∀ N : E 5 → ℝ, d.PoloidalTestWork A k B D t ε p N →
        deriv E₀ t+η₀*(∫ x, ‖gradient U x‖^2 ∂μ) ≤ C*p^2*(E₀ t+EΓ) := by
  obtain ⟨C,hC,H⟩ := d.poloidal_energy_from_interior_test_work geo A hc he hB hD
  refine ⟨C,hC,?_⟩
  intro t ε p hr hε hp
  exact H hr.interiorSlice hε hp

/-- The classical exterior profiles supply one realization of the test work. -/
theorem PhysicalData.poloidal_power_energy_with_wall_from_harmonic_tests (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t ε p : ℝ}, d.CurrentSliceRegularity t → 0 < ε → 2 ≤ p →
      let z (s : ℝ) := laplacian (d.wInterior s)
      let Φ := moserPower ε p
      let U := moserPower ε (p/2) ∘ z t
      let μ := volume.restrict d.conductor5
      let ν : Measure (E 5) := A.measure
      let E₀ (s : ℝ) := ∫ x, Φ (z s x) ∂μ
      let EΓ := ∫ x, Φ (z t x) ∂ν
      ∀ (_Hη : ClassicalDirichletProfile d.conductor5 (d.eta t))
        (_Hz : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*z t x))
        (_HΦ : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*Φ (z t x))),
        deriv E₀ t+η₀*(∫ x, ‖gradient U x‖^2 ∂μ) ≤ C*p^2*(E₀ t+EΓ) := by
  obtain ⟨B,hB,work⟩ := d.poloidal_current_power_work_from_harmonic_tests geo A
  obtain ⟨D,hD,wall⟩ := d.regularized_poloidal_wall_energy geo A
  obtain ⟨C,hC,energy⟩ := d.poloidal_energy_from_test_work geo A hc he hB hD
  refine ⟨C,hC,?_⟩
  intro t ε p hr hε hp z Φ U μ ν E₀ EΓ Hη H HΦ
  have ht := hr.positive
  have hG := d.lifted_conductor_open_bounded geo
  let N := H.normalDerivative A hG.1 hG.2
  apply energy hr hε hp N
  have zreg (x : E 5) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 (z t) x := ContDiffAt.sum (fun i _ =>
    cartesian_partial_regular (cartesian_partial_regular (hr.spatial x hx) (m := 3) (by decide) i) (m := 2) (by decide) i)
  have hl := work hε hp hc hm htr hi he hv ht hr.wall hr.vacuum hr.far hr.timeFar H
  have hw := wall hc t ht.le (fun x hx => ⟨z t,(zreg x hx).of_le (by decide),EventuallyEq.rfl⟩) hε hp Hη H HΦ
  have cZ : ContinuousOn (z t) (frontier d.conductor5) := fun x hx => (zreg x (frontier_subset_closure hx)).continuousAt.continuousWithinAt
  have cN := (((moser_power_smooth hε p).continuous_deriv (by simp)).comp_continuousOn cZ).mul (H.normalDerivative_spec A hG.1 hG.2).1.continuousOn
  have hΓ := hG.2.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := d.conductor5))
  have iN := cN.integrableOn_compact (μ := ν) hΓ
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem A.carried] at iN
  exact ⟨hl.1,hl.2.1,iN,hl.2.2,hw⟩

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_power_energy_with_wall (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_power_energy_with_wall_from_harmonic_tests d geo A) :=
  @PhysicalData.poloidal_power_energy_with_wall_from_harmonic_tests d geo A

end Cowling
