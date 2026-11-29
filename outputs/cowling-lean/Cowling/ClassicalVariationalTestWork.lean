module

public import Cowling.ClassicalVariationalCurrentNorms
public import Cowling.ClassicalVariationalWallWork

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Young's inequality separates the conjugate root of the wall energy
from the root of the bulk energy in the signed forcing estimate. -/
theorem moser_conjugate_energy_product {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (pq : p.HolderConjugate q) :
    p*(a^(1/q)*b^(1/p)) ≤ (p-1)*a+b := by
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg ha (1/q)) (Real.rpow_nonneg hb (1/p)) pq.symm
  rw [←Real.rpow_mul ha,←Real.rpow_mul hb,div_mul_cancel₀ 1 pq.symm.ne_zero,div_mul_cancel₀ 1 pq.ne_zero,Real.rpow_one,Real.rpow_one] at h
  have ratio : p/q = p-1 := (div_eq_iff pq.symm.ne_zero).mpr pq.sub_one_mul_conj.symm
  exact (mul_le_mul_of_nonneg_left h pq.nonneg).trans_eq (by rw [←ratio]; field_simp [pq.ne_zero,pq.symm.ne_zero])

/-- A signed bound on the boundary error gives an admissible variational
density for each nonlinear current test. Only the conductor jets are needed
to construct the boundary data and apply the convexity inequalities. -/
theorem PhysicalData.variational_test_work_from_current_norms (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    {T : ℝ → Prop} (slice : ∀ t, T t → d.InteriorCurrentSlice t)
    {B : ℝ} (hB : 0 < B) (force : ∀ {t p q : ℝ}, 2 ≤ p → p.HolderConjugate q → T t → d.CurrentForcingNorms A B k t p q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t ε p : ℝ}, T t → 0 < ε → 2 ≤ p →
      ∃ N : E 5 → ℝ, d.PoloidalTestWork A k B D t ε p N := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have hn : d.conductor5.Nonempty := ⟨liftPhysical x,(d.mem_lift_conductor geo x).mpr hx⟩
  obtain ⟨D,hD,extη⟩ := d.diffusivity_core_flux geo A
  obtain ⟨X⟩ := vacuum_core_exhaustion_exists ho
  refine ⟨D,hD.le,?_⟩
  intro t ε p mem hε hp
  have hr := slice t mem
  let G := d.conductor5
  let μ := volume.restrict G
  let ν : Measure (E 5) := A.measure
  let z := laplacian (d.wInterior t)
  let Φ := moserPower ε p
  let F := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
  let c (x : E 5) := fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x)
  let C (x : E 5) := d.eta t x*fderiv ℝ z x (A.normal x)+c x*z x
  let E₀ := ∫ x, Φ (z x) ∂μ
  let EΓ := ∫ x, Φ (z x) ∂ν
  let Y := (∫ x, |z x|^p ∂μ)^(1/p)
  let K := (1+B*k)*p
  let q := Real.conjExponent p
  have pq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have ht := hr.positive
  have Φreg : ContDiff ℝ ∞ Φ := moser_power_smooth hε p
  have fcreg : ContDiff ℝ 1 (deriv Φ) := (contDiff_infty_iff_deriv.mp Φreg).2.of_le (by simp)
  have d₀ : deriv Φ 0 = 0 := by simp [Φ,moser_power_deriv_eq hε]
  have zreg (x : E 5) (hx : x ∈ closure G) : ContDiffAt ℝ 2 z x := ContDiffAt.sum (fun i _ =>
    cartesian_partial_regular (cartesian_partial_regular (hr.spatial x hx) (m := 3) (by decide) i) (m := 2) (by decide) i)
  have zc : ContinuousOn z (closure G) := fun x hx => (zreg x hx).continuousAt.continuousWithinAt
  obtain ⟨Z,cZ,eq⟩ := compact_smooth_side_representative hb.isCompact_closure (fun x hx => ⟨z,zreg x hx,EventuallyEq.rfl⟩ : ∀ x ∈ closure G, SmoothSideAt 2 z (closure G) x)
  have eqZ {x} (hx : x ∈ closure G) : Z x = z x := (eq x hx).self_of_nhdsWithin hx
  obtain ⟨z₀,U,_,inside,agree⟩ := vacuum_compact_datum hb (cZ.of_le (by decide))
  have lift {x} (hx : x ∈ closure G) : z₀ x = z x := (agree (inside hx)).trans (eqZ hx)
  have faceZ : (z₀ : E 5 → ℝ) =ᵐ[ν] z := A.carried.mono (fun _ hx => lift (frontier_subset_closure hx))
  obtain ⟨e,ereg,ematch,eFlux⟩ := extη hc ht.le
  let f : VacuumEnergyTest ⊤ := ⟨fun x => e x*Z x,e.contDiff.mul (cZ.of_le (by decide)),e.hasCompactSupport.mul_right,subset_univ _⟩
  have freg : ContDiff ℝ 2 (f : E 5 → ℝ) := ereg.mul cZ
  have fmatch : EqOn f (fun x => d.eta t x*z x) (frontier G) := by
    intro x hx
    change e x*Z x = _
    rw [ematch (frontier_subset_closure hx),eqZ (frontier_subset_closure hx)]
  obtain ⟨v,L,ext⟩ := X.extension_exists f
  obtain ⟨u,J,wt⟩ := X.extension_exists e
  obtain ⟨N,n⟩ := ext.normal_density A ho hb hn freg
  obtain ⟨W,w⟩ := wt.normal_density A ho hb hn ereg
  have ni : Integrable (N : E 5 → ℝ) ν := (Lp.memLp N).integrable (by norm_num)
  have wi : Integrable (W : E 5 → ℝ) ν := (Lp.memLp W).integrable (by norm_num)
  have ep : ∀ᵐ x ∂ν, 0 < e x := A.carried.mono (fun x hx => (ematch (frontier_subset_closure hx)).symm ▸
    hc.eta0_pos.trans_le (hc.ellipticity t ht.le x (frontier_subset_closure hx)).1)
  have data : ∀ᵐ x ∂ν, f x = e x*z₀ x := A.carried.mono (fun x hx => congrArg (e x*·) ((eqZ (frontier_subset_closure hx)).trans (lift (frontier_subset_closure hx)).symm))
  let b := vacuumCompose z₀ (deriv Φ) fcreg d₀
  have trace : (b : E 5 → ℝ) =ᵐ[ν] (fun x => deriv Φ (z x)) := faceZ.mono (fun x ex => congrArg (deriv Φ) ex)
  have iN : Integrable (fun x => deriv Φ (z x)*N x) ν :=
    (A.integrable_test_mul hb ni b).congr (trace.mono (fun x ex => congrArg (· * N x) ex))
  have iW := A.variational_moser_work ho hb ext wt n w ni wi z₀ ep data (mul_nonneg hD.le hc.bound_nonneg) (eFlux wt) hε hp
  have Ew : (∫ x, Φ (z₀ x) ∂ν) = EΓ := integral_congr_ae (faceZ.mono (fun x ex => congrArg Φ ex))
  have niEq : (∫ x, b x*N x ∂ν) = ∫ x, deriv Φ (z x)*N x ∂ν :=
    integral_congr_ae (trace.mono (fun x ex => congrArg (· * N x) ex))
  change (∫ x, b x*N x ∂ν) ≤ D*k*(p+1)*(∫ x, Φ (z₀ x) ∂ν) at iW
  rw [Ew,niEq] at iW
  have intG {a : E 5 → ℝ} (cc : ContinuousOn a (closure G)) : Integrable a μ :=
    (cc.integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set subset_closure
  have intΓ {a : E 5 → ℝ} (cc : ContinuousOn a (frontier G)) : Integrable a ν := by
    have hΓ := hb.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := G))
    have pr := cc.integrableOn_compact (μ := ν) hΓ
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem A.carried] at pr
  have posΦ (s : ℝ) : 0 ≤ Φ s := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  have h₀ : 0 ≤ E₀ := integral_nonneg (fun _ => posΦ _)
  have hΓ : 0 ≤ EΓ := integral_nonneg (fun _ => posΦ _)
  have mag {s : ℝ} : |s|^p ≤ Φ s := by
    rw [show Φ s = _ from moser_power_magnitude ε p s]
    exact Real.rpow_le_rpow (abs_nonneg _) (moserMagnitude_bounds s hε.le).1 pq.nonneg
  have yb : Y ≤ E₀^(1/p) := Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
    (integral_mono (intG ((Real.continuous_rpow_const pq.nonneg).comp_continuousOn zc.abs))
      (intG (Φreg.continuous.comp_continuousOn zc)) (fun _ => mag)) pq.one_div_nonneg
  have normQ := moser_slope_conjugate_norm hε hp pq
    (A.integrable_continuous hb ((Real.continuous_rpow_const pq.symm.nonneg).comp (fcreg.continuous.comp z₀.continuous).abs))
    (A.integrable_continuous hb (Φreg.continuous.comp z₀.continuous))
  change (∫ x, |b x|^q ∂ν)^(1/q) ≤ p*(∫ x, Φ (z₀ x) ∂ν)^(1/q) at normQ
  rw [Ew] at normQ
  have zme : AEStronglyMeasurable z μ := (zc.mono subset_closure).aestronglyMeasurable ho.measurableSet
  have Fme : AEStronglyMeasurable F μ := ContinuousOn.aestronglyMeasurable (s := G) (fun x hx =>
    (poloidal_forcing_continuousAt (fun i => (hc.velocity_c2 t ht.le i).1.contDiffAt) (hc.a_c2 t ht.le).1.contDiffAt
      ((hr.spatial x (subset_closure hx)).of_le (by decide))).continuousWithinAt) ho.measurableSet
  obtain ⟨iF,normF,wall⟩ := force hp pq mem
  have kb : B*k*p ≤ K := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) pq.nonneg
  have kp : 0 < K := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hB.le hc.bound_nonneg)) pq.pos
  have blk := moser_power_signed_work hε hp kp h₀ zme Fme (intG (Φreg.continuous.comp_continuousOn zc)) iF
    (normF.trans (mul_le_mul kb yb (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _) kp.le))
  have Creg : ContinuousOn C (frontier G) := by
    intro x hx
    have hy := frontier_subset_closure hx
    have dZ := ((zreg x hy).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply A.normal_continuous.continuousAt
    have dη := ((hc.eta_c2 t ht.le).1.continuous_fderiv (by decide)).clm_apply A.normal_continuous
    have vc : Continuous (d.liftedVelocity t) := ((contDiff_piLp 2).mpr (fun i => (hc.velocity_c2 t ht.le i).1)).continuous
    have co := (dη.continuousAt (x := x)).sub (A.normal_continuous.continuousAt.inner (𝕜 := ℝ) vc.continuousAt)
    exact (((hc.eta_c2 t ht.le).1.continuous.continuousAt.mul dZ).add (co.mul (zreg x hy).continuousAt)).continuousWithinAt
  have iC := intΓ ((fcreg.continuous.comp_continuousOn (zc.mono frontier_subset_closure)).mul Creg)
  change Integrable (fun x => deriv Φ (z x)*C x) ν at iC
  let face (x : E 5) := deriv Φ (z x)*(C x-N x)
  have ifac : Integrable face ν := (iC.sub iN).congr (ae_of_all _ (fun x => (mul_sub ..).symm))
  have fac : (∫ x, face x ∂ν) = (∫ x, b x*C x ∂ν)-vacuumCoreFlux G L f b := by
    rw [n b,niEq,←integral_congr_ae (f := fun x => deriv Φ (z x)*C x)
      (g := fun x => b x*C x) (trace.symm.mono (fun x ex => congrArg (· * C x) ex)),←integral_sub iC iN]
    exact integral_congr_ae (ae_of_all _ (fun x => mul_sub ..))
  have wallBound := wall ext fmatch b
  change |(∫ x, b x*C x ∂ν)-vacuumCoreFlux G L f b| ≤ B*k*p*(∫ x, |b x|^q ∂ν)^(1/q)*Y at wallBound
  rw [←fac] at wallBound
  have w₁ := wallBound.trans (mul_le_mul (mul_le_mul kb normQ (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _) kp.le)
    yb (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _) (mul_nonneg kp.le (mul_nonneg pq.nonneg (Real.rpow_nonneg hΓ _))))
  have w₂ := mul_le_mul_of_nonneg_left (moser_conjugate_energy_product hΓ h₀ pq) kp.le
  have w₃ : |∫ x, face x ∂ν| ≤ K*((p-1)*EΓ+E₀) := w₁.trans ((le_of_eq (by ring)).trans w₂)
  refine ⟨N,blk.1,ifac,iN,?_,iW⟩
  exact (add_le_add blk.2 w₃).trans_eq (by ring)

/-- Every positive classical time slice supplies a variational normal
density for the nonlinear power test. All three wall data are handled
by the exterior energy equation and the physical transmission law. -/
theorem PhysicalData.variational_test_work (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ {t ε p : ℝ}, d.CurrentSliceRegularity t → 0 < ε → 2 ≤ p →
      ∃ N : E 5 → ℝ, d.PoloidalTestWork A k B D t ε p N := by
  obtain ⟨B,hB,H⟩ := d.variational_current_forcing geo A
  obtain ⟨D,hD,work⟩ := d.variational_test_work_from_current_norms geo A hc (T := d.CurrentSliceRegularity)
    (fun _ h => h.interiorSlice) hB (fun hp pq hr => H hp pq hc hm htr hi he hv hr)
  exact ⟨B,hB,D,hD,work⟩

/-- The nonlinear differential estimate follows from the physical equations,
local regularity and the geometry of the vacuum. -/
theorem PhysicalData.poloidal_power_energy_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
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
      deriv E₀ t+η₀*(∫ x, ‖gradient U x‖^2 ∂μ) ≤ C*p^2*(E₀ t+EΓ) := by
  obtain ⟨B,hB,D,hD,work⟩ := d.variational_test_work geo A hc hm htr hi he hv
  obtain ⟨C,hC,energy⟩ := d.poloidal_energy_from_test_work geo A hc he hB hD
  refine ⟨C,hC,?_⟩
  intro t ε p hr hε hp
  obtain ⟨N,hN⟩ := work hr hε hp
  exact energy hr hε hp N hN

end Cowling
