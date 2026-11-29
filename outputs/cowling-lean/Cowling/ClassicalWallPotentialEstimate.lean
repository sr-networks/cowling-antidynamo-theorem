module

public import Cowling.ClassicalTransportExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A pointwise bound with an integrable majorant gives the same
constant in each positive power norm. -/
theorem power_norm_le_of_pointwise {n : ℕ} {S : Set (E n)} (hS : MeasurableSet S)
    {f u : E n → ℝ} {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (hu : ∀ x, 0 ≤ u x)
    (hi : IntegrableOn (fun x => u x^p) S volume) (h : ∀ x ∈ S, |f x| ≤ L*u x) :
    (∫ x in S, |f x|^p)^(1/p) ≤ L*(∫ x in S, u x^p)^(1/p) := by
  have hs : (∫ x in S, |f x|^p) ≤ L^p*(∫ x in S, u x^p) := by
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg (f x)) p)) (hi.const_mul (L^p))
    refine ae_restrict_of_forall_mem hS (fun x hx => ?_)
    exact (Real.rpow_le_rpow (abs_nonneg _) (h x hx) hp.le).trans_eq (Real.mul_rpow hL (hu x))
  have hn : 0 ≤ ∫ x in S, u x^p := integral_nonneg (fun x => Real.rpow_nonneg (hu x) _)
  calc
    _ ≤ (L^p*(∫ x in S, u x^p))^(1/p) := Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)) hs (by positivity)
    _ = _ := by rw [Real.mul_rpow (Real.rpow_nonneg hL _) hn,one_div,Real.rpow_rpow_inv hL hp.ne']

/-- The power integral of the physical exterior jet is finite on every
fixed compact vacuum region, even when the Hessian jumps at a wall. -/
theorem PhysicalData.vacuum_jet_integrable (d : PhysicalData) (geo : Geometry d.conductor)
    (htx : d.TransmissionRegularity) {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t)
    (hr : ∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x))
    {K : Set (E 5)} (hK : IsCompact K) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x => poloidalPotentialJet (d.w t) x^p) (K ∩ (closure d.conductor5)ᶜ) volume := by
  obtain ⟨u,hu,he⟩ := d.vacuum_potential_on_compact geo htx ht hs hr hK
  have hc : Continuous (fun x => poloidalPotentialJet u x^p) := (Real.continuous_rpow_const hp).comp (poloidal_potential_jet_continuous hu)
  exact (hc.continuousOn.integrableOn_compact hK |>.mono_set inter_subset_left).congr_fun
    (fun x hx => congrArg (fun s : ℝ => s^p) (poloidal_potential_jet_congr (he x hx)))
    (hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet)

/-- In the conductor the same potential jet controls the actual forcing
in the current equation, using the original velocity and reaction. -/
theorem PhysicalData.poloidal_bulk_forcing_from_potential (d : PhysicalData) (geo : Geometry d.conductor)
    {η₀ η₁ k t p : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (ht : 0 ≤ t) (hp : 0 < p)
    (hw : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x) :
    let f := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
    let J := poloidalPotentialJet (d.wInterior t)
    IntegrableOn (fun x => J x^p) d.conductor5 volume ∧
      (∫ x in d.conductor5, |f x|^p)^(1/p) ≤ 21*k*(∫ x in d.conductor5, J x^p)^(1/p) := by
  intro f J
  have hG := d.lifted_conductor_open_bounded geo
  have hJ : ContinuousOn (fun x => J x^p) (closure d.conductor5) := fun x hx =>
    ((Real.continuous_rpow_const hp.le).continuousAt.comp (poloidal_potential_jet_continuousAt (hw x hx))).continuousWithinAt
  have hi := (hJ.integrableOn_compact (μ := volume) hG.2.isCompact_closure).mono_set (subset_closure (s := d.conductor5))
  refine ⟨hi,power_norm_le_of_pointwise hG.1.measurableSet hp (mul_nonneg (by norm_num) hc.bound_nonneg)
    (poloidal_potential_jet_nonneg _) hi ?_⟩
  intro x hx
  exact (by norm_num : (6+3*(5:ℝ)) = 21) ▸ poloidal_forcing_pointwise (w := d.wInterior t) hc.bound_nonneg
    (fun j => (hc.velocity_c2 t ht j).2 x (subset_closure hx)) ((hc.a_c2 t ht).2 x (subset_closure hx))

/-- The physical poloidal boundary forcing on all walls is controlled
by the vacuum potential through second order. The coefficient factor
uses only the uniform spatial bound in the closed conductor. The same
compact set and constant work for all times and power exponents. -/
theorem PhysicalData.poloidal_wall_forcing_potential_estimate (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ (K : Set (E 5)) (C : ℝ), IsCompact K ∧ 0 < C ∧
      ∀ {p η₀ η₁ k : ℝ}, 2 ≤ p → UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.PoloidalEquation → d.VacuumHarmonicity →
      ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
        (∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)) →
        Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
        ∀ H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x),
        let hG := d.lifted_conductor_open_bounded geo
        let z := laplacian (d.wInterior t)
        (∫ x, |d.eta t x*fderiv ℝ z x (A.normal x) +
          (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x|^p
          ∂(A.measure : Measure (E 5)))^(1/p) ≤ C*k*(∫ x in K ∩ (closure d.conductor5)ᶜ, poloidalPotentialJet (d.w t) x^p)^(1/p) := by
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨T,_,B,_,hB,hsamp⟩ := smooth_conductor_uniform_c2_extension hG.1 geo.liftedBoundary hG.2
  let b := d.extendTransport T
  obtain ⟨β,Q,hβ,hK,_,hQ,hwall⟩ := b.poloidal_wall_forcing_volume_estimate geo A
  let K := tsupport β
  have hβ₂ := hβ.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨M,hM,hm⟩ := compact_coordinate_jet_bound hK hβ₂
  obtain ⟨N,hN,hn⟩ := compact_lifted_coordinate_bounds hK
  let L := 21*(4*M*(4*B*N))
  have hLp : 0 < L := by
    have mp := zero_lt_one.trans_le hM
    have bp := zero_lt_one.trans_le hB
    have np := zero_lt_one.trans_le hN
    dsimp [L]; positivity
  refine ⟨K,Q*L,hK,mul_pos (zero_lt_one.trans_le hQ) hLp,?_⟩
  intro p η₀ η₁ k hp hc hm₀ htR heq hv t ht hs hr hfar H _ z
  have hT {f : E 5 → ℝ} (h : SpatialC2BoundOn f (closure d.conductor5) k) :=
    (hsamp hc.bound_nonneg h).1
  have hT' {f : E 5 → ℝ} (h : SpatialC2BoundOn f (closure d.conductor5) k) :=
    (hsamp hc.bound_nonneg h).2.2
  obtain ⟨hc',he',hs',ht'⟩ := d.extend_transport_spec geo (T := T) (C := B) (fun h => ⟨hT h,hT' h⟩) hc
  obtain ⟨hvel,ha,hz⟩ := ht' t ht.le
  let f := poloidalLaplacianForcing (fun y => β y • b.liftedVelocity t y) (fun y => β y*b.a t y) (d.w t)
  let D := (closure d.conductor5)ᶜ
  have hbase := hwall hp hc' hm₀ htR (he' heq) hv ht (hs' ht hs) hr hfar H
  have hfb (x : E 5) (hx : x ∈ K ∩ D) : |f x| ≤ (L*k)*poloidalPotentialJet (d.w t) x := by
    have h := b.cutoff_poloidal_forcing_bound (mul_nonneg (zero_le_one.trans hB) hc.bound_nonneg) ha hz hβ₂ hM hN
      (hm x hx.1) (fun i => hn i x hx.1) (d.w t)
    have hconst : 21*(4*M*(4*(B*k)*N)) = L*k := by dsimp only [L]; ring
    exact hconst ▸ h
  have hp₀ : 0 < p := by linarith only [hp]
  have hj := d.vacuum_jet_integrable geo htR ht hs hr hK hp₀.le
  have hnorm := power_norm_le_of_pointwise (hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet) hp₀
    (mul_nonneg hLp.le hc.bound_nonneg) (poloidal_potential_jet_nonneg (d.w t)) hj hfb
  have he : (∫ x, |d.eta t x*fderiv ℝ z x (A.normal x) +
      (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x|^p ∂(A.measure : Measure (E 5))) =
      ∫ x, |d.eta t x*fderiv ℝ z x (A.normal x) +
      (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (b.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x|^p ∂(A.measure : Measure (E 5)) := by
    apply integral_congr_ae (A.carried.mono ?_)
    intro x hx
    rw [hvel (frontier_subset_closure hx)]
  rw [he]
  exact hbase.trans ((mul_le_mul_of_nonneg_left hnorm (zero_le_one.trans hQ)).trans_eq (by ring))

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_wall_forcing_from_potential (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_wall_forcing_potential_estimate d geo A) :=
  @PhysicalData.poloidal_wall_forcing_potential_estimate d geo A

end Cowling
