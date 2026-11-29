module

public import Cowling.ClassicalNewtonSecondEstimate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The one-sided classical wall assumptions and ordinary interior
regularity give the matched spatial extensions used in the Newton estimates. -/
theorem PhysicalData.poloidal_matched_spatial_slices (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t)
    (hr : ∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,x)) :
    (∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x) ∧ MatchedSpatialExtensions 2 d.conductor5 (d.w t) := by
  have hG := d.lifted_conductor_open_bounded geo
  have hI (x : E 5) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 (d.wInterior t) x := by
    by_cases h : x ∈ d.conductor5
    · exact (hi t ht).1.contDiffAt (hG.1.mem_nhds h)
    · have hΓ : x ∈ frontier d.conductor5 := hG.1.frontier_eq.symm ▸ ⟨hx,h⟩
      exact ((hs.interior ⟨x,hΓ⟩).comp (f := fun y : E 5 => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)
  obtain ⟨a,ha,he⟩ := compact_smooth_side_representative (S := univ) hG.2.isCompact_closure (H := d.wInterior t)
    (fun y hy => ⟨d.wInterior t,hI y hy,EventuallyEq.rfl⟩)
  refine ⟨hI,?_⟩
  intro x
  let U := ball x 1
  let D := (closure d.conductor5)ᶜ
  obtain ⟨b,hb,hb'⟩ := d.vacuum_potential_on_compact geo htr ht hs hr (isCompact_closedBall x 1)
  have out : EqOn (d.w t) b (U ∩ D) := fun y hy => (hb' y ⟨ball_subset_closedBall hy.1,hy.2⟩).eq_of_nhds.symm
  have hext : EqOn (d.w t) b (U ∩ closure D) := out.of_subset_closure (htr t ht.le).1.continuous.continuousOn hb.continuous.continuousOn
    (inter_subset_inter_right U subset_closure) isOpen_ball.inter_closure
  change EqOn (d.w t) b (U ∩ closure ((closure d.conductor5)ᶜ)) at hext
  rw [smooth_boundary_vacuum_closure hG.1 geo.liftedBoundary] at hext
  refine ⟨U,isOpen_ball,mem_ball_self zero_lt_one,a,b,ha.contDiffOn,hb.contDiffOn,?_,hext⟩
  intro y hy
  have hg := he y hy.2
  rw [nhdsWithin_univ] at hg
  exact (hm t ht.le y hy.2).1.symm.trans hg.eq_of_nhds.symm

/-- The forcing of the conductor current equation and the actual signed
wall forcing are bounded in their respective square norms by the
conductor source. All walls use the same estimate. -/
theorem PhysicalData.poloidal_current_square_forcing (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η₀ η₁ k : ℝ}, UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.InteriorClassicalRegularity →
      d.PoloidalEquation → d.VacuumHarmonicity → ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
      (∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,x)) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      ∀ H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x),
        let hG := d.lifted_conductor_open_bounded geo
        let z := laplacian (d.wInterior t)
        let F := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
        let g (x : E 5) := d.eta t x*fderiv ℝ z x (A.normal x) +
          (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x
        Real.sqrt (∫ x in d.conductor5, F x^2)+Real.sqrt (∫ x, g x^2 ∂(A.measure : Measure (E 5))) ≤
          C*k*Real.sqrt (∫ x in d.conductor5, z x^2) := by
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨K,B,hK,hB,wall⟩ := d.poloidal_wall_forcing_potential_estimate geo A
  let U := K ∪ closure d.conductor5
  obtain ⟨D,hD,Hj⟩ := d.poloidal_newton_second_order_square geo (hK.union hG.2.isCompact_closure)
  have hDp := Real.sqrt_pos.mpr (zero_lt_one.trans_le hD)
  refine ⟨(21+B)*Real.sqrt D,by positivity,?_⟩
  intro η₀ η₁ k hc hm htr hi he hv t ht hs hr hfar hfar' H _ z F g
  let J := poloidalPotentialJet (d.w t)
  obtain ⟨hin,hm'⟩ := d.poloidal_matched_spatial_slices geo hm htr hi ht hs hr
  obtain ⟨hj,hbound⟩ := Hj ht.le htr hm hv hm' hfar
  have bound {T : Set (E 5)} (hT : MeasurableSet T) (htU : T ⊆ U) :
      Real.sqrt (∫ x in T, J x^2) ≤ Real.sqrt D*Real.sqrt (∫ x in d.conductor5, z x^2) := by
    rw [←Real.sqrt_mul (zero_le_one.trans hD)]
    exact Real.sqrt_le_sqrt ((setIntegral_mono_set hj (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun x hx => htU hx))).trans hbound)
  have wall' := wall (p := 2) le_rfl hc hm htr he hv ht hs hr hfar' H
  have bulk := (d.poloidal_bulk_forcing_from_potential geo hc ht.le (by norm_num : (0:ℝ) < 2) hin).2
  simp only [Real.rpow_two,sq_abs,←Real.sqrt_eq_rpow] at bulk wall'
  have heJ : (∫ x in d.conductor5, poloidalPotentialJet (d.wInterior t) x^2) = ∫ x in d.conductor5, J x^2 := by
    apply setIntegral_congr_fun hG.1.measurableSet
    exact fun x hx => congrArg (· ^ (2:ℕ)) (poloidal_potential_jet_congr
      (mem_of_superset (hG.1.mem_nhds hx) (fun y hy => (hm t ht.le y (subset_closure hy)).1)))
  rw [heJ] at bulk
  have hbi := bound hG.1.measurableSet (subset_closure.trans subset_union_right)
  have hwa := bound (T := K ∩ (closure d.conductor5)ᶜ) (hK.measurableSet.inter isClosed_closure.isOpen_compl.measurableSet) (inter_subset_left.trans subset_union_left)
  have b := bulk.trans (mul_le_mul_of_nonneg_left hbi (mul_nonneg (by norm_num) hc.bound_nonneg))
  have c := wall'.trans (mul_le_mul_of_nonneg_left hwa (mul_nonneg hB.le hc.bound_nonneg))
  exact (add_le_add b c).trans_eq (by ring)

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_square_forcing_from_current (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_current_square_forcing d geo A) :=
  @PhysicalData.poloidal_current_square_forcing d geo A

end Cowling
