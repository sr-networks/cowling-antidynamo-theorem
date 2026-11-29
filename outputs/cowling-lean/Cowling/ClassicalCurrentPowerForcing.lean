module

public import Cowling.ClassicalPotentialPower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Twice continuously differentiable spatial representatives give a continuous
representative of the differentiated transport forcing at that point. -/
theorem poloidal_forcing_continuousAt {V : E 5 → E 5} {a w : E 5 → ℝ} {x : E 5}
    (hV : ∀ j, ContDiffAt ℝ 2 (fun y => V y j) x) (ha : ContDiffAt ℝ 2 a x) (hw : ContDiffAt ℝ 2 w x) :
    ContinuousAt (poloidalLaplacianForcing V a w) x := by
  have first {f : E 5 → ℝ} (hf : ContDiffAt ℝ 2 f x) (i : Fin 5) :
      ContinuousAt (spatialPartial i f) x := (cartesian_partial_regular hf (m := 1) (by decide) i).continuousAt
  have second (i j : Fin 5) : ContinuousAt (spatialPartial i (spatialPartial j w)) x :=
    (cartesian_partial_regular (cartesian_partial_regular hw (m := 1) (by decide) j) (m := 0) (by decide) i).continuousAt
  have h₁ (j : Fin 5) : ContinuousAt (fun y => dot (gradient (fun q => V q j) y) (gradient (spatialPartial j w) y)) x :=
    tendsto_finsetSum _ (fun i _ => (first (hV j) i).mul (second i j))
  have h₂ (j : Fin 5) := (first hw j).mul (lifted_laplacian_continuousAt (hV j))
  have h₃ : ContinuousAt (fun y => dot (gradient a y) (gradient w y)) x :=
    tendsto_finsetSum _ (fun i _ => (first ha i).mul (first hw i))
  exact (((continuousAt_const.mul (tendsto_finsetSum _ (fun j _ => h₁ j))).sub
    (tendsto_finsetSum _ (fun j _ => h₂ j))).sub (continuousAt_const.mul h₃)).sub
    ((continuousAt_const.mul (lifted_laplacian_continuousAt ha)).mul hw.continuousAt)

/-- The signed boundary forcing has a continuous one-sided representative at every
wall point, including the walls of bounded cavities. -/
theorem PhysicalData.poloidal_wall_forcing_continuousAt (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) {t : ℝ} (hs : d.PoloidalWallSmoothness t)
    (H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x))
    {x : E 5} (hx : x ∈ frontier d.conductor5) :
    let hG := d.lifted_conductor_open_bounded geo
    let z := laplacian (d.wInterior t)
    ContinuousAt (fun y => d.eta t y*fderiv ℝ z y (A.normal y)+
      (fderiv ℝ (d.eta t) y (A.normal y)-inner ℝ (A.normal y) (d.liftedVelocity t y))*z y-H.normalDerivative A hG.1 hG.2 y) x := by
  intro hG z
  let y : ↥(frontier d.conductor5) := ⟨x,hx⟩
  have hw : ContDiffAt ℝ 3 (d.wInterior t) x :=
    (hs.interior y).comp (f := fun q : E 5 => (t,q)) x (contDiffAt_const.prodMk contDiffAt_id)
  have hz := cartesian_laplacian_c1_at hw
  have hη := hs.diffusivity y
  have hN := A.normal_continuous.continuousAt (x := x)
  have hzN := ((hz.fderiv_right (m := 0) (by decide)).continuousAt).clm_apply hN
  have hηN := ((hη.fderiv_right (m := 0) (by decide)).continuousAt).clm_apply hN
  have hV := (hs.velocity y).continuousAt
  exact ((hη.continuousAt.mul hzN).add
    ((hηN.sub (hN.inner hV)).mul hz.continuousAt)).sub (H.normalDerivative_spec A hG.1 hG.2).1.continuousAt

/-- The signed interior forcing and the flux into the complete vacuum have finite
power integrals. Their combined norm grows at most linearly with the exponent.
The constant depends on the geometry and is uniform in the solution time. -/
theorem PhysicalData.poloidal_current_power_forcing (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p η₀ η₁ k : ℝ}, 2 ≤ p → UniformSpatialBounds d η₀ η₁ k →
      d.InteriorExtensionsAgree → d.TransmissionRegularity → d.InteriorClassicalRegularity →
      d.PoloidalEquation → d.VacuumHarmonicity → ∀ {t : ℝ}, 0 < t → d.PoloidalWallSmoothness t →
      (∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x)) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      ∀ H : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*laplacian (d.wInterior t) x),
        let hG := d.lifted_conductor_open_bounded geo
        let z := laplacian (d.wInterior t)
        let F := poloidalLaplacianForcing (d.liftedVelocity t) (d.a t) (d.wInterior t)
        let g (x : E 5) := d.eta t x*fderiv ℝ z x (A.normal x) +
          (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x-H.normalDerivative A hG.1 hG.2 x
        IntegrableOn (fun x => |F x|^p) d.conductor5 ∧ Integrable (fun x => |g x|^p) (A.measure : Measure (E 5)) ∧
          (∫ x in d.conductor5, |F x|^p)^(1/p)+(∫ x, |g x|^p ∂(A.measure : Measure (E 5)))^(1/p) ≤
            C*k*p*(∫ x in d.conductor5, |z x|^p)^(1/p) := by
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨K,B,hK,hB,wall⟩ := d.poloidal_wall_forcing_potential_estimate geo A
  let U := K ∪ closure d.conductor5
  obtain ⟨D,hD,hjet⟩ := d.poloidal_newton_second_order_power geo (hK.union hG.2.isCompact_closure)
  refine ⟨(21+B)*D,mul_pos (by linarith) (zero_lt_one.trans_le hD),?_⟩
  intro p η₀ η₁ k hp hc hm htr hi he hv t ht hs hr hfar hfar' H _ z F g
  let J := poloidalPotentialJet (d.w t)
  have hp0 : 0 < p := by linarith only [hp]
  obtain ⟨hin,hmatch⟩ := d.poloidal_matched_spatial_slices geo hm htr hi ht hs hr
  obtain ⟨hJ,hnorm⟩ := hjet hp ht.le htr hm hv hmatch hfar
  have hFin : ContinuousOn (fun x => |F x|^p) (closure d.conductor5) := by
    intro x hx
    have hcF := poloidal_forcing_continuousAt (fun i => (hc.velocity_c2 t ht.le i).1.contDiffAt)
      (hc.a_c2 t ht.le).1.contDiffAt (hin x hx)
    exact ((Real.continuous_rpow_const hp0.le).continuousAt.comp hcF.abs).continuousWithinAt
  have hgF : ContinuousOn (fun x => |g x|^p) (frontier d.conductor5) := fun x hx =>
    ((Real.continuous_rpow_const hp0.le).continuousAt.comp (d.poloidal_wall_forcing_continuousAt geo A hs H hx).abs).continuousWithinAt
  have hΓ := hG.2.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := d.conductor5))
  have hgI := hgF.integrableOn_compact (μ := (A.measure : Measure (E 5))) hΓ
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem A.carried] at hgI
  refine ⟨(hFin.integrableOn_compact (μ := volume) hG.2.isCompact_closure).mono_set subset_closure,hgI,?_⟩
  have bound {T : Set (E 5)} (hT : T ⊆ U) :
      (∫ x in T, J x^p)^(1/p) ≤ D*p*(∫ x in d.conductor5, |z x|^p)^(1/p) := by
    have hn (x : E 5) : 0 ≤ J x^p := Real.rpow_nonneg (poloidal_potential_jet_nonneg _ _) _
    exact (Real.rpow_le_rpow (integral_nonneg hn)
      (setIntegral_mono_set hJ (ae_of_all _ hn) (ae_of_all _ (fun _ hx => hT hx))) (by positivity)).trans hnorm
  have bulk := (d.poloidal_bulk_forcing_from_potential geo hc ht.le hp0 hin).2
  have heJ : (∫ x in d.conductor5, poloidalPotentialJet (d.wInterior t) x^p) = ∫ x in d.conductor5, J x^p := by
    apply setIntegral_congr_fun hG.1.measurableSet
    exact fun x hx => congrArg (· ^ p) (poloidal_potential_jet_congr
      (mem_of_superset (hG.1.mem_nhds hx) (fun q hq => (hm t ht.le q (subset_closure hq)).1)))
  rw [heJ] at bulk
  have hbi := bound (T := d.conductor5) (subset_closure.trans subset_union_right)
  have hwa := bound (T := K ∩ (closure d.conductor5)ᶜ) (inter_subset_left.trans subset_union_left)
  have b := bulk.trans (mul_le_mul_of_nonneg_left hbi (mul_nonneg (by norm_num) hc.bound_nonneg))
  have c := (wall hp hc hm htr he hv ht hs hr hfar' H).trans (mul_le_mul_of_nonneg_left hwa (mul_nonneg hB.le hc.bound_nonneg))
  exact (add_le_add b c).trans_eq (by ring)

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_power_forcing_from_current (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_current_power_forcing d geo A) :=
  @PhysicalData.poloidal_current_power_forcing d geo A

end Cowling
