module

public import Cowling.ClassicalToroidalWallLift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- An axisymmetric coefficient that is twice continuously differentiable
near the closed conductor has a globally twice continuously differentiable
axisymmetric representative. The two functions agree on a neighborhood of
each point of the closed conductor, including points on the rotation axis. -/
theorem PhysicalData.axisymmetric_coefficient_representative (d : PhysicalData) (geo : Geometry d.conductor)
    {f : E 5 → ℝ} (axis : Axisymmetric5 f) (hf : ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 f x) :
    ∃ F : E 5 → ℝ, ContDiff ℝ 2 F ∧ Axisymmetric5 F ∧ ∀ x ∈ closure d.conductor5, F =ᶠ[𝓝 x] f := by
  let π (x : E 5) := (rhoSquared5 x,x 4)
  let s (p : ℝ × ℝ) : E 5 := !₂[Real.sqrt p.1,0,0,0,p.2]
  have hπ : ContDiff ℝ 2 π := by unfold π rhoSquared5; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have sectionEq (x : E 5) : rhoSquared5 (s (π x)) = rhoSquared5 x ∧ s (π x) 4 = x 4 := by
    constructor
    · change rhoSquared5 (liftPhysical (physicalSlice x)) = rhoSquared5 x
      rw [slice_radius]
      change (rho5 x)^2+0^2 = _
      rw [zero_pow (by decide),add_zero]
      exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · rfl
  let K := π '' closure d.conductor5
  let U := s ⁻¹' {y | ContDiffAt ℝ 2 f y}
  have hK : IsCompact K := (d.lifted_conductor_open_bounded geo).2.isCompact_closure.image hπ.continuous
  have good : IsOpen {y | ContDiffAt ℝ 2 f y} := isOpen_iff_mem_nhds.mpr (fun x hx =>
    (show ContDiffAt ℝ 2 f x from hx).eventually (by decide))
  have hU : IsOpen U := good.preimage hs
  have incl : K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    apply hf
    change liftPhysical (physicalSlice x) ∈ closure d.conductor5
    exact (show MapsTo liftPhysical d.conductor d.conductor5 from fun p hp => (d.mem_lift_conductor geo p).mpr hp).closure
      (physicalLiftLinear.continuous.congr physicalLiftLinear_apply) ((d.physical_slice_closed_conductor geo x).mpr hx)
  have jet (x : E 5) (h : π x ∈ U) : ContDiffAt ℝ 2 f x := by
    obtain ⟨R,he,rot⟩ := lifted_radius_isometry (sectionEq x).1.symm (sectionEq x).2.symm
    have hsx : ContDiffAt ℝ 2 f (R x) := he.symm ▸ h
    have eq : f ∘ R = f := funext (fun y => axis (R y) y (rot y).1 (rot y).2)
    exact eq ▸ hsx.comp x R.toContinuousLinearEquiv.contDiff.contDiffAt
  obtain ⟨β,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ (ℝ × ℝ))
    (n := 2) hU.isClosed_compl hK.isClosed (Set.disjoint_left.mpr (fun _ h hc => h (incl hc)))
  have hβ : ContDiff ℝ 2 (fun x => β (π x)) := (contMDiff_iff_contDiff.mp β.contMDiff).comp hπ
  let F (x : E 5) := β (π x)*f x
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases h : π x ∈ U
    · exact hβ.contDiffAt.mul (jet x h)
    · have zero := (hπ.continuous.continuousAt (x := x)).eventually (hzero.filter_mono (nhds_le_nhdsSet (show π x ∈ Uᶜ from h)))
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [zero] with y hy
      simp [F,hy]
  · intro x y hr hz
    change β (rhoSquared5 x,x 4)*f x = β (rhoSquared5 y,y 4)*f y
    rw [hr,hz,axis x y hr hz]
  · intro x hx
    have one := (hπ.continuous.continuousAt (x := x)).eventually (hone.filter_mono (nhds_le_nhdsSet (mem_image_of_mem π hx)))
    filter_upwards [one] with y hy
    simp [F,hy]

end Cowling
