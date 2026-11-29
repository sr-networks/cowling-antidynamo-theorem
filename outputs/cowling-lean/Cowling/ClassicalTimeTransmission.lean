module

public import Cowling.ClassicalScalarTheorem

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Two local continuously differentiable representatives give a
continuously differentiable function across the wall when their values and
first derivatives match at all nearby wall points. -/
theorem local_matched_first_derivative {n : ℕ} {G : Set (E n)} (ho : IsOpen G)
    {x : E n} {f u v : E n → ℝ} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x)
    (hI : ∀ᶠ y in 𝓝 x, y ∈ closure G → u y = f y) (hE : ∀ᶠ y in 𝓝 x, y ∉ G → v y = f y)
    (hjet : ∀ᶠ y in 𝓝 x, y ∈ frontier G → fderiv ℝ u y = fderiv ℝ v y) : ContDiffAt ℝ 1 f x := by
  classical
  have H := (hu.eventually (by decide)).and ((hv.eventually (by decide)).and (hI.and (hE.and hjet)))
  obtain ⟨U,h,op,hx⟩ := _root_.eventually_nhds_iff.mp H
  let w := G.piecewise u v
  let dw := G.piecewise (fderiv ℝ u) (fderiv ℝ v)
  have hreg : ContDiffAt ℝ 1 w x := by
    apply contDiffAt_one_iff.mpr
    refine ⟨dw,U,op.mem_nhds hx,?_,?_⟩
    · apply ContinuousOn.piecewise (fun y hy => (h y hy.1).2.2.2.2 hy.2)
      · exact fun y hy => (((h y hy.1).1.fderiv_right (m := 0) (by decide)).continuousAt).continuousWithinAt
      · exact fun y hy => (((h y hy.1).2.1.fderiv_right (m := 0) (by decide)).continuousAt).continuousWithinAt
    · intro y hy
      obtain ⟨au,av,ai,ae,aj⟩ := h y hy
      by_cases hi : y ∈ G
      · change HasFDerivAt w (G.piecewise (fderiv ℝ u) (fderiv ℝ v) y) y
        rw [G.piecewise_eq_of_mem _ _ hi]
        exact au.differentiableAt_one.hasFDerivAt.congr_of_eventuallyEq
          (mem_of_superset (ho.mem_nhds hi) (G.piecewise_eqOn u v))
      change HasFDerivAt w (G.piecewise (fderiv ℝ u) (fderiv ℝ v) y) y
      rw [G.piecewise_eq_of_notMem _ _ hi]
      by_cases hc : y ∈ closure G
      · have hΓ : y ∈ frontier G := by rw [ho.frontier_eq]; exact ⟨hc,hi⟩
        have hval : w y = u y := (G.piecewise_eq_of_notMem u v hi).trans ((ae hi).trans (ai hc).symm)
        have a := au.differentiableAt_one.hasFDerivAt.hasFDerivWithinAt.congr (G.piecewise_eqOn u v) hval
        have b := av.differentiableAt_one.hasFDerivAt.hasFDerivWithinAt.congr' (G.piecewise_eqOn_compl u v) hi
        rw [aj hΓ] at a
        simpa only [union_compl_self,hasFDerivWithinAt_univ] using a.union b
      · exact av.differentiableAt_one.hasFDerivAt.congr_of_eventuallyEq
          (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hc)
            (fun z hz => G.piecewise_eq_of_notMem u v (fun h => hz (subset_closure h))))
  apply hreg.congr_of_eventuallyEq
  filter_upwards [hI,hE] with y a b
  by_cases hy : y ∈ G
  · exact (a (subset_closure hy)).symm.trans (G.piecewise_eq_of_mem u v hy).symm
  · exact (b hy).symm.trans (G.piecewise_eq_of_notMem u v hy).symm

/-- Differentiating the actual matched transmission data gives global
spatial first-order regularity of the time derivative of the poloidal
potential on each positive time slice. -/
theorem PhysicalData.matched_time_derivative_of_energy_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    {t : ℝ} (hr : d.PoloidalEnergyRegularity t) : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t) := by
  let G := d.conductor5
  let W (p : ℝ × E 5) := d.wInterior p.1 p.2
  let u (y : E 5) := deriv (fun s => W (s,y)) t
  let f (y : E 5) := deriv (fun s => d.w s y) t
  have ho : IsOpen G := (d.lifted_conductor_open_bounded geo).1
  have inTime (y : E 5) (hy : y ∈ closure G) : u y = f y :=
    (show (fun s => W (s,y)) =ᶠ[𝓝 t] fun s => d.w s y from
      mem_of_superset (Ioi_mem_nhds hr.positive) (fun s hs => (hm s hs.le y hy).1)).deriv_eq
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hc : x ∈ closure G
  · have hw : ContDiffAt ℝ 2 W (t,x) := hr.interior _ hc
    have ur : ContDiffAt ℝ 1 u x := (poloidal_mixed_time_space hw).1
    by_cases hi : x ∈ G
    · exact ur.congr_of_eventuallyEq (mem_of_superset (ho.mem_nhds hi) (fun y hy => (inTime y (subset_closure hy)).symm))
    have wall : x ∈ frontier d.conductor5 := by rw [ho.frontier_eq]; exact ⟨hc,hi⟩
    obtain ⟨V,hV,he⟩ := hr.exterior ⟨x,wall⟩
    let v (y : E 5) := deriv (fun s => V (s,y)) t
    have vr : ContDiffAt ℝ 1 v x := (poloidal_mixed_time_space hV).1
    have space : ContinuousAt (fun y : E 5 => (t,y)) x := continuousAt_const.prodMk continuousAt_id
    have time (y : E 5) : ContinuousAt (fun s : ℝ => (s,y)) t := continuousAt_id.prodMk continuousAt_const
    have extj := d.poloidal_vacuum_first_jets htr hr.positive (hV.of_le (by decide)) he
    have wallj := d.poloidal_wall_first_jets geo hm htr hr.positive ⟨x,wall⟩ (hw.of_le (by decide)) (hV.of_le (by decide)) he
    apply local_matched_first_derivative ho ur vr (Eventually.of_forall inTime)
    · filter_upwards [space.tendsto.eventually (eventually_eventually_nhds.mpr extj)] with y hy hyE
      have hy' : y ∈ closure (closure d.conductor5)ᶜ := by
        rw [smooth_boundary_vacuum_closure ho geo.liftedBoundary]; exact hyE
      exact (show (fun s => V (s,y)) =ᶠ[𝓝 t] fun s => d.w s y from ((time y).tendsto.eventually hy).mono
        (fun _ hz => (hz hy').1)).deriv_eq
    · filter_upwards [space.tendsto.eventually (eventually_eventually_nhds.mpr wallj),
        space.tendsto.eventually (hw.eventually (by decide)),space.tendsto.eventually (hV.eventually (by decide))] with y hy hyI hyE hyΓ
      exact (matching_wall_time_derivatives hyI hyE
        (((time y).tendsto.eventually hy).mono (fun _ hz => hz hyΓ))).2
  · exact (poloidal_mixed_time_space (hr.vacuum x hc)).1

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalData.matched_potential_time_c1 (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    {t : ℝ} (hr : d.CurrentSliceRegularity t) : ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t) :=
  d.matched_time_derivative_of_energy_regularity geo hm htr hr.energy

end Cowling
