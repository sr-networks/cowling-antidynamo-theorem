module

public import Cowling.ClassicalPowerInequality
public import Cowling.ClassicalPoloidalFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These one-sided classical derivatives suffice for magnetic energy.
The poloidal potential has two local joint derivatives inside the conductor
and in the vacuum, including an exterior representative at each wall. -/
structure PhysicalData.PoloidalEnergyRegularity (d : PhysicalData) (t : ℝ) : Prop where
  positive : 0 < t
  interior : ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,y)
  vacuum : ∀ y ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 2 (fun p : ℝ × E 5 => d.w p.1 p.2) (t,y)
  exterior : ∀ y : ↥(frontier d.conductor5), ∃ W : ℝ × E 5 → ℝ, ContDiffAt ℝ 2 W (t,(y:E 5)) ∧
    ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2

theorem PhysicalData.CurrentSliceRegularity.energy {d : PhysicalData} {t : ℝ} (hr : d.CurrentSliceRegularity t) :
    d.PoloidalEnergyRegularity t := by
  obtain ⟨a,b,ha,hb,H⟩ := hr.joint
  refine ⟨hr.positive,fun y hy => (H t ⟨ha.le,hb.le⟩ y hy).of_le (by decide),
    fun y hy => (hr.vacuum y hy).of_le (by decide),?_⟩
  intro y
  obtain ⟨W,hW,eq⟩ := hr.wall.exterior y
  exact ⟨W,hW.of_le (by decide),eq⟩

theorem PhysicalData.PoloidalEnergyRegularity.spatial {d : PhysicalData} {t : ℝ} (h : d.PoloidalEnergyRegularity t)
    (x : E 5) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 (d.wInterior t) x :=
  (h.interior x hx).comp (f := fun y : E 5 => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)

/-- The joint second derivatives suffice to make the spatial Laplacian
continuous in time and space. -/
theorem joint_laplacian_continuousAt {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : ContDiffAt ℝ 2 W q) :
    ContinuousAt (fun m : ℝ × E n => laplacian (fun y => W (m.1,y)) m.2) q := by
  let P (i : Fin n) (m : ℝ × E n) := spatialPartial i (fun y => W (m.1,y)) m.2
  have first (i : Fin n) : ContDiffAt ℝ 1 (P i) q := by
    have e : P i =ᶠ[𝓝 q] fun m => fderiv ℝ W m (0,EuclideanSpace.single i 1) :=
      (h.eventually (by decide)).mono (fun _ hm => space_slice_jet (hm.differentiableAt (by decide)) i)
    exact ((h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).congr_of_eventuallyEq e
  suffices H : ContDiffAt ℝ 0 (fun m : ℝ × E n => laplacian (fun y => W (m.1,y)) m.2) q from H.continuousAt
  apply ContDiffAt.sum
  intro i _
  have e : (fun m : ℝ × E n => spatialPartial i (fun y => P i (m.1,y)) m.2) =ᶠ[𝓝 q]
      fun m => fderiv ℝ (P i) m (0,EuclideanSpace.single i 1) :=
    ((first i).eventually (by decide)).mono (fun _ hm => space_slice_jet (hm.differentiableAt (by decide)) i)
  exact (((first i).fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).congr_of_eventuallyEq e

end Cowling
