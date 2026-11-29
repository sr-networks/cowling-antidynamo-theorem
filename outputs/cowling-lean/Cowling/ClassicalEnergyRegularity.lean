module

public import Cowling.ClassicalPowerInequality
public import Cowling.ClassicalPoloidalFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Magnetic energy uses two spatial derivatives and continuous mixed derivatives
with one time differentiation. The exterior regularity holds up to each wall on
its vacuum side. -/
structure PhysicalData.PoloidalEnergyRegularity (d : PhysicalData) (t : ℝ) : Prop where
  positive : 0 < t
  interior : ∀ y ∈ closure d.conductor5, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,y)
  vacuum : ∀ y ∈ (closure d.conductor5)ᶜ, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,y)
  exterior : ∀ y : ↥(frontier d.conductor5), ∃ W : ℝ × E 5 → ℝ, SpatialTimeTwoAt W (t,(y:E 5)) ∧
    ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2


/-- This is the regularity of a classical parabolic scalar on one side of a
wall. It has two spatial derivatives and continuous first space-time derivatives. -/
structure ParabolicScalarAt {n : ℕ} (W : ℝ × E n → ℝ) (p : ℝ × E n) : Prop where
  joint : ContDiffAt ℝ 1 W p
  spatial : ContDiffAt ℝ 2 (fun y => W (p.1,y)) p.2

/-- The conductor Laplacian is continuous in space and time, as it is for a
classical parabolic solution with continuous second spatial derivatives. The
vacuum representative on each wall supplies its one-sided spatial derivatives. -/
structure PhysicalData.PoloidalParabolicRegularity (d : PhysicalData) (t : ℝ) : Prop where
  positive : 0 < t
  interior : ∀ y ∈ closure d.conductor5, ParabolicScalarAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,y)
  laplacian : ∀ y ∈ closure d.conductor5, ContinuousAt (fun p : ℝ × E 5 => laplacian (d.wInterior p.1) p.2) (t,y)
  vacuum : ∀ y ∈ (closure d.conductor5)ᶜ, ParabolicScalarAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,y)
  exterior : ∀ y : ↥(frontier d.conductor5), ∃ W : ℝ × E 5 → ℝ, ParabolicScalarAt W (t,(y:E 5)) ∧
    ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2

theorem PhysicalData.PoloidalParabolicRegularity.spatial {d : PhysicalData} {t : ℝ} (h : d.PoloidalParabolicRegularity t)
    (x : E 5) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 (d.wInterior t) x :=
  (h.interior x hx).spatial

theorem PhysicalData.PoloidalEnergyRegularity.parabolic {d : PhysicalData} {t : ℝ} (h : d.PoloidalEnergyRegularity t) :
    d.PoloidalParabolicRegularity t := by
  refine ⟨h.positive,fun x hx => ⟨(h.interior x hx).point.joint,(h.interior x hx).point.spatial⟩,
    fun x hx => (h.interior x hx).laplacian_continuous,
    fun x hx => ⟨(h.vacuum x hx).point.joint,(h.vacuum x hx).point.spatial⟩,?_⟩
  intro y
  obtain ⟨W,hW,eq⟩ := h.exterior y
  exact ⟨W,⟨hW.point.joint,hW.point.spatial⟩,eq⟩

theorem PhysicalData.CurrentSliceRegularity.energy {d : PhysicalData} {t : ℝ} (hr : d.CurrentSliceRegularity t) :
    d.PoloidalEnergyRegularity t := by
  obtain ⟨a,b,ha,hb,H⟩ := hr.joint
  refine ⟨hr.positive,fun y hy => (H t ⟨ha.le,hb.le⟩ y hy).point.lower,
    fun y hy => (hr.vacuum y hy).point.lower,?_⟩
  intro y
  obtain ⟨W,hW,eq⟩ := hr.wall.exterior y
  exact ⟨W,hW.point.lower,eq⟩

theorem PhysicalData.PoloidalEnergyRegularity.spatial {d : PhysicalData} {t : ℝ} (h : d.PoloidalEnergyRegularity t)
    (x : E 5) (hx : x ∈ closure d.conductor5) : ContDiffAt ℝ 2 (d.wInterior t) x :=
  (h.interior x hx).point.spatial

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
