module

public import Cowling.ClassicalSpatialTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

theorem spatialSlicePartial_congr_near {n : ℕ} {U V : ℝ × E n → ℝ} {q : ℝ × E n} (H : U =ᶠ[𝓝 q] V) (i : Fin n) :
    spatialSlicePartial i U =ᶠ[𝓝 q] spatialSlicePartial i V := by
  filter_upwards [eventually_eventually_nhds.mpr H] with p hp
  have h : (fun y => U (p.1,y)) =ᶠ[𝓝 p.2] fun y => V (p.1,y) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hp
  exact congrArg (fun F : E n →L[ℝ] ℝ => F (EuclideanSpace.single i 1)) h.fderiv_eq

theorem timeSlicePartial_congr_near {n : ℕ} {U V : ℝ × E n → ℝ} {q : ℝ × E n} (H : U =ᶠ[𝓝 q] V) :
    timeSlicePartial U =ᶠ[𝓝 q] timeSlicePartial V := by
  filter_upwards [eventually_eventually_nhds.mpr H] with p hp
  have h : (fun s => U (s,p.2)) =ᶠ[𝓝 p.1] fun s => V (s,p.2) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hp
  exact h.deriv_eq

theorem SpatialTimeTwoAt.congr_of_eventuallyEq {n : ℕ} {U V : ℝ × E n → ℝ} {q : ℝ × E n} (h : SpatialTimeTwoAt V q)
    (he : U =ᶠ[𝓝 q] V) : SpatialTimeTwoAt U q := by
  filter_upwards [h,eventually_eventually_nhds.mpr he] with p hp eq
  have T := timeSlicePartial_congr_near eq
  have L : Tendsto (fun y : E n => (p.1,y)) (𝓝 p.2) (𝓝 p) := continuousAt_const.prodMk continuousAt_id
  exact ⟨hp.joint.congr_of_eventuallyEq eq,hp.spatial.congr_of_eventuallyEq (L.eventually eq),
    fun i => (hp.spatialJoint i).congr_of_eventuallyEq (spatialSlicePartial_congr_near eq i),
    hp.temporal.congr_of_eventuallyEq (L.eventually T),fun i => (hp.mixed i).congr_of_eventuallyEq (spatialSlicePartial_congr_near T i)⟩

theorem SpatialTimeTwoAt.laplacian_continuous {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : SpatialTimeTwoAt W q) :
    ContinuousAt (fun p : ℝ × E n => laplacian (fun y => W (p.1,y)) p.2) q :=
  (ContDiffAt.sum (fun i _ => spatialSlicePartial_regular (m := 0) (h.point.spatialJoint i) (by decide) i)).continuousAt

/-- At third order the potential has three spatial derivatives and the time
derivative has two spatial derivatives. Each first spatial partial has the
same second-order spatial and mixed regularity used in the energy proof. -/
structure SpatialTimeThreePoint {n : ℕ} (W : ℝ × E n → ℝ) (q : ℝ × E n) : Prop where
  lower : SpatialTimeTwoAt W q
  spatial : ContDiffAt ℝ 3 (fun y => W (q.1,y)) q.2
  temporal : ContDiffAt ℝ 2 (fun y => timeSlicePartial W (q.1,y)) q.2
  spatialJoint : ∀ i, SpatialTimeTwoAt (spatialSlicePartial i W) q

def SpatialTimeThreeAt {n : ℕ} (W : ℝ × E n → ℝ) (q : ℝ × E n) : Prop :=
  ∀ᶠ p in 𝓝 q, SpatialTimeThreePoint W p

theorem SpatialTimeThreeAt.point {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : SpatialTimeThreeAt W q) :
    SpatialTimeThreePoint W q := mem_of_mem_nhds h

theorem SpatialTimeThreeAt.of_joint {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : ContDiffAt ℝ 3 W q) : SpatialTimeThreeAt W q := by
  filter_upwards [h.eventually (by decide)] with p hp
  refine ⟨SpatialTimeTwoAt.of_joint (hp.of_le (by decide)),hp.comp (f := fun y => (p.1,y)) p.2 (contDiffAt_const.prodMk contDiffAt_id),
    (timeSlicePartial_regular (m := 2) hp (by decide)).comp (f := fun y => (p.1,y)) p.2 (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  exact fun i => SpatialTimeTwoAt.of_joint (spatialSlicePartial_regular hp (by decide) i)

theorem SpatialTimeThreeAt.laplacian_c1 {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : SpatialTimeThreeAt W q) :
    ContDiffAt ℝ 1 (fun p : ℝ × E n => laplacian (fun y => W (p.1,y)) p.2) q :=
  ContDiffAt.sum (fun i _ => (h.point.spatialJoint i).point.spatialJoint i)

theorem SpatialTimeThreeAt.laplacian_time {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n} (h : SpatialTimeThreeAt W (t,y)) :
    HasDerivAt (fun s => laplacian (fun z => W (s,z)) y) (laplacian (fun z => deriv (fun s => W (s,z)) t) y) t := by
  have L : Tendsto (fun z : E n => (t,z)) (𝓝 y) (𝓝 (t,y)) := continuousAt_const.prodMk continuousAt_id
  apply HasDerivAt.fun_sum
  intro i _
  let P := spatialSlicePartial i W
  have he : (fun z => deriv (fun s => P (s,z)) t) =ᶠ[𝓝 y] spatialPartial i (fun z => deriv (fun s => W (s,z)) t) :=
    (L.eventually h).mono (fun z hz => (hz.lower.time_of_partial i).deriv)
  exact ((h.point.spatialJoint i).time_of_partial i).congr_deriv
    (congrArg (fun F : E n →L[ℝ] ℝ => F (EuclideanSpace.single i 1)) he.fderiv_eq)

end Cowling
