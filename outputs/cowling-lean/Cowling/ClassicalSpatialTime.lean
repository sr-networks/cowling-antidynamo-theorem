module

public import Cowling.ClassicalElectricProfiles
public import Cowling.ClassicalMixedRectangle

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

theorem time_slice_jet {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : DifferentiableAt ℝ W (t,y)) :
    HasDerivAt (fun s => W (s,y)) (fderiv ℝ W (t,y) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem space_slice_jet {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : DifferentiableAt ℝ W (t,y)) (i : Fin n) :
    spatialPartial i (fun z => W (t,z)) y = fderiv ℝ W (t,y) (0,EuclideanSpace.single i 1) := by
  have he := (h.hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))).fderiv
  change fderiv ℝ (W ∘ Prod.mk t) y _ = _
  rw [he]; rfl


/-- The spatial derivative of a space-time function holds the time fixed. -/
def spatialSlicePartial {n : ℕ} (i : Fin n) (W : ℝ × E n → ℝ) (p : ℝ × E n) : ℝ :=
  spatialPartial i (fun y => W (p.1,y)) p.2

/-- The temporal derivative of a space-time function holds the spatial point fixed. -/
def timeSlicePartial {n : ℕ} (W : ℝ × E n → ℝ) (p : ℝ × E n) : ℝ :=
  deriv (fun s => W (s,p.2)) p.1

theorem spatialSlicePartial_regular {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} {m k : ℕ∞ω}
    (h : ContDiffAt ℝ k W q) (hm : m+1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (spatialSlicePartial i W) q := by
  have h₁ : (1:ℕ∞ω) ≤ k := (le_add_of_nonneg_left (zero_le : 0 ≤ m) : 1 ≤ m+1).trans hm
  have eq := ((h.of_le h₁).eventually (by decide)).mono (fun p hp => space_slice_jet hp.differentiableAt_one i)
  exact ((h.fderiv_right hm).clm_apply contDiffAt_const).congr_of_eventuallyEq eq

theorem timeSlicePartial_regular {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} {m k : ℕ∞ω}
    (h : ContDiffAt ℝ k W q) (hm : m+1 ≤ k) : ContDiffAt ℝ m (timeSlicePartial W) q := by
  have h₁ : (1:ℕ∞ω) ≤ k := (le_add_of_nonneg_left (zero_le : 0 ≤ m) : 1 ≤ m+1).trans hm
  have eq := ((h.of_le h₁).eventually (by decide)).mono (fun p hp => (time_slice_jet hp.differentiableAt_one).deriv)
  exact ((h.fderiv_right hm).clm_apply contDiffAt_const).congr_of_eventuallyEq eq

/-- These local derivatives allow one time differentiation and two spatial
differentiations. The mixed partials are recorded as ordinary continuous
derivatives. Their equality follows from the rectangular mean-value theorem. -/
structure SpatialTimeTwoPoint {n : ℕ} (W : ℝ × E n → ℝ) (q : ℝ × E n) : Prop where
  joint : ContDiffAt ℝ 1 W q
  spatial : ContDiffAt ℝ 2 (fun y => W (q.1,y)) q.2
  spatialJoint : ∀ i, ContDiffAt ℝ 1 (spatialSlicePartial i W) q
  temporal : ContDiffAt ℝ 1 (fun y => timeSlicePartial W (q.1,y)) q.2
  mixed : ∀ i, ContinuousAt (spatialSlicePartial i (timeSlicePartial W)) q

/-- The indicated spatial and mixed derivatives exist on a neighborhood of the point. -/
def SpatialTimeTwoAt {n : ℕ} (W : ℝ × E n → ℝ) (q : ℝ × E n) : Prop :=
  ∀ᶠ p in 𝓝 q, SpatialTimeTwoPoint W p

theorem SpatialTimeTwoAt.point {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : SpatialTimeTwoAt W q) :
    SpatialTimeTwoPoint W q := mem_of_mem_nhds h

theorem SpatialTimeTwoAt.eventually {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : SpatialTimeTwoAt W q) :
    ∀ᶠ p in 𝓝 q, SpatialTimeTwoAt W p := eventually_eventually_nhds.mpr h

theorem SpatialTimeTwoAt.of_joint {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : ContDiffAt ℝ 2 W q) : SpatialTimeTwoAt W q := by
  filter_upwards [h.eventually (by decide)] with p hp
  have T := timeSlicePartial_regular (m := 1) hp (by decide)
  refine ⟨hp.of_le (by decide),hp.comp (f := fun y => (p.1,y)) p.2 (contDiffAt_const.prodMk contDiffAt_id),
    spatialSlicePartial_regular hp (by decide),T.comp (f := fun y => (p.1,y)) p.2 (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  exact fun i => (spatialSlicePartial_regular (m := 0) T (by decide) i).continuousAt

/-- Differentiating a spatial coordinate once in time agrees with differentiating the
time derivative in that spatial coordinate. No pure second time derivative enters. -/
theorem SpatialTimeTwoAt.time_of_partial {n : ℕ} {W : ℝ × E n → ℝ} {t : ℝ} {y : E n}
    (h : SpatialTimeTwoAt W (t,y)) (i : Fin n) : HasDerivAt (fun s => spatialPartial i (fun z => W (s,z)) y)
      (spatialPartial i (fun z => deriv (fun s => W (s,z)) t) y) t := by
  let e : E n := EuclideanSpace.single i 1
  let L (p : ℝ × ℝ) : ℝ × E n := (t+p.1,y+p.2 • e)
  let A := timeSlicePartial (spatialSlicePartial i W)
  let B := spatialSlicePartial i (timeSlicePartial W)
  have origin : L (0,0) = (t,y) := by simp [L]
  have cL : Continuous L := by unfold L; fun_prop
  have near : Tendsto L (𝓝 (0,0)) (𝓝 (t,y)) := origin ▸ cL.continuousAt
  have line {g : E n → ℝ} {r : ℝ} (hg : DifferentiableAt ℝ g (y+r • e)) :
      HasDerivAt (fun s : ℝ => g (y+s • e)) (fderiv ℝ g (y+r • e) e) r := by
    have v : HasDerivAt (fun s : ℝ => y+s • e) e r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).smul_const e).const_add y)
    exact hg.hasFDerivAt.comp_hasDerivAt r v
  have time {F : ℝ × E n → ℝ} {s r : ℝ} (hr : ContDiffAt ℝ 1 F (L (s,r))) :
      HasDerivAt (fun z => F (L (z,r))) (timeSlicePartial F (L (s,r))) s := by
    have slice := (time_slice_jet (t := t+s) (y := y+r • e) hr.differentiableAt_one).differentiableAt.hasDerivAt
    simpa only [L,timeSlicePartial,Function.comp_def,mul_one] using slice.comp s ((hasDerivAt_id' s).const_add t)
  have ca : ContinuousAt A (L (0,0)) := by
    rw [origin]
    exact (timeSlicePartial_regular (m := 0) (h.point.spatialJoint i) (by decide)).continuousAt
  have cb : ContinuousAt B (L (0,0)) := by rw [origin]; exact h.point.mixed i
  have mixed := continuous_mixed_partials_commute
    (f := fun s r => W (L (s,r))) (x := fun s r => timeSlicePartial W (L (s,r))) (y := fun s r => spatialSlicePartial i W (L (s,r)))
    (a := fun s r => A (L (s,r))) (b := fun s r => B (L (s,r))) (by
      filter_upwards [near.eventually h] with p hp
      exact ⟨line (hp.spatial.differentiableAt (by decide)),time (hp.spatialJoint i),time hp.joint,line hp.temporal.differentiableAt_one⟩)
    (ca.comp cL.continuousAt) (cb.comp cL.continuousAt)
  change A (L (0,0)) = B (L (0,0)) at mixed
  rw [origin] at mixed
  exact (time_slice_jet (h.point.spatialJoint i).differentiableAt_one).differentiableAt.hasDerivAt.congr_deriv mixed

end Cowling
