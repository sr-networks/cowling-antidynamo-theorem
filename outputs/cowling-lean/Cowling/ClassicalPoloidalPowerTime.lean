module

public import Cowling.ClassicalPoloidalPowerBalance
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A joint derivative of order three gives joint first-order regularity of the
spatial Laplacian, including continuity of its actual time derivative. -/
theorem poloidal_laplacian_joint_c1 {n : ℕ} {W : ℝ × E n → ℝ} {q : ℝ × E n} (h : ContDiffAt ℝ 3 W q) :
    ContDiffAt ℝ 1 (fun m : ℝ × E n => laplacian (fun y => W (m.1,y)) m.2) q := by
  let P (i : Fin n) (m : ℝ × E n) := spatialPartial i (fun y => W (m.1,y)) m.2
  have first (i : Fin n) : ContDiffAt ℝ 2 (P i) q := by
    have e : P i =ᶠ[𝓝 q] fun m => fderiv ℝ W m (0,EuclideanSpace.single i 1) :=
      (h.eventually (by decide)).mono (fun _ hm => space_slice_jet (hm.differentiableAt (by decide)) i)
    exact ((h.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const).congr_of_eventuallyEq e
  apply ContDiffAt.sum
  intro i _
  have e : (fun m : ℝ × E n => spatialPartial i (fun y => P i (m.1,y)) m.2) =ᶠ[𝓝 q]
      fun m => fderiv ℝ (P i) m (0,EuclideanSpace.single i 1) :=
    ((first i).eventually (by decide)).mono (fun _ hm => space_slice_jet (hm.differentiableAt (by decide)) i)
  exact (((first i).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).congr_of_eventuallyEq e

/-- Local smoothness on a compact time slab justifies differentiating the conductor
integral of a nonlinear scalar energy. The domination used here is confined
to this slab and places no uniform bound on time derivatives of coefficients. -/
theorem conductor_power_integral_time_derivative {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {z : ℝ → E n → ℝ} {a t b : ℝ} (ha : a < t) (hb' : t < b)
    (hc : ∀ s ∈ Icc a b, ∀ x ∈ closure G, ContDiffAt ℝ 1 (fun q : ℝ × E n => z q.1 q.2) (s,x))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    let v (x : E n) := deriv Φ (z t x)*deriv (fun s => z s x) t
    IntegrableOn v G ∧
      HasDerivAt (fun s => ∫ x in G, Φ (z s x)) (∫ x in G, v x) t := by
  intro v
  let I := Icc a b
  let S := I ×ˢ closure G
  let Z (m : ℝ × E n) := z m.1 m.2
  let F := Φ ∘ Z
  let D (m : ℝ × E n) := fderiv ℝ F m (1,0)
  have hZ (m : ℝ × E n) (hm : m ∈ S) : ContDiffAt ℝ 1 Z m := hc _ hm.1 _ hm.2
  have hF (m : ℝ × E n) (hm : m ∈ S) : ContDiffAt ℝ 1 F m := hΦ.contDiffAt.comp _ (hZ _ hm)
  have hD (m : ℝ × E n) (hm : m ∈ S) : ContinuousAt D m :=
    (((hF m hm).fderiv_right (m := 0) (by decide)).continuousAt).clm_apply continuousAt_const
  have hS := (isCompact_Icc (a := a) (b := b)).prod hb.isCompact_closure
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (show ContinuousOn D S from fun m hm => (hD m hm).continuousWithinAt)
  have hI : I ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ha hb') Ioo_subset_Icc_self
  have ht : t ∈ I := ⟨ha.le,hb'.le⟩
  have hvalue (s : ℝ) (hs : s ∈ I) : ContinuousOn (fun x => F (s,x)) (closure G) := fun x hx =>
    ((hF (s,x) ⟨hs,hx⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hdz : ContinuousOn (fun x => D (t,x)) (closure G) := fun x hx =>
    ((hD (t,x) ⟨ht,hx⟩).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have dF (s : ℝ) (hs : s ∈ I) (x : E n) (hx : x ∈ closure G) :
      HasDerivAt (fun u => F (u,x)) (D (s,x)) s := time_slice_jet ((hF _ ⟨hs,hx⟩).differentiableAt (by decide))
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict G) (F := fun s x => F (s,x))
    (F' := fun s x => D (s,x)) (bound := fun _ => M) hI
    (mem_of_superset hI (fun s hs => ((hvalue s hs).mono subset_closure).aestronglyMeasurable ho.measurableSet))
    (((hvalue t ht).integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set subset_closure)
    ((hdz.mono subset_closure).aestronglyMeasurable ho.measurableSet)
    (ae_restrict_of_forall_mem ho.measurableSet (fun x hx s hs => hM (s,x) ⟨hs,subset_closure hx⟩))
    (integrable_const M) (ae_restrict_of_forall_mem ho.measurableSet (fun x hx s hs => dF s hs x (subset_closure hx)))
  have e : (fun x => D (t,x)) =ᵐ[volume.restrict G] v := by
    apply ae_restrict_of_forall_mem ho.measurableSet
    intro x hx
    have hzt := time_slice_jet ((hZ (t,x) ⟨ht,subset_closure hx⟩).differentiableAt (by decide))
    have hchain := ((hΦ.differentiable (by decide) (z t x)).hasDerivAt.comp t hzt.differentiableAt.hasDerivAt).deriv
    exact (dF t ht x (subset_closure hx)).deriv.symm.trans hchain
  exact ⟨H.1.congr e,(integral_congr_ae e) ▸ H.2⟩

/-- For the poloidal current the required joint derivative follows from
three local derivatives of the conductor-side potential on the slab. -/
theorem poloidal_power_integral_time_derivative {n : ℕ} {G : Set (E n)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {W : ℝ × E n → ℝ} {a t b : ℝ} (ha : a < t) (hb' : t < b)
    (hc : ∀ s ∈ Icc a b, ∀ x ∈ closure G, ContDiffAt ℝ 3 W (s,x))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    let z (s : ℝ) (x : E n) := laplacian (fun y => W (s,y)) x
    let v (x : E n) := deriv Φ (z t x)*deriv (fun s => z s x) t
    IntegrableOn v G ∧
      HasDerivAt (fun s => ∫ x in G, Φ (z s x)) (∫ x in G, v x) t := by
  intro z v
  exact conductor_power_integral_time_derivative (z := z) ho hb ha hb' (fun s hs x hx => poloidal_laplacian_joint_c1 (hc s hs x hx)) hΦ

end Cowling
