module

public import Cowling.ClassicalSlabRegularity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Equality with a local representative on an open side extends to its
spatial closure at all nearby times when both spatial traces are continuous. -/
theorem side_values_from_local_continuity {S : Set (E 3)} {B U : ℝ × E 3 → E 3} {z : ℝ × E 3}
    (hU : ∀ᶠ p in 𝓝 z, ContinuousAt U p) (hB : ∀ᶠ s in 𝓝 z.1, Continuous fun y => B (s,y))
    (eq : ∀ᶠ p in 𝓝 z, p.2 ∈ S → U p = B p) :
    ∀ᶠ p in 𝓝 z, p.2 ∈ closure S → U p = B p := by
  filter_upwards [hU,eventually_eventually_nhds.mpr eq,
    (continuous_fst.tendsto z).eventually hB] with p hp he hb hcl
  let : (𝓝[S] p.2).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have slice : ContinuousAt (fun y : E 3 => (p.1,y)) p.2 := continuousAt_const.prodMk continuousAt_id
  have hnear : (fun y => U (p.1,y)) =ᶠ[𝓝[S] p.2] (fun y => B (p.1,y)) :=
    eventually_nhdsWithin_iff.mpr (slice.tendsto.eventually he)
  exact tendsto_nhds_unique (((hp.comp (f := fun y => (p.1,y)) slice).tendsto.mono_left
    nhdsWithin_le_nhds).congr' hnear) (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem side_values_in_space_time {S : Set (E 3)} {B U : ℝ × E 3 → E 3} {z : ℝ × E 3}
    (hU : ContDiffAt ℝ 1 U z) (hB : ∀ᶠ s in 𝓝 z.1, Continuous fun y => B (s,y))
    (eq : ∀ᶠ p in 𝓝 z, p.2 ∈ S → U p = B p) :
    ∀ᶠ p in 𝓝 z, p.2 ∈ closure S → U p = B p :=
  side_values_from_local_continuity ((hU.eventually (by decide)).mono (fun _ h => h.continuousAt)) hB eq

/-- The time derivative of a local joint representative gives the
continuous one-sided time derivative on the whole closed side. -/
theorem time_derivative_continuous_on_side {S : Set (E 3)} {B U : ℝ × E 3 → E 3} {z : ℝ × E 3}
    (hz : z.2 ∈ closure S) (hU : ContDiffAt ℝ 1 U z) (hB : ∀ᶠ s in 𝓝 z.1, Continuous fun y => B (s,y))
    (eq : ∀ᶠ p in 𝓝 z, p.2 ∈ S → U p = B p) :
    ContinuousWithinAt (fun p : ℝ × E 3 => deriv (fun s => B (s,p.2)) p.1) (univ ×ˢ closure S) z := by
  have H := side_values_in_space_time hU hB eq
  have A : ContinuousAt (fun p : ℝ × E 3 => fderiv ℝ U p (1,0)) z :=
    (hU.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply continuousAt_const
  apply A.continuousWithinAt.congr_of_eventuallyEq_of_mem _ (show z ∈ univ ×ˢ closure S from ⟨mem_univ _,hz⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.eventually (by decide)),
    mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr H),self_mem_nhdsWithin] with p hp he hc
  have slice : ContinuousAt (fun s : ℝ => (s,p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
  have match' : (fun s => B (s,p.2)) =ᶠ[𝓝 p.1] (fun s => U (s,p.2)) :=
    (slice.tendsto.eventually he).mono (fun _ h => (h hc.2).symm)
  have hd : HasDerivAt (fun s => U (s,p.2)) (fderiv ℝ U p (1,0)) p.1 :=
    (hp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact (hd.congr_of_eventuallyEq match').deriv

/-- A one-sided representative supplies both the physical field and its
time derivative continuously on the closure of the same side. -/
theorem field_and_time_derivative_continuous_on_side {S : Set (E 3)} {B U : ℝ × E 3 → E 3} {z : ℝ × E 3}
    (hz : z.2 ∈ closure S) (hU : ContDiffAt ℝ 1 U z) (hB : ∀ᶠ s in 𝓝 z.1, Continuous fun y => B (s,y))
    (eq : ∀ᶠ p in 𝓝 z, p.2 ∈ S → U p = B p) :
    ContinuousWithinAt (fun p : ℝ × E 3 => (B p,deriv (fun s => B (s,p.2)) p.1)) (univ ×ˢ closure S) z := by
  refine ContinuousWithinAt.prodMk ?_ (time_derivative_continuous_on_side hz hU hB eq)
  apply hU.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem _ (show z ∈ univ ×ˢ closure S from ⟨mem_univ _,hz⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (side_values_in_space_time hU hB eq),self_mem_nhdsWithin] with p hp h
  exact (hp h.2).symm

/-- Local continuity from the right at time zero and continuity on positive
slabs give continuity on a closed initial slab, also on the boundary of the spatial set. -/
theorem continuousOn_closed_initial_slab {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    {S : Set X} {f : ℝ × X → F} {T : ℝ}
    (init : ∀ x ∈ S, ContinuousWithinAt f (Ici (0:ℝ) ×ˢ S) (0,x))
    (pos : ∀ a > (0:ℝ), ∀ b : ℝ, ContinuousOn f (Icc a b ×ˢ S)) :
    ContinuousOn f (Icc 0 T ×ˢ S) := by
  intro ⟨t,x⟩ ht
  rcases eq_or_lt_of_le ht.1.1 with rfl|hp
  · exact (init x ht.2).mono (prod_mono (fun _ h => h.1) Subset.rfl)
  have interval : Icc (t/2) (t+1) ×ˢ (univ : Set X) ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  apply ((pos _ (half_pos hp) (t+1)) (t,x) ⟨⟨by linarith,by linarith⟩,ht.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds interval,self_mem_nhdsWithin] with p h₁ h₂ using ⟨h₁.1,h₂.2⟩

end Cowling
