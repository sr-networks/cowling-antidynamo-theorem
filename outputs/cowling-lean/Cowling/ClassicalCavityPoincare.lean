module

public import Cowling.ClassicalCavityMeans

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- A patch has oscillation control relative to a fixed interior reference ball
when one constant works for all continuously differentiable scalar probes. -/
def CavityControlled (D B A : Set (E 2)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : E 2 → ℝ, ContDiff ℝ 1 φ →
    cavityOsc A φ (cavityMean B φ) ≤ C*cavityGradientMass D φ

theorem CavityControlled.mono {D B A S : Set (E 2)} (h : CavityControlled D B A)
    (hb : Bornology.IsBounded A) (hs : S ⊆ A) : CavityControlled D B S := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun φ hf => le_trans ?_ (h φ hf)⟩
  exact setIntegral_mono_set (cavity_continuous_integrable hb (hf.continuous.sub continuous_const).abs)
    (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun x hx => hs hx))

theorem CavityControlled.transfer {D B A S : Set (E 2)} (h : CavityControlled D B S)
    (hbd : Bornology.IsBounded D) (hD : MeasurableSet D) (hA : MeasurableSet A) (hS : MeasurableSet S)
    (ha : A ⊆ D) (hs : S ⊆ D) (hv : 0 < volume.real S)
    (hvis : ∀ x ∈ A, ∀ y ∈ S, segment ℝ x y ⊆ D) : CavityControlled D B A := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨K,hK,hpair⟩ := cavity_transfer_oscillation hbd hD hA hS ha hs hv hvis
  refine ⟨(K+volume.real A*C)/volume.real S,div_nonneg (add_nonneg hK (mul_nonneg measureReal_nonneg hC)) hv.le,?_⟩
  intro φ hf
  calc
    _ ≤ _ := hpair φ hf (cavityMean B φ)
    _ ≤ (K*cavityGradientMass D φ+volume.real A*(C*cavityGradientMass D φ))/volume.real S :=
      div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h φ hf) measureReal_nonneg)) hv.le
    _ = _ := by ring

theorem cavity_ball_area_pos (p : E 2) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball p r) :=
  ENNReal.toReal_pos (measure_ball_pos volume p hr).ne' measure_ball_lt_top.ne

/-- Controlled patches cover a bounded region with a single global constant
when finitely many of them cover its closure. -/
theorem cavity_control_of_cover {D B : Set (E 2)} (ho : IsOpen D) (hbd : Bornology.IsBounded D)
    (hc : ∀ x ∈ closure D, ∃ U : Set (E 2), IsOpen U ∧ x ∈ U ∧ CavityControlled D B (D ∩ U)) :
    CavityControlled D B D := by
  choose U hU hxU C hC hbound using (fun x : closure D => hc x x.2)
  obtain ⟨I,hI⟩ := hbd.isCompact_closure.elim_nhds_subcover' (fun z hz => U ⟨z,hz⟩) (fun z hz => (hU _).mem_nhds (hxU ⟨z,hz⟩))
  refine ⟨∑ i ∈ I, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro φ hf
  let v := fun x => |φ x-cavityMean B φ|
  let S := fun i => D ∩ U i
  have hm i : MeasurableSet (S i) := ho.measurableSet.inter (hU i).measurableSet
  have hn (S' : Set (E 2)) (x : E 2) : 0 ≤ S'.indicator v x := by
    by_cases hx : x ∈ S' <;> simp [hx,v]
  have he (x : E 2) : D.indicator v x ≤ ∑ i ∈ I, (S i).indicator v x := by
    by_cases hx : x ∈ D
    · obtain ⟨i,hi,hiU⟩ := mem_iUnion₂.mp (hI (subset_closure hx))
      have hxi : x ∈ S i := ⟨hx,hiU⟩
      rw [indicator_of_mem hx,←indicator_of_mem hxi v]
      exact Finset.single_le_sum (fun j _ => hn (S j) x) hi
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun j _ => hn (S j) x)
  have hcv : Continuous v := (hf.continuous.sub continuous_const).abs
  have hi := (cavity_continuous_integrable hbd hcv).integrable_indicator ho.measurableSet
  have hs i := (cavity_continuous_integrable (hbd.subset (inter_subset_left (t := U i))) hcv).integrable_indicator (hm i)
  have h := integral_mono hi (integrable_finsetSum I (fun i _ => hs i)) he
  rw [integral_indicator ho.measurableSet,integral_finsetSum I (fun i _ => hs i)] at h
  rw [Finset.sum_mul]
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  change (∫ x, (S i).indicator v x) ≤ _
  rw [integral_indicator (hm i)]
  exact hbound i φ hf

/-- On every bounded connected planar domain with regular boundary, the
integral of the gradient controls the integral deviation from the average on
any fixed interior ball. The bound is uniform over all smooth test functions. -/
theorem smooth_cavity_poincare {D : Set (E 2)} (ho : IsOpen D) (hbd : Bornology.IsBounded D)
    (hc : IsConnected D) (hw : Weak.SmoothBoundary D) {a : E 2} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hB : ball a r₀ ⊆ D) : CavityControlled D (ball a r₀) D := by
  let B := ball a r₀
  let Good := {x : E 2 | ∃ U : Set (E 2), IsOpen U ∧ x ∈ U ∧ CavityControlled D B (D ∩ U)}
  have hGood : IsOpen Good := isOpen_iff_forall_mem_open.mpr (by
    rintro x ⟨U,hU,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,hU,hy,h⟩,hU,hx⟩)
  have hbase : CavityControlled D B B := cavity_anchor_oscillation hbd ho.measurableSet measurableSet_ball hB
    (cavity_ball_area_pos _ hr₀) (fun x hx y hy => ((convex_ball a r₀).segment_subset hx hy).trans hB)
  have hnon : (D ∩ Good).Nonempty := ⟨a,hB (mem_ball_self hr₀),B,isOpen_ball,mem_ball_self hr₀,
    hbase.mono (hbd.subset hB) inter_subset_right⟩
  have hclosed (x : E 2) (hx : x ∈ D) (hcl : x ∈ closure Good) : x ∈ Good := by
    obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨y,hy,hgood⟩ := mem_closure_iff_nhds.mp hcl _ (ball_mem_nhds x hr)
    obtain ⟨V,hV,hyV,hcontrol⟩ := hgood
    obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.inter hV).mem_nhds (show y ∈ ball x r ∩ V from ⟨hy,hyV⟩))
    have hsmall : CavityControlled D B (ball y s) := hcontrol.mono (hbd.subset inter_subset_left)
      (fun z hz => ⟨hin (hS hz).1,(hS hz).2⟩)
    refine ⟨ball x r,isOpen_ball,mem_ball_self hr,hsmall.transfer hbd ho.measurableSet
      (ho.inter isOpen_ball).measurableSet measurableSet_ball inter_subset_left (fun _ h => hin (hS h).1)
      (cavity_ball_area_pos _ hs) ?_⟩
    exact fun z hz w hw => ((convex_ball x r).segment_subset hz.2 (hS hw).1).trans hin
  have hcov : D ⊆ Good ∪ (closure Good)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure Good
    · exact Or.inl (hclosed x hx h)
    · exact Or.inr h
  have hDG := hc.isPreconnected.subset_left_of_subset_union hGood isClosed_closure.isOpen_compl
    (disjoint_left.mpr (fun _ hg hn => hn (subset_closure hg))) hcov hnon
  apply cavity_control_of_cover ho hbd
  intro x hx
  obtain ⟨r,hr,p,s,hs,hp,hvis⟩ := cavity_visible_ball ho hw hx
  obtain ⟨V,hV,hpV,hcontrol⟩ := hDG (hp (mem_ball_self hs))
  obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.inter hV).mem_nhds
    (show p ∈ ball p s ∩ V from ⟨mem_ball_self hs,hpV⟩))
  have hsmall : CavityControlled D B (ball p e) := hcontrol.mono (hbd.subset inter_subset_left)
    (fun z hz => ⟨hp (hE hz).1,(hE hz).2⟩)
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,hsmall.transfer hbd ho.measurableSet (ho.inter isOpen_ball).measurableSet
    measurableSet_ball inter_subset_left (fun _ h => hp (hE h).1) (cavity_ball_area_pos _ he)
    (fun y hy z hz => hvis y hy z (hE hz).1)⟩

end Cowling
