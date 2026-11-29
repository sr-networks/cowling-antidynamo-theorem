module

public import Cowling.ClassicalToroidalExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Moving a point radially inward while staying beyond every boundary point
preserves membership in the open vacuum section. -/
theorem vacuum_radial_segment {D : Set (E 2)} (ho : IsOpen D) {b a : ℝ}
    (hb : ∀ z ∈ frontier D, ‖z‖ ≤ b) (hab : b < a) (ha : 0 < a)
    {p : E 2} (hp : p ∈ D) (hr : a < ‖p‖) : (a/‖p‖) • p ∈ D := by
  let f := fun t : ℝ => (t/‖p‖) • p
  let I := Icc a ‖p‖
  have hf : Continuous f := (continuous_id.div_const _).smul continuous_const
  have hpre : IsPreconnected (f '' I) := isPreconnected_Icc.image _ hf.continuousOn
  have hnorm (t : ℝ) (ht : t ∈ I) : ‖f t‖ = t := by
    rw [show f t = _ from rfl,norm_smul,Real.norm_of_nonneg (div_nonneg (ha.le.trans ht.1) (norm_nonneg _)),
      div_mul_cancel₀ _ (ha.trans hr).ne']
  have hsub : f '' I ⊆ D ∪ (closure D)ᶜ := by
    rintro y ⟨t,ht,rfl⟩
    by_cases hy : f t ∈ D
    · exact Or.inl hy
    · apply Or.inr
      intro hc
      exact (hab.trans_le ht.1).not_ge ((hnorm t ht) ▸ hb _ (ho.frontier_eq.symm ▸ ⟨hc,hy⟩))
  have hdis : Disjoint D (closure D)ᶜ := disjoint_left.mpr (fun _ hd hc => hc (subset_closure hd))
  have hlast : p ∈ f '' I := ⟨‖p‖,right_mem_Icc.mpr hr.le,by simp [f,(ha.trans hr).ne']⟩
  rcases hpre.subset_or_subset ho isClosed_closure.isOpen_compl hdis hsub with h|h
  · exact h ⟨a,left_mem_Icc.mpr hr.le,rfl⟩
  · exact False.elim (h hlast (subset_closure hp))

/-- Intersecting a connected open section with a ball beyond its entire
boundary preserves connectedness whenever the ball contains a section point. -/
theorem connected_vacuum_truncation {D : Set (E 2)} (ho : IsOpen D) (hc : IsConnected D) {b R : ℝ}
    (hb : ∀ z ∈ frontier D, ‖z‖ ≤ b) (hR : max b 0 < R) (hne : (D ∩ ball 0 R).Nonempty) :
    IsConnected (D ∩ ball 0 R) := by
  refine ⟨hne,isPreconnected_of_forall_pair ?_⟩
  intro x hx y hy
  have hxy : max (max b 0) (max ‖x‖ ‖y‖) < R := max_lt hR (max_lt (by simpa using hx.2) (by simpa using hy.2))
  obtain ⟨a,ha,haR⟩ := exists_between hxy
  have ha₀ : 0 < a := (le_max_right b 0).trans_lt ((le_max_left ..).trans_lt ha)
  have hba : b < a := (le_max_left b 0).trans_lt ((le_max_left ..).trans_lt ha)
  let F := fun p : E 2 => (a/max a ‖p‖) • p
  have hd (p : E 2) : max a ‖p‖ ≠ 0 := (ha₀.trans_le (le_max_left ..)).ne'
  have hF : Continuous F := (continuous_const.div (continuous_const.max continuous_norm) hd).smul continuous_id
  have hfix {p : E 2} (hp : ‖p‖ ≤ a) : F p = p := by simp [F,max_eq_left hp,ha₀.ne']
  have hmaps : MapsTo F D (D ∩ ball 0 R) := by
    intro p hp
    by_cases hr : ‖p‖ ≤ a
    · rw [hfix hr]
      exact ⟨hp,by simpa using hr.trans_lt haR⟩
    · have hlt := lt_of_not_ge hr
      change (a/max a ‖p‖) • p ∈ _
      rw [max_eq_right hlt.le]
      refine ⟨vacuum_radial_segment ho hb hba ha₀ hp hlt,?_⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_nonneg ha₀.le (norm_nonneg _)),
        div_mul_cancel₀ _ (ha₀.trans hlt).ne']
      exact haR
  refine ⟨F '' D,image_subset_iff.mpr hmaps,⟨x,hx.1,hfix ?_⟩,⟨y,hy.1,hfix ?_⟩,
    hc.isPreconnected.image _ hF.continuousOn⟩
  · exact (le_max_left ..).trans ((le_max_right ..).trans ha.le)
  · exact (le_max_right ..).trans ((le_max_right ..).trans ha.le)

/-- A large circle adds a regular boundary separate from the physical wall. -/
theorem smooth_vacuum_truncation {D : Set (E 2)} (ho : IsOpen D) (hw : SmoothBoundary D) {b R : ℝ}
    (hb : ∀ z ∈ frontier D, ‖z‖ ≤ b) (hR : max b 0 < R) : SmoothBoundary (D ∩ ball 0 R) := by
  have hr : 0 < R := (le_max_right b 0).trans_lt hR
  intro x hx
  rcases frontier_inter_subset D (ball 0 R) hx with h|h
  · obtain ⟨U,hU,hxU,f,hf,hz,hd,hm⟩ := hw x h.1
    have hball : x ∈ ball 0 R := by simpa using (hb x h.1).trans_lt ((le_max_left ..).trans_lt hR)
    exact ⟨U ∩ ball 0 R,hU.inter isOpen_ball,⟨hxU,hball⟩,f,hf.mono inter_subset_left,hz,hd,
      fun y hy => by simp only [mem_inter_iff,hy.2,and_true,hm y hy.1]⟩
  · have hn : ‖x‖ = R := by simpa [frontier_ball _ hr.ne'] using h.2
    have hD : x ∈ D := by
      by_contra hnD
      have hfr : x ∈ frontier D := ho.frontier_eq.symm ▸ ⟨h.1,hnD⟩
      linarith only [hb x hfr,hn,(le_max_left b 0).trans_lt hR]
    let f := fun y : E 2 => ‖y‖^2-R^2
    have hf : ContDiff ℝ ∞ f := (contDiff_norm_sq ℝ).sub contDiff_const
    have hd : fderiv ℝ f x ≠ 0 := by
      have hder := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (R^2)).fderiv
      change fderiv ℝ f x = 2 • innerSL ℝ x at hder
      intro hz
      rw [hz] at hder
      have hval := congrArg (fun L : E 2 →L[ℝ] ℝ => L x) hder
      simp only [two_smul,add_apply,zero_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,hn] at hval
      linarith only [hval,sq_pos_of_pos hr]
    refine ⟨D,ho,hD,f,hf.contDiffOn,by simp [f,hn],hd,?_⟩
    intro y hy
    simp only [mem_inter_iff,hy,true_and,mem_ball,dist_zero_right,f,sub_neg]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm

/-- Every compact part of a connected smooth signed section with bounded
boundary is contained in a bounded smooth connected truncation. Reflection
symmetry of the section is preserved by the circular cut. -/
theorem bounded_symmetric_vacuum_section {D K : Set (E 2)} (ho : IsOpen D) (hc : IsConnected D)
    (hw : SmoothBoundary D) (hb : Bornology.IsBounded (frontier D)) (hK : IsCompact K)
    (hR : ∀ p, radiusReflection p ∈ D ↔ p ∈ D) :
    ∃ S : Set (E 2), IsOpen S ∧ Bornology.IsBounded S ∧ IsConnected S ∧ SmoothBoundary S ∧
      (∀ p, radiusReflection p ∈ S ↔ p ∈ S) ∧ S ⊆ D ∧ D ∩ K ⊆ S := by
  obtain ⟨b,hb₀,hb⟩ := hb.exists_pos_norm_le
  obtain ⟨k,_,hk⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨z,hz⟩ := hc.nonempty
  let R := max b (max k ‖z‖)+1
  have hR' : max b 0 < R := by
    rw [max_eq_left hb₀.le]
    dsimp [R]
    linarith only [le_max_left b (max k ‖z‖)]
  have hkR : k < R := by dsimp [R]; linarith only [(le_max_left k ‖z‖).trans (le_max_right b _)]
  have hzR : ‖z‖ < R := by dsimp [R]; linarith only [(le_max_right k ‖z‖).trans (le_max_right b _)]
  refine ⟨D ∩ ball 0 R,ho.inter isOpen_ball,isBounded_ball.subset inter_subset_right,
    connected_vacuum_truncation ho hc hb hR' ⟨z,hz,by simpa using hzR⟩,smooth_vacuum_truncation ho hw hb hR',?_,
    inter_subset_left,fun p hp => ⟨hp.1,by simpa using (hk p hp.2).trans_lt hkR⟩⟩
  intro p
  simp [hR,mem_ball,dist_zero_right]

end Cowling
