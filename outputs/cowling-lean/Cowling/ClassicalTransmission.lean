module

public import Cowling.ClassicalMaxwell
public import Cowling.WeakAngularExtension
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace Cowling.Weak

/-- One-sided spatial extensions agree in value with the field on each closed
side of the interface and have the specified number of continuous derivatives. -/
def MatchedSpatialExtensions {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ∞ω) (G : Set (E n)) (b : E n → X) : Prop :=
  ∀ x, ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧ ∃ f g : E n → X,
    ContDiffOn ℝ k f U ∧ ContDiffOn ℝ k g U ∧ EqOn b f (U ∩ closure G) ∧ EqOn b g (U ∩ Gᶜ)

/-- A matched classical field has continuously differentiable one-sided
extensions agreeing with the field on each closed side of a wall. -/
abbrev MatchedC1 {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : Set (E n)) (b : E n → X) := MatchedSpatialExtensions 1 G b

/-- A segment from the closed conductor to its complement contains a point
where the two traces are prescribed. -/
theorem segment_hits_interface {n : ℕ} {G : Set (E n)} (hG : IsOpen G) {p q : E n}
    (hp : p ∈ closure G) (hq : q ∉ G) :
    ∃ z ∈ segment ℝ p q, z ∈ closure G ∧ z ∉ G := by
  by_contra! h
  have hu : segment ℝ p q ⊆ G ∪ (closure G)ᶜ := by
    intro z hz
    by_cases hcl : z ∈ closure G
    · exact Or.inl (h z hz hcl)
    · exact Or.inr hcl
  have hd : Disjoint G (closure G)ᶜ := disjoint_left.mpr (fun _ h₁ h₂ => h₂ (subset_closure h₁))
  rcases (convex_segment p q).isPreconnected.subset_or_subset hG isClosed_closure.isOpen_compl hd hu with ha|hb
  · exact hq (ha (right_mem_segment ℝ p q))
  · exact hb (left_mem_segment ℝ p q) hp

/-- The common traces imply a local Lipschitz bound even on segments which
cross the conductor wall more than once. -/
theorem MatchedC1.locallyLipschitz {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : Set (E n)} {b : E n → X} (h : MatchedC1 G b) (hG : IsOpen G) : LocallyLipschitz b := by
  intro x
  obtain ⟨U,hU,hx,f,g,hf,hg,hef,heg⟩ := h x
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S := closedBall x (r/2)
  have hSU : S ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨a,ha⟩ := (hf.mono hSU).exists_lipschitzOnWith (by simp) (convex_closedBall ..) (isCompact_closedBall ..)
  obtain ⟨c,hc⟩ := (hg.mono hSU).exists_lipschitzOnWith (by simp) (convex_closedBall ..) (isCompact_closedBall ..)
  let K := max a c
  have hfK := ha.weaken (le_max_left a c)
  have hgK := hc.weaken (le_max_right a c)
  have hcross {p q : E n} (hp : p ∈ S) (hq : q ∈ S) (hpG : p ∈ closure G) (hqG : q ∉ G) :
      dist (b p) (b q) ≤ K*dist p q := by
    obtain ⟨z,hseg,hz,hz'⟩ := segment_hits_interface hG hpG hqG
    have hzS : z ∈ S := (convex_closedBall x (r/2)).segment_subset hp hq hseg
    calc _ ≤ dist (b p) (b z)+dist (b z) (b q) := dist_triangle ..
         _ ≤ K*dist p z+K*dist z q := add_le_add
           (by rw [hef ⟨hSU hp,hpG⟩,hef ⟨hSU hzS,hz⟩]; exact hfK.dist_le_mul _ hp _ hzS)
           (by rw [heg ⟨hSU hzS,hz'⟩,heg ⟨hSU hq,hqG⟩]; exact hgK.dist_le_mul _ hzS _ hq)
         _ = _ := by rw [←mul_add,dist_add_dist_of_mem_segment hseg]
  refine ⟨K,S,closedBall_mem_nhds _ (half_pos hr),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  by_cases hpG : p ∈ G
  · by_cases hqG : q ∈ G
    · rw [hef ⟨hSU hp,subset_closure hpG⟩,hef ⟨hSU hq,subset_closure hqG⟩]
      exact hfK.dist_le_mul _ hp _ hq
    · exact hcross hp hq (subset_closure hpG) hqG
  · by_cases hqG : q ∈ G
    · simpa only [dist_comm (b q) (b p),dist_comm q p] using hcross hq hp (subset_closure hqG) hpG
    · rw [heg ⟨hSU hp,hpG⟩,heg ⟨hSU hq,hqG⟩]; exact hgK.dist_le_mul _ hp _ hq

/-- A locally Lipschitz scalar obeys integration by parts across the whole
physical space. Only a neighbourhood of the smooth probe enters the proof. -/
theorem locally_lipschitz_partial_pair {n : ℕ} {f : E n → ℝ} (hf : LocallyLipschitz f) (i : Fin n)
    (p : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤) :
    Integrable (fun x => spatialPartial i f x*p x) volume ∧
    (∫ x, f x*spatialPartial i p x) = -(∫ x, spatialPartial i f x*p x) := by
  let v := EuclideanSpace.single i (1:ℝ)
  obtain ⟨R,_,hR⟩ := p.hasCompactSupport.isBounded.exists_pos_norm_le
  let S := closedBall (0 : E n) (R+1)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (s := S) (isCompact_closedBall ..) hf.locallyLipschitzOn
  obtain ⟨F,hF,hs⟩ := hK.extend_real
  have hloc {x} (hx : x ∈ tsupport (p : E n → ℝ)) : f =ᶠ[𝓝 x] F := by
    have hball : x ∈ ball (0 : E n) (R+1) := by rw [mem_ball,dist_zero_right]; linarith only [hR x hx]
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy using hs (ball_subset_closedBall hy)
  have hp₀ (x : E n) : spatialPartial i f x*p x = spatialPartial i F x*p x := by
    by_cases hx : x ∈ tsupport (p : E n → ℝ)
    · unfold spatialPartial; rw [(hloc hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  have hp₁ (x : E n) : f x*spatialPartial i p x = F x*spatialPartial i p x := by
    by_cases hx : x ∈ tsupport (p : E n → ℝ)
    · rw [(hloc hx).eq_of_nhds]
    · simp [spatialPartial,fderiv_of_notMem_tsupport ℝ hx]
  have hpInt := p.continuous.integrable_of_hasCompactSupport (μ := volume) p.hasCompactSupport
  have hi : Integrable (fun x => spatialPartial i F x*p x) volume := by
    apply hpInt.bdd_mul (measurable_fderiv_apply_const ℝ F v).aestronglyMeasurable (c := (K:ℝ))
    filter_upwards with x
    simpa [v] using ((fderiv ℝ F x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg v))
  refine ⟨hi.congr (ae_of_all _ (fun x => (hp₀ x).symm)),?_⟩
  simp_rw [hp₀,hp₁]
  obtain ⟨C,hC⟩ := p.contDiff.lipschitzWith_of_hasCompactSupport p.hasCompactSupport (by simp)
  have h := hF.integral_lineDeriv_mul_eq (μ := volume) hC p.hasCompactSupport v
  have hd (x) := (p.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv (v := -v)
  simp only [hd,map_neg,neg_mul,integral_neg] at h
  have heq : (∫ x, lineDeriv ℝ F x v*p x) = ∫ x, spatialPartial i F x*p x :=
    integral_congr_ae ((hF.ae_differentiableAt (μ := volume)).mono (fun x hd => congrArg (fun k : ℝ => k*p x) (hd.lineDeriv_eq_fderiv (v := v))))
  rw [heq] at h
  have hcomm (x) : F x*spatialPartial i p x = (fderiv ℝ (p : E n → ℝ) x) v*F x := mul_comm ..
  simp only [hcomm]; linarith only [h]

/-- The classical curl and divergence of a continuous field with matching
one-sided extensions agree with their global distributional counterparts. -/
theorem MatchedC1.curl_div_pair {G : Set (E 3)} {f : E 3 → E 3} (hm : MatchedC1 G f) (ho : IsOpen G) :
    (∀ p : Test ℝ, (∫ x, inner ℝ (f x) (gradient p x)) = -(∫ x, divergence f x*p x)) ∧
    ∀ v : Test (E 3), (∫ x, inner ℝ (f x) (curl3 v x)) = ∫ x, inner ℝ (curl3 f x) (v x) := by
  have h := hm.locallyLipschitz ho
  apply cartesian_curl_div_pair h.continuous
  intro j i p
  exact locally_lipschitz_partial_pair ((EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp h) i p

/-- The two classical magnetic equations on the open sides of each wall give
the full weak graph pair when the magnetic traces match. The physical current
is the conductor curl extended by zero. -/
theorem matched_magnetic_graph {G : Set (E 3)} (geo : Geometry G) {f : E 3 → E 3} {B J : Field}
    (hm : MatchedC1 G f) (hb : B =ᵐ[volume] f) (hj : J =ᵐ[volume] G.indicator (curl3 f))
    (hd : ∀ x ∈ G, divergence f x = 0)
    (hv : ∀ x ∉ closure G, curl3 f x = 0 ∧ divergence f x = 0) : CurlGraph G B J := by
  have hn : ∀ᵐ x ∂volume, x ∉ frontier G := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have hclass : ∀ᵐ x ∂volume, divergence f x = 0 ∧ curl3 f x = J x := by
    filter_upwards [hn,hj] with x hx hJ
    rw [geo.isOpen.frontier_eq] at hx
    by_cases hg : x ∈ G
    · exact ⟨hd x hg,by rw [hJ,indicator_of_mem hg]⟩
    · have hext : x ∉ closure G := fun hc => hx ⟨hc,hg⟩
      exact ⟨(hv _ hext).2,by rw [hJ,indicator_of_notMem hg,(hv _ hext).1]⟩
  obtain ⟨hdiv,hcurl⟩ := hm.curl_div_pair geo.isOpen
  refine ⟨?_,?_,?_⟩
  · intro p
    calc _ = ∫ x, inner ℝ (f x) (gradient p x) := integral_congr_ae (hb.mono (fun x hx => by dsimp only; rw [hx]))
         _ = -(∫ x, divergence f x*p x) := hdiv p
         _ = 0 := by rw [integral_eq_zero_of_ae (hclass.mono (fun x hx => by simp [hx.1])),neg_zero]
  · intro p
    calc _ = ∫ x, inner ℝ (f x) (curl3 p x) := integral_congr_ae (hb.mono (fun x hx => by dsimp only; rw [hx]))
         _ = ∫ x, inner ℝ (curl3 f x) (p x) := hcurl p
         _ = _ := integral_congr_ae (hclass.mono (fun x hx => by dsimp only; rw [hx.2]))
  · filter_upwards [ae_restrict_of_ae (s := Gᶜ) hj,ae_restrict_mem geo.isOpen.measurableSet.compl] with x hx h
    exact hx.trans (indicator_of_notMem h _)

end Cowling.Weak
