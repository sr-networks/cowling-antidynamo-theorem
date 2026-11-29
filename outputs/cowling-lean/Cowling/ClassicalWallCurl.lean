module

public import Cowling.ClassicalWallGauge
public import Cowling.ClassicalCurrent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling.Weak

/-- A one-sided classical extension can be chosen on a neighbourhood of any
point. At a point outside the closed side, a zero extension suffices locally. -/
theorem one_sided_local_extension {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set (E 3)} (hc : IsClosed C) {f : E 3 → X}
    (hf : ∀ y ∈ C, ContDiffAt ℝ 1 f y) (x : E 3) :
    ∃ U ∈ 𝓝 x, ∃ g : E 3 → X, ContDiffOn ℝ 1 g U ∧ EqOn f g (U ∩ C) := by
  by_cases hx : x ∈ C
  · obtain ⟨U,hU,hs⟩ := (hf _ hx).contDiffOn le_rfl (by simp)
    exact ⟨U,hU,f,hs,fun _ _ => rfl⟩
  · exact ⟨Cᶜ,hc.isOpen_compl.mem_nhds hx,0,contDiffOn_const,fun _ h => (h.1 h.2).elim⟩

/-- Equal traces make the piecewise field locally Lipschitz across a smooth or
nonsmooth wall whenever both sides have continuously differentiable extensions. -/
theorem matched_piecewise {G : Set (E 3)} (ho : IsOpen G)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : E 3 → X}
    (hf : ∀ y ∈ closure G, ContDiffAt ℝ 1 f y) (hg : ∀ y ∈ Gᶜ, ContDiffAt ℝ 1 g y)
    (ht : EqOn f g (frontier G)) : MatchedC1 G (G.piecewise f g) := by
  intro x
  obtain ⟨U,hU,F,hF,heF⟩ := one_sided_local_extension isClosed_closure hf x
  obtain ⟨V,hV,H,hH,heH⟩ := one_sided_local_extension ho.isClosed_compl hg x
  let W := interior (U ∩ V)
  have hWU : W ⊆ U := interior_subset.trans inter_subset_left
  have hWV : W ⊆ V := interior_subset.trans inter_subset_right
  refine ⟨W,isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hU hV),F,H,hF.mono hWU,hH.mono hWV,?_,?_⟩
  · rintro y ⟨hy,hyc⟩
    by_cases hyG : y ∈ G
    · rw [piecewise_eq_of_mem _ _ _ hyG]
      exact heF ⟨hWU hy,hyc⟩
    · rw [piecewise_eq_of_notMem _ _ _ hyG,←ht (ho.frontier_eq.symm ▸ ⟨hyc,hyG⟩)]
      exact heF ⟨hWU hy,hyc⟩
  · rintro y ⟨hy,hyG⟩
    rw [piecewise_eq_of_notMem _ _ _ hyG]
    exact heH ⟨hWV hy,hyG⟩

theorem wall_partial_sub {f g : E 3 → ℝ} {x : E 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    spatialPartial i (fun y => f y-g y) x = spatialPartial i f x-spatialPartial i g x := by
  unfold spatialPartial
  rw [fderiv_fun_sub hf hg]; rfl

theorem wall_curl_gradient {s : E 3 → ℝ} {x : E 3} (hs : ContDiffAt ℝ 2 s x) :
    curl3 (gradient s) x = 0 := by
  ext i
  fin_cases i
  · exact sub_eq_zero.mpr (cartesian_mixed_partials_at hs 1 2)
  · exact sub_eq_zero.mpr (cartesian_mixed_partials_at hs 2 0)
  · exact sub_eq_zero.mpr (cartesian_mixed_partials_at hs 0 1)

theorem wall_curl_sub {f g : E 3 → E 3} {x : E 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    curl3 (fun y => f y-g y) x = curl3 f x-curl3 g x := by
  have h (i k : Fin 3) : spatialPartial k (fun y => f y i-g y i) x =
      spatialPartial k (fun y => f y i) x-spatialPartial k (fun y => g y i) x :=
    wall_partial_sub ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiableAt.comp x hf)
      ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiableAt.comp x hg) k
  ext i
  fin_cases i <;> simp [curl3,h] <;> ring

/-- The divergence of the curl of a smooth compactly supported probe vanishes
at every point by equality of its mixed Cartesian derivatives. -/
theorem wall_test_div_curl (v : Test (E 3)) (x : E 3) : divergence (curlTest v) x = 0 := by
  let P (i : Fin 3) := coordTest v i
  let d (a b : Fin 3) := spatialPartial a (P b)
  have hd (a b : Fin 3) : DifferentiableAt ℝ (d a b) x :=
    (partialTest a (P b)).contDiff.differentiable (by simp) _
  have hm (i a b : Fin 3) : spatialPartial i (d a b) x = spatialPartial a (d i b) x :=
    congrArg (fun q : Test ℝ => q x) (mixed_partialTest i a (P b))
  rw [divergence,Fin.sum_univ_three]
  change spatialPartial 0 (fun y => d 1 2 y-d 2 1 y) x+
    spatialPartial 1 (fun y => d 2 0 y-d 0 2 y) x+
    spatialPartial 2 (fun y => d 0 1 y-d 1 0 y) x = 0
  rw [wall_partial_sub (hd ..) (hd ..),wall_partial_sub (hd ..) (hd ..),wall_partial_sub (hd ..) (hd ..)]
  linarith only [hm 0 1 2,hm 0 2 1,hm 1 2 0]

/-- A locally Lipschitz scalar has zero distributional curl of its gradient.
The proof also gives integrability against each compact smooth curl probe. -/
theorem lipschitz_gradient_curl_pair {s : E 3 → ℝ} (hs : LocallyLipschitz s) (v : Test (E 3)) :
    Integrable (fun x => inner ℝ (gradient s x) (curl3 v x)) volume ∧
      (∫ x, inner ℝ (gradient s x) (curl3 v x)) = 0 := by
  let P (i : Fin 3) := coordTest (curlTest v) i
  have h i := locally_lipschitz_partial_pair hs i (P i)
  have he (x) : inner ℝ (gradient s x) (curl3 v x) = ∑ i, spatialPartial i s x*P i x := by
    rw [←curlTest_apply,inner_eq_dot]; rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  have hi i : Integrable (fun x => s x*spatialPartial i (P i) x) volume :=
    product_test_integrable hs.continuous (partialTest i (P i))
  have hd (x) : ∑ i, s x*spatialPartial i (P i) x = 0 := by
    rw [←Finset.mul_sum]
    change s x*divergence (curlTest v) x = 0
    rw [wall_test_div_curl,mul_zero]
  have hsum : ∑ i, ∫ x, s x*spatialPartial i (P i) x = 0 := by
    rw [←integral_finsetSum _ (fun i _ => hi i)]
    simp only [hd,integral_zero]
  have hneg (i : Fin 3) : (∫ x, spatialPartial i s x*P i x) = -(∫ x, s x*spatialPartial i (P i) x) := by
    linarith only [(h i).2]
  simp only [hneg,Finset.sum_neg_distrib,hsum,neg_zero]

theorem wall_gradient_congr_near {f g : E 3 → ℝ} {x : E 3} (h : f =ᶠ[𝓝 x] g) :
    gradient f x = gradient g x := by
  ext i
  change fderiv ℝ f x _ = fderiv ℝ g x _
  rw [h.fderiv_eq]

/-- Tangential electric matching on every physical wall identifies the global
distributional curl with the two ordinary curls. The normal electric traces
may differ and the vacuum may have several connected components. -/
theorem global_curl_of_tangential_traces {G : Set (E 3)} (geo : Geometry G)
    {f g : E 3 → E 3} {P D : Field}
    (hf : ∀ x ∈ closure G, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ Gᶜ, ContDiffAt ℝ 1 g x)
    (hj : ∀ x ∈ frontier G, ContDiffAt ℝ 2 (fun y => f y-g y) x)
    (ht : TangentialWallJump G (fun y => f y-g y))
    (hP : P =ᵐ[volume] G.piecewise f g) (hD : D =ᵐ[volume] G.piecewise (curl3 f) (curl3 g)) :
    HasGlobalCurl P D := by
  obtain ⟨s,hs,hw⟩ := wall_global_potential geo ht hj
  let a := G.piecewise s 0
  let f' := fun y => f y-gradient s y
  let F := G.piecewise f' g
  have hgrad (x) : ContDiffAt ℝ 1 (gradient s) x := wall_gradient_contDiffAt hs.contDiffAt (by decide)
  have ha : MatchedC1 G a := matched_piecewise geo.isOpen
    (fun y _ => hs.contDiffAt.of_le (by decide)) (fun _ _ => contDiffAt_const) (fun _ h => (hw _ h).1)
  have hm : MatchedC1 G F := matched_piecewise geo.isOpen
    (fun x hx => (hf x hx).sub (hgrad x)) hg (fun y hy => by
      change f y-gradient s y = g y
      rw [(hw y hy).2]; abel)
  have hwall : ∀ᵐ x ∂volume, x ∉ frontier G := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have he : ∀ᵐ x ∂volume, P x = F x+gradient a x ∧ D x = curl3 F x := by
    filter_upwards [hwall,hP,hD] with x hx hp hd
    rw [geo.isOpen.frontier_eq] at hx
    by_cases hin : x ∈ G
    · have hnear : F =ᶠ[𝓝 x] f' := by
        filter_upwards [geo.isOpen.mem_nhds hin] with y hy using piecewise_eq_of_mem _ _ _ hy
      have hnear' : a =ᶠ[𝓝 x] s := by
        filter_upwards [geo.isOpen.mem_nhds hin] with y hy using piecewise_eq_of_mem _ _ _ hy
      rw [hp,hd,piecewise_eq_of_mem _ _ _ hin,piecewise_eq_of_mem _ _ _ hin,
        hnear.eq_of_nhds,wall_gradient_congr_near hnear',curl3_congr_near hnear]
      change f x = (f x-gradient s x)+gradient s x ∧ curl3 f x = curl3 (fun y => f y-gradient s y) x
      simp only [sub_add_cancel,wall_curl_sub (hf x (subset_closure hin)).differentiableAt_one
        (hgrad x).differentiableAt_one,wall_curl_gradient hs.contDiffAt,sub_zero,and_self]
    · have hext : x ∉ closure G := fun h => hx ⟨h,hin⟩
      have N := isClosed_closure.isOpen_compl.mem_nhds hext
      have hnear : F =ᶠ[𝓝 x] g := by
        filter_upwards [N] with y hy using piecewise_eq_of_notMem _ _ _ (fun h => hy (subset_closure h))
      have hnear' : a =ᶠ[𝓝 x] 0 := by
        filter_upwards [N] with y hy using piecewise_eq_of_notMem _ _ _ (fun h => hy (subset_closure h))
      have hz : gradient (0 : E 3 → ℝ) x = 0 := by ext i; simp [gradient,spatialPartial]
      rw [hp,hd,piecewise_eq_of_notMem _ _ _ hin,piecewise_eq_of_notMem _ _ _ hin,
        hnear.eq_of_nhds,wall_gradient_congr_near hnear',hz,add_zero,curl3_congr_near hnear]
      exact ⟨rfl,rfl⟩
  intro v
  have hc := (hm.locallyLipschitz geo.isOpen).continuous
  have hi : Integrable (fun x => inner ℝ (F x) (curl3 v x)) volume := by
    simp_rw [←curlTest_apply v,inner_eq_dot,dot]
    exact integrable_finsetSum _ (fun i _ => product_test_integrable
      ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).continuous.comp hc) (coordTest (curlTest v) i))
  obtain ⟨hI,hzero⟩ := lipschitz_gradient_curl_pair (ha.locallyLipschitz geo.isOpen) v
  calc
    _ = ∫ x, inner ℝ (F x) (curl3 v x)+inner ℝ (gradient a x) (curl3 v x) :=
      integral_congr_ae (he.mono (fun x h => by dsimp only; rw [h.1,inner_add_left]))
    _ = ∫ x, inner ℝ (F x) (curl3 v x) := by rw [integral_add hi hI,hzero,add_zero]
    _ = ∫ x, inner ℝ (curl3 F x) (v x) := (hm.curl_div_pair geo.isOpen).2 v
    _ = _ := integral_congr_ae (he.mono (fun x h => by dsimp only; rw [h.2]))

end Cowling.Weak
