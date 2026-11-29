module

public import Cowling.ClassicalTransmission

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The two electric traces match tangentially when their jump annihilates
every tangent vector to a local defining level of the physical wall. -/
def TangentialWallJump (G : Set (E 3)) (j : E 3 → E 3) : Prop :=
  ∀ x ∈ frontier G, ∀ (U : Set (E 3)) (φ : E 3 → ℝ), IsOpen U → x ∈ U →
    ContDiffOn ℝ ∞ φ U → (∀ y ∈ U, y ∈ G ↔ φ y < 0) → gradient φ x ≠ 0 →
    ∀ τ, inner ℝ (gradient φ x) τ = 0 → inner ℝ (j x) τ = 0

theorem wall_gradient_contDiffAt {m n : ℕ∞ω} {φ : E 3 → ℝ} {x : E 3}
    (hφ : ContDiffAt ℝ n φ x) (hm : m+1 ≤ n) : ContDiffAt ℝ m (gradient φ) x := by
  apply (contDiffAt_piLp 2).2
  intro i
  exact (hφ.fderiv_right hm).clm_apply contDiffAt_const

theorem wall_gradient_ne_zero {φ : E 3 → ℝ} {x : E 3} (h : fderiv ℝ φ x ≠ 0) :
    gradient φ x ≠ 0 := by
  intro hz
  apply h
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change spatialPartial i φ x = 0
  exact congrArg (fun v : E 3 => v i) hz

theorem wall_normal_projection {n j : E 3} (hn : n ≠ 0)
    (ht : ∀ τ, inner ℝ n τ = 0 → inner ℝ j τ = 0) :
    (inner ℝ j n / inner ℝ n n) • n = j := by
  let k := inner ℝ j n / inner ℝ n n
  have hd : inner ℝ n n ≠ 0 := fun h => hn (inner_self_eq_zero.mp h)
  have hk : k * inner ℝ n n = inner ℝ j n := div_mul_cancel₀ _ hd
  have horth : inner ℝ n (j - k • n) = 0 := by
    rw [inner_sub_right,real_inner_smul_right,hk,sub_eq_zero]
    exact real_inner_comm _ _
  have hzero : inner ℝ (j-k • n) (j-k • n) = 0 := by
    rw [inner_sub_left,ht _ horth,real_inner_smul_left,horth,mul_zero,sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

/-- On an open defining chart the physical boundary is contained in its zero level. -/
theorem wall_defining_zero {G U : Set (E 3)} (ho : IsOpen G) (hU : IsOpen U)
    {φ : E 3 → ℝ} (hs : ContinuousOn φ U) (hside : ∀ y ∈ U, y ∈ G ↔ φ y < 0)
    {x} (hx : x ∈ U) (hw : x ∈ frontier G) : φ x = 0 := by
  rw [ho.frontier_eq] at hw
  refine le_antisymm ?_ (le_of_not_gt (fun h => hw.2 ((hside x hx).2 h)))
  by_contra! hpos
  have hp : {y | 0 < φ y} ∈ 𝓝 x :=
    ((hs x hx).continuousAt (hU.mem_nhds hx)) (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨y,⟨hy,hypos⟩,hyG⟩ := mem_closure_iff_nhds.mp hw.1 _ (inter_mem (hU.mem_nhds hx) hp)
  exact (not_lt_of_gt hypos) ((hside _ hy).1 hyG)

theorem wall_gradient_mul {b s : E 3 → ℝ} {x : E 3}
    (hb : DifferentiableAt ℝ b x) (hs : DifferentiableAt ℝ s x) (hz : s x = 0) :
    gradient (fun y => b y*s y) x = b x • gradient s x := by
  ext i
  change fderiv ℝ (fun y => b y*s y) x _ = b x * (fderiv ℝ s x _)
  simp only [fderiv_fun_mul hb hs,hz,zero_smul,add_zero,smul_apply,smul_eq_mul]

theorem wall_gradient_add {f g : E 3 → ℝ} {x : E 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y+g y) x = gradient f x+gradient g x := by
  ext i
  change fderiv ℝ (fun y => f y+g y) x _ = (fderiv ℝ f x _)+(fderiv ℝ g x _)
  rw [fderiv_fun_add hf hg]; rfl

/-- A normal electric jump is locally the gradient of a scalar vanishing on
the wall. The construction multiplies a defining function by the normal
coefficient of the jump. -/
theorem wall_local_potential {G : Set (E 3)} (geo : Geometry G) {j : E 3 → E 3}
    (ht : TangentialWallJump G j) {x} (hx : x ∈ frontier G)
    (hj : ContDiffAt ℝ 2 j x) :
    ∃ U : Set (E 3), IsOpen U ∧ x ∈ U ∧ ∃ s : E 3 → ℝ, ContDiffOn ℝ 2 s U ∧
      ∀ y ∈ U, y ∈ frontier G → s y = 0 ∧ gradient s y = j y := by
  obtain ⟨V,hV,hxV,φ,hφ,_,hd,hside⟩ := geo.physicalBoundary x hx
  let n := gradient φ
  let k := fun y => inner ℝ (j y) (n y) / inner ℝ (n y) (n y)
  have hn y (hy : y ∈ V) : ContDiffAt ℝ 2 n y :=
    wall_gradient_contDiffAt ((hφ y hy).contDiffAt (hV.mem_nhds hy)) (by simp)
  have hd₀ : n x ≠ 0 := wall_gradient_ne_zero hd
  have hev : ∀ᶠ y in 𝓝 x, y ∈ V ∧ ContDiffAt ℝ 2 j y ∧ n y ≠ 0 := by
    filter_upwards [hV.mem_nhds hxV,hj.eventually (by decide),
      (hn x hxV).continuousAt.eventually_ne hd₀] with y hy hd' hn' using ⟨hy,hd',hn'⟩
  obtain ⟨U,hh,hU,hxU⟩ := _root_.eventually_nhds_iff.mp hev
  have hk y (hy : y ∈ U) : ContDiffAt ℝ 2 k y := by
    obtain ⟨hyV,hj',hne⟩ := hh y hy
    have hn' := hn y hyV
    exact (hj'.inner ℝ hn').div (hn'.inner ℝ hn') (fun h => hne (inner_self_eq_zero.mp h))
  refine ⟨U,hU,hxU,fun y => k y*φ y,fun y hy => ?_,?_⟩
  · exact ((hk y hy).mul (((hφ y (hh y hy).1).contDiffAt (hV.mem_nhds (hh y hy).1)).of_le (by simp))).contDiffWithinAt
  · intro y hy hw
    obtain ⟨hyV,_,hne⟩ := hh y hy
    have hzero := wall_defining_zero geo.isOpen hV hφ.continuousOn hside hyV hw
    refine ⟨by simp only [hzero,mul_zero],?_⟩
    rw [wall_gradient_mul ((hk _ hy).differentiableAt (by decide))
      (((hφ y hyV).contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)) hzero]
    exact wall_normal_projection hne (ht _ hw V φ hV hyV hφ hside hne)

/-- A cutoff supported in a single chart turns the local normal potential into
a global function. Its boundary gradient is the cutoff times the prescribed jump. -/
theorem wall_cutoff_potential {S U : Set (E 3)} {j : E 3 → E 3} {x : E 3}
    (hU : IsOpen U) (hx : x ∈ U) {s : E 3 → ℝ} (hs : ContDiffOn ℝ 2 s U)
    (hw : ∀ y ∈ U, y ∈ S → s y = 0 ∧ gradient s y = j y) :
    ∃ O ∈ 𝓝 x, ∃ β F : E 3 → ℝ, ContDiff ℝ 2 β ∧ ContDiff ℝ 2 F ∧
      (∀ y ∈ O, β y = 1) ∧ ∀ y ∈ S, F y = 0 ∧ gradient F y = β y • j y := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨β,hβ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (s := ball x (r/2)) (t := closedBall x (r/4)) isOpen_ball isClosed_closedBall
    (closedBall_subset_ball (by linarith only [hr]))
  have hsupport : tsupport β ⊆ U := by
    rw [tsupport,hsupp]
    exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hr)).trans hsub)
  let F := fun y => β y*s y
  have hzero {y} (hy : y ∉ tsupport β) : F =ᶠ[𝓝 y] (0 : E 3 → ℝ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change β z = 0 at hz
    simp [F,hz]
  have hF : ContDiff ℝ 2 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport β
    · exact hβ.contDiffAt.mul ((hs _ (hsupport hy)).contDiffAt (hU.mem_nhds (hsupport hy)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero hy)
  refine ⟨ball x (r/4),ball_mem_nhds _ (by linarith only [hr]),β,F,hβ,hF,
    fun y hy => (hone _).mp (ball_subset_closedBall hy),?_⟩
  intro y hy
  by_cases hy' : y ∈ tsupport β
  · obtain ⟨hz,hj⟩ := hw _ (hsupport hy') hy
    refine ⟨by simp [F,hz],?_⟩
    exact (wall_gradient_mul (hβ.differentiable (by decide) _)
      (((hs _ (hsupport hy')).contDiffAt (hU.mem_nhds (hsupport hy'))).differentiableAt (by decide)) hz).trans
        (congrArg (β y • ·) hj)
  · have hz := hzero hy'
    refine ⟨hz.eq_of_nhds,?_⟩
    rw [image_eq_zero_of_notMem_tsupport hy',zero_smul]
    ext i
    change fderiv ℝ F y _ = 0
    simp [hz.fderiv_eq]

/-- Finitely many chart potentials give one twice continuously differentiable
potential whose trace vanishes and whose gradient realizes the normal jump on
every boundary component, including the walls of all enclosed cavities. -/
theorem wall_global_potential {G : Set (E 3)} (geo : Geometry G) {j : E 3 → E 3}
    (ht : TangentialWallJump G j) (hj : ∀ x ∈ frontier G, ContDiffAt ℝ 2 j x) :
    ∃ s : E 3 → ℝ, ContDiff ℝ 2 s ∧ ∀ x ∈ frontier G, s x = 0 ∧ gradient s x = j x := by
  classical
  let S := frontier G
  have hS : IsCompact S := geo.bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hlocal (x : S) : ∃ O ∈ 𝓝 (x : E 3), ∃ β F : E 3 → ℝ, ContDiff ℝ 2 β ∧ ContDiff ℝ 2 F ∧
      (∀ y ∈ O, β y = 1) ∧ ∀ y ∈ S, F y = 0 ∧ gradient F y = β y • j y := by
    obtain ⟨U,hU,hx,s,hs,hw⟩ := wall_local_potential geo ht x.2 (hj _ x.2)
    exact wall_cutoff_potential hU hx hs hw
  choose O hO β F hβ hF hone hw using hlocal
  obtain ⟨I,hcover⟩ := hS.elim_nhds_subcover' (fun x hx => O ⟨x,hx⟩) (fun x hx => hO ⟨x,hx⟩)
  have patch (T : Finset S) : ∃ s : E 3 → ℝ, ContDiff ℝ 2 s ∧
      (∀ y ∈ S, s y = 0) ∧ ∀ y ∈ S, (∃ i ∈ T, y ∈ O i) → gradient s y = j y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,contDiff_const,fun _ _ => rfl,by simp⟩
    | @insert i T _ ih =>
      obtain ⟨s,hs,hz,he⟩ := ih
      let b := fun y => 1-β i y
      have hb : ContDiff ℝ 2 b := contDiff_const.sub (hβ i)
      refine ⟨fun y => b y*s y+F i y,(hb.mul hs).add (hF i),?_,?_⟩
      · intro y hy
        simp only [hz y hy,mul_zero,(hw i y hy).1,add_zero]
      · rintro y hy ⟨k,hk,hyk⟩
        rw [wall_gradient_add ((hb.mul hs).differentiable (by decide) _) ((hF i).differentiable (by decide) _),
          wall_gradient_mul (hb.differentiable (by decide) _) (hs.differentiable (by decide) _) (hz y hy),
          (hw i y hy).2]
        rcases Finset.mem_insert.mp hk with rfl|hk
        · simp [b,hone k y hyk]
        · rw [he y hy ⟨k,hk,hyk⟩,←add_smul]
          simp [b]
  obtain ⟨s,hs,hz,he⟩ := patch I
  refine ⟨s,hs,fun y hy => ⟨hz y hy,he y hy ?_⟩⟩
  obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (hcover hy)
  exact ⟨i,hi,hy'⟩

end Cowling.Weak
