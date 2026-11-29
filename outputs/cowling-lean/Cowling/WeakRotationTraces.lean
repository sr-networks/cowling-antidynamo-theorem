module
public import Cowling.WeakRotationalForcing
public import Cowling.WeakProjectedGraph

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace Cowling.Weak

/-- Every point outside a smooth open conductor is a limit of points of the open vacuum. -/
theorem smooth_boundary_vacuum_closure {n : ℕ} {G : Set (E n)} (ho : IsOpen G)
    (hw : SmoothBoundary G) : closure (closure G)ᶜ = Gᶜ := by
  rw [closure_compl]
  suffices interior (closure G) = G by rw [this]
  apply Subset.antisymm _ (ho.subset_interior_iff.mpr subset_closure)
  intro x hx
  by_contra h
  have hbd : x ∈ frontier G := ho.frontier_eq.symm ▸ ⟨interior_subset hx,h⟩
  obtain ⟨U,hU,hxU,f,hf,hzero,hD,hs⟩ := hw x hbd
  apply hD
  apply IsLocalMax.fderiv_eq_zero
  filter_upwards [hU.mem_nhds hxU,isOpen_interior.mem_nhds hx] with y hy hclos
  rw [hzero]
  by_contra! hp
  have hn := ((hf.continuousOn y hy).continuousAt (hU.mem_nhds hy)) (isOpen_Ioi.mem_nhds hp)
  obtain ⟨z,⟨hzU,hzpos⟩,hz⟩ := mem_closure_iff_nhds.mp (interior_subset hclos) _ (inter_mem (hU.mem_nhds hy) hn)
  exact (not_lt_of_gt hzpos) ((hs z hzU).mp hz)

/-- The closure of the physical vacuum includes every conductor wall. -/
theorem geometry_vacuum_closure {G : Set (E 3)} (geo : Geometry G) : closure (closure G)ᶜ = Gᶜ :=
  smooth_boundary_vacuum_closure geo.isOpen geo.physicalBoundary

/-- A smooth scalar has zero gradient at almost every point of its zero set. -/
theorem smooth_gradient_zero_on_level (φ : Test ℝ) : ∀ᵐ x ∂volume, φ x = 0 → gradient φ x = 0 := by
  let S := {x : E 3 | φ x = 0 ∧ fderiv ℝ (φ : E 3 → ℝ) x ≠ 0}
  have hS : MeasurableSet S := (isClosed_eq φ.contDiff.continuous continuous_const).measurableSet.inter
    (isClosed_eq (φ.contDiff.fderiv_right (m := ∞) (by simp)).continuous continuous_const).measurableSet.compl
  have hnull : volume S = 0 := by
    apply measure_null_of_locally_null; intro x hx
    obtain ⟨r,hr,hl⟩ := null_near_regular_level (φ.contDiff.contDiffAt.hasStrictFDerivAt (by simp)) hx.2
    refine ⟨ball x r ∩ S,?_,hl _ (isOpen_ball.measurableSet.inter hS) inter_subset_left (fun y hy => hy.2.1)⟩
    simpa [inter_comm] using inter_mem_nhdsWithin S (ball_mem_nhds x hr)
  have ha : ∀ᵐ x ∂volume, x ∉ S := by simpa [ae_iff] using hnull
  filter_upwards [ha] with x hx hz
  have hd : fderiv ℝ (φ : E 3 → ℝ) x = 0 := by by_contra hn; exact hx ⟨hz,hn⟩
  ext i; change spatialPartial i φ x = 0; simp [spatialPartial,hd]

/-- Smooth tests that vanish off the conductor can be approximated by smooth
interior tests with uniformly bounded values and gradients and almost-everywhere
convergence of both. -/
theorem interior_approximation_of_smooth_zero_trace {G : Set (E 3)} (φ : Test ℝ)
    (hz : ∀ x ∉ G, φ x = 0) :
    ∃ (u : ℕ → Test ℝ) (Q : ℝ), (∀ n, tsupport (u n : E 3 → ℝ) ⊆ G) ∧
      (∀ n x, |u n x|+‖gradient (u n) x‖ ≤ Q) ∧
      ∀ᵐ x ∂volume, ∀ᶠ n in atTop, u n x = φ x ∧ gradient (u n) x = gradient φ x := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let h := fun y : ℝ => y*β y
  have hs : ContDiff ℝ ∞ h := contDiff_id.mul β.contDiff
  have hk : HasCompactSupport h := β.hasCompactSupport.mul_left
  have h0 : h 0 = 0 := by simp [h]
  obtain ⟨M,hM,hm⟩ := ((hk.deriv).isCompact_range (hs.continuous_deriv (by simp))).isBounded.exists_pos_norm_le
  let a := fun n : ℕ => (n:ℝ)+1
  have ha n : 0 < a n := by dsimp [a]; positivity
  let T := fun (n : ℕ) (s : ℝ) => s-(a n)⁻¹*h (a n*s)
  have hT n : ContDiff ℝ ∞ (T n) := contDiff_id.sub (contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id)))
  have dT n s : HasDerivAt (T n) (1-deriv h (a n*s)) s := by
    convert! (hasDerivAt_id' s).sub ((((hs.differentiable (by simp) _).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_mul (a n))).const_mul (a n)⁻¹)) using 1
    field_simp [(ha n).ne']
  let u := fun n => (⟨T n ∘ φ,(hT n).comp φ.contDiff,φ.hasCompactSupport.comp_left
    (by simp [T,h0]),subset_univ _⟩ : Test ℝ)
  have du n x : gradient (u n) x = (1-deriv h (a n*φ x)) • gradient φ x := by
    have hd := ((dT n (φ x)).comp_hasFDerivAt x (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    ext i; change fderiv ℝ (T n ∘ φ) x _ = (1-deriv h (a n*φ x))*spatialPartial i φ x
    rw [hd]; simp [spatialPartial,mul_comm]
  have vbound (n) (x) : |u n x| ≤ |φ x| := by
    have he : u n x = φ x*(1-β (a n*φ x)) := by
      change φ x-(a n)⁻¹*((a n*φ x)*β (a n*φ x)) = _
      field_simp [(ha n).ne']
    rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr β.le_one)]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ β.nonneg) (abs_nonneg _)).trans_eq (mul_one _)
  obtain ⟨Q,_,hQ⟩ := rotation_cutoff_bound φ
  refine ⟨u,(1+M)*Q,?_,?_,?_⟩
  · intro n x hx
    by_contra hn
    have hball : (fun y => a n*φ y) ⁻¹' Ioo (-1) 1 ∈ 𝓝 x :=
      (continuous_const.mul φ.contDiff.continuous).continuousAt (isOpen_Ioo.mem_nhds (by simp [hz x hn]))
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hball] with y hy
    have hb : β (a n*φ y) = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs]; exact abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    change φ y-(a n)⁻¹*((a n*φ y)*β (a n*φ y)) = 0
    rw [hb]; field_simp [(ha n).ne']; ring
  · intro n x
    have hb : |1-deriv h (a n*φ x)| ≤ 1+M := by
      exact (abs_sub _ _).trans (add_le_add (by norm_num) (hm _ (mem_range_self _)))
    rw [du,norm_smul,Real.norm_eq_abs]
    nlinarith only [vbound n x,mul_le_mul_of_nonneg_right hb (norm_nonneg (gradient φ x)),
      mul_le_mul_of_nonneg_left (hQ x) (by linarith : 0 ≤ 1+M),mul_nonneg hM.le (abs_nonneg (φ x))]
  · filter_upwards [smooth_gradient_zero_on_level φ] with x hx
    by_cases hφ : φ x = 0
    · exact Eventually.of_forall (fun n => by rw [du,hx hφ,smul_zero]; simp [u,T,hφ,h0])
    · have hp : 0 < |φ x| := abs_pos.mpr hφ
      have hlim : Tendsto (fun n => a n*|φ x|) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hp
      filter_upwards [hlim.eventually_gt_atTop 2] with n hn
      have hfar : a n*φ x ∉ tsupport (β : ℝ → ℝ) := by
        rw [β.tsupport_eq,mem_closedBall_zero_iff,Real.norm_eq_abs,abs_mul,abs_of_pos (ha n)]; exact hn.not_ge
      have hfar' : h =ᶠ[𝓝 (a n*φ x)] fun _ => 0 := (notMem_tsupport_iff_eventuallyEq.mp hfar).mono
        (fun y hy => by change y*β y = 0; change β y = 0 at hy; rw [hy,mul_zero])
      rw [du,hfar'.deriv_eq,deriv_const,sub_zero,one_smul]
      exact ⟨by change φ x-(a n)⁻¹*h (a n*φ x) = _; rw [hfar'.self_of_nhds,mul_zero,sub_zero],rfl⟩

theorem rotation_density_estimates {G : Set (E 3)} {Ω : E 3 → ℝ} {g : E 3 → E 3} {L Q : ℝ}
    (sl : RotationSlice G Ω g L) (hL : 0 ≤ L) (m : Field) (φ : Test ℝ) (hb : ∀ x, |φ x|+‖gradient φ x‖ ≤ Q) :
    let f := fun x => inner ℝ (m x) (Ω x • gradient φ x + φ x • g x)
    AEStronglyMeasurable f (volume.restrict G) ∧ ∀ᵐ x ∂volume.restrict G, ‖f x‖ ≤ (Q*L)*‖m x‖ := by
  dsimp only
  refine ⟨((Lp.memLp m).restrict G).aestronglyMeasurable.inner ((sl.value_measurable.smul
    (gradTest φ).contDiff.continuous.aestronglyMeasurable).add (φ.contDiff.continuous.aestronglyMeasurable.smul sl.grad_measurable)),?_⟩
  filter_upwards [sl.value_bound,sl.grad_bound] with x hx hg
  apply (abs_real_inner_le_norm _ _).trans
  rw [mul_comm (Q*L)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (gradient φ x)),
    mul_le_mul_of_nonneg_left hg (abs_nonneg (φ x)),mul_le_mul_of_nonneg_right (hb x) hL]

/-- The product test for a smooth zero-trace amplitude is valid in the original
open conductor, even when the test support touches its boundary. -/
theorem rotationNode_zero_trace {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L) (hL : 0 ≤ L)
    (m : Field) (hm : Solenoidal m) (φ : Test ℝ) (hz : ∀ x ∈ (closure G)ᶜ, φ x = 0) :
    rotationNode G Ω g m φ = 0 := by
  have hclosed := closure_minimal (show (closure G)ᶜ ⊆ {x | φ x = 0} from hz) (isClosed_eq φ.contDiff.continuous continuous_const)
  rw [geometry_vacuum_closure geo] at hclosed
  obtain ⟨u,Q,hs,hb,hlim⟩ := interior_approximation_of_smooth_zero_trace φ (fun x hx => hclosed hx)
  let f := fun (v : Test ℝ) (x : E 3) => inner ℝ (m x) (Ω x • gradient v x + v x • g x)
  have he := fun n => rotation_density_estimates sl hL m (u n) (hb n)
  obtain ⟨_,_,hV⟩ := conductor_norm_integral_bound geo
  have hl : Tendsto (fun n => ∫ x in G, f (u n) x) atTop (𝓝 (∫ x in G, f φ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (Q*L)*‖m x‖) (fun n => (he n).1)
      ((hV m).1.const_mul _) (fun n => (he n).2)
    filter_upwards [ae_restrict_of_ae (s := G) hlim] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    simp only [f,hn]
  have hu n : (∫ x in G, f (u n) x) = 0 :=
    neg_eq_zero.mp (rotationNode_interior geo sl m hm (u n) (hs n))
  rw [rotationNode,neg_eq_zero]
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr (fun n => (hu n).symm))

/-- The signed rotation flux is linear in the chosen lift of a boundary value. -/
def rotationNodeMap {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L) (hL : 0 ≤ L)
    (m : Field) : Test ℝ →ₗ[ℝ] ℝ where
  toFun := rotationNode G Ω g m
  map_add' u v := by
    obtain ⟨_,_,hV⟩ := conductor_norm_integral_bound geo
    let H := fun (φ : Test ℝ) (x : E 3) => inner ℝ (m x) (Ω x • gradient φ x+φ x • g x)
    have hi (φ : Test ℝ) : IntegrableOn (H φ) G := by
      obtain ⟨Q,_,hq⟩ := rotation_cutoff_bound φ
      have he := rotation_density_estimates sl hL m φ hq
      exact ((hV m).1.const_mul _).mono' he.1 he.2
    have he : H (u+v) = H u+H v := by
      funext x
      have hg : gradient (u+v : Test ℝ) x = gradient u x+gradient v x :=
        by ext i; exact partialTest_add_value i u v x
      have hv : (u+v) x = u x+v x := rfl
      dsimp only [H,Pi.add_apply]; rw [hg,hv,smul_add,add_smul]; simp only [inner_add_right]; abel
    change -(∫ x in G, H (u+v) x) = _
    rw [he]; simp only [Pi.add_apply]; rw [integral_add (hi u) (hi v)]
    unfold rotationNode; dsimp only [H]; ring
  map_smul' a v := by
    have hg (x) : gradient (a • v) x = a • gradient v x :=
      by ext i; exact partialTest_smul_value i a v x
    have he (x) : inner ℝ (m x) (Ω x • gradient (a • v) x+(a • v) x • g x) =
        a*inner ℝ (m x) (Ω x • gradient v x+v x • g x) := by
      change inner ℝ _ (_+(a*v x) • _) = _
      rw [hg,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_smul_right,real_inner_smul_right]; ring
    dsimp [rotationNode]; simp_rw [he]; rw [integral_const_mul]; ring

/-- Two smooth lifts with the same values in the open vacuum give exactly the
same signed flux for any admissible spatial angular velocity. -/
theorem rotationNode_independent {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L) (hL : 0 ≤ L)
    {m : Field} (hm : Solenoidal m) {u v : Test ℝ} (he : EqOn u v (closure G)ᶜ) :
    rotationNode G Ω g m u = rotationNode G Ω g m v := by
  let N := rotationNodeMap geo sl hL m
  have h : N (u-v) = 0 := rotationNode_zero_trace geo sl hL m hm _ (fun x hx => sub_eq_zero.mpr (he hx))
  exact sub_eq_zero.mp ((N.map_sub u v).symm.trans h)

/-- The unsplit rotation term paired with a smooth amplitude is its bulk source
plus the signed flux represented by that amplitude. -/
theorem rotation_shear_parts {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L)
    (m : Field) (φ : Test ℝ) :
    -(∫ x in G, Ω x*inner ℝ (m x) (gradient φ x)) =
      (∫ x in G, φ x*rotationSource m g x)+rotationNode G Ω g m φ := by
  obtain ⟨_,_,hV⟩ := conductor_norm_integral_bound geo
  obtain ⟨Q,_,hq⟩ := rotation_cutoff_bound φ
  have hgrad (x) : ‖gradient φ x‖ ≤ Q := (le_add_of_nonneg_left (abs_nonneg (φ x))).trans (hq x)
  have hval (x) : |φ x| ≤ Q := (le_add_of_nonneg_right (norm_nonneg (gradient φ x))).trans (hq x)
  have hi {v : E 3 → E 3} {K : ℝ} (hv : AEStronglyMeasurable v (volume.restrict G))
      (hb : ∀ᵐ x ∂volume.restrict G, ‖v x‖ ≤ K) : IntegrableOn (rotationSource m v) G :=
    ((hV m).1.const_mul K).mono' (((Lp.memLp m).restrict G).aestronglyMeasurable.inner hv)
      (hb.mono (fun x hx => (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))))
  have hs : IntegrableOn (fun x => Ω x*inner ℝ (m x) (gradient φ x)) G :=
    (hi (gradTest φ).contDiff.continuous.aestronglyMeasurable (ae_of_all _ hgrad)).bdd_mul sl.value_measurable sl.value_bound
  have hf := (hi sl.grad_measurable sl.grad_bound).bdd_mul φ.contDiff.continuous.aestronglyMeasurable (ae_of_all _ hval)
  rw [rotationNode]
  simp_rw [inner_add_right,real_inner_smul_right]
  unfold rotationSource at hf ⊢
  rw [integral_add hs hf]; ring

/-- Every selected cavity has its own orientation in the weak rotation term.
The vacuum equality allows any smooth test with the prescribed constant traces. -/
theorem smooth_rotation_shear_split {G : Set (E 3)} (geo : Geometry G)
    {Ω : E 3 → ℝ} {g : E 3 → E 3} {L : ℝ} (sl : RotationSlice G Ω g L) (hL : 0 ≤ L)
    {m : Field} (hm : Solenoidal m) {ι : Type*} [Fintype ι] (χ : ι → Test ℝ)
    (k : ι → ℝ) (φ : Test ℝ) (ht : EqOn φ (∑ j, k j • χ j : Test ℝ) (closure G)ᶜ) :
    -(∫ x in G, Ω x*inner ℝ (m x) (gradient φ x)) =
      (∫ x in G, φ x*rotationSource m g x)+∑ j, k j*rotationNode G Ω g m (χ j) := by
  let N := rotationNodeMap geo sl hL m
  have he : N φ = N (∑ j, k j • χ j) := rotationNode_independent geo sl hL hm ht
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  exact (rotation_shear_parts geo sl m φ).trans (congrArg (_+·) he)

open Classical in
/-- Smooth cutoffs representing the distinct cavity values exist on every
allowed conductor, including a conductor with no off-axis vacuum component. -/
theorem exists_rotation_selectors {G : Set (E 3)} (geo : Geometry G) {ι : Type*}
    (D : ι → Set (E 3)) (hc : ∀ j, D j ∈ vacuumComponents G) (ht : ∀ j, isToroidalCavity (D j)) :
    ∃ χ : ι → Test ℝ, ∀ j S, S ∈ vacuumComponents G → ∀ x ∈ S,
      χ j x = if S = D j then 1 else 0 := by
  classical
  choose χ hone _ hother using fun j => exists_cavity_cutoff geo (hc j) (ht j).1 (ht j).2
  refine ⟨χ,?_⟩; intro j S hs x hx
  by_cases h : S = D j
  · rw [ite_eq_left h]; exact (hone j x (subset_closure (h ▸ hx))).self_of_nhds
  · rw [ite_eq_right h]; exact image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (hother j S hs h) (subset_closure hx))

end Cowling.Weak
