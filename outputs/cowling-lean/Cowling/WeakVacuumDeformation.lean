module

public import Cowling.WeakConductorPaths
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff NNReal
namespace Cowling.Weak

/-- Every regular wall patch has a fixed direction which moves exterior points
strictly into open vacuum, including points on the interface itself. -/
theorem regular_wall_outward_direction {G : Set (E 3)} (geo : Geometry G)
    {x : E 3} (hx : x ∈ frontier G) :
    ∃ (r τ : ℝ) (v : E 3), 0 < r ∧ 0 < τ ∧ ∀ y ∈ ball x r, y ∉ G →
      ∀ t ∈ Ioc (0:ℝ) τ, y+t • v ∈ (closure G)ᶜ := by
  obtain ⟨U,hU,hxU,f,hf,_,hA,hside⟩ := geo.physicalBoundary _ hx
  let A := fderiv ℝ f x
  obtain ⟨w,hw⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  let v := (2/(A w)) • w
  have hv : A v = 2 := by simp [v,map_smul,hw]
  let e := 1/(‖v‖+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hstrict : HasStrictFDerivAt f A x := (hf.contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt (by simp)
  obtain ⟨s,hs,hlin⟩ := Metric.eventually_nhds_iff.mp (hstrict.isLittleO.def he)
  obtain ⟨u,hu,hUball⟩ := Metric.isOpen_iff.mp hU _ hxU
  let r := min s u/2
  have hr : 0 < r := half_pos (lt_min hs hu)
  have hrs : 2*r ≤ s := by dsimp [r]; linarith only [min_le_left s u]
  have hru : 2*r ≤ u := by dsimp [r]; linarith only [min_le_right s u]
  refine ⟨r,r/(‖v‖+1),v,hr,div_pos hr (by positivity),?_⟩
  intro y hy hyG t ht
  let z := y+t • v
  have hzy : z-y = t • v := add_sub_cancel_left ..
  have hzy' : dist z y = t*‖v‖ := by rw [dist_eq_norm,hzy,norm_smul,Real.norm_of_nonneg ht.1.le]
  have hstep := (le_div_iff₀ (show 0 < ‖v‖+1 by positivity)).mp ht.2
  have hyx : dist y x < r := hy
  have hzx : dist z x < 2*r := by
    linarith only [dist_triangle z y x,hzy',hyx,hstep,ht.1,show t*(‖v‖+1) = t*‖v‖+t by ring]
  have hyU := hUball (show y ∈ ball x u by change dist y x < u; linarith)
  have hzU := hUball (show z ∈ ball x u from hzx.trans_le hru)
  have h := hlin (show dist (z,y) (x,x) < s by rw [Prod.dist_eq]; exact max_lt (hzx.trans_le hrs) (by linarith))
  change ‖f z-f y-A (z-y)‖ ≤ e*‖z-y‖ at h
  rw [hzy,map_smul,hv,smul_eq_mul,norm_smul,Real.norm_of_nonneg ht.1.le,Real.norm_eq_abs] at h
  have hsmall : e*‖v‖ ≤ 1 := by
    have heq : e*(‖v‖+1) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [heq,he,show e*(‖v‖+1) = e*‖v‖+e by ring]
  have hfy : 0 ≤ f y := le_of_not_gt (fun hneg => hyG ((hside y hyU).mpr hneg))
  have hfz : 0 < f z := by
    nlinarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hsmall ht.1.le,hfy,ht.1]
  intro hcl
  apply (mem_closure_iff_frequently.mp hcl)
  filter_upwards [hU.mem_nhds hzU,(hf.continuousOn.continuousAt (hU.mem_nhds hzU)) (Ioi_mem_nhds hfz)] with p hp hfpos
  exact fun hG => (not_lt_of_ge (show (0:ℝ) ≤ f p from le_of_lt hfpos)) ((hside p hp).mp hG)

/-- A displacement sends the covered wall points into open vacuum. At every
other point outside the conductor it either enters open vacuum or fixes the point. -/
def MovesWall (G S : Set (E 3)) (V : E 3 → E 3) : Prop :=
  ∀ x, x ∉ G → x+V x ∈ (closure G)ᶜ ∨ (x+V x = x ∧ x ∉ S)

/-- A smooth cut-off in a fixed outward direction can be made arbitrarily
small in both displacement and Lipschitz constant on one wall patch. -/
theorem local_vacuum_deformation {G : Set (E 3)} (geo : Geometry G)
    (x : frontier G) : ∃ r > (0:ℝ), ∀ ε : ℝ≥0, 0 < ε →
      ∃ V : E 3 → E 3, ContDiff ℝ ∞ V ∧ LipschitzWith ε V ∧ (∀ y, ‖V y‖ ≤ ε) ∧
        MovesWall G (ball x.val r) V := by
  obtain ⟨r,τ,v,hr,hτ,hstep⟩ := regular_wall_outward_direction geo x.property
  let β : ContDiffBump x.val := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let F := fun y : E 3 => β y • v
  have hF : ContDiff ℝ ∞ F := β.contDiff.smul contDiff_const
  have hK : HasCompactSupport F := β.hasCompactSupport.smul_right
  obtain ⟨C,hC⟩ := hF.lipschitzWith_of_hasCompactSupport hK (by simp)
  refine ⟨r,hr,?_⟩
  intro ε hε
  let d := min τ ((ε:ℝ)/(‖v‖+(C:ℝ)+1))
  have hd : 0 < d := lt_min hτ (div_pos (by exact_mod_cast hε) (by positivity))
  have hbound := (le_div_iff₀ (show 0 < ‖v‖+(C:ℝ)+1 by positivity)).mp (min_le_right τ ((ε:ℝ)/(‖v‖+(C:ℝ)+1)))
  change d*(‖v‖+(C:ℝ)+1) ≤ ε at hbound
  have hdv : d*‖v‖ ≤ ε := by nlinarith only [hbound,mul_nonneg hd.le C.coe_nonneg,hd]
  have hdC : d*(C:ℝ) ≤ ε := by nlinarith only [hbound,mul_nonneg hd.le (norm_nonneg v),hd]
  refine ⟨fun y => d • F y,(contDiff_const (c := d)).smul hF,lipschitzWith_iff_norm_sub_le.mpr ?_,?_,?_⟩
  · intro y z
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
    calc
      _ ≤ d*((C:ℝ)*‖y-z‖) := mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hC y z) hd.le
      _ ≤ (ε:ℝ)*‖y-z‖ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hdC (norm_nonneg _)
  · intro y
    change ‖d • β y • v‖ ≤ _
    rw [smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hd.le β.nonneg)]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le β.le_one) (norm_nonneg _)).trans hdv
  · intro y hy
    by_cases h : y ∈ ball x.val r
    · left
      change y+d • β y • v ∈ _
      rw [smul_smul]
      exact hstep y h hy _ ⟨mul_pos hd (β.pos_of_mem_ball h),
        (mul_le_of_le_one_right hd.le β.le_one).trans (min_le_left ..)⟩
    · right
      have hz : β y = 0 := by
        by_contra hn
        exact h (β.support_eq ▸ hn)
      exact ⟨by simp [F,hz],h⟩

/-- Displacements compose without losing a previously covered patch. A point
already in open vacuum stays there at every stage of the composition. -/
theorem MovesWall.comp {G S T : Set (E 3)} {U V : E 3 → E 3}
    (hU : MovesWall G S U) (hV : MovesWall G T V) :
    MovesWall G (S ∪ T) (fun x => U x+V (x+U x)) := by
  intro x hx
  rw [←add_assoc]
  rcases hU x hx with hu|⟨he,hs⟩
  · left
    rcases hV _ (fun hg => hu (subset_closure hg)) with hv|⟨he,_⟩
    · exact hv
    · rwa [he]
  · rw [he]
    rcases hV _ hx with hv|⟨he',ht⟩
    · exact Or.inl hv
    · exact Or.inr ⟨he',fun h => h.elim hs ht⟩

/-- Any finite union of wall patches admits one smooth displacement with a
prescribed bound on its size and its Lipschitz constant. -/
theorem finite_vacuum_deformation {G : Set (E 3)} {ι : Type*} {S : ι → Set (E 3)}
    (hS : ∀ i, ∀ ε : ℝ≥0, 0 < ε → ∃ V : E 3 → E 3, ContDiff ℝ ∞ V ∧ LipschitzWith ε V ∧
      (∀ x, ‖V x‖ ≤ ε) ∧ MovesWall G (S i) V) (s : Finset ι) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ V : E 3 → E 3, ContDiff ℝ ∞ V ∧ LipschitzWith ε V ∧ (∀ x, ‖V x‖ ≤ ε) ∧
      MovesWall G (⋃ i ∈ s, S i) V := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨fun _ => 0,contDiff_const,(LipschitzWith.const _).weaken hε.le,by simp,?_⟩
    intro x hx
    exact Or.inr (by simp)
  | @insert i s hi ih =>
    let d := min (ε/4) (1/4)
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    have hde : d*4 ≤ ε := (le_div_iff₀ (by norm_num)).mp (min_le_left ..)
    have hd1 : d ≤ 1 := (min_le_right (ε/4) (1/4)).trans ((div_le_iff₀ (by norm_num : (0:ℝ≥0)<4)).mpr (by norm_num))
    obtain ⟨U,hu,hul,hu',hum⟩ := hS i d hd
    obtain ⟨V,hv,hvl,hv',hvm⟩ := ih d hd
    let g := fun x : E 3 => x+U x
    have hg : LipschitzWith (1+d) g := LipschitzWith.id.add hul
    refine ⟨fun x => U x+V (g x),hu.add (hv.comp (contDiff_id.add hu)),
      (hul.add (hvl.comp hg)).weaken ?_,?_,?_⟩
    · have h1 : (d:ℝ) ≤ 1 := by exact_mod_cast hd1
      have h4 : (d:ℝ)*4 ≤ ε := by exact_mod_cast hde
      have h : (d:ℝ)+(d:ℝ)*(1+(d:ℝ)) ≤ ε := by nlinarith only [h4,mul_le_mul_of_nonneg_left h1 d.coe_nonneg,d.coe_nonneg]
      exact_mod_cast h
    · intro x
      have hreal : (d:ℝ)*4 ≤ ε := by exact_mod_cast hde
      linarith only [norm_add_le (U x) (V (g x)),hu' x,hv' (g x),hreal,d.coe_nonneg]
    · simpa only [Finset.set_biUnion_insert] using hum.comp hvm

/-- Every geometry in the theorem admits arbitrarily small smooth
perturbations of the identity that send its closed exterior into open vacuum.
The construction treats all conductor interfaces at the same time. -/
theorem smooth_vacuum_deformation {G : Set (E 3)} (geo : Geometry G) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ V : E 3 → E 3, ContDiff ℝ ∞ V ∧ LipschitzWith ε V ∧ (∀ x, ‖V x‖ ≤ ε) ∧
      ∀ x ∉ G, x+V x ∈ (closure G)ᶜ := by
  choose r hr h using local_vacuum_deformation geo
  let S := fun x : frontier G => ball x.val (r x)
  have hcov : frontier G ⊆ ⋃ i, S i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  have hcomp := geo.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := G))
  obtain ⟨s,hs⟩ := hcomp.elim_finite_subcover S (fun _ => isOpen_ball) hcov
  obtain ⟨V,hV,hL,hN,hM⟩ := finite_vacuum_deformation h s ε hε
  refine ⟨V,hV,hL,hN,fun x hx => ?_⟩
  rcases hM x hx with hv|⟨he,hs'⟩
  · exact hv
  · rw [he]
    intro hcl
    exact hs' (hs (geo.isOpen.frontier_eq.symm ▸ ⟨hcl,hx⟩))

/-- After a small smooth perturbation, a single positive mollification radius
works simultaneously for every point outside the conductor. -/
theorem vacuum_deformation_with_clearance {G : Set (E 3)} (geo : Geometry G)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (V : E 3 → E 3) (r : ℝ), ContDiff ℝ ∞ V ∧ LipschitzWith ε V ∧ (∀ x, ‖V x‖ ≤ ε) ∧
      0 < r ∧ ∀ x ∉ G, closedBall (x+V x) r ⊆ (closure G)ᶜ := by
  let d := min ε (1/2)
  have hd : 0 < d := lt_min hε (by positivity)
  obtain ⟨V,hV,hL,hN,hmap⟩ := smooth_vacuum_deformation geo d hd
  let g := fun x : E 3 => x+V x
  have ha : AntilipschitzWith 2 g := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    simp only [NNReal.coe_ofNat]
    have hhalf : (d:ℝ) ≤ 1/2 := by exact_mod_cast (min_le_right ε (1/2))
    have heq : x-y = (g x-g y)-(V x-V y) := by dsimp [g]; abel
    have hb := norm_sub_le (g x-g y) (V x-V y)
    rw [←heq] at hb
    simp only [dist_eq_norm]
    linarith only [hb,lipschitzWith_iff_norm_sub_le.mp hL x y,mul_le_mul_of_nonneg_right hhalf (norm_nonneg (x-y))]
  have hclosed : IsClosed (g '' Gᶜ) := (ha.isClosedEmbedding ((LipschitzWith.id.add hL).uniformContinuous)).isClosedMap _ geo.isOpen.isClosed_compl
  have hsafe : closure G ⊆ (g '' Gᶜ)ᶜ := by
    rintro z hz ⟨x,hx,rfl⟩
    exact hmap _ hx hz
  obtain ⟨r,hr,hball⟩ := geo.bounded.isCompact_closure.exists_cthickening_subset_open hclosed.isOpen_compl hsafe
  refine ⟨V,r,hV,hL.weaken (min_le_left ..),fun x => (hN x).trans (by exact_mod_cast min_le_left ε (1/2)),hr,?_⟩
  intro x hx z hz hc
  apply hball (mem_cthickening_of_dist_le (g x) z r (closure G) hc (by rwa [dist_comm]))
  exact mem_image_of_mem _ hx

end Cowling.Weak
