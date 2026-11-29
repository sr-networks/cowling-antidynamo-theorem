module

public import Cowling.ClassicalWallTaylor
public import Cowling.ClassicalVacuumWallBarrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem cartesian_laplacian_constant {n : ℕ} (k : ℝ) (x : E n) :
    laplacian (fun _ : E n => k) x = 0 := by
  have hc (i : Fin n) : spatialPartial i (fun _ : E n => k) = fun _ => 0 := by
    funext z
    simp [spatialPartial]
  simp [laplacian,hc,spatialPartial]

/-- A harmonic extension that decays at infinity inherits the uniform absolute
bound on the prescribed data on the entire vacuum boundary. -/
theorem VacuumHarmonicExtension.abs_bound {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    {f u : E n → ℝ} (h : VacuumHarmonicExtension D f u) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ z ∈ frontier D, |f z| ≤ K) {z : E n} (hz : z ∈ closure D) : |u z| ≤ K := by
  have upper {b v : E n → ℝ} (e : VacuumHarmonicExtension D b v) (hw : ∀ x ∈ frontier D, b x ≤ K) : v z ≤ K := by
    have hL (x : E n) (hx : x ∈ D) : laplacian (fun y => K-v y) x ≤ 0 := by
      rw [cartesian_laplacian_sub contDiffAt_const (e.regular x hx),cartesian_laplacian_constant,e.harmonic x hx,sub_self]
    have hf : Tendsto (fun x => K-v x) (vacuumInfinity D) (𝓝 K) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := K)).sub e.infinity
    exact sub_nonneg.mp (vacuum_minimum ho (continuousOn_const.sub e.continuous)
      (fun x hx => contDiffAt_const.sub (e.regular x hx)) hL
      (fun x hx => sub_nonneg.mpr ((e.boundary x hx).symm ▸ hw x hx)) hf hK z hz)
  apply abs_le.mpr
  refine ⟨?_,upper h (fun x hx => (abs_le.mp (hb x hx)).2)⟩
  have hneg := upper (h.const_mul (-1)) (fun x hx => by simpa only [neg_one_mul] using neg_le.mpr (abs_le.mp (hb x hx)).1)
  simpa only [neg_one_mul,neg_le] using hneg

theorem vacuum_normal_trace_of_differential {n : ℕ} {u : E n → ℝ} {y v : E n}
    {A : E n →L[ℝ] ℝ} (h : HasFDerivAt u A y) : HasVacuumNormalTrace u y v (A v) := by
  let L (s : ℝ) := y+s • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L,Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  exact (h.comp_hasDerivAt_of_eq 0 hL (by simp [L])).hasDerivWithinAt

theorem vacuum_affine_differential {n : ℕ} (b : ℝ) (A : E n →L[ℝ] ℝ) (y z : E n) :
    HasFDerivAt (fun x => b+A (x-y)) A z := by
  simpa using ((A.hasFDerivAt.comp z ((hasFDerivAt_id z (𝕜 := ℝ)).sub_const y)).const_add b)

theorem vacuum_affine_laplacian {n : ℕ} (b : ℝ) (A : E n →L[ℝ] ℝ) (y z : E n) :
    laplacian (fun x => b+A (x-y)) z = 0 := by
  have he (i : Fin n) : spatialPartial i (fun x => b+A (x-y)) = fun _ => A (EuclideanSpace.single i 1) := by
    funext x
    exact congrArg (fun F : E n →L[ℝ] ℝ => F (EuclideanSpace.single i 1)) (vacuum_affine_differential b A y x).fderiv
  simp only [laplacian,he,spatialPartial,fderiv_const_apply,zero_apply,Finset.sum_const_zero]

/-- On a vacuum patch, control of the quadratic wall remainder and a uniform
bound on the outer sphere control the normal derivative at the contact point. -/
theorem vacuum_trace_bound_from_barrier {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    {y v : E n} (hy : y ∈ frontier D) (hv : ‖v‖ = 1)
    (hdir : ∀ᶠ s in 𝓝[>] (0:ℝ), y+s • v ∈ D) {r M : ℝ} (hr : 0 < r) (B : VacuumWallBarrier D y r M)
    {f u : E n → ℝ} (h : VacuumHarmonicExtension D f u) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ z ∈ frontier D, |f z| ≤ K) (A : E n →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T)
    (ht : ∀ z ∈ frontier D ∩ closedBall y r, |f z-f y-A (z-y)| ≤ T*‖z-y‖^2)
    (hsphere : 2*K+‖A‖*r ≤ T*r^2) {q : ℝ} (hd : HasVacuumNormalTrace u y v q) :
    |q| ≤ ‖A‖+T*M := by
  let S := D ∩ ball y r
  let P := fun z => f y+A (z-y)
  let R := fun z => u z-P z
  have hP : ContDiff ℝ 2 P := contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hD : closure S ⊆ closure D := closure_mono inter_subset_left
  have hball : closure S ⊆ closedBall y r := closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hR₀ : R y = 0 := by simp [R,P,h.boundary y hy]
  have hR (z : E n) (hz : z ∈ S) : ContDiffAt ℝ 2 R z := (h.regular z hz.1).sub hP.contDiffAt
  have hL (z : E n) (hz : z ∈ S) : laplacian R z = 0 := by
    rw [show laplacian R z = _ from cartesian_laplacian_sub (h.regular z hz.1) (f := u) (g := P) hP.contDiffAt,
      h.harmonic z hz.1,show laplacian P z = 0 from vacuum_affine_laplacian _ _ _ _,sub_self]
  have hwall (z : E n) (hz : z ∈ frontier S) : |R z| ≤ T*B.value z := by
    have hzc := frontier_subset_closure hz
    have hzd := hD hzc
    have hzB := hball hzc
    apply le_trans _ (mul_le_mul_of_nonneg_left (B.dominates z ⟨hzd,hzB⟩) hT)
    rcases frontier_inter_subset D (ball y r) hz with hw|hs
    · simpa only [R,P,h.boundary z hw.1,←sub_sub] using ht z ⟨hw.1,hzB⟩
    · have hn : ‖z-y‖ = r := by simpa only [mem_sphere,dist_eq_norm] using frontier_ball_subset_sphere hs.2
      rw [hn]
      have hAz := A.le_opNorm (z-y)
      rw [Real.norm_eq_abs,hn] at hAz
      calc |R z| ≤ |u z|+|P z| := abs_sub _ _
           _ ≤ K+(|f y|+|A (z-y)|) := add_le_add (h.abs_bound ho hK hb hzd) (abs_add_le _ _)
           _ ≤ K+(K+‖A‖*r) := add_le_add le_rfl (add_le_add (hb y hy) hAz)
           _ ≤ _ := by linarith only [hsphere]
  have hyB := mem_closedBall_self (x := y) hr.le
  let L (s : ℝ) := y+s • v
  have hnear : ∀ᶠ s in 𝓝[>] (0:ℝ), y+s • v ∈ ball y r := by
    have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    exact (hc.continuousAt.eventually (isOpen_ball.mem_nhds (show L 0 ∈ ball y r by simpa [L] using mem_ball_self (x := y) hr))).filter_mono nhdsWithin_le_nhds
  have hray : ∀ᶠ s in 𝓝[>] (0:ℝ), y+s • v ∈ S := hdir.and hnear
  have dB := vacuum_normal_trace_of_differential (v := v) (((B.regular y hyB).differentiableAt (by decide)).hasFDerivAt)
  have dP := vacuum_normal_trace_of_differential (v := v) (vacuum_affine_differential (f y) A y y)
  have dR : HasVacuumNormalTrace R y v (q-A v) := hd.sub dP
  have bound (s : ℝ) (hs : |s| ≤ 1) : s*(q-A v) ≤ T*fderiv ℝ B.value y v := by
    let H := fun z => T*B.value z-s*R z
    have hcont : ContinuousOn H (closure S) := (continuousOn_const.mul (fun z hz =>
      (B.regular z (hball hz)).continuousAt.continuousWithinAt)).sub
      (continuousOn_const.mul ((h.continuous.mono hD).sub hP.continuous.continuousOn))
    have hreg (z : E n) (hz : z ∈ S) : ContDiffAt ℝ 2 H z :=
      (contDiffAt_const.mul (B.regular z (ball_subset_closedBall hz.2))).sub (contDiffAt_const.mul (hR z hz))
    have hΔ (z : E n) (hz : z ∈ S) : laplacian H z ≤ 0 := by
      have hB := B.regular z (ball_subset_closedBall hz.2)
      dsimp only [H]
      rw [cartesian_laplacian_sub (contDiffAt_const.mul hB) (contDiffAt_const.mul (hR z hz)),
        cartesian_laplacian_const_mul hB,cartesian_laplacian_const_mul (hR z hz),hL z hz,mul_zero,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hT (B.superharmonic z hz)
    have hbd (z : E n) (hz : z ∈ frontier S) : 0 ≤ H z := by
      have hl := (le_abs_self (s*R z)).trans_eq (abs_mul s (R z))
      exact sub_nonneg.mpr (hl.trans ((mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ((one_mul _).le.trans (hwall z hz))))
    have hn := bounded_vacuum_minimum (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right) hcont hreg hΔ hbd
    have dH : HasVacuumNormalTrace H y v (T*fderiv ℝ B.value y v-s*(q-A v)) := (dB.const_mul T).sub (dR.const_mul s)
    exact sub_nonneg.mp (vacuum_trace_at_zero_minimum hray hn (by simp [H,B.zero,hR₀]) dH)
  have slope : |q-A v| ≤ T*fderiv ℝ B.value y v := by
    apply abs_le.mpr
    constructor
    · linarith only [bound (-1) (by norm_num)]
    · simpa only [one_mul] using bound 1 (by norm_num)
  have dBm : fderiv ℝ B.value y v ≤ M :=
    (le_abs_self _).trans (((fderiv ℝ B.value y).le_opNorm v).trans (by rw [hv,mul_one]; exact B.derivative_bound))
  have hA : |A v| ≤ ‖A‖ := by simpa only [hv,mul_one,Real.norm_eq_abs] using A.le_opNorm v
  calc |q| = |q-A v+A v| := by rw [sub_add_cancel]
       _ ≤ |q-A v|+|A v| := abs_add_le _ _
       _ ≤ _ := by linarith only [slope,hA,mul_le_mul_of_nonneg_left dBm hT]

/-- A fixed smooth bounded conductor admits a common bound on the normal
derivatives of harmonic extensions. The constant depends only on the
geometry. The size of the data and their spatial derivatives is measured
on the conductor side of the wall. -/
theorem smooth_diffusivity_flux_bound {n : ℕ} [NeZero n] {G : Set (E n)} (ho : IsOpen G)
    (hw : SmoothBoundary G) (hb : Bornology.IsBounded G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ} {f u : E n → ℝ}, 0 ≤ K → SpatialC2BoundOn f (closure G) K →
      VacuumHarmonicExtension (closure G)ᶜ f u → ∀ (y : ↥(frontier G)) {q : ℝ},
      HasVacuumNormalTrace u y (smoothWallNormal hw y) q → |q| ≤ C*K := by
  classical
  obtain ⟨δ,Ct,hδ,hCt,hTaylor⟩ := smooth_wall_taylor_bound ho hw hb
  choose r M hr hδr hM hbar using fun x : ↥(frontier G) =>
    smooth_vacuum_wall_barriers ho hw x.property hδ
  let T (x : ↥(frontier G)) := max Ct ((2+(n:ℝ)*r x)/(r x)^2)
  let C (x : ↥(frontier G)) := (n:ℝ)+T x*M x
  have hT (x) : 0 ≤ T x := hCt.trans (le_max_left ..)
  have hC (x) : 0 ≤ C x := add_nonneg (Nat.cast_nonneg n) (mul_nonneg (hT x) (hM x))
  let U (x : ↥(frontier G)) := ball x.val (r x)
  have hcover : frontier G ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  have hcompact := hb.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := G))
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  refine ⟨∑ x ∈ s, C x,Finset.sum_nonneg (fun x _ => hC x),?_⟩
  intro K f u hK hf he y q hd
  obtain ⟨x,hxs,hyx⟩ := mem_iUnion₂.mp (hs y.property)
  have hfront := smooth_vacuum_frontier ho hw
  have hyD : y.val ∈ frontier (closure G)ᶜ := hfront.symm ▸ y.property
  obtain ⟨B⟩ := hbar x y ⟨y.property,hyx⟩
  let A := fderiv ℝ f y
  have hA : ‖A‖ ≤ (n:ℝ)*K := (hf.derivative_bounds hK (frontier_subset_closure y.property)).1
  have hdata (z : E n) (hz : z ∈ frontier (closure G)ᶜ) : |f z| ≤ K :=
    (hf.2 z (frontier_subset_closure (hfront ▸ hz))).1
  have hrem (z : E n) (hz : z ∈ frontier (closure G)ᶜ ∩ closedBall y.val (r x)) :
      |f z-f y-A (z-y.val)| ≤ (T x*K)*‖z-y.val‖^2 := by
    have hdist : dist y.val z ≤ r x := (dist_comm y.val z).le.trans hz.2
    have ht := hTaylor hK hf y.val (frontier_subset_closure y.property) z
      (frontier_subset_closure (hfront ▸ hz.1)) (hdist.trans_lt (hδr x))
    rw [dist_eq_norm'] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hK) (sq_nonneg _))
  have hratio : 2+(n:ℝ)*r x ≤ T x*(r x)^2 :=
    (div_le_iff₀ (sq_pos_of_pos (hr x))).mp (le_max_right ..)
  have houter : 2*K+‖A‖*r x ≤ (T x*K)*(r x)^2 := calc
    _ ≤ 2*K+((n:ℝ)*K)*r x := add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (hr x).le)
    _ = (2+(n:ℝ)*r x)*K := by ring
    _ ≤ (T x*(r x)^2)*K := mul_le_mul_of_nonneg_right hratio hK
    _ = _ := by ring
  have hn := smooth_wall_normal_ray hw y
  calc
    |q| ≤ ‖A‖+(T x*K)*M x := vacuum_trace_bound_from_barrier isClosed_closure.isOpen_compl hyD
      hn.1 hn.2 (hr x) B he hK hdata A (mul_nonneg (hT x) hK) hrem houter hd
    _ ≤ (n:ℝ)*K+(T x*K)*M x := add_le_add hA le_rfl
    _ = C x*K := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j (_ : j ∈ s) => hC j) hxs) hK

/-- The same geometric constant controls the normal flux of the physical
diffusivity at every time and on every lifted conductor wall. -/
theorem PhysicalData.diffusivity_normal_flux_bound (d : PhysicalData) (geo : Geometry d.conductor) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η₀ η₁ K : ℝ}, UniformSpatialBounds d η₀ η₁ K →
      ∀ t, 0 ≤ t → ∀ {u : E 5 → ℝ}, VacuumHarmonicExtension (closure d.conductor5)ᶜ (d.eta t) u →
      ∀ (y : ↥(frontier d.conductor5)) {q : ℝ}, HasVacuumNormalTrace u y (smoothWallNormal geo.liftedBoundary y) q →
        |q| ≤ C*K := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨C,hC,he⟩ := smooth_diffusivity_flux_bound ho geo.liftedBoundary hb
  refine ⟨C,hC,?_⟩
  intro η₀ η₁ K hc t ht u h y q hd
  exact he hc.bound_nonneg (hc.eta_c2 t ht) h y hd

end Cowling
