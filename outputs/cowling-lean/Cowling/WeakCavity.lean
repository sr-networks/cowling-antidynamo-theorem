module

public import Cowling.WeakBoundary
public import Cowling.WeakCalculus
public import Cowling.WeakForm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-! A logarithmic potential gives a global curl graph test that selects one cavity.
The corresponding Faraday law controls the cavity moment at every nonnegative time. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The horizontal curl of this potential is the physical unit toroidal field off the axis. -/
def logPotential (x : E 3) : ℝ := (-1/2 : ℝ) * Real.log (rhoSquared3 x)

/-- The regular cutoff makes the potential smooth even at the symmetry axis. -/
def cavityPotential (χ : Test ℝ) (hg : ∀ x ∈ tsupport (χ : E 3 → ℝ), 0 < rhoSquared3 x) :
    Test ℝ := by
  refine ⟨fun x => χ x * logPotential x, contDiff_iff_contDiffAt.mpr ?_,
    χ.hasCompactSupport.mul_right, subset_univ _⟩
  intro x
  by_cases hx : x ∈ tsupport (χ : E 3 → ℝ)
  · have hr : ContDiff ℝ ∞ rhoSquared3 := by unfold rhoSquared3; fun_prop
    exact χ.contDiff.contDiffAt.mul (contDiffAt_const.mul
      (hr.contDiffAt.log (hg x hx).ne'))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

/-- This is the Cartesian differential of the squared cylindrical radius. -/
def radiusDerivative (x : E 3) : E 3 →L[ℝ] ℝ :=
  (2 * x 0) • EuclideanSpace.proj 0 + (2 * x 1) • EuclideanSpace.proj 1

theorem hasFDerivAt_radiusSquared (x : E 3) :
    HasFDerivAt rhoSquared3 (radiusDerivative x) x := by
  have hp (i : Fin 3) : HasFDerivAt (fun x : E 3 => x i) (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).hasFDerivAt
  change HasFDerivAt ((fun y : E 3 => y 0 ^ 2) + fun y : E 3 => y 1 ^ 2) _ x
  simpa [radiusDerivative, two_mul] using ((hp 0).pow 2).add ((hp 1).pow 2)

theorem horizontal_logPotential {x : E 3} (hr : rhoSquared3 x ≠ 0) :
    (!₂[spatialPartial 1 logPotential x, -spatialPartial 0 logPotential x, 0] : E 3) =
      unitCavityField x := by
  have hd := (((hasFDerivAt_radiusSquared x).log hr).const_mul (-1/2 : ℝ)).fderiv
  change fderiv ℝ logPotential x = _ at hd
  ext i
  fin_cases i <;>
    simp [unitCavityField, spatialPartial, hd, radiusDerivative, EuclideanSpace.proj,
      EuclideanSpace.single, div_eq_mul_inv] <;> ring

/-- The curl of the unit cavity field vanishes at every positive-radius point. -/
theorem curl_unitCavityField {x : E 3} (hr : rhoSquared3 x ≠ 0) :
    curl3 unitCavityField x = 0 := by
  have hp (i : Fin 3) : HasFDerivAt (fun x : E 3 => x i) (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).hasFDerivAt
  have hi := (hasDerivAt_inv hr).comp_hasFDerivAt x (hasFDerivAt_radiusSquared x)
  have h₀ := ((hp 1).neg.mul hi).fderiv
  have h₁ := ((hp 0).mul hi).fderiv
  have he₀ : (fun y => unitCavityField y 0) = fun y => -y 1 * (rhoSquared3 y)⁻¹ := by
    funext y; simp [unitCavityField, div_eq_mul_inv]
  have he₁ : (fun y => unitCavityField y 1) = fun y => y 0 * (rhoSquared3 y)⁻¹ := by
    funext y; simp [unitCavityField, div_eq_mul_inv]
  change fderiv ℝ (fun y => -y 1 * (rhoSquared3 y)⁻¹) x = _ at h₀
  change fderiv ℝ (fun y => y 0 * (rhoSquared3 y)⁻¹) x = _ at h₁
  have he₂ : (fun y => unitCavityField y 2) = fun _ => 0 := rfl
  ext i
  simp only [curl3, spatialPartial, he₀, he₁, he₂, h₀, h₁, fderiv_const_apply]
  fin_cases i <;> simp [radiusDerivative, EuclideanSpace.proj, EuclideanSpace.single]
  field_simp [hr]
  unfold rhoSquared3
  ring

/-- Pointwise curl depends only on the germ of a vector field. -/
theorem curl3_congr_near {x : E 3} {f g : E 3 → E 3} (h : f =ᶠ[𝓝 x] g) :
    curl3 f x = curl3 g x := by
  have hc (j : Fin 3) : (fun y => f y j) =ᶠ[𝓝 x] fun y => g y j :=
    h.mono (fun _ he => congrArg (fun z : E 3 => z j) he)
  simp only [curl3, spatialPartial, (hc _).fderiv_eq]

/-- The horizontal curl of a smooth potential belongs to the global graph whenever
its classical curl is zero in the open vacuum. The regular interface is volume null. -/
theorem horizontalCurl_graph {G : Set (E 3)} (geo : Geometry G) (p : Test ℝ)
    (hv : ∀ x ∉ closure G, curl3 (horizontalCurl p) x = 0) :
    CurlGraph G (testField (horizontalCurl p)) (testField (curlTest (horizontalCurl p))) := by
  let f := horizontalCurl p
  have hF := testField_eq_ae f
  have hK := testField_eq_ae (curlTest f)
  have hb : ∀ᵐ x ∂volume, x ∉ frontier G := by
    simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  constructor
  · intro φ
    exact (integral_congr_ae (hF.mono (fun x h => congrArg
      (fun v => inner ℝ v (gradient φ x)) h))).trans (integral_horizontalCurl_gradient p φ)
  · intro φ
    calc
      _ = ∫ x, inner ℝ (f x) (curl3 φ x) := integral_congr_ae
        (hF.mono (fun x h => congrArg (fun v => inner ℝ v (curl3 φ x)) h))
      _ = _ := integral_test_curl f φ
      _ = _ := integral_congr_ae (hK.mono (fun x h => congrArg
        (fun v => inner ℝ v (φ x)) ((curlTest_apply f x).symm.trans h.symm)))
  · apply (ae_restrict_iff' geo.isOpen.measurableSet.compl).2
    filter_upwards [hb, hK] with x hbd hcurl
    intro hx
    rw [hcurl, curlTest_apply]
    exact hv x (fun hcl => hbd (geo.isOpen.frontier_eq.symm ▸ ⟨hcl, hx⟩))

/-- The horizontal curl can be computed using any potential agreeing on a neighborhood. -/
theorem horizontalCurl_congr_near (p : Test ℝ) {g : E 3 → ℝ} {x : E 3}
    (h : (p : E 3 → ℝ) =ᶠ[𝓝 x] g) :
    horizontalCurl p x = !₂[spatialPartial 1 g x, -spatialPartial 0 g x, 0] := by
  have he : horizontalCurl p x = !₂[spatialPartial 1 p x, -spatialPartial 0 p x, 0] := by
    ext i; fin_cases i <;> rfl
  simp only [he, spatialPartial, h.fderiv_eq]

/-- The geometric hypotheses produce a global divergence-free test whose vacuum part
is precisely the unit mode in the selected cavity. Its current is a bulk conductor field. -/
theorem exists_cavity_graph_test {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) (hb : Bornology.IsBounded D)
    (ha : ∀ x ∈ D, rhoSquared3 x ≠ 0) :
    ∃ F K : Field, CurlGraph G F K ∧ SelectsCavity G D F := by
  obtain ⟨χ, hone, hgap, hsep⟩ := exists_cavity_cutoff geo hD hb ha
  let p := cavityPotential χ hgap
  let f := horizontalCurl p
  have hopen := (vacuumComponent_open_disjoint hD).1
  have hunit (x) (hx : x ∈ D) : f x = unitCavityField x := by
    apply (horizontalCurl_congr_near p (g := logPotential) ?_).trans (horizontal_logPotential (ha x hx))
    filter_upwards [hone x (subset_closure hx)] with y hy
    change χ y * logPotential y = logPotential y
    rw [hy, one_mul]
  have hzero (x) (hx : x ∉ tsupport (χ : E 3 → ℝ)) : f x = 0 := by
    have hp : (p : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change χ y * logPotential y = 0
      rw [hy]; exact zero_mul _
    rw [show f x = _ from horizontalCurl_congr_near p hp]
    ext i; fin_cases i <;> simp [spatialPartial, fderiv_const_apply]
  have hother (x) (hx : x ∉ closure G) (hxd : x ∉ D) : x ∉ tsupport (χ : E 3 → ℝ) := by
    let S := connectedComponentIn (closure G)ᶜ x
    have hxS : x ∈ S := mem_connectedComponentIn hx
    have hS : S ∈ vacuumComponents G := ⟨x, hx, rfl⟩
    exact Set.disjoint_left.mp (hsep S hS (fun he => hxd (he ▸ hxS))) (subset_closure hxS)
  have hv (x) (hx : x ∉ closure G) : curl3 f x = 0 := by
    by_cases hxd : x ∈ D
    · have he : (f : E 3 → E 3) =ᶠ[𝓝 x] unitCavityField := by
        filter_upwards [hopen.mem_nhds hxd] with y hy using hunit y hy
      exact (curl3_congr_near he).trans (curl_unitCavityField (ha x hxd))
    · have hn := hother x hx hxd
      have he : (f : E 3 → E 3) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy using hzero y hy
      rw [curl3_congr_near he]
      ext i; fin_cases i <;> simp [curl3, spatialPartial, fderiv_const_apply]
  refine ⟨testField f, testField (curlTest f), horizontalCurl_graph geo p hv, ?_⟩
  constructor
  · filter_upwards [ae_restrict_of_ae (μ := volume) (testField_eq_ae f),
      ae_restrict_mem hopen.measurableSet] with x hF hx
    exact hF.trans (hunit x hx)
  · have hbd : ∀ᵐ x ∂volume, x ∉ frontier G := by
      simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
    filter_upwards [hbd, testField_eq_ae f] with x hfr he
    intro hG hxd
    exact he.trans (hzero x (hother x (fun hc => hfr (geo.isOpen.frontier_eq.symm ▸ ⟨hc, hG⟩)) hxd))

/-- The integrated electromotive forcing and the change of conductor storage recover
the cavity moment for every finite-energy solution and every pair of endpoint times. -/
theorem cavity_moment_faraday {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {F K : Field} (hk : CurlGraph G F K) (hf : SelectsCavity G D F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cavityMoment D (B t) - cavityMoment D (B s) =
      (∫ τ in Ioc s t, emfPair G c B J K τ) -
      (conductorPair G (B t) F - conductorPair G (B s) F) := by
  obtain ⟨ho, hsep⟩ := vacuumComponent_open_disjoint hD
  have he := (sol.faraday F K hk s t hs hst).2
  rw [pair_selecting_cavity_moment geo.isOpen.measurableSet ho.measurableSet hsep hf,
    pair_selecting_cavity_moment geo.isOpen.measurableSet ho.measurableSet hsep hf] at he
  linarith only [he]

/-- A single geometry-dependent test measures the flux for all solutions, coefficients,
and time intervals. No spatial mode or boundary trace at an endpoint is assumed. -/
theorem geometric_cavity_flux {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) (hb : Bornology.IsBounded D)
    (ha : ∀ x ∈ D, rhoSquared3 x ≠ 0) :
    ∃ F K : Field, CurlGraph G F K ∧ SelectsCavity G D F ∧
      ∀ (c : Coefficients) (B J : ℝ → Field), Solution G c B J →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          cavityMoment D (B t) - cavityMoment D (B s) =
            (∫ τ in Ioc s t, emfPair G c B J K τ) -
              (conductorPair G (B t) F - conductorPair G (B s) F) := by
  obtain ⟨F, K, hk, hf⟩ := exists_cavity_graph_test geo hD hb ha
  exact ⟨F, K, hk, hf, fun _ _ _ sol _ _ hs hst => cavity_moment_faraday geo hD sol hk hf hs hst⟩

/-- The sum of conductor storage and the selected cavity moment is absolutely continuous.
Its time derivative equals the conductor electromotive pairing almost everywhere. -/
theorem cavity_storage_time_law {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {F K : Field} (hk : CurlGraph G F K) (hf : SelectsCavity G D F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let storage := fun τ => conductorPair G (B τ) F + cavityMoment D (B τ)
    AbsolutelyContinuousOnInterval storage s t ∧ ∀ᵐ τ ∂volume.restrict (Icc s t),
      HasDerivAt storage (emfPair G c B J K τ) τ := by
  let S := fun τ => conductorPair G (B τ) F + cavityMoment D (B τ)
  let q := emfPair G c B J K
  change AbsolutelyContinuousOnInterval S s t ∧ _
  have hi : IntervalIntegrable q volume s t := intervalIntegrable_iff.mpr
    (uIoc_of_le hst ▸ (sol.faraday F K hk s t hs hst).1)
  have hfun : EqOn (fun y => S s + ∫ r in s..y, q r) S (uIcc s t) := by
    rw [uIcc_of_le hst]
    intro y hy
    change S s + (∫ r in s..y, q r) = S y
    rw [intervalIntegral.integral_of_le hy.1]
    have he := cavity_moment_faraday geo hD sol hk hf hs hy.1
    dsimp [S, q]
    linarith only [he]
  constructor
  · have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => S s) s t :=
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
    exact (hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))).congr hfun
  · rw [← restrict_Ioo_eq_restrict_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hi.ae_hasDerivAt_integral] with y hd
    intro hy
    have hy' : y ∈ uIcc s t := uIcc_of_le hst ▸ Ioo_subset_Icc_self hy
    have hloc : S =ᶠ[𝓝 y] fun z => S s + ∫ r in s..z, q r := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using
        (hfun (uIcc_of_le hst ▸ Ioo_subset_Icc_self hz)).symm
    exact ((hd hy' s (by simp)).const_add (S s)).congr_of_eventuallyEq hloc

/-- The unit mode belongs to the physical L² space in a bounded off-axis cavity,
and the capacity of that cavity is strictly positive. -/
theorem cavity_mode_memLp {G D : Set (E 3)} (geo : Geometry G)
    (hD : D ∈ vacuumComponents G) (hb : Bornology.IsBounded D)
    (ha : ∀ x ∈ D, rhoSquared3 x ≠ 0) :
    MemLp unitCavityField 2 (volume.restrict D) ∧ 0 < cavityCapacity D := by
  obtain ⟨d, hd, hgap⟩ := (geo.axisOrGap D hD hb).resolve_left
    (fun ⟨x, hx, h₀⟩ => ha x hx h₀)
  have ho := (vacuumComponent_open_disjoint hD).1
  have hne : D.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hD
    exact ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨hi, hpos⟩ := cavity_capacity_finite_positive ho.measurableSet
    (ho.measure_pos volume hne) hb.measure_lt_top.ne hd (fun x hx => hgap x (subset_closure hx))
  refine ⟨(memLp_two_iff_integrable_sq_norm ?_).2 hi, hpos⟩
  apply Measurable.aestronglyMeasurable
  unfold unitCavityField rhoSquared3
  fun_prop

/-- The cavity moment varies continuously along a strong L² trajectory, including at
times where the current has no specified pointwise value. -/
theorem continuous_cavityMoment {D : Set (E 3)} (hm : MeasurableSet D)
    (hu : MemLp unitCavityField 2 (volume.restrict D)) : Continuous (cavityMoment D) := by
  classical
  have hi := (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 hu
  let U : Field := hi.toLp (D.indicator unitCavityField)
  have he (B : Field) : cavityMoment D B = inner ℝ B U := by
    rw [L2.inner_def, cavityMoment, ← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    change D.indicator _ x = inner ℝ (B x) (U x)
    rw [show U x = _ from hx]
    by_cases h : x ∈ D <;> simp [h]
  simp_rw [funext he]
  exact continuous_id.inner continuous_const

/-- The squared cavity moment divided by the capacity is bounded by the magnetic
energy inside the cavity, even when the magnetic field also has a poloidal part. -/
theorem cavity_moment_energy_bound {D : Set (E 3)} (B : Field)
    (hU : MemLp unitCavityField 2 (volume.restrict D)) :
    (cavityMoment D B)^2 ≤ (∫ x in D, ‖B x‖^2) * cavityCapacity D := by
  let μ := volume.restrict D
  let b := ((Lp.memLp B).restrict (s := D)).toLp (fun x => B x)
  let u := hU.toLp unitCavityField
  have hb : b =ᵐ[μ] (fun x => B x) := MemLp.coeFn_toLp _
  have hu : u =ᵐ[μ] unitCavityField := hU.coeFn_toLp
  have hpair : inner ℝ b u = cavityMoment D B := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hb.and hu).mono fun x ⟨hx, hy⟩ =>
      congrArg₂ (inner ℝ) hx hy)
  have hnorm (v : Lp (E 3) 2 μ) (f : E 3 → E 3) (h : v =ᵐ[μ] f) :
      ‖v‖^2 = ∫ x in D, ‖f x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [← hpair, ← hnorm b _ hb, cavityCapacity, ← hnorm u _ hu]
  have hcs := abs_real_inner_le_norm b u
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- The sum of the projected modal energies in any finite family of toroidal cavities
is controlled by their actual magnetic energy, and hence by the global initial or later energy. -/
theorem finite_cavity_energy_budget {G : Set (E 3)} (geo : Geometry G)
    (S : Finset (Set (E 3))) (B : Field)
    (hs : ∀ D ∈ S, D ∈ vacuumComponents G ∧ Bornology.IsBounded D ∧ ∀ x ∈ D, rhoSquared3 x ≠ 0) :
    (∑ D ∈ S, (cavityMoment D B)^2 / cavityCapacity D) ≤
      (∫ x in ⋃ D ∈ S, D, ‖B x‖^2) ∧ (∫ x in ⋃ D ∈ S, D, ‖B x‖^2) ≤ ‖B‖^2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp B).aestronglyMeasurable).1 (Lp.memLp B)
  have hm (D) (hD : D ∈ S) := (vacuumComponent_open_disjoint (hs D hD).1).1.measurableSet
  have hpair : (↑S : Set (Set (E 3))).Pairwise Disjoint := by
    intro D hD U hU hne
    exact (geo.separated D (hs D hD).1 U (hs U hU).1 hne).mono subset_closure subset_closure
  constructor
  · rw [integral_biUnion_finset S hm hpair (fun _ _ => hi.integrableOn)]
    apply Finset.sum_le_sum
    intro D hD
    obtain ⟨hcomp, hb, ha⟩ := hs D hD
    obtain ⟨hu, hpos⟩ := cavity_mode_memLp geo hcomp hb ha
    exact (div_le_iff₀ hpos).2 (cavity_moment_energy_bound B hu)
  · rw [← field_energy_integral]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)

end Cowling.Weak
