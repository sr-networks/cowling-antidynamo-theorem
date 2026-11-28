module

public import Cowling.WeakVacuumDeformation
public import Cowling.WeakDeformationNorm
public import Cowling.WeakConductorInitialDensity
public import Cowling.WeakVacuumCirculation

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace Cowling.Weak

/-- A magnetic field whose distributional curl vanishes in open vacuum can
be approximated in the physical norm by smooth one-forms with curl supported
in the closed conductor. The original field may have tangential jumps. -/
theorem vacuum_initial_smooth_approximation {G : Set (E 3)} (geo : Geometry G)
    {b : Field} (hb : VacuumInitial G b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : E 3 → E 3) (hF : MemLp F 2 volume), ContDiff ℝ ∞ F ∧
      (∀ x ∉ G, curl3 F x = 0) ∧ ‖hF.toLp F-b‖ < ε := by
  let a := ε/12
  have ha : 0 < a := div_pos hε (by norm_num)
  obtain ⟨p,hpk,hpclose,hpc,hp⟩ := (Lp.memLp b).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr ha)
  let P := hp.toLp p
  have hbP : ‖b-P‖ ≤ a := by
    rw [←ENNReal.toReal_ofReal ha.le]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpclose
    rw [←Lp.norm_toLp _ ((Lp.memLp b).sub hp),MemLp.toLp_sub (Lp.memLp b) hp,Lp.toLp_coeFn b (Lp.memLp b)] at h
    exact h
  obtain ⟨q,hq,hshift⟩ := compact_field_displacement hpk hpc ha
  obtain ⟨d₀,hd₀,hvol⟩ := near_identity_volume_bound
  let cap := a/(2*(‖b‖+a)+1)
  have hcap : 0 < cap := div_pos ha (by positivity)
  let d : ℝ≥0 := min d₀ (min q.toNNReal cap.toNNReal)
  have hd : 0 < d := lt_min hd₀ (lt_min (Real.toNNReal_pos.mpr hq) (Real.toNNReal_pos.mpr hcap))
  have hdq : (d:ℝ) ≤ q := by
    have h : d ≤ q.toNNReal := (min_le_right ..).trans (min_le_left ..)
    exact (NNReal.coe_le_coe.mpr h).trans (by rw [Real.coe_toNNReal _ hq.le])
  have hdc : (d:ℝ) ≤ cap := by
    have h : d ≤ cap.toNNReal := (min_le_right ..).trans (min_le_right ..)
    exact (NNReal.coe_le_coe.mpr h).trans (by rw [Real.coe_toNNReal _ hcap.le])
  obtain ⟨V,r,hV,hL,hN,hr,hsafe⟩ := vacuum_deformation_with_clearance geo d hd
  let g := fun x : E 3 => x+V x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add hV
  have hdist := hvol (hL.weaken (min_le_left ..))
  obtain ⟨hQ,hQn⟩ := hshift hV.continuous (fun x => (hN x).trans hdq)
  obtain ⟨u,hu,hsmooth⟩ := smoothField_approximation_radius b ha
  obtain ⟨κ,hκ,hK,hpos,hint,hs,_⟩ := exists_radial_kernel (min r u) (lt_min hr hu)
  let f := smoothField κ b
  obtain ⟨hf,hfb⟩ := hsmooth κ hκ hK hpos hint (hs.trans (ball_subset_ball (min_le_right ..)))
  have hsm : ContDiff ℝ ∞ f := hK.contDiff_convolution_right _ ((Lp.memLp b).locallyIntegrable (by norm_num)) hκ
  let F := magneticPullback g f
  have hFs : ContDiff ℝ ∞ F := magneticPullback_smooth hg hsm
  have hcurl (x) (hx : x ∉ G) : curl3 F x = 0 := curl_magneticPullback_zero hg hsm
    (vacuum_mollified_curl hb hκ hK (hs.trans (ball_subset_ball (min_le_left ..))) (hsafe x hx))
  obtain ⟨hA,hAn⟩ := deformed_field_norm hg.continuous hdist hf
  obtain ⟨hD,hDn⟩ := deformed_field_norm hg.continuous hdist (hf.sub hp)
  let e := F-(f ∘ g)
  have he (x) : ‖e x‖ ≤ (d:ℝ)*‖(f ∘ g) x‖ := magneticPullback_error (hV.differentiable (by simp)) hL f x
  have hE : MemLp e 2 volume := (hA.norm.const_mul (d:ℝ)).mono' (hFs.continuous.sub (hsm.continuous.comp hg.continuous)).aestronglyMeasurable
    (ae_of_all _ he)
  have hEn : ‖hE.toLp e‖ ≤ (d:ℝ)*‖hA.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE.coeFn_toLp,hA.coeFn_toLp] with x hx hy
    rw [hx,hy]; exact he x
  have hsum := ((hE.add hD).add hQ).add hp
  have hfunc : F = ((e+((f-p) ∘ g))+(fun x => p (x+V x)-p x))+p := by
    funext x
    change F x = (F x-f (g x)+(f (g x)-p (g x))+(p (g x)-p x))+p x
    abel
  have hF : MemLp F 2 volume := hfunc ▸ hsum
  refine ⟨F,hF,hFs,hcurl,?_⟩
  let E₀ := hE.toLp e
  let D := hD.toLp ((f-p) ∘ g)
  let Q := hQ.toLp (fun x => p (x+V x)-p x)
  have heq : hF.toLp F-b = E₀+D+Q+(P-b) := by
    rw [hF.toLp_congr hsum (ae_of_all _ (congrFun hfunc))]
    change (E₀+D+Q+P)-b = _
    abel
  rw [MemLp.toLp_sub hf hp] at hDn
  have hDn' : ‖D‖ ≤ 4*a := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (hf.toLp f) b P
    linarith only [hDn,hfb,hbP,htri]
  have hfN : ‖hf.toLp f‖ ≤ ‖b‖+a := by
    have h := norm_le_norm_sub_add (hf.toLp f) b
    linarith only [h,hfb]
  have hsmall := (le_div_iff₀ (show 0 < 2*(‖b‖+a)+1 by positivity)).mp hdc
  have hEn' : ‖E₀‖ ≤ a := by
    have ht := hEn.trans (mul_le_mul_of_nonneg_left (hAn.trans (mul_le_mul_of_nonneg_left hfN (by norm_num))) d.coe_nonneg)
    nlinarith only [ht,hsmall,d.coe_nonneg]
  rw [heq]
  have hpB : ‖P-b‖ ≤ a := by rwa [norm_sub_rev P b]
  linarith only [norm_add_le (E₀+D+Q) (P-b),norm_add_le (E₀+D) Q,norm_add_le E₀ D,hEn',hDn',hQn,hpB,
    show 12*a = ε by dsimp [a]; ring,ha]

/-- Solenoidal projection preserves the global curl and contracts magnetic
distance to every solenoidal datum. The smooth input may extend through vacuum. -/
theorem project_initial_approximation {G : Set (E 3)} (geo : Geometry G)
    {b : Field} (hb : Solenoidal b) {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f)
    (hm : MemLp f 2 volume) (hv : ∀ x ∉ G, curl3 f x = 0) :
    ∃ u : faradayGraph G, ‖graphMagnetic G u-b‖ ≤ ‖hm.toLp f-b‖ := by
  let : CompleteSpace solenoidalSpace := isClosed_solenoidalSpace.completeSpace_coe
  let A := solenoidalSpace.starProjection
  let F := hm.toLp f
  have hc : Continuous (curl3 f) := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
    apply (contDiff_piLp 2).mpr
    have hd (i : Fin 3) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp hf
    intro i; fin_cases i <;> exact ((smooth_partial (hd _) _).sub (smooth_partial (hd _) _))
  have hk : HasCompactSupport (curl3 f) := geo.bounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    (closure_mono (fun x hx => Classical.byContradiction (fun hn => hx (hv x hn))))
  let hJ := hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hk
  let J := hJ.toLp (curl3 f)
  have hmag := (mem_solenoidalSpace _).mp (solenoidalSpace.orthogonalProjectionOnto F).property
  have hgraph : CurlGraph G (A F) J := by
    refine ⟨hmag,?_,?_⟩
    · intro φ
      change (∫ x, inner ℝ (A F x) (curlTest φ x)) = _
      rw [integral_against_test]
      change inner ℝ (solenoidalSpace.starProjection F) _ = _
      rw [solenoidalSpace.inner_starProjection_left_eq_right,solenoidalSpace.starProjection_eq_self_iff.mpr
        ((mem_solenoidalSpace _).mpr (solenoidal_curl_test φ)),←integral_against_test]
      calc
        _ = ∫ x, inner ℝ (f x) (curl3 φ x) := integral_congr_ae (hm.coeFn_toLp.mono (fun x hx => by
          change inner ℝ (hm.toLp f x) (curlTest φ x) = _; rw [hx,curlTest_apply]))
        _ = ∫ x, inner ℝ (curl3 f x) (φ x) := (smooth_curl_div_pair hf).2 φ
        _ = _ := integral_congr_ae (hJ.coeFn_toLp.mono (fun x hx => congrArg (fun v : E 3 => inner ℝ v (φ x)) hx.symm))
    · filter_upwards [ae_restrict_of_ae (s := Gᶜ) hJ.coeFn_toLp,ae_restrict_mem geo.isOpen.measurableSet.compl] with x hx hG
      exact hx.trans (hv _ hG)
  refine ⟨faradayGraphTest hgraph,?_⟩
  change ‖A F-b‖ ≤ ‖F-b‖
  have hab : A b = b := solenoidalSpace.starProjection_eq_self_iff.mpr ((mem_solenoidalSpace b).mpr hb)
  have heq : A F-b = A (F-b) := by rw [map_sub,hab]
  rw [heq]
  exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) solenoidalSpace.starProjection_norm_le)

/-- The magnetic graph closure contains every distributionally compatible
finite-energy initial field on every allowed geometry, without a symmetry assumption. -/
theorem vacuum_initial_in_graph_closure {G : Set (E 3)} (geo : Geometry G) {b : Field}
    (hb : VacuumInitial G b) : b ∈ closure (range (graphMagnetic G)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hm,hf,hv,hclose⟩ := vacuum_initial_smooth_approximation geo hb hε
  obtain ⟨u,hu⟩ := project_initial_approximation geo hb.1 hf hm hv
  refine ⟨graphMagnetic G u,mem_range_self u,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hu.trans_lt hclose

/-- The existence and uniqueness statement of Theorem 2 holds for every
compatible initial field and every coefficient family in the paper. -/
theorem weak_well_posedness : WellPosednessTarget := by
  intro G geo a M L ha hM hL c hc b _ hb
  exact weak_solution_of_graph_closure geo ha hM hL hc (vacuum_initial_in_graph_closure geo hb)

end Cowling.Weak
