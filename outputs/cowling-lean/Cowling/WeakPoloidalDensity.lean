module

public import Cowling.WeakMeridionalCurl

@[expose] public section

/-! A single smooth exhaustion cuts off a meridional potential at the axis and
at infinity. Its gradient is uniformly bounded after multiplication by the radius,
so the angular energy controls every localization error. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

def meridianScale (p : ℝ × ℝ) : ℝ := p.1/(1+p.1^2+p.2^2)

theorem meridianScale_smooth : ContDiff ℝ ∞ meridianScale :=
  contDiff_fst.div ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2))
    (fun _ => by positivity)

theorem meridianScale_slope (p : ℝ × ℝ) (hp : 0 < p.1) :
    |p.1*meridianD (1,0) meridianScale p| ≤ meridianScale p ∧
    |p.1*meridianD (0,1) meridianScale p| ≤ meridianScale p := by
  obtain ⟨r,z⟩ := p
  let S := 1+r^2+z^2
  have hs : 0 < S := by dsimp [S]; positivity
  have hq : 0 ≤ r/S := div_nonneg hp.le hs.le
  have dr := (hasDerivAt_id' r).fun_div ((((hasDerivAt_id' r).pow 2).const_add 1).add_const (z^2)) hs.ne'
  have dz := (hasDerivAt_const z r).fun_div (((hasDerivAt_id' z).pow 2).const_add (1+r^2)) hs.ne'
  have hd := meridianD_slices (meridianScale_smooth.differentiable (by simp) (r,z))
  rw [hd.1,hd.2]
  change |r*deriv (fun t => t/(1+t^2+z^2)) r| ≤ r/S ∧ |r*deriv (fun t => r/(1+r^2+t^2)) z| ≤ r/S
  change HasDerivAt (fun t : ℝ => t/(1+t^2+z^2)) _ r at dr
  change HasDerivAt (fun t : ℝ => r/(1+r^2+t^2)) _ z at dz
  rw [dr.deriv,dz.deriv]
  have h₁ : r*((1*S-r*(2*r^1*1))/S^2) = r/S*(1-2*r^2/S) := by field_simp
  have h₂ : r*((0*S-r*(2*z^1*1))/S^2) = r/S*(-(2*r*z)/S) := by field_simp; ring
  change |r*((1*S-r*(2*r^1*1))/S^2)| ≤ _ ∧ |r*((0*S-r*(2*z^1*1))/S^2)| ≤ _
  rw [h₁,h₂,abs_mul,abs_mul,abs_of_nonneg hq]
  have a : |1-2*r^2/S| ≤ 1 := by
    apply abs_le.mpr; constructor <;> field_simp [hs] <;> dsimp [S] <;> nlinarith only [sq_nonneg r,sq_nonneg z]
  have b : |-(2*r*z)/S| ≤ 1 := by
    apply abs_le.mpr; constructor <;> field_simp [hs] <;> dsimp [S] <;> nlinarith only [sq_nonneg (r-z),sq_nonneg (r+z)]
  exact ⟨(mul_le_mul_of_nonneg_left a hq).trans_eq (mul_one _),(mul_le_mul_of_nonneg_left b hq).trans_eq (mul_one _)⟩

def meridianCutoff (n : ℕ) (p : ℝ × ℝ) : ℝ := Real.smoothTransition (((n:ℝ)+1)*meridianScale p-1)

theorem meridianCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (meridianCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul meridianScale_smooth).sub contDiff_const)

theorem meridianCutoff_support (n : ℕ) :
    HasCompactSupport (meridianCutoff n) ∧ tsupport (meridianCutoff n) ⊆ meridianHalf := by
  let k : ℝ := (n:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  have hclosed : IsClosed {p | 1 ≤ k*meridianScale p} :=
    isClosed_le continuous_const (continuous_const.mul meridianScale_smooth.continuous)
  have hsub : tsupport (meridianCutoff n) ⊆ {p | 1 ≤ k*meridianScale p} := by
    apply closure_minimal _ hclosed
    intro p hp
    change 1 ≤ k*meridianScale p
    apply le_of_not_gt
    intro h
    exact hp (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  have hbnd (p) (hp : p ∈ tsupport (meridianCutoff n)) :
      0 < p.1 ∧ p.1 ≤ k ∧ |p.2| ≤ k := by
    have h := hsub hp
    change 1 ≤ k*(p.1/(1+p.1^2+p.2^2)) at h
    rw [←mul_div_assoc] at h
    have hh := (le_div_iff₀ (by positivity : 0 < 1+p.1^2+p.2^2)).mp h
    have hpos : 0 < k*p.1 := by nlinarith only [hh,sq_nonneg p.1,sq_nonneg p.2]
    have hr := pos_of_mul_pos_right hpos hk.le
    have hrk : p.1 ≤ k := le_of_not_gt (fun h' => by nlinarith only [hh,mul_lt_mul_of_pos_right h' hr,sq_nonneg p.2])
    have hz : p.2^2 ≤ k^2 := by nlinarith only [hh,mul_le_mul_of_nonneg_left hrk hk.le,sq_nonneg p.1]
    exact ⟨hr,hrk,(sq_le_sq₀ (abs_nonneg _) hk.le).mp ((sq_abs _).le.trans hz)⟩
  refine ⟨?_,fun p hp => (hbnd p hp).1⟩
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (-k,-k)) (b := (k,k))) (isClosed_tsupport _)
  intro p hp
  obtain ⟨hr,h₁,h₂⟩ := hbnd p hp
  exact ⟨⟨(neg_nonpos.mpr hk.le).trans hr.le,(abs_le.mp h₂).1⟩,h₁,(abs_le.mp h₂).2⟩

def cutoffDirection (i : Fin 3) : ℝ × ℝ := ![(1,0),(0,1),(0,0)] i

def cutoffGradient (n : ℕ) (i : Fin 3) (p : ℝ × ℝ) := p.1*meridianD (cutoffDirection i) (meridianCutoff n) p

theorem cutoffGradient_continuous (n : ℕ) (i : Fin 3) : Continuous (cutoffGradient n i) :=
  continuous_fst.mul (((meridianCutoff_smooth n).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

/-- All cutoff-gradient errors are uniformly bounded by the angular component.
Both spatial derivatives satisfy the same estimate. -/
theorem cutoffGradient_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n i p, p ∈ meridianHalf → |cutoffGradient n i p| ≤ M := by
  let S := (Real.smoothTransition : ℝ → ℝ)
  have hsm : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hd : Continuous (deriv S) := (contDiff_infty_iff_deriv.mp hsm).2.continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨2*C,by positivity,?_⟩
  intro n i p hp
  let k : ℝ := (n:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  let b := meridianScale p
  have hr : 0 < p.1 := hp
  have hb : 0 < b := by dsimp [b,meridianScale]; positivity
  have hgrad : cutoffGradient n i p = deriv S (k*b-1) * (k*(p.1*meridianD (cutoffDirection i) meridianScale p)) := by
    have hf := ((meridianScale_smooth.differentiable (by simp) p).hasFDerivAt.const_smul k).sub_const 1
    have hh := ((hsm.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p hf).fderiv
    change fderiv ℝ (meridianCutoff n) p = _ at hh
    unfold cutoffGradient meridianD; rw [hh]
    change p.1*(deriv S (k*b-1)*(k*(fderiv ℝ meridianScale p (cutoffDirection i)))) = _
    ring
  have hdir : |p.1*meridianD (cutoffDirection i) meridianScale p| ≤ b := by
    fin_cases i
    · exact (meridianScale_slope p hr).1
    · exact (meridianScale_slope p hr).2
    · change |p.1*(fderiv ℝ meridianScale p) 0| ≤ b
      simpa using hb.le
  rw [hgrad,abs_mul,abs_mul,abs_of_pos hk]
  by_cases hlo : k*b-1 < 0
  · have hl : S =ᶠ[𝓝 (k*b-1)] fun _ => 0 := (gt_mem_nhds hlo).mono (fun _ h => Real.smoothTransition.zero_of_nonpos h.le)
    simp [hl.deriv_eq,hC₀]
  by_cases hhi : 1 < k*b-1
  · have hl : S =ᶠ[𝓝 (k*b-1)] fun _ => 1 := (lt_mem_nhds hhi).mono (fun _ h => Real.smoothTransition.one_of_one_le h.le)
    simp [hl.deriv_eq,hC₀]
  have hc := hC (k*b-1) ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
  rw [Real.norm_eq_abs] at hc
  have hkb : k*b ≤ 2 := by linarith [le_of_not_gt hhi]
  exact (mul_le_mul hc ((mul_le_mul_of_nonneg_left hdir hk.le).trans hkb) (by positivity) hC₀).trans_eq (mul_comm _ _)

theorem meridianCutoff_eventually_one (p : ℝ × ℝ) (hp : p ∈ meridianHalf) :
    ∀ᶠ n : ℕ in atTop, meridianCutoff n =ᶠ[𝓝 p] fun _ => 1 := by
  have hr : 0 < p.1 := hp
  have hb : 0 < meridianScale p := by unfold meridianScale; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2/meridianScale p)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : 2 < ((n:ℝ)+1)*meridianScale p := by
    have hn' : 2/meridianScale p < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
    linarith [(div_lt_iff₀ hb).mp hn']
  have he : ∀ᶠ y in 𝓝 p, 2 < ((n:ℝ)+1)*meridianScale y :=
    ((continuous_const.mul meridianScale_smooth.continuous).continuousAt (x := p)).eventually (lt_mem_nhds h)
  exact he.mono (fun _ h' => Real.smoothTransition.one_of_one_le (by linarith))
/-- Every smooth finite-energy profile on the open half-plane belongs to the
signed energy space. The weighted cutoff terms converge strongly in L². -/
theorem smooth_poloidal_energy_density {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f meridianHalf)
    {u : PoloidalJet} (hu : RepresentsPoloidalJet f u) : u ∈ signedPoloidalTests := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict meridianHalf
  obtain ⟨M,hM,hbound⟩ := cutoffGradient_bound
  have hχ (n) : ∀ᵐ x ∂μ, |meridianCutoff n x| ≤ 1 := ae_of_all _ (fun x => by
    exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _))
  have hq (n i) : ∀ᵐ x ∂μ, |cutoffGradient n i x| ≤ M :=
    (ae_restrict_mem isOpen_meridianHalf.measurableSet).mono (fun x hx => hbound n i x hx)
  let v := fun n (i : Fin 3) => multiplyL2 (meridianCutoff n) (u i)
    (meridianCutoff_smooth n).continuous.aestronglyMeasurable (hχ n) + multiplyL2 (cutoffGradient n i) (u 2)
    (cutoffGradient_continuous n i).aestronglyMeasurable (hq n i)
  have hreg (n) : v n ∈ (poloidalTestCore : Set PoloidalJet) := by
    let φ := fun x => meridianCutoff n x*f x
    have hs := (meridianCutoff_support n).2
    have hsφ : tsupport φ ⊆ tsupport (meridianCutoff n) :=
      tsupport_smul_subset_left (meridianCutoff n) f
    have hd : ContDiff ℝ 1 φ := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : x ∈ meridianHalf
      · exact (meridianCutoff_smooth n).contDiffAt.of_le (by norm_num) |>.mul
          (hf.contDiffAt (isOpen_meridianHalf.mem_nhds hx))
      · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs (hsφ h))))
    refine ⟨φ,hd,(meridianCutoff_support n).1.of_isClosed_subset (isClosed_tsupport _) hsφ,hsφ.trans hs,?_⟩
    intro i
    let a := multiplyL2 (meridianCutoff n) (u i) (meridianCutoff_smooth n).continuous.aestronglyMeasurable (hχ n)
    let b := multiplyL2 (cutoffGradient n i) (u 2) (cutoffGradient_continuous n i).aestronglyMeasurable (hq n i)
    filter_upwards [Lp.coeFn_add a b,multiplyL2_ae (meridianCutoff n) (u i) _ (hχ n),
      multiplyL2_ae (cutoffGradient n i) (u 2) _ (hq n i),hu i,hu 2,
      ae_restrict_mem isOpen_meridianHalf.measurableSet] with x hv ha hb hi h₂ hx
    change (a+b) x = _
    change a x = _ at ha
    change b x = _ at hb
    rw [hv,Pi.add_apply,ha,hb,hi,h₂]
    have hr : 0 < x.1 := hx
    have hroot : x.1 / Real.sqrt x.1 = Real.sqrt x.1 :=
      (div_eq_iff (Real.sqrt_ne_zero'.mpr hr)).2 (by rw [←sq,Real.sq_sqrt hr.le])
    have prod (e : ℝ × ℝ) : meridianD e φ x = meridianCutoff n x*meridianD e f x+f x*meridianD e (meridianCutoff n) x := by
      have h := ((meridianCutoff_smooth n).differentiable (by simp) x).hasFDerivAt.fun_mul
        ((hf.contDiffAt (isOpen_meridianHalf.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
      change fderiv ℝ (fun y => meridianCutoff n y*f y) x e = _
      rw [h.fderiv]; rfl
    have calcDir (e : ℝ × ℝ) : meridianCutoff n x*(Real.sqrt x.1*meridianD e f x) +
        (x.1*meridianD e (meridianCutoff n) x)*(f x/Real.sqrt x.1) = Real.sqrt x.1*meridianD e φ x := by
      rw [prod]
      calc
        _ = meridianCutoff n x*(Real.sqrt x.1*meridianD e f x) +
            (x.1/Real.sqrt x.1)*meridianD e (meridianCutoff n) x*f x := by ring
        _ = _ := by rw [hroot]; ring
    fin_cases i
    · exact calcDir (1,0)
    · exact calcDir (0,1)
    · change meridianCutoff n x*(f x/Real.sqrt x.1)+(x.1*(fderiv ℝ (meridianCutoff n) x) 0)*(f x/Real.sqrt x.1) = (meridianCutoff n x*f x)/Real.sqrt x.1
      rw [map_zero,mul_zero,zero_mul,add_zero]; ring
  have hlim : Tendsto v atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h1 : ∀ᵐ x ∂μ, |(1:ℝ)| ≤ 1 := by simp
    have h0 : ∀ᵐ x ∂μ, |(0:ℝ)| ≤ M := ae_of_all _ (fun _ => by simpa using hM)
    have hlimχ : ∀ᵐ x ∂μ, Tendsto (fun n => meridianCutoff n x) atTop (𝓝 1) :=
      (ae_restrict_mem isOpen_meridianHalf.measurableSet).mono (fun x hx =>
        tendsto_const_nhds.congr' ((meridianCutoff_eventually_one x hx).mono (fun _ h => h.self_of_nhds.symm)))
    have hlimq : ∀ᵐ x ∂μ, Tendsto (fun n => cutoffGradient n i x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [meridianCutoff_eventually_one x hx] with n h
      simp [cutoffGradient,meridianD,h.fderiv_eq]
    have hχ' := multiplyL2_tendsto zero_le_one (fun n => (meridianCutoff_smooth n).continuous.aestronglyMeasurable)
      hχ aestronglyMeasurable_const h1 hlimχ (tendsto_const_nhds (x := u i))
    have hq' := multiplyL2_tendsto hM (fun n => (cutoffGradient_continuous n i).aestronglyMeasurable)
      (fun n => hq n i) aestronglyMeasurable_const h0 hlimq (tendsto_const_nhds (x := u 2))
    have hone : multiplyL2 (fun _ => 1) (u i) aestronglyMeasurable_const h1 = u i := by
      apply Lp.ext; exact (multiplyL2_ae (fun _ => 1) (u i) _ h1).mono (fun _ h => by simpa using h)
    have hzero : multiplyL2 (fun _ => 0) (u 2) aestronglyMeasurable_const h0 = 0 := by
      apply Lp.ext
      filter_upwards [multiplyL2_ae (fun _ => 0) (u 2) _ h0,Lp.coeFn_zero ℝ 2 μ] with x h h'
      rw [h,h']; simp
    simpa only [hone,hzero,add_zero] using hχ'.add hq'
  exact mem_closure_iff_seq_limit.mpr ⟨v,hreg,hlim⟩

/-- The global transmission barrier can be subtracted with any real coefficient
before taking a positive part, for every potential in the signed energy space. -/
theorem transmission_barrier_positive_part {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ∃ H : PoloidalJet, RepresentsPoloidalJet (fun p => transmissionBarrier k c p.1 p.2) H ∧
      ∀ u ∈ signedPoloidalTests, ∀ a : ℝ, positivePoloidalJet (u-a • H) ∈ positivePoloidalTests ∧
        poloidalJetPair (u-a • H) (positivePoloidalJet (u-a • H)) =
          poloidalJetPair (positivePoloidalJet (u-a • H)) (positivePoloidalJet (u-a • H)) := by
  obtain ⟨H,hrep⟩ := exists_poloidal_jet (transmissionBarrier_smooth hk hc) (transmissionBarrier_finite_energy hk hc)
  have hs := smooth_poloidal_energy_density ((transmissionBarrier_smooth hk hc).of_le (by norm_num)) hrep
  exact ⟨H,hrep,fun _ hu a => poloidal_difference_positive_test hu (poloidalEnergySpace.smul_mem a hs)⟩

end Cowling.Weak
