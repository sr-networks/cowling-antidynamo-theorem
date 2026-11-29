module

public import Cowling.ClassicalVacuumGreen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- Vacuum extensions add and their weak gradients add on every component. -/
theorem VacuumEnergyExtension.add {D f g u v J K} (h : VacuumEnergyExtension D f u J)
    (k : VacuumEnergyExtension D g v K) : VacuumEnergyExtension D (f+g) (u+v) (J+K) := by
  obtain ⟨φ,hφ,hj⟩ := h.approximation
  obtain ⟨ψ,hψ,hk⟩ := k.approximation
  refine ⟨⟨fun n => φ n+ψ n,?_,?_⟩,fun p => ?_⟩
  · simpa only [map_add,sub_add_sub_comm] using hφ.add hψ
  · simpa only [map_add,sub_add_sub_comm] using hj.add hk
  · rw [inner_add_left,h.harmonic,k.harmonic,add_zero]

/-- Multiplication by a scalar commutes with the variational extension. -/
theorem VacuumEnergyExtension.smul {D f u J} (h : VacuumEnergyExtension D f u J) (t : ℝ) :
    VacuumEnergyExtension D (t • f) (t • u) (t • J) := by
  obtain ⟨φ,hφ,hj⟩ := h.approximation
  refine ⟨⟨fun n => t • φ n,?_,?_⟩,fun p => ?_⟩
  · simpa only [map_smul,smul_sub] using hφ.const_smul t
  · simpa only [map_smul,smul_sub] using hj.const_smul t
  · rw [inner_smul_left,h.harmonic,mul_zero]

/-- Among all compact lifts with the same boundary data in a neighborhood of
the conductor, the harmonic extension minimizes the gradient energy. -/
theorem VacuumEnergyExtension.minimizes {D f u J} (h : VacuumEnergyExtension D f u J) {g : VacuumEnergyTest ⊤}
    (hs : tsupport (g-f : VacuumEnergyTest ⊤) ⊆ D) : ‖J‖ ≤ ‖vacuumTestGradient g‖ := by
  have hk := (h.change_lift hs).variations
  have he := norm_add_sq_real J (vacuumTestGradient g-J)
  rw [add_sub_cancel,hk.2 _ hk.1] at he
  nlinarith only [he,sq_nonneg ‖vacuumTestGradient g-J‖,norm_nonneg J,norm_nonneg (vacuumTestGradient g)]

/-- A continuously differentiable scalar contraction fixes zero and saturates
at one above any prescribed threshold greater than one. -/
theorem vacuum_unit_saturation {a : ℝ} (ha : 0 < a) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ 1 τ ∧ τ 0 = 0 ∧ (∀ s, 1+a ≤ s → τ s = 1) ∧ ∀ s, |deriv τ s| ≤ 1 := by
  let g (s : ℝ) := 1-Real.smoothTransition ((s-1)/a)
  have hg : Continuous g := continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const a))
  have hnon (s) : 0 ≤ g s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hle (s) : g s ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have gone (s) (hs : s ≤ 1) : g s = 1 := by
    simp [g,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) ha.le)]
  have gzero (s) (hs : 1+a ≤ s) : g s = 0 := by
    have ht : 1 ≤ (s-1)/a := (le_div_iff₀ ha).mpr (by linarith)
    simp only [g,Real.smoothTransition.one_of_one_le ht,sub_self]
  let H (s : ℝ) := ∫ y in (0:ℝ)..s, g y
  have hH (s) : HasDerivAt H (g s) s := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hC : ContDiff ℝ 1 H := contDiff_one_iff_deriv.mpr ⟨fun s => (hH s).differentiableAt,
    (show deriv H = g from funext (fun s => (hH s).deriv)).symm ▸ hg⟩
  let b := H (1+a)
  have hb : 1 ≤ b := by
    have h₁ : H 1 = 1 := by
      change (∫ y in (0:ℝ)..1, g y) = 1
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun x hx => gone x (show x ∈ Icc (0:ℝ) 1 by simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hx).2)]
      norm_num
    have he := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 1) (hg.intervalIntegrable (μ := volume) 1 (1+a))
    have hp := intervalIntegral.integral_nonneg (μ := volume) (show (1:ℝ) ≤ 1+a by linarith) (fun x _ => hnon x)
    change H 1+_ = b at he
    linarith
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  let τ := fun s => H s/b
  refine ⟨τ,hC.div_const b,by simp [τ,H],fun s hs => ?_,fun s => ?_⟩
  · have he := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 (1+a)) (hg.intervalIntegrable (μ := volume) (1+a) s)
    have hzero : (∫ y in (1+a)..s, g y) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => gzero x (uIcc_of_le hs ▸ hx).1)]
      simp
    rw [hzero,add_zero] at he
    change H s/b = 1
    rw [show H s = b from he.symm,div_self hb₀.ne']
  · have hd : deriv τ s = g s/b := ((hH s).div_const b).deriv
    rw [hd,abs_of_nonneg (div_nonneg (hnon s) hb₀.le),div_le_one hb₀]
    exact (hle s).trans hb

/-- Composing a lift with a scalar contraction fixing zero preserves compact
support and decreases its whole-space gradient norm. -/
theorem vacuum_contract_gradient (f : VacuumEnergyTest ⊤) {τ : ℝ → ℝ} (hc : ContDiff ℝ 1 τ)
    (h0 : τ 0 = 0) (hd : ∀ s, |deriv τ s| ≤ 1) :
    ∃ g : VacuumEnergyTest ⊤, (g : E 5 → ℝ) = τ ∘ f ∧ ‖vacuumTestGradient g‖ ≤ ‖vacuumTestGradient f‖ := by
  let g : VacuumEnergyTest ⊤ := ⟨τ ∘ f,hc.comp f.contDiff,f.hasCompactSupport.comp_left h0,subset_univ _⟩
  refine ⟨g,rfl,?_⟩
  change ‖(vacuum_test_gradient_memLp g).toLp _‖ ≤ ‖(vacuum_test_gradient_memLp f).toLp _‖
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply ENNReal.toReal_mono (vacuum_test_gradient_memLp f).eLpNorm_ne_top
  apply eLpNorm_mono_ae (vacuum_test_gradient_memLp g).aestronglyMeasurable
  filter_upwards with x
  have hn (v : VacuumEnergyTest ⊤) : ‖gradient v x‖ = ‖fderiv ℝ (v : E 5 → ℝ) x‖ := by
    rw [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map]
  rw [hn,hn]
  change ‖fderiv ℝ (τ ∘ f) x‖ ≤ _
  rw [fderiv_comp x (hc.differentiable (by decide) _) (f.contDiff.differentiable (by simp) _)]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
    (by rw [←norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]; exact hd _))

/-- If a boundary lift exceeds one by a fixed positive margin, its extension
has energy at least that of the extension of the unit datum. The comparison
uses compact variations before passing to the Sobolev limit. -/
theorem vacuum_unit_energy_comparison {D one f u v J K} (h : VacuumEnergyExtension D one u J)
    (k : VacuumEnergyExtension D f v K) (h1 : ∀ x ∉ D, (one : E 5 → ℝ) =ᶠ[𝓝 x] fun _ => 1)
    {a : ℝ} (ha : 0 < a) (hf : ∀ x ∉ D, 1+a < f x) : ‖J‖ ≤ ‖K‖ := by
  obtain ⟨τ,hτ,h0,hcap,hd⟩ := vacuum_unit_saturation ha
  obtain ⟨φ,_,hg⟩ := k.approximation
  let F (i : ℕ) : VacuumEnergyTest ⊤ := ⟨φ i,(φ i).contDiff,(φ i).hasCompactSupport,subset_univ _⟩
  have he (i : ℕ) : vacuumTestGradient (F i) = vacuumTestGradient (φ i) := rfl
  have bound (i : ℕ) : ‖J‖ ≤ ‖vacuumTestGradient (f-F i)‖ := by
    obtain ⟨g,heq,hg⟩ := vacuum_contract_gradient (f-F i) hτ h0 hd
    apply le_trans (h.minimizes (g := g) ?_) hg
    intro x hx
    by_contra hxd
    have hp : x ∉ tsupport (φ i : E 5 → ℝ) := fun ha => hxd ((φ i).tsupport_subset ha)
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have hnear := f.continuous.continuousAt.eventually (Ioi_mem_nhds (hf x hxd))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp,h1 x hxd,hnear] with y hφ hOne hfy
    change g y-one y = 0
    rw [show g y = τ (f y-(φ i) y) from congrFun heq y,show (φ i) y = 0 from hφ,sub_zero,
      hcap _ (le_of_lt hfy),hOne,sub_self]
  have hlim : Tendsto (fun i => vacuumTestGradient (f-F i)) atTop (𝓝 K) := by
    simp only [map_sub,he]
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := vacuumTestGradient f)).sub hg
  exact ge_of_tendsto hlim.norm (Eventually.of_forall bound)

/-- For nonnegative data on the closed conductor, the harmonic gradient has
nonnegative Dirichlet pairing with the unit extension. The proof takes a
one-sided first variation of the capacitary minimum. -/
theorem vacuum_capacity_pair_nonneg {D one f u v J K} (h : VacuumEnergyExtension D one u J)
    (k : VacuumEnergyExtension D f v K) (h1 : ∀ x ∉ D, (one : E 5 → ℝ) =ᶠ[𝓝 x] fun _ => 1)
    (hf : ∀ x ∉ D, 0 ≤ f x) : 0 ≤ inner ℝ J K := by
  have variation (t : ℝ) (ht : 0 < t) : 0 ≤ 2*inner ℝ J (K+t • J)+t*‖K+t • J‖^2 := by
    have he := h.add ((k.add (h.smul t)).smul t)
    have ha : 0 < t^2/2 := by positivity
    have upper : ‖J‖ ≤ ‖J+t • (K+t • J)‖ := vacuum_unit_energy_comparison h he h1 ha (fun x hx => by
      change 1+t^2/2 < one x+t*(f x+t*one x)
      rw [(h1 x hx).eq_of_nhds]
      nlinarith only [mul_nonneg ht.le (hf x hx),sq_pos_of_pos ht])
    have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr upper
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at hs
    apply (mul_nonneg_iff_of_pos_left ht).mp
    nlinarith only [hs]
  have hcont : Continuous (fun t : ℝ => 2*inner ℝ J (K+t • J)+t*‖K+t • J‖^2) := by fun_prop
  have hlim := (hcont.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hp := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht using variation t ht)
  simp only [zero_smul,add_zero,zero_mul] at hp
  linarith only [hp]

/-- The total variational flux of a nonnegative datum is nonpositive. The
unit lift is constant near the conductor, so only the vacuum contributes
to the pairing, including every enclosed cavity. -/
theorem vacuum_total_flux_nonpos {D one f u v J K} (h : VacuumEnergyExtension D one u J)
    (k : VacuumEnergyExtension D f v K) (h1 : ∀ x ∉ D, (one : E 5 → ℝ) =ᶠ[𝓝 x] fun _ => 1)
    (hf : ∀ x ∉ D, 0 ≤ f x) : vacuumEnergyFluxPair D K one ≤ 0 := by
  have hz (x : E 5) (hx : x ∉ D) : gradient one x = 0 := by
    apply (InnerProductSpace.toDual ℝ (E 5)).injective
    rw [cartesian_gradient_dual,(h1 x hx).fderiv_eq,fderiv_const_apply,map_zero]
  have hJ : ∀ᵐ x ∂volume, x ∉ D → J x = 0 :=
    ((ae_restrict_iff' D.isOpen.measurableSet.compl).mp h.matches_lift.2).mono
      (fun x he hx => (he hx).trans (hz x hx))
  rw [vacuum_energy_green k h,setIntegral_eq_integral_of_ae_compl_eq_zero,←L2.inner_def,real_inner_comm]
  · exact neg_nonpos.mpr (vacuum_capacity_pair_nonneg h k h1 hf)
  · filter_upwards [hJ] with x he hx
    rw [he hx,inner_zero_right]

/-- Every globally continuously differentiable datum that is nonnegative on
the closure of a bounded conductor admits a finite-energy harmonic extension
whose total flux into the vacuum is nonpositive. -/
theorem bounded_vacuum_total_flux {G : Set (E 5)} (hb : Bornology.IsBounded G) {b : E 5 → ℝ}
    (hreg : ContDiff ℝ 1 b) (hbpos : ∀ x ∈ closure G, 0 ≤ b x) :
    let D : TopologicalSpace.Opens (E 5) := ⟨(closure G)ᶜ,isClosed_closure.isOpen_compl⟩
    ∃ (one f : VacuumEnergyTest ⊤) (U : Set (E 5)) (u v : VacuumPotential) (J K : VacuumGradient),
      IsOpen U ∧ closure G ⊆ U ∧ EqOn one (fun _ => 1) U ∧ EqOn f b U ∧
      VacuumEnergyExtension D one u J ∧ VacuumEnergyExtension D f v K ∧ vacuumEnergyFluxPair D K one ≤ 0 := by
  intro D
  obtain ⟨one,U,hU,hu,h1⟩ := vacuum_compact_datum hb (contDiff_const (c := (1:ℝ)))
  obtain ⟨f,V,hV,hv,hf⟩ := vacuum_compact_datum hb hreg
  obtain ⟨u,J,hJ⟩ := vacuum_energy_extension_exists D one
  obtain ⟨v,K,hK⟩ := vacuum_energy_extension_exists D f
  refine ⟨one,f,U ∩ V,u,v,J,K,hU.inter hV,subset_inter hu hv,h1.mono inter_subset_left,hf.mono inter_subset_right,hJ,hK,?_⟩
  have hout {x : E 5} (hx : x ∉ D) : x ∈ closure G := not_not.mp hx
  exact vacuum_total_flux_nonpos hJ hK (fun x hx => h1.eventuallyEq_of_mem (hU.mem_nhds (hu (hout hx))))
    (fun x hx => (hf (hv (hout hx))).symm ▸ hbpos x (hout hx))

/-- In an enclosed vacuum the unit datum admits a lift constant on the
entire cavity. Its harmonic extension has zero gradient in that cavity,
and the total variational flux of each harmonic datum is exactly zero. -/
theorem bounded_cavity_total_flux_zero (D : TopologicalSpace.Opens (E 5)) (hb : Bornology.IsBounded (D : Set (E 5))) :
    ∃ (one : VacuumEnergyTest ⊤) (U : Set (E 5)), IsOpen U ∧ closure (D : Set (E 5)) ⊆ U ∧
      EqOn one (fun _ => 1) U ∧ VacuumEnergyExtension D one (vacuumTestValue one) (vacuumTestGradient one) ∧
      ((vacuumTestGradient one : E 5 → E 5) =ᵐ[volume.restrict (D : Set (E 5))] 0) ∧
      ∀ {f u J}, VacuumEnergyExtension D f u J → vacuumEnergyFluxPair D J one = 0 := by
  obtain ⟨one,U,hU,hinc,h1⟩ := vacuum_compact_datum hb (contDiff_const (c := (1:ℝ)))
  have hzero (x : E 5) (hx : x ∈ D) : gradient one x = 0 := by
    have he := h1.eventuallyEq_of_mem (hU.mem_nhds (hinc (subset_closure hx)))
    apply (InnerProductSpace.toDual ℝ (E 5)).injective
    rw [cartesian_gradient_dual,he.fderiv_eq,fderiv_const_apply,map_zero]
  have hz : (vacuumTestGradient one : E 5 → E 5) =ᵐ[volume.restrict (D : Set (E 5))] 0 := by
    filter_upwards [ae_restrict_of_ae (s := (D : Set (E 5))) (vacuum_test_gradient_ae one),ae_restrict_mem D.isOpen.measurableSet] with x he hx
    exact he.trans (hzero x hx)
  refine ⟨one,U,hU,hinc,h1,⟨⟨fun _ => 0,by simp,by simp⟩,?_⟩,hz,?_⟩
  · intro φ
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [vacuum_test_gradient_ae one,vacuum_test_gradient_ae φ] with x ha he
    change inner ℝ (vacuumTestGradient one x) (vacuumTestGradient φ x) = 0
    rw [ha,he]
    by_cases hx : x ∈ D
    · rw [hzero x hx,inner_zero_left]
    · have hout : x ∉ tsupport (φ : E 5 → ℝ) := fun h => hx (φ.tsupport_subset h)
      have hg : gradient φ x = 0 := by
        apply (InnerProductSpace.toDual ℝ (E 5)).injective
        rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ hout,map_zero]
      rw [hg,inner_zero_right]
  · intro f u J _
    unfold vacuumEnergyFluxPair
    rw [integral_eq_zero_of_ae,neg_zero]
    filter_upwards [hz] with x hx
    rw [hx]
    exact inner_zero_right _

end Cowling
