module

public import Cowling.ClassicalVacuumAmplitude
public import Cowling.ClassicalVacuumFluxSign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling
open Weak

theorem vacuum_test_gradient_zero_off {D : TopologicalSpace.Opens (E 5)} (φ : VacuumEnergyTest D)
    {x : E 5} (hx : x ∉ D) : gradient φ x = 0 := by
  apply (InnerProductSpace.toDual ℝ (E 5)).injective
  rw [cartesian_gradient_dual,fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)),map_zero]

/-- Testing the classical harmonic equation with a scalar truncation bounds
the test's entire Dirichlet energy by the energy of the original lift. -/
theorem VacuumHarmonicExtension.truncated_energy {D : TopologicalSpace.Opens (E 5)} {f : VacuumEnergyTest ⊤}
    {H : E 5 → ℝ} (h : VacuumHarmonicExtension (D : Set (E 5)) f H)
    (φ : VacuumEnergyTest D) {c : ℝ → ℝ} (hc : ∀ s, 0 ≤ c s ∧ c s ≤ 1)
    (hφ : ∀ x ∈ D, gradient φ x = c (f x-H x) • (gradient f x-gradient H x)) :
    ‖vacuumTestGradient φ‖ ≤ ‖vacuumTestGradient f‖ := by
  let X := vacuumTestGradient φ
  let Y := vacuumTestGradient f
  obtain ⟨hi,hzero⟩ := h.interior_pair φ
  have hle : inner ℝ X X ≤ inner ℝ Y X := calc
    _ = ∫ x, inner ℝ (X x) (X x)+inner ℝ (gradient H x) (gradient φ x) := by
      rw [integral_add (L2.integrable_inner (𝕜 := ℝ) X X) hi,hzero,add_zero,L2.inner_def]
    _ ≤ _ := by
      rw [L2.inner_def]
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) X X).add hi) (L2.integrable_inner (𝕜 := ℝ) Y X)
      filter_upwards [vacuum_test_gradient_ae φ,vacuum_test_gradient_ae f] with x hX hY
      change X x = _ at hX
      change Y x = _ at hY
      change inner ℝ (X x) (X x)+inner ℝ (gradient H x) (gradient φ x) ≤ inner ℝ (Y x) (X x)
      rw [hX,hY]
      by_cases hx : x ∈ D
      · have h₁ : inner ℝ (gradient φ x) (gradient φ x) ≤ inner ℝ (gradient f x-gradient H x) (gradient φ x) := by
          rw [hφ x hx,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
          exact mul_le_of_le_one_left (mul_nonneg (hc _).1 (sq_nonneg _)) (hc _).2
        rw [inner_sub_left] at h₁
        linarith
      · rw [vacuum_test_gradient_zero_off φ hx,inner_zero_right,inner_zero_right,inner_zero_right,add_zero]
  rw [real_inner_self_eq_norm_sq] at hle
  have hb := hle.trans (real_inner_le_norm Y X)
  by_contra! hn
  nlinarith only [hb,mul_pos (sub_pos.mpr hn) ((norm_nonneg Y).trans_lt hn)]

/-- Classical Dirichlet data yield an energy-class correction, including at
infinity. Truncation tests have uniformly bounded gradients and converge in
the whole-space energy norm to the vacuum gradient of the datum correction. -/
theorem VacuumHarmonicExtension.gradient_variation {D : TopologicalSpace.Opens (E 5)} {f : VacuumEnergyTest ⊤}
    {H : E 5 → ℝ} (h : VacuumHarmonicExtension (D : Set (E 5)) f H) :
    ∃ W ∈ vacuumVariationSpace D, W =ᵐ[volume] (D : Set (E 5)).indicator (fun x => gradient f x-gradient H x) := by
  let a (k : ℕ) : ℝ := 1/(k+1)
  have ha (k) : 0 < a k := by dsimp [a]; positivity
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ c hc hone hφ using fun k => h.truncated_test (ha k)
  let g (k : ℕ) : E 5 → E 5 := gradient (φ k)
  let w := (D : Set (E 5)).indicator (fun x => gradient f x-gradient H x)
  have hm k := vacuum_test_gradient_memLp (φ k)
  have hbound (k : ℕ) (x : E 5) : ‖g k x‖ ≤ ‖w x‖ := by
    by_cases hx : x ∈ D
    · change ‖gradient (φ k) x‖ ≤ ‖(D : Set (E 5)).indicator _ x‖
      rw [hφ k x hx,indicator_of_mem hx,norm_smul,Real.norm_of_nonneg (hc k _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc k _).2
    · simp only [g,vacuum_test_gradient_zero_off (φ k) hx,w,indicator_of_notMem hx,le_refl]
  have hlim : ∀ᵐ x ∂volume, ∀ᶠ k in atTop, g k x = w x := by
    have hz := open_gradient_zero_on_level D.isOpen (w := fun x => f x-H x)
      (fun x hx => f.contDiff.contDiffAt.sub ((h.regular x hx).of_le (by decide)))
    filter_upwards [hz] with x hx0
    by_cases hx : x ∈ D
    · have hw : w x = gradient f x-gradient H x := indicator_of_mem hx _
      by_cases he : f x-H x = 0
      · have hz' := hx0 hx he
        have hg : gradient f x-gradient H x = 0 := (InnerProductSpace.toDual ℝ (E 5)).injective (by
          rw [map_sub,cartesian_gradient_dual,cartesian_gradient_dual,←fderiv_fun_sub
            (f.contDiff.differentiable (by decide) x) ((h.regular x hx).differentiableAt (by decide)),←cartesian_gradient_dual,hz'])
        exact Eventually.of_forall (fun k => by simp only [g,hφ k x hx,hw,hg,smul_zero])
      · have hsmall : Tendsto (fun k => 2*a k) atTop (𝓝 0) := by simpa only [mul_zero] using ha₀.const_mul 2
        filter_upwards [hsmall.eventually (Iio_mem_nhds (abs_pos.mpr he))] with k hk
        simp only [g,hφ k x hx,hw,hone k _ (le_of_lt hk),one_smul]
    · exact Eventually.of_forall (fun k => by simp only [g,vacuum_test_gradient_zero_off (φ k) hx,w,indicator_of_notMem hx])
  have hpt : ∀ᵐ x ∂volume, Tendsto (fun k => g k x) atTop (𝓝 (w x)) :=
    hlim.mono (fun _ he => tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm)))
  have hmeas : AEStronglyMeasurable w volume := aestronglyMeasurable_of_tendsto_ae _ (fun k => (hm k).aestronglyMeasurable) hpt
  have hb (k : ℕ) : eLpNorm (g k) 2 volume ≤ eLpNorm (gradient f) 2 volume := by
    rw [←Lp.enorm_toLp (hm k),←Lp.enorm_toLp (vacuum_test_gradient_memLp f),enorm_le_iff_norm_le]
    exact h.truncated_energy (φ k) (hc k) (hφ k)
  have hw : MemLp w 2 volume := (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb)
    (fun k => (hm k).aestronglyMeasurable) hmeas hpt).trans_lt (vacuum_test_gradient_memLp f).eLpNorm_lt_top
  let W := hw.toLp w
  let X k := vacuumTestGradient (φ k)
  have heq k : ‖X k-W‖^2 = ∫ x, ‖g k x-w x‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (X k) W,vacuum_test_gradient_ae (φ k),hw.coeFn_toLp] with x hs hg hx
    change X k x = g k x at hg
    change W x = w x at hx
    rw [hs,Pi.sub_apply,hg,hx,real_inner_self_eq_norm_sq]
  have hI := (memLp_two_iff_integrable_sq_norm hmeas).mp hw
  have he : Tendsto (fun k => ∫ x, ‖g k x-w x‖^2) atTop (𝓝 0) := by
    rw [←integral_zero (μ := (volume : Measure (E 5))) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (F := fun k x => ‖g k x-w x‖^2) (f := fun _ => 0) (fun x => 4*‖w x‖^2)
      (fun k => (((hm k).aestronglyMeasurable.sub hmeas).norm.pow 2)) (hI.const_mul 4)
    · intro k
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hn := (norm_sub_le (g k x) (w x)).trans (add_le_add (hbound k x) (le_refl ‖w x‖))
      nlinarith only [sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hn]
    · exact hlim.mono (fun x hx => tendsto_const_nhds.congr' (hx.mono (fun k he => by change 0 = ‖g k x-w x‖^2; simp [he])))
  have ht : Tendsto X atTop (𝓝 W) := tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using (he.congr (fun k => (heq k).symm)).sqrt)
  exact ⟨W,mem_closure_of_tendsto ht (Eventually.of_forall (fun k => Set.mem_range_self (φ k))),hw.coeFn_toLp⟩

/-- Every classical harmonic Dirichlet solution decaying at infinity has the
very same vacuum gradient as the unique Sobolev energy extension. No energy
bound or boundary derivative of the classical solution is assumed. -/
theorem VacuumEnergyExtension.classical_gradient {D : TopologicalSpace.Opens (E 5)} {f : VacuumEnergyTest ⊤}
    {u J} (v : VacuumEnergyExtension D f u J) {H : E 5 → ℝ} (h : VacuumHarmonicExtension (D : Set (E 5)) f H) :
    J =ᵐ[volume.restrict (D : Set (E 5))] gradient H := by
  obtain ⟨W,hW,hw⟩ := h.gradient_variation
  let K := vacuumTestGradient f-W
  have hK : ∀ᵐ x ∂volume, x ∈ D → K x = gradient H x := by
    filter_upwards [Lp.coeFn_sub (vacuumTestGradient f) W,vacuum_test_gradient_ae f,hw] with x hs hf hx hd
    change (vacuumTestGradient f-W) x = _
    rw [hs,Pi.sub_apply,hf,hx,indicator_of_mem hd,sub_sub_cancel]
  have horth (φ : VacuumEnergyTest D) : inner ℝ K (vacuumTestGradient φ) = 0 := by
    rw [L2.inner_def,←(h.interior_pair φ).2]
    apply integral_congr_ae
    filter_upwards [hK,vacuum_test_gradient_ae φ] with x hx hφ
    rw [hφ]
    by_cases hd : x ∈ D
    · rw [hx hd]
    · rw [vacuum_test_gradient_zero_off φ hd,inner_zero_right,inner_zero_right]
  have hcl : IsClosed {z : VacuumGradient | inner ℝ K z = 0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hall : ∀ z ∈ vacuumVariationSpace D, inner ℝ K z = 0 := fun _ hz =>
    closure_minimal (by rintro _ ⟨φ,rfl⟩; exact horth φ) hcl hz
  have hd : J-K ∈ vacuumVariationSpace D := by
    convert (vacuumVariationSpace D).sub_mem hW v.variations.1 using 1
    dsimp only [K]
    abel
  have hz : inner ℝ (J-K) (J-K) = 0 := by rw [inner_sub_left,v.variations.2 _ hd,hall _ hd,sub_self]
  rw [sub_eq_zero.mp (inner_self_eq_zero.mp hz)]
  exact (ae_restrict_iff' D.isOpen.measurableSet).mpr hK

/-- On every wall of a bounded smooth conductor, the variational flux
equals the integral of the actual classical normal derivative into the
vacuum whenever that solution has local one-sided second derivatives. -/
theorem ConductorWallArea.variational_surface {G : Set (E 5)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) {f : VacuumEnergyTest ⊤} {H q : E 5 → ℝ} {u J}
    (v : VacuumEnergyExtension ⟨(closure G)ᶜ,isClosed_closure.isOpen_compl⟩ f u J)
    (h : VacuumHarmonicExtension (closure G)ᶜ f H)
    (hs : ∀ x ∈ frontier G, SmoothSideAt 2 H (closure (closure G)ᶜ) x)
    (hq : ∀ x : ↥(frontier G), HasVacuumNormalTrace H x (smoothWallNormal hw x) (q x))
    (g : VacuumEnergyTest ⊤) :
    vacuumEnergyFluxPair ⟨(closure G)ᶜ,isClosed_closure.isOpen_compl⟩ J g = ∫ x, g x*q x ∂(A.measure : Measure (E 5)) := by
  rw [←A.harmonic_surface ho h hs hq g.contDiff g.hasCompactSupport]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [v.classical_gradient h,ae_restrict_of_ae (s := (closure G)ᶜ) (vacuum_test_gradient_ae g)] with x hJ hg
  rw [hJ,hg]

end Cowling
