module

public import Cowling.ClassicalVacuumGreen
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical ENNReal
namespace Cowling

/-- Every open conductor is the increasing union of compact sets lying
strictly inside it, including when there are several boundary components. -/
theorem conductor_inner_exhaustion {G : Set (E 5)} (ho : IsOpen G) :
    ∃ K : ℕ → Set (E 5), Monotone K ∧ (∀ n, IsCompact (K n) ∧ K n ⊆ G) ∧ ∀ x ∈ G, ∃ n, x ∈ K n := by
  let : LocallyCompactSpace G := ho.locallyCompactSpace
  let C := CompactExhaustion.choice G
  refine ⟨fun n => Subtype.val '' C n,fun _ _ h => image_mono (C.subset h),
    fun n => ⟨(C.isCompact n).image continuous_subtype_val,fun _ ⟨y,_,e⟩ => e ▸ y.property⟩,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := C.exists_mem ⟨x,hx⟩
  exact ⟨n,⟨⟨x,hx⟩,hn,rfl⟩⟩

theorem vacuum_variations_monotone {D T : TopologicalSpace.Opens (E 5)} (h : D ≤ T) :
    vacuumVariationSpace D ≤ vacuumVariationSpace T := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨f,rfl⟩
  let g : VacuumEnergyTest T := ⟨f,f.contDiff,f.hasCompactSupport,f.tsupport_subset.trans h⟩
  exact ⟨g,Lp.ext ((vacuum_test_gradient_ae g).trans (vacuum_test_gradient_ae f).symm)⟩

/-- The whole-space Sobolev recovery map recovers the scalar member of
every variational Dirichlet extension from its gradient. -/
theorem vacuum_recovery_for_extensions :
    ∃ P : VacuumGradient →L[ℝ] VacuumPotential, ∀ {D f u J}, VacuumEnergyExtension D f u J → P J = u := by
  obtain ⟨P,hP⟩ := vacuum_potential_recovery_exists ⊤
  have test {D : TopologicalSpace.Opens (E 5)} (φ : VacuumEnergyTest D) : P (vacuumTestGradient φ) = vacuumTestValue φ := by
    let g : VacuumEnergyTest ⊤ := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
    have hg : vacuumTestGradient φ = vacuumTestGradient g := Lp.ext ((vacuum_test_gradient_ae φ).trans (vacuum_test_gradient_ae g).symm)
    rw [hg,hP]
    exact Lp.ext ((vacuum_test_value_ae g).trans (vacuum_test_value_ae φ).symm)
  refine ⟨P,?_⟩
  intro D f u J h
  obtain ⟨φ,hφ,hJ⟩ := h.approximation
  have eq := tendsto_nhds_unique (((P.continuous.tendsto _).comp hJ).congr (fun n => test (φ n))) hφ
  rwa [map_sub,hP,sub_right_inj] at eq

/-- For decreasing open vacuum domains, the gradients of the Dirichlet
replacements of one datum converge strongly. Orthogonality identifies
the squared difference with the increase in Dirichlet energy. -/
theorem vacuum_nested_extensions_converge {D : ℕ → TopologicalSpace.Opens (E 5)} (anti : Antitone D)
    {f : VacuumEnergyTest ⊤} {u : ℕ → VacuumPotential} {J : ℕ → VacuumGradient}
    (h : ∀ n, VacuumEnergyExtension (D n) f (u n) (J n)) :
    ∃ v L, Tendsto u atTop (𝓝 v) ∧ Tendsto J atTop (𝓝 L) := by
  let A := fun n => ‖J n‖^2
  have energy {i j : ℕ} (hij : i ≤ j) : ‖J j-J i‖^2 = A j-A i := by
    have mem : J j-J i ∈ vacuumVariationSpace (D i) := by
      have m := (vacuumVariationSpace (D i)).sub_mem (h i).variations.1
        (vacuum_variations_monotone (anti hij) (h j).variations.1)
      rwa [sub_sub_sub_cancel_left] at m
    have H := norm_add_sq_real (J i) (J j-J i)
    rw [add_sub_cancel,(h i).variations.2 _ mem,mul_zero,add_zero] at H
    dsimp only [A]; linarith only [H]
  have mono : Monotone A := fun i j hij => sub_nonneg.mp ((energy hij) ▸ sq_nonneg ‖J j-J i‖)
  have lim : Tendsto A atTop (𝓝 (⨆ n, A n)) := tendsto_atTop_ciSup mono ⟨‖vacuumTestGradient f‖^2,by
    rintro _ ⟨n,rfl⟩
    have eq := norm_add_sq_real (J n) (vacuumTestGradient f-J n)
    rw [add_sub_cancel,(h n).variations.2 _ (h n).variations.1,mul_zero,add_zero] at eq
    exact eq.symm ▸ le_add_of_nonneg_right (sq_nonneg _)⟩
  have cj : CauchySeq J := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp lim.cauchySeq (ε^2) (sq_pos_of_pos hε)
    refine ⟨N,fun m hm => ?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    rw [energy hm]
    exact (le_abs_self _).trans_lt (hN m hm)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete cj
  obtain ⟨P,r⟩ := vacuum_recovery_for_extensions
  exact ⟨P L,L,((P.continuous.tendsto _).comp hL).congr (fun n => r (h n)),hL⟩

/-- Strong limits of the Dirichlet replacements agree in value and gradient
with the datum almost everywhere in the open conductor exhausted by the cores. -/
theorem vacuum_exhaustion_matches {G : Set (E 5)} (ho : IsOpen G) {K : ℕ → Set (E 5)} (mon : Monotone K)
    (hK : ∀ n, IsCompact (K n)) (cover : ∀ x ∈ G, ∃ n, x ∈ K n)
    {f : VacuumEnergyTest ⊤} {u : ℕ → VacuumPotential} {J : ℕ → VacuumGradient}
    (h : ∀ n, VacuumEnergyExtension ⟨(K n)ᶜ,(hK n).isClosed.isOpen_compl⟩ f (u n) (J n))
    {v L} (hv : Tendsto u atTop (𝓝 v)) (hL : Tendsto J atTop (𝓝 L)) :
    v =ᵐ[volume.restrict G] (f : E 5 → ℝ) ∧ L =ᵐ[volume.restrict G] gradient f := by
  have limit {F : Type} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
      {w : ℕ → Lp F p (volume : Measure (E 5))} {W : Lp F p (volume : Measure (E 5))} {g : E 5 → F}
      (hw : Tendsto w atTop (𝓝 W)) (agree : ∀ n, (w n : E 5 → F) =ᵐ[volume.restrict (K n)] g) :
      (W : E 5 → F) =ᵐ[volume.restrict G] g := by
    obtain ⟨a,ha,ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [ae,ae_all_iff.mpr (fun n => (ae_restrict_iff' (hK n).measurableSet).mp (agree n))] with x hx eq hxG
    obtain ⟨N,hN⟩ := cover x hxG
    have H : ∀ᶠ n in atTop, (w (a n)) x = g x := by
      filter_upwards [ha.tendsto_atTop.eventually_ge_atTop N] with n hn
      exact eq _ (mon hn hN)
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr' (H.mono (fun _ e => e.symm)))
  refine ⟨limit hv (fun n => ?_),limit hL (fun n => ?_)⟩
  · have eq := (h n).matches_lift.1
    change _ =ᵐ[volume.restrict (K n)ᶜᶜ] _ at eq
    simpa only [compl_compl] using eq
  · have eq := (h n).matches_lift.2
    change _ =ᵐ[volume.restrict (K n)ᶜᶜ] _ at eq
    simpa only [compl_compl] using eq

end Cowling
