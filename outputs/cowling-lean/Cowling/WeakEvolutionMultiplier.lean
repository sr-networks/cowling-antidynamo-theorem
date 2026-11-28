module

public import Cowling.WeakEvolutionIntegral

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Cowling.Weak

/-- A uniformly bounded family of operators acts on Bochner energy functions when its
action on each fixed vector is measurable. The operator norm itself need not be measurable. -/
theorem bounded_evolution_multiplier {X V H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : X → V →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ v, AEStronglyMeasurable (fun t => M t v) μ)
    (hb : ∀ᵐ t ∂μ, ∀ v, ‖M t v‖ ≤ C*‖v‖) :
    ∃ A : Lp V 2 μ →L[ℝ] Lp H 2 μ, ‖A‖ ≤ C ∧ ∀ u, A u =ᵐ[μ] fun t => M t (u t) := by
  classical
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hs (v : SimpleFunc X V) : AEStronglyMeasurable (fun t => M t (v t)) μ := by
    let S := fun z : v.range => v ⁻¹' {z.val}
    have hu : (⋃ z, S z) = univ := eq_univ_of_forall (fun t => mem_iUnion.mpr ⟨⟨v t,v.mem_range_self t⟩,rfl⟩)
    rw [←Measure.restrict_univ (μ := μ),←hu,aestronglyMeasurable_iUnion_iff]
    intro z
    apply (hm z.val).restrict.congr
    filter_upwards [ae_restrict_mem (v.measurableSet_fiber z.val)] with t ht
    exact congrArg (M t) (show v t = z.val from ht).symm
  have hp (u : Lp V 2 μ) : MemLp (fun t => M t (u t)) 2 μ := by
    have hu := Lp.stronglyMeasurable u
    apply ((Lp.memLp u).norm.const_mul C).mono'
    · exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => hs (hu.approx n))
        (ae_of_all _ (fun t => ((M t).continuous.tendsto _).comp (hu.tendsto_approx t)))
    · exact hb.mono (fun t h => h _)
  let A : Lp V 2 μ →ₗ[ℝ] Lp H 2 μ :=
    { toFun := fun u => (hp u).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(hp (u+v)).coeFn_toLp,(hp u).coeFn_toLp,(hp v).coeFn_toLp,
          Lp.coeFn_add u v,Lp.coeFn_add ((hp u).toLp _) ((hp v).toLp _)] with t h hu hv hi ho
        simpa only [h,ho,hi,Pi.add_apply,hu,hv] using (M t).map_add (u t) (v t)
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(hp (c • u)).coeFn_toLp,(hp u).coeFn_toLp,Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((hp u).toLp _)] with t h hu hi ho
        simpa only [RingHom.id_apply,h,ho,hi,Pi.smul_apply,hu] using (M t).map_smul c (u t) }
  have hn (u : Lp V 2 μ) : ‖A u‖ ≤ C*‖u‖ := by
    have h : ‖A u‖ ≤ ‖C • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hb,(hp u).coeFn_toLp,Lp.coeFn_smul C u] with t ht h₁ h₂
      change ‖((hp u).toLp _) t‖ ≤ _
      simpa only [h₁,h₂,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using ht (u t)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using h
  exact ⟨A.mkContinuous C hn,ContinuousLinearMap.opNorm_le_bound _ hC hn,fun u => (hp u).coeFn_toLp⟩

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The magnetic pairing and the current pairing give the two terms of the shifted
evolution form on the Hilbert space of time trajectories. -/
def shiftedEvolutionForm (μ : Measure ℝ) (j k : V →L[ℝ] H) (E : Lp V 2 μ →L[ℝ] Lp H 2 μ) (d : ℝ) :
    Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  d • ((j.compLpL 2 μ).adjoint.comp (j.compLpL 2 μ)) - (k.compLpL 2 μ).adjoint.comp E

theorem shiftedEvolutionForm_pair (μ : Measure ℝ) (j k : V →L[ℝ] H) (E : Lp V 2 μ →L[ℝ] Lp H 2 μ)
    (d : ℝ) (u : Lp V 2 μ) : ∀ᵐ t ∂μ, ∀ q : V, inner ℝ (shiftedEvolutionForm μ j k E d u t) q =
      d*inner ℝ (j (u t)) (j q)-inner ℝ (k q) (E u t) := by
  let U := j.compLpL 2 μ u
  have he : shiftedEvolutionForm μ j k E d u = d • j.adjoint.compLpL 2 μ U - k.adjoint.compLpL 2 μ (E u) := by
    change d • (j.compLpL 2 μ).adjoint U - (k.compLpL 2 μ).adjoint (E u) = _
    rw [time_comp_adjoint,time_comp_adjoint]
  filter_upwards [Lp.coeFn_sub (d • j.adjoint.compLpL 2 μ U) (k.adjoint.compLpL 2 μ (E u)),
    Lp.coeFn_smul d (j.adjoint.compLpL 2 μ U),j.adjoint.coeFn_compLpL U,
    k.adjoint.coeFn_compLpL (E u),j.coeFn_compLpL u] with t hsub hsc h₁ h₂ h₃
  have ht : shiftedEvolutionForm μ j k E d u t = d • j.adjoint (j (u t))-k.adjoint (E u t) := by
    rw [he,hsub,Pi.sub_apply,hsc,Pi.smul_apply,h₁,h₂]
    exact congrArg (fun z => d • j.adjoint z-k.adjoint (E u t)) h₃
  intro q
  rw [ht,inner_sub_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm (k q) (E u t)]

omit [CompleteSpace V] in
theorem integrated_form_coercivity (μ : Measure ℝ) (A : Lp V 2 μ →L[ℝ] Lp V 2 μ) (κ : ℝ)
    (h : ∀ u, ∀ᵐ t ∂μ, κ*‖u t‖^2 ≤ inner ℝ (A u t) (u t)) (u : Lp V 2 μ) :
    κ*‖u‖^2 ≤ inner ℝ (A u) u := by
  rw [←real_inner_self_eq_norm_sq (x := u),L2.inner_def,L2.inner_def,←integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul κ) (L2.integrable_inner ..)
  filter_upwards [h u] with t ht
  simpa only [real_inner_self_eq_norm_sq] using ht

end Cowling.Weak
