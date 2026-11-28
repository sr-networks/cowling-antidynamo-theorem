module

public import Cowling.WeakEvolutionExistence
public import Cowling.WeakEvolutionTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded coercive space-time form produces an energy-continuous solution on the
closed interval. The dual equation holds at every endpoint and has its actual
square-integrable derivative at almost every interior time. -/
theorem finite_variational_evolution (j : V →L[ℝ] H) (hj : Function.Injective j) {s T : ℝ} (hs : s < T)
    (A : Lp V 2 (volume.restrict (Ioc s T)) →L[ℝ] Lp V 2 (volume.restrict (Ioc s T)))
    {κ : ℝ} (hκ : 0 < κ) (hA : ∀ u, κ*‖u‖^2 ≤ inner ℝ (A u) u)
    {b : H} (hb : b ∈ closure (range j)) :
    let μ := volume.restrict (Ioc s T)
    ∃ (u : Lp V 2 μ) (B : ℝ → H), ContinuousOn B (Icc s T) ∧ B s = b ∧
      (B =ᵐ[μ] fun r => j (u r)) ∧ AbsolutelyContinuousOnInterval (fun t => j.adjoint (B t)) s T ∧
      ∀ᵐ r ∂μ, HasDerivAt (fun t => j.adjoint (B t)) (-(A u r)) r := by
  let μ := volume.restrict (Ioc s T)
  obtain ⟨u,_,hu⟩ := variational_evolution_primitive μ j A hκ hA b
  let f := A u
  let p := fun t => j.adjoint b - ∫ r in s..t, f r
  have hi : IntervalIntegrable f volume s T := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mpr
    ((Lp.memLp f).integrable (by norm_num))
  have hp : AbsolutelyContinuousOnInterval p s T := (LipschitzWith.const (j.adjoint b)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
    (bochner_primitive_ac hi)
  have h₀ : p s = j.adjoint b := by simp [p]
  have hI : ∀ᵐ r ∂μ, r ∈ Ioo s T := by
    change ∀ᵐ r ∂volume.restrict (Ioc s T), r ∈ Ioo s T
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hd : ∀ᵐ r ∂μ, HasDerivAt p (-(f r)) r := by
    filter_upwards [hI,ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r hr h
    exact (h (uIcc_of_le hs.le ▸ Ioo_subset_Icc_self hr) s left_mem_uIcc).const_sub (j.adjoint b)
  have hpu : ∀ᵐ r ∂μ, p r = j.adjoint (j (u r)) := by
    filter_upwards [hu,ae_restrict_mem measurableSet_Ioc] with r h hr
    rw [h]
    dsimp only [p]
    rw [intervalIntegral.integral_of_le hr.1.le]
    have hset : Iic r ∩ Ioc s T = Ioc s r := by
      ext a
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.1,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁,h₂.trans hr.2⟩⟩
    change _ = _ - ∫ x, f x ∂(volume.restrict (Ioc s T)).restrict (Iic r)
    rw [Measure.restrict_restrict measurableSet_Iic,hset]
  have hd' : ∀ᵐ r ∂μ, HasDerivAt p ((-f) r) r := by
    filter_upwards [hd,Lp.coeFn_neg f] with r h he
    exact he.symm ▸ h
  obtain ⟨B,hB,hBs,hBu⟩ := evolution_continuous_trace j hj hs.le u (-f) p hp hd' hpu hb h₀
  have hpoint : EqOn (fun t => j.adjoint (B t)) p (Icc s T) := by
    apply Measure.eqOn_of_ae_eq (μ := volume) _ (j.adjoint.continuous.comp_continuousOn hB)
      (uIcc_of_le hs.le ▸ hp.continuousOn)
    · rw [interior_Icc,closure_Ioo hs.ne]
    · apply ae_mono (show volume.restrict (Icc s T) ≤ μ from restrict_Ioc_eq_restrict_Icc.ge)
      filter_upwards [hBu,hpu] with t ht hh
      exact (congrArg j.adjoint ht).trans hh.symm
  refine ⟨u,B,hB,hBs,hBu,hp.congr (fun t ht => (hpoint (uIcc_of_le hs.le ▸ ht)).symm),?_⟩
  filter_upwards [hd,hI] with r hr ht
  apply hr.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with t h using hpoint (Ioo_subset_Icc_self h)

end Cowling.Weak
