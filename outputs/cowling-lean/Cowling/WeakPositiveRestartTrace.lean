module

public import Cowling.WeakEnergyTheorem

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical
namespace Cowling.Weak

/-- A magnetic trajectory continuous in energy and in the curl graph at
almost every positive time has compatible vacuum data at its initial trace. -/
theorem compatible_initial_trace {G : Set (E 3)} (hG : MeasurableSet G) {B J : ℝ → Field}
    (hB : ContinuousOn B (Ici 0)) (hg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (B t) (J t)) :
    VacuumInitial G (B 0) := by
  have ha := hg.mono (fun _ h => vacuumInitial_of_graph hG h)
  have test (f : Test (E 3)) (hf : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (∫ x, inner ℝ (B t x) (f x)) = 0) :
      (∫ x, inner ℝ (B 0 x) (f x)) = 0 := by
    simp_rw [integral_against_test] at hf ⊢
    exact Measure.eqOn_of_ae_eq hf (hB.inner continuousOn_const) continuousOn_const
      (by simp only [interior_Ici,closure_Ioi]; exact Subset.rfl) le_rfl
  refine ⟨fun φ => test (gradTest φ) (ha.mono (fun _ h => h.1 φ)),?_⟩
  intro φ hs
  simp_rw [←curlTest_apply]
  exact test (curlTest φ) (ha.mono (fun _ h => by simpa only [curlTest_apply] using h.2 φ hs))

/-- A trajectory that satisfies Faraday's law after every positive restart
and has a strong initial magnetic trace coincides with the global weak
solution. The current is identified almost everywhere, including the whole
vacuum complement. -/
theorem faraday_solution_from_positive_restarts {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J : ℝ → Field} (hB : ContinuousOn B (Ici 0)) (axis : ∀ t ≥ (0:ℝ), Axisymmetric (B t))
    (hg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (B t) (J t))
    (restart : ∀ s > (0:ℝ), Solution G (c.after s) (fun r => B (r+s)) (fun r => J (r+s))) :
    ∃ F K : ℝ → Field, Solution G c F K ∧ EqOn F B (Ici 0) ∧ K =ᵐ[volume.restrict (Ici (0:ℝ))] J := by
  obtain ⟨F,K,initial,sol,_⟩ := weak_well_posedness G geo a M L ha hM hL c hc (B 0) (axis 0 le_rfl)
    (compatible_initial_trace geo.isOpen.measurableSet hB hg)
  have symmF : Axisymmetric (F 0) := initial ▸ axis 0 le_rfl
  obtain ⟨A,_,bound⟩ := weak_total_magnetic_energy_bounded geo ha hM hL
  have equal : EqOn F B (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl|ht
    · exact initial
    have lim : Tendsto (fun s => A*‖B s-F s‖^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have H := ((hB.sub sol.continuous).norm.pow 2) 0 (show (0:ℝ) ∈ Ici 0 from le_rfl)
      simpa [Pi.pow_apply,initial]
        using (tendsto_const_nhds (x := A)).mul (H.mono Ioi_subset_Ici_self)
    have hbound : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖B t-F t‖^2 ≤ A*‖B s-F s‖^2 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs hst
      have sc := admissible_after hc (le_of_lt hs)
      have diff := solution_sub geo ha hL sc (restart s hs) (sol.after hs.le)
      have axF := solution_preserves_initial_symmetry geo ha hM hL hc sol symmF hs.le
      have ax : Axisymmetric (B s-F s) := by
        intro θ
        apply (fieldRotation_fixed_iff θ _).mp
        rw [map_sub,(fieldRotation_fixed_iff θ _).mpr (axis s hs.le θ),(fieldRotation_fixed_iff θ _).mpr (axF θ)]
      have step := bound sc diff (by simpa only [Pi.sub_apply,zero_add] using ax) (t-s) (sub_nonneg.mpr hst.le)
      simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using step
    have zero : ‖B t-F t‖^2 ≤ 0 := ge_of_tendsto lim hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [zero,norm_nonneg (B t-F t)]) : B t-F t = 0) |>.symm
  refine ⟨F,K,sol,equal,?_⟩
  filter_upwards [sol.graph,hg,ae_restrict_mem measurableSet_Ici] with t hF h ht
  exact curlGraph_current_unique ((equal ht).symm ▸ hF) h

end Cowling.Weak
