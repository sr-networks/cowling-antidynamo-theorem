module

public import Cowling.ClassicalWallMeasure

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical NNReal ENNReal BoundedContinuousFunction
namespace Cowling
open Weak

/-- Measures of uniformly bounded mass carried by a common compact set
admit a limit along a filter refining the sequence. All continuous scalar
tests have the expected integral limit because the support stays compact. -/
theorem wall_measures_compact_limit {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    (μ : ℕ → FiniteMeasure (E n)) {C : ℝ≥0} (hC : ∀ k, (μ k).mass ≤ C)
    (hμ : ∀ k, ∀ᵐ x ∂(μ k : Measure (E n)), x ∈ K) :
    ∃ (σ : FiniteMeasure (E n)) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧
      (∀ᵐ x ∂(σ : Measure (E n)), x ∈ K) ∧ ∀ b : E n → ℝ, Continuous b →
        Tendsto (fun k => ∫ x, b x ∂(μ k : Measure (E n))) l (𝓝 (∫ x, b x ∂(σ : Measure (E n)))) := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hnull (k) : μ k Kᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null ..).mpr (ae_iff.mp (hμ k))
  obtain ⟨σ,hσ,hconv⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact C hK).ultrafilter_le_nhds'
    (l.map μ) (by
      change ∀ᶠ k in (l : Filter ℕ), (μ k).mass ≤ C ∧ μ k Kᶜ = 0
      exact Eventually.of_forall (fun k => ⟨hC k,hnull k⟩))
  have ht : Tendsto μ (l : Filter ℕ) (𝓝 σ) := hconv
  have hs : ∀ᵐ x ∂(σ : Measure (E n)), x ∈ K := by
    exact ae_iff.mpr ((FiniteMeasure.null_iff_toMeasure_null ..).mp hσ.2)
  refine ⟨σ,l,inferInstance,Ultrafilter.of_le _,hs,?_⟩
  intro b hc
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let c (x : E n) := min (max (-|M|) (b x)) |M|
  have hcb (x) : ‖c x‖ ≤ |M| := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_min (le_max_left ..) (by linarith only [abs_nonneg M]),min_le_right ..⟩
  let g := BoundedContinuousFunction.ofNormedAddCommGroup c ((continuous_const.max hc).min continuous_const) |M| hcb
  have he (x) (hx : x ∈ K) : g x = b x := by
    have hm := abs_le.mp ((hM x hx).trans (le_abs_self M))
    change min (max (-|M|) (b x)) |M| = _
    rw [max_eq_right hm.1,min_eq_left hm.2]
  have hind {ν : FiniteMeasure (E n)} (hν : ∀ᵐ x ∂(ν : Measure (E n)), x ∈ K) :
      (∫ x, g x ∂(ν : Measure (E n))) = ∫ x, b x ∂(ν : Measure (E n)) :=
    integral_congr_ae (hν.mono he)
  have ht' := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  rw [hind hs] at ht'
  exact ht'.congr (fun k => hind (hμ k))

/-- A wall area measure is carried by the actual conductor boundary and
integrates normal fluxes there according to the divergence theorem. The
normal extends continuously and agrees with every oriented defining chart. -/
structure ConductorWallArea {n : ℕ} (G : Set (E n)) (hw : SmoothBoundary G) where
  measure : FiniteMeasure (E n)
  carried : ∀ᵐ x ∂(measure : Measure (E n)), x ∈ frontier G
  normal : E n → E n
  normal_continuous : Continuous normal
  normal_eq : ∀ x : ↥(frontier G), normal x = smoothWallNormal hw x
  gauss : ∀ V : E n → E n, ContDiff ℝ 1 V →
    (∫ x in G, divergence V x) = ∫ x, inner ℝ (normal x) (V x) ∂(measure : Measure (E n))

/-- Every smooth bounded conductor has a finite positive boundary measure
satisfying the Gauss–Green formula for all continuously differentiable
vector fields. A limit of positive inner-layer measures supplies the
measure and fixes the orientation simultaneously on all components. -/
theorem smooth_conductor_gauss_green {n : ℕ} {G : Set (E n)} (ho : IsOpen G)
    (hw : SmoothBoundary G) (hb : Bornology.IsBounded G) : Nonempty (ConductorWallArea G hw) := by
  obtain ⟨ρ⟩ := smooth_wall_global_defining_function ho hw hb
  obtain ⟨m,hm,hcol⟩ := ρ.gradient_collar hb
  let a (k : ℕ) : ℝ := (k:ℝ)+m⁻¹
  have ha (k) : 0 < a k := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (inv_pos.mpr hm)
  have hscale (k) : 1 ≤ a k*m := by
    dsimp [a]
    rw [add_mul,inv_mul_cancel₀ hm.ne']
    linarith only [mul_nonneg (Nat.cast_nonneg k) hm.le]
  have htop : Tendsto a atTop atTop := tendsto_atTop_mono (fun k => le_add_of_nonneg_right (inv_nonneg.mpr hm.le))
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let μ (k : ℕ) := ρ.layerMeasure ho hb (a k) (ha k)
  obtain ⟨C,hC⟩ := ρ.layer_bound ho hb hm hcol
  obtain ⟨σ,l,hl,hle,hσ,hlim⟩ := wall_measures_compact_limit hb.isCompact_closure μ
    (fun k => hC _ (ha k) (hscale k)) (fun k => ρ.layer_carried ho hb (ha k))
  let : l.NeBot := hl
  have hstrip (k) : ∀ᵐ x ∂(μ k : Measure (E n)), |ρ.value x| ≤ (a k)⁻¹ := by
    change ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (wallLayerDensity ρ.value (a k) x)), _
    have he : Measurable (fun x => ENNReal.ofReal (wallLayerDensity ρ.value (a k) x)) :=
      ENNReal.measurable_ofReal.comp (wall_layer_density_continuous ρ.smooth _).measurable
    rw [ae_withDensity_iff he]
    filter_upwards with x hx
    exact (wall_layer_support_strip ρ.value (ha k) (fun h => hx (by simp [wallLayerDensity,h]))).2
  have integrable {ν : FiniteMeasure (E n)} (hv : ∀ᵐ x ∂(ν : Measure (E n)), x ∈ closure G) :
      Integrable (fun x => |ρ.value x|) (ν : Measure (E n)) := by
    obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ρ.smooth.continuous.abs.continuousOn
    exact memLp_one_iff_integrable.mp (MemLp.of_bound ρ.smooth.continuous.abs.aestronglyMeasurable M (hv.mono hM))
  have hu (k) : (∫ x, |ρ.value x| ∂(μ k : Measure (E n))) ≤ (a k)⁻¹*(C:ℝ) := calc
    _ ≤ ∫ _ : E n, (a k)⁻¹ ∂(μ k : Measure (E n)) := integral_mono_ae
      (integrable (ρ.layer_carried ho hb (ha k))) (integrable_const _) (hstrip k)
    _ = (a k)⁻¹*((μ k).mass:ℝ) := by rw [integral_const,smul_eq_mul,mul_comm]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hC _ (ha k) (hscale k)) (inv_nonneg.mpr (ha k).le)
  have hzero : (∫ x, |ρ.value x| ∂(σ : Measure (E n))) = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => abs_nonneg _))
    have hz : Tendsto (fun k => (a k)⁻¹*(C:ℝ)) l (𝓝 0) := by
      simpa only [zero_mul,Function.comp_apply] using ((tendsto_inv_atTop_zero.comp htop).mono_left hle).mul_const (C:ℝ)
    exact le_of_tendsto_of_tendsto (hlim _ ρ.smooth.continuous.abs) hz (Eventually.of_forall hu)
  have hwall : ∀ᵐ x ∂(σ : Measure (E n)), x ∈ frontier G :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (integrable hσ)).mp hzero).mono
      (fun x hx => (ρ.wall x).mpr (abs_eq_zero.mp hx))
  let N := wallLayerNormal ρ.value m
  have hN : Continuous N := wall_layer_normal_continuous ρ.smooth hm
  refine ⟨⟨σ,hwall,N,hN,fun x => ?_,fun V hV => ?_⟩⟩
  · have hnorm := hcol x (frontier_subset_closure x.property) (by rw [(ρ.wall x).mp x.property,abs_zero]; exact hm.le)
    change (max m ‖gradient ρ.value x‖)⁻¹ • gradient ρ.value x = _
    rw [max_eq_right hnorm]
    exact ρ.normal_eq hw x
  · have htest := hlim (fun x => inner ℝ (N x) (V x)) (hN.inner hV.continuous)
    have hv := (ρ.layer_divergence_limit ho hb ha htop hV).mono_left hle
    exact tendsto_nhds_unique (hv.congr (fun k => (ρ.normal_layer_integral ho hb hm (ha k) (hscale k) hcol hV).symm)) htest

end Cowling
