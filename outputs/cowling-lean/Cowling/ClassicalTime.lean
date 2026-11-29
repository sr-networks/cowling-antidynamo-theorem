module

public import Cowling.ClassicalEnergy
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Cowling.Weak

/-- Dominated pointwise convergence of representatives of a field difference gives
strong convergence in the magnetic energy norm. -/
theorem field_tendsto_of_dominated_error {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → Field} {b : Field} {g : ι → E 3 → E 3} {U : E 3 → ℝ}
    (hrep : ∀ᶠ i in l, (v i-b : Field) =ᵐ[volume] g i)
    (hU : MemLp U 2 volume) (hb : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖g i x‖ ≤ U x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => g i x) l (𝓝 0)) : Tendsto v l (𝓝 b) := by
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x => ‖g i x‖^2) volume := by
    filter_upwards [hrep] with i hi
    exact ((Lp.memLp (v i-b)).aestronglyMeasurable.congr hi).norm.pow 2
  have hbd : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖‖g i x‖^2‖ ≤ U x^2 := by
    filter_upwards [hb] with i hi
    filter_upwards [hi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have ht' : ∀ᵐ x ∂volume, Tendsto (fun i => ‖g i x‖^2) l (𝓝 (0:ℝ)) :=
    ht.mono (fun x hx => by simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using hx.norm.pow 2)
  have hi := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun x => U x^2) hm hbd ((memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mp hU) ht'
  rw [integral_zero] at hi
  have hsq : Tendsto (fun i => ‖v i-b‖^2) l (𝓝 0) := by
    refine hi.congr' ?_
    filter_upwards [hrep] with i h
    exact (integral_congr_ae (h.mono (fun x hx => congrArg (fun y : E 3 => ‖y‖^2) hx.symm))).trans
      (field_energy_integral _)
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Function.comp_def,dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp hsq)

/-- On a closed time slab the interior derivative bound also controls differences
from the endpoints, provided the pointwise trajectory is continuous there. -/
theorem closed_slab_difference {u du : ℝ → E 3} {T K : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (du t) t ∧ ‖du t‖ ≤ K)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : ‖u t-u s‖ ≤ K*‖t-s‖ := by
  obtain ⟨m,hm₀,hmT⟩ := exists_between hT
  have hK := (norm_nonneg _).trans (hd m ⟨hm₀,hmT⟩).2
  let c : ℝ≥0 := ⟨K,hK⟩
  have hin : LipschitzOnWith c u (Ioo 0 T) :=
    (convex_Ioo (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t h => (hd t h).1.hasDerivWithinAt) (fun t h => (hd t h).2)
  have hc : ContinuousOn u (closure (Ioo 0 T)) := by simpa [closure_Ioo hT.ne] using hcont
  have hout := hin.closure hc
  rw [closure_Ioo hT.ne] at hout
  exact lipschitzOnWith_iff_norm_sub_le.mp hout ht hs

/-- A square-integrable spatial profile determines a physical Hilbert-space field. -/
def realizedField (f : E 3 → E 3) : Field :=
  by
    classical
    exact if h : MemLp f 2 volume then h.toLp f else 0

theorem realizedField_rep {f : E 3 → E 3} (h : MemLp f 2 volume) :
    realizedField f =ᵐ[volume] f := by
  simpa only [realizedField,dite_eq_left h] using h.coeFn_toLp

/-- An envelope for the pointwise derivative on a finite slab propagates finite
magnetic energy from its initial value to every point of the slab. -/
theorem slab_field_memLp {f df : ℝ → E 3 → E 3} {T : ℝ} (hT : 0 < T)
    (hzero : MemLp (f 0) 2 volume) {U : E 3 → ℝ} (hU : MemLp U 2 volume)
    (hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (f t) volume)
    (hslab : ∀ᵐ x ∂volume, ContinuousOn (fun t => f t x) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => f r x) (df t x) t ∧ ‖df t x‖ ≤ U x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : MemLp (f t) 2 volume := by
  apply (hzero.norm.add (hU.const_mul t)).mono' (hm t ht)
  filter_upwards [hslab] with x hx
  have h := closed_slab_difference hT hx.1 hx.2 (s := 0) ⟨le_rfl,hT.le⟩ ht
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  change ‖f t x‖ ≤ ‖f 0 x‖+t*U x
  linarith only [norm_le_norm_sub_add (f t x) (f 0 x),h]

/-- Almost-everywhere pointwise time continuity on a closed slab and a common
square-integrable spatial envelope give a continuous trajectory of physical fields. -/
theorem realized_continuousOn {f : ℝ → E 3 → E 3} {S : Set ℝ} {U : E 3 → ℝ}
    (hU : MemLp U 2 volume) (hm : ∀ s ∈ S, AEStronglyMeasurable (f s) volume)
    (hb : ∀ s ∈ S, ∀ᵐ x ∂volume, ‖f s x‖ ≤ U x)
    (hc : ∀ᵐ x ∂volume, ContinuousOn (fun s => f s x) S) :
    ContinuousOn (fun s => realizedField (f s)) S := by
  have hrep s (hs : s ∈ S) := realizedField_rep (hU.mono' (hm s hs) (hb s hs))
  intro t ht
  apply field_tendsto_of_dominated_error (g := fun s x => f s x-f t x) (U := fun x => 2*U x)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [Lp.coeFn_sub (realizedField (f s)) (realizedField (f t)),hrep s hs,hrep t ht] with x h h₁ h₂
    simpa only [Pi.sub_apply,h₁,h₂] using h
  · exact hU.const_mul _
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hb s hs,hb t ht] with x h₁ h₂
    linarith only [norm_sub_le (f s x) (f t x),h₁,h₂]
  · filter_upwards [hc] with x h
    simpa only [sub_self] using (h t ht).tendsto.sub_const (f t x)

/-- The time derivative in the energy Hilbert space is the realized pointwise
derivative in the open slab. Its proof controls difference quotients with the
same spatial envelope as the derivative. -/
theorem realized_hasDerivAt {f df : ℝ → E 3 → E 3} {T : ℝ} (hT : 0 < T)
    {U : E 3 → ℝ} (hU : MemLp U 2 volume)
    (hm : ∀ s ∈ Icc 0 T, MemLp (f s) 2 volume)
    (hdm : ∀ s ∈ Ioo 0 T, AEStronglyMeasurable (df s) volume)
    (hslab : ∀ᵐ x ∂volume, ContinuousOn (fun s => f s x) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (fun r => f r x) (df s x) s ∧ ‖df s x‖ ≤ U x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => realizedField (f s)) (realizedField (df t)) t := by
  have hdt := realizedField_rep (hU.mono' (hdm t ht) (hslab.mono (fun x h => (h.2 t ht).2)))
  let F := fun s => realizedField (f s)
  have hmem : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo 0 T := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply field_tendsto_of_dominated_error (g := fun s x => slope (fun r => f r x) t s-df t x)
    (U := fun x => 2*U x)
  · filter_upwards [hmem] with s hs
    have h₁ := realizedField_rep (hm s (Ioo_subset_Icc_self hs))
    have h₂ := realizedField_rep (hm t (Ioo_subset_Icc_self ht))
    simp only [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (F s-F t)) (realizedField (df t)),
      Lp.coeFn_smul (s-t)⁻¹ (F s-F t),Lp.coeFn_sub (F s) (F t),h₁,h₂,hdt] with x he ha hb hsx htx hdx
    change (((s-t)⁻¹ • (F s-F t)-realizedField (df t)) : Field) x = _
    change F s x = f s x at hsx
    change F t x = f t x at htx
    simpa only [Pi.sub_apply,Pi.smul_apply,ha,hb,hsx,htx,hdx] using he
  · exact hU.const_mul _
  · filter_upwards [hmem,self_mem_nhdsWithin] with s hs hne
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show s ≠ t from hne))
    filter_upwards [hslab] with x h
    have hdiff := closed_slab_difference hT h.1 h.2 (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
    have hq : ‖slope (fun r => f r x) t s‖ ≤ U x := by
      rw [slope_def_module,norm_smul,norm_inv]
      calc _ ≤ ‖s-t‖⁻¹*(U x*‖s-t‖) := mul_le_mul_of_nonneg_left hdiff (by positivity)
           _ = U x := by field_simp
    linarith only [norm_sub_le (slope (fun r => f r x) t s) (df t x),hq,(h.2 t ht).2]
  · filter_upwards [hslab] with x h
    simpa only [sub_self] using ((h.2 t ht).1.tendsto_slope.sub_const (df t x))

/-- Spatial measurability of a pointwise time derivative follows by taking
difference quotients of the measurable nonnegative-time magnetic slices. -/
theorem time_derivative_spatially_measurable {f : ℝ → E 3 → E 3} {df : E 3 → E 3}
    {t : ℝ} (ht : 0 < t) (hm : ∀ s ≥ (0:ℝ), AEStronglyMeasurable (f s) volume)
    (hd : ∀ᵐ x ∂volume, HasDerivAt (fun s => f s x) (df x) t) : AEStronglyMeasurable df volume := by
  let q := fun s x => (s-t)⁻¹ • (f (max s 0) x-f t x)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t) (f := q)
  · intro s
    exact ((hm (max s 0) (le_max_right s 0)).sub (hm t ht.le)).const_smul ((s-t)⁻¹)
  · filter_upwards [hd] with x hx
    refine hx.tendsto_slope.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
    simp only [q,max_eq_left (le_of_lt hs),slope_def_module]

/-- Finite initial energy and compact-time spatial envelopes for the classical
time derivative determine the full magnetic trajectory and its Hilbert derivative. -/
theorem classical_magnetic_trajectory {f df : ℝ → E 3 → E 3} (hzero : MemLp (f 0) 2 volume)
    (hm : ∀ t ≥ (0:ℝ), AEStronglyMeasurable (f t) volume)
    (hslabs : ∀ T > (0:ℝ), ∃ U : E 3 → ℝ, MemLp U 2 volume ∧
      ∀ᵐ x ∂volume, ContinuousOn (fun t => f t x) (Icc 0 T) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => f s x) (df t x) t ∧ ‖df t x‖ ≤ U x) :
    (∀ t ≥ (0:ℝ), realizedField (f t) =ᵐ[volume] f t) ∧
    ContinuousOn (fun t => realizedField (f t)) (Ici 0) ∧
    ∀ t > (0:ℝ), HasDerivAt (fun s => realizedField (f s)) (realizedField (df t)) t := by
  have hLp t (ht : 0 ≤ t) : MemLp (f t) 2 volume := by
    obtain ⟨U,hU,hu⟩ := hslabs (t+1) (by linarith)
    exact slab_field_memLp (by linarith) hzero hU (fun s hs => hm s hs.1) hu ⟨ht,by linarith⟩
  refine ⟨fun t ht => realizedField_rep (hLp t ht),?_,?_⟩
  · intro t ht
    have ht₀ : 0 ≤ t := ht
    let T := t+1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    obtain ⟨U,hU,hu⟩ := hslabs T hT
    have he : MemLp (fun x => ‖f 0 x‖+T*U x) 2 volume := hzero.norm.add (hU.const_mul _)
    have hbound s (hs : s ∈ Icc 0 T) : ∀ᵐ x ∂volume, ‖f s x‖ ≤ ‖f 0 x‖+T*U x := by
      filter_upwards [hu] with x hx
      have h := closed_slab_difference hT hx.1 hx.2 (s := 0) ⟨le_rfl,hT.le⟩ hs
      rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at h
      have hU₀ := (norm_nonneg _).trans (hx.2 (T/2) ⟨by linarith,by linarith⟩).2
      nlinarith only [norm_le_norm_sub_add (f s x) (f 0 x),h,mul_le_mul_of_nonneg_right hs.2 hU₀]
    have hc := realized_continuousOn he (fun s (hs : s ∈ Icc 0 T) => hm s hs.1) hbound (hu.mono (fun _ h => h.1))
    apply (hc t ⟨ht₀,htT.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with s hs h
    exact ⟨hs,le_of_lt h⟩
  · intro t ht
    obtain ⟨U,hU,hu⟩ := hslabs (t+1) (by linarith)
    exact realized_hasDerivAt (by linarith) hU (fun s hs => hLp s hs.1)
      (fun s hs => time_derivative_spatially_measurable hs.1 hm (hu.mono (fun x hx => (hx.2 s hs).1)))
      hu ⟨ht,by linarith⟩

/-- A conductor current continuous up to the wall on a compact time slab gives
a square-integrable time trajectory after extension by zero into every vacuum component. -/
theorem classical_current_slab {G : Set (E 3)} (geo : Geometry G) {j : ℝ → E 3 → E 3}
    {T : ℝ} (hc : ContinuousOn (fun p : ℝ × E 3 => j p.1 p.2) (Icc 0 T ×ˢ closure G)) :
    (∀ t ∈ Icc 0 T, realizedField (G.indicator (j t)) =ᵐ[volume] G.indicator (j t)) ∧
    MemLp (fun t => realizedField (G.indicator (j t))) 2 (volume.restrict (Icc 0 T)) := by
  classical
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod geo.bounded.isCompact_closure).exists_bound_of_continuousOn hc
  have hU : MemLp (G.indicator (fun _ => K)) 2 volume := memLp_indicator_const 2
    geo.isOpen.measurableSet.nullMeasurableSet K (.inr (geo.bounded.measure_lt_top.ne))
  have hm t (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (G.indicator (j t)) volume := by
    apply (aestronglyMeasurable_indicator_iff geo.isOpen.measurableSet).mpr
    have h : ContinuousOn (j t) G := hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht,subset_closure hx⟩)
    exact h.aestronglyMeasurable geo.isOpen.measurableSet
  have hb t (ht : t ∈ Icc 0 T) : ∀ᵐ x ∂volume, ‖G.indicator (j t) x‖ ≤ G.indicator (fun _ => K) x := by
    filter_upwards with x
    by_cases h : x ∈ G
    · simpa only [indicator_of_mem h] using hK (t,x) ⟨ht,subset_closure h⟩
    · simp [h]
  have htime : ∀ᵐ x ∂volume, ContinuousOn (fun t => G.indicator (j t) x) (Icc 0 T) := by
    filter_upwards with x
    by_cases hx : x ∈ G
    · simp only [indicator_of_mem hx]
      exact hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,subset_closure hx⟩)
    · simp only [indicator_of_notMem hx]
      exact continuousOn_const
  have h := realized_continuousOn hU hm hb htime
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨fun t ht => realizedField_rep (hU.mono' (hm t ht) (hb t ht)),
    MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C (ae_restrict_of_forall_mem measurableSet_Icc hC)⟩

end Cowling.Weak
