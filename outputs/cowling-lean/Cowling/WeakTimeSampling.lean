module

public import Cowling.Weak
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Each nonnegative time is assigned to the interval starting at its grid point. -/
def gridIndex (h t : ℝ) : ℕ := ⌊t/h⌋₊

theorem grid_distance {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    dist t ((gridIndex h t : ℝ)*h) < h := by
  have hlow := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
  have hhigh := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/h))
  change dist t ((⌊t/h⌋₊:ℝ)*h) < h
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Selecting a measurable spatial function on each time cell gives a jointly
measurable function even when the sequence of functions has infinitely many terms. -/
theorem measurable_grid_profile {X : Type*} [MeasurableSpace X] (h : ℝ)
    {p : ℕ → X → ℝ} (hp : ∀ k, Measurable (p k)) :
    Measurable (fun z : ℝ × X => p (gridIndex h z.1) z.2) := by
  have hs : Measurable (fun z : ℕ × X => p z.1 z.2) := measurable_from_prod_countable_right hp
  exact hs.comp ((Nat.measurable_floor.comp (measurable_fst.div_const h)).prodMk measurable_snd)

theorem integrable_profile_distance {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x => dist (f x) (g x)) ν := by
  simpa only [dist_eq_norm,Pi.sub_apply] using (hf.sub hg).norm

/-- The integral of the spatial distance measures the error of one time slice. -/
def profileDistance {X : Type*} [MeasurableSpace X] (ν : Measure X) (f g : X → ℝ) : ℝ :=
  ∫ x, dist (f x) (g x) ∂ν

theorem profileDistance_comm {X : Type*} [MeasurableSpace X] (ν : Measure X) (f g : X → ℝ) :
    profileDistance ν f g = profileDistance ν g f := by
  unfold profileDistance
  simp only [dist_comm (f _) (g _)]

theorem profileDistance_triangle {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g k : X → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hk : Integrable k ν) :
    profileDistance ν f k ≤ profileDistance ν f g + profileDistance ν g k := by
  unfold profileDistance
  rw [←integral_add (integrable_profile_distance hf hg) (integrable_profile_distance hg hk)]
  exact integral_mono (integrable_profile_distance hf hk) ((integrable_profile_distance hf hg).add (integrable_profile_distance hg hk)) (fun _ => dist_triangle ..)

/-- A near-minimizer chosen from the profiles preserves every spatial property
shared by the family. Its distance to a reference is at most the best error plus ε. -/
theorem near_minimum_profile {ι : Type*} [Nonempty ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε : 0 < ε) : ∃ i, ∀ j, d i ≤ d j+ε := by
  have hne : (range d).Nonempty := range_nonempty d
  have hbd : BddBelow (range d) := ⟨0,by rintro _ ⟨i,rfl⟩; exact hd i⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (range d)) hε)
  exact ⟨i,fun j => hi.le.trans (add_le_add (csInf_le hbd (mem_range_self j)) le_rfl)⟩

/-- Each time cell uses one of the prescribed spatial profiles. The integrated
error tends to zero with ε, even if the original profile is only measurable in time. -/
theorem approximate_time_profiles {ι : Type*} [Nonempty ι] {μ : Measure ℝ} {ν : Measure (E 3)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hpos : ∀ᵐ t ∂μ, 0 ≤ t)
    {p : ι → E 3 → ℝ} (hp : ∀ i, Measurable (p i)) {M : ℝ} (hb : ∀ i x, ‖p i x‖ ≤ M)
    {f : ℝ × E 3 → ℝ} (hf : Integrable f (μ.prod ν))
    (hslice : ∀ᵐ t ∂μ, ∃ i, p i =ᵐ[ν] fun x => f (t,x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > (0:ℝ), ∃ k : ℕ → ι,
      (∫ z, dist (p (k (gridIndex h z.1)) z.2) (f z) ∂μ.prod ν) ≤
        2*ε + μ.real univ*(ε+2*(ν.real univ*ε)) := by
  obtain ⟨g,hgc,herr,hg,hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le hε
  obtain ⟨h,hh,hclose⟩ := Metric.uniformContinuous_iff.mp (hgc.uniformContinuous_of_continuous hg) ε hε
  let gslice := fun (t : ℝ) (x : E 3) => g (t,x)
  have hgsl (t) : Integrable (gslice t) ν := by
    have hcont : Continuous (gslice t) := hg.comp (continuous_const.prodMk continuous_id)
    obtain ⟨K,hK⟩ := hgc.exists_bound_of_continuous hg
    exact (integrable_const K).mono' hcont.aestronglyMeasurable (ae_of_all _ (fun x => hK (t,x)))
  have hpi (i) : Integrable (p i) ν :=
    (integrable_const M).mono' (hp i).aestronglyMeasurable (ae_of_all _ (hb i))
  choose k hbest using fun n : ℕ => near_minimum_profile
    (fun i => profileDistance ν (p i) (gslice (n*h))) (fun _ => integral_nonneg (fun _ => dist_nonneg)) hε
  let F := fun z : ℝ × E 3 => p (k (gridIndex h z.1)) z.2
  have hFi : Integrable F (μ.prod ν) := (integrable_const M).mono'
    (measurable_grid_profile h (fun n => hp (k n))).aestronglyMeasurable (ae_of_all _ (fun z => hb _ _))
  have hlocal : ∀ᵐ t ∂μ, profileDistance ν (fun x => F (t,x)) (fun x => f (t,x)) ≤
      2*profileDistance ν (fun x => f (t,x)) (gslice t) + (ε+2*(ν.real univ*ε)) := by
    filter_upwards [hslice,hpos] with t hslice ht
    obtain ⟨j,hj⟩ := hslice
    let n := gridIndex h t
    let s := (n:ℝ)*h
    have hosc : profileDistance ν (gslice t) (gslice s) ≤ ν.real univ*ε := by
      calc
        _ ≤ ∫ _ : E 3, ε ∂ν := by
          apply integral_mono (integrable_profile_distance (hgsl t) (hgsl s)) (integrable_const _)
          intro x
          apply le_of_lt
          apply hclose
          simpa [Prod.dist_eq,s,n] using grid_distance hh ht
        _ = _ := by simp [smul_eq_mul]
    have hnear := hbest n j
    have h₁ := profileDistance_triangle (hpi (k n)) (hgsl s) (hpi j)
    have h₂ := profileDistance_triangle (hpi j) (hgsl t) (hgsl s)
    rw [profileDistance_comm ν (gslice s) (p j)] at h₁
    have hrewrite (u : E 3 → ℝ) : profileDistance ν u (fun x => f (t,x)) = profileDistance ν u (p j) :=
      integral_congr_ae (hj.symm.mono (fun x hx => congrArg (dist (u x)) hx))
    have hrewrite' : profileDistance ν (fun x => f (t,x)) (gslice t) = profileDistance ν (p j) (gslice t) :=
      integral_congr_ae (hj.symm.mono (fun x hx => congrArg (fun v => dist v (gslice t x)) hx))
    change profileDistance ν (p (k n)) _ ≤ _
    rw [hrewrite,hrewrite']
    change profileDistance ν (p (k n)) (gslice s) ≤ profileDistance ν (p j) (gslice s)+ε at hnear
    linarith only [hnear,h₁,h₂,hosc]
  have hdist := integrable_profile_distance hf hgi
  have herror : ∫ z, dist (f z) (g z) ∂μ.prod ν ≤ ε := by simpa only [dist_eq_norm] using herr
  refine ⟨h,hh,k,?_⟩
  change (∫ z, dist (F z) (f z) ∂μ.prod ν) ≤ _
  rw [integral_prod _ (integrable_profile_distance hFi hf)]
  have hi := hdist.integral_prod_left
  have hbound := integral_mono_ae (integrable_profile_distance hFi hf).integral_prod_left
    ((hi.const_mul 2).add (integrable_const (ε+2*(ν.real univ*ε)))) hlocal
  calc
    _ ≤ _ := hbound
    _ = 2*(∫ z, dist (f z) (g z) ∂μ.prod ν)+μ.real univ*(ε+2*(ν.real univ*ε)) := by
      simp only [Pi.add_apply]
      rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,←integral_prod _ hdist,integral_const,smul_eq_mul]
    _ ≤ _ := by linarith

/-- A single sequence of grid profiles converges almost everywhere in joint
time and space. Its terms belong to the prescribed family on every cell. -/
theorem approximate_time_profiles_ae {ι : Type*} [Nonempty ι] {μ : Measure ℝ} {ν : Measure (E 3)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hpos : ∀ᵐ t ∂μ, 0 ≤ t)
    {p : ι → E 3 → ℝ} (hp : ∀ i, Measurable (p i)) {M : ℝ} (hb : ∀ i x, ‖p i x‖ ≤ M)
    {f : ℝ × E 3 → ℝ} (hf : Integrable f (μ.prod ν))
    (hslice : ∀ᵐ t ∂μ, ∃ i, p i =ᵐ[ν] fun x => f (t,x)) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ ∃ k : ℕ → ℕ → ι, ∀ᵐ z ∂μ.prod ν,
      Tendsto (fun n => p (k n (gridIndex (h n) z.1)) z.2) atTop (𝓝 (f z)) := by
  let ε := fun (n : ℕ) => 1/((n:ℝ)+1)
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hz : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose h hh k he using fun n => approximate_time_profiles hpos hp hb hf hslice (hε n)
  let F := fun (n : ℕ) (z : ℝ × E 3) => p (k n (gridIndex (h n) z.1)) z.2
  have hi (n) : Integrable (F n) (μ.prod ν) := (integrable_const M).mono'
    (measurable_grid_profile (h n) (fun j => hp (k n j))).aestronglyMeasurable (ae_of_all _ (fun _ => hb _ _))
  have herr : Tendsto (fun n => ∫ z, dist (F n z) (f z) ∂μ.prod ν) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => dist_nonneg)) he
    simpa using (hz.const_mul 2).add ((hz.add ((hz.const_mul (ν.real univ)).const_mul 2)).const_mul (μ.real univ))
  have hnorm : Tendsto (fun n => eLpNorm (F n-f) 1 (μ.prod ν)) atTop (𝓝 0) := by
    have heq (n) : eLpNorm (F n-f) 1 (μ.prod ν) = ENNReal.ofReal (∫ z, dist (F n z) (f z) ∂μ.prod ν) := by
      rw [eLpNorm_one_eq_lintegral_enorm ((hi n).sub hf).aestronglyMeasurable,
        ←ofReal_integral_norm_eq_lintegral_enorm ((hi n).sub hf)]
      simp only [dist_eq_norm,Pi.sub_apply]
    simp only [heq]
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp herr
  obtain ⟨seq,_,hconv⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ENNReal) ≠ 0) hnorm).exists_seq_tendsto_ae
  exact ⟨h ∘ seq,fun n => hh (seq n),k ∘ seq,hconv⟩

end Cowling.Weak
