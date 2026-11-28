module

public import Cowling.WeakDiffusionProfile
public import Cowling.WeakTimeSampling

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Only the diffusivity is frozen on the time grid. All three velocity
coefficients continue to take their original values at every point and time. -/
def Coefficients.withGridDiffusivity {G : Set (E 3)} {a M L : ℝ} (c : Coefficients)
    (h : ℝ) (p : ℕ → DiffusionProfile G a M L) : Coefficients :=
  { c with eta := fun z => (p (gridIndex h z.1)).physical z.2 }

theorem grid_diffusivity_admissible {G : Set (E 3)} {a M L : ℝ} {c : Coefficients}
    (hc : Admissible G c a M L) (h : ℝ) (p : ℕ → DiffusionProfile G a M L) :
    Admissible G (c.withGridDiffusivity h p) a M L := by
  refine ⟨⟨(measurable_grid_profile h (fun k => (p k).measurable_physical)).aestronglyMeasurable,
    ae_of_all _ (fun t θ => ae_of_all _ (fun x => (p (gridIndex h t)).rotation θ x))⟩,
    hc.2.1,hc.2.2.1,hc.2.2.2.1,ae_of_all _ (fun t => (p (gridIndex h t)).gradient),hc.2.2.2.2.2.1,?_⟩
  filter_upwards [hc.2.2.2.2.2.2] with t ht
  filter_upwards [ht] with x hx
  exact ⟨((p (gridIndex h t)).bounds _).1,((p (gridIndex h t)).bounds _).2,hx.2.2⟩

/-- Every compact time interval crosses finitely many cells of a fixed positive
mesh. A relation valid on each cell can therefore be chained over the interval. -/
theorem chain_across_time_grid {h : ℝ} (hh : 0 < h) {R : ℝ → ℝ → Prop}
    (cell : ∀ (k : ℕ) {s t : ℝ}, k*h ≤ s → s ≤ t → t ≤ ((k:ℝ)+1)*h → R s t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Relation.ReflTransGen R s t := by
  have aux (n : ℕ) : ∀ {t : ℝ}, s ≤ t → t ≤ (n:ℝ)*h → Relation.ReflTransGen R s t := by
    induction n with
    | zero =>
      intro t hst htop
      simp only [Nat.cast_zero,zero_mul] at htop
      exact le_antisymm hst (htop.trans hs) ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      intro t hst htop
      rw [Nat.cast_succ] at htop
      by_cases ht : t ≤ (n:ℝ)*h
      · exact ih hst ht
      by_cases hstart : s ≤ (n:ℝ)*h
      · exact (ih hstart le_rfl).tail (cell n le_rfl (le_of_not_ge ht) htop)
      · exact Relation.ReflTransGen.single (cell n (le_of_not_ge hstart) hst htop)
  apply aux (⌊t/h⌋₊+1) hst
  rw [Nat.cast_succ]
  exact ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/h))).le

/-- The spatial multiplier may change at grid endpoints. The Faraday comparison
uses its exact normalization on the interior of each cell. -/
theorem grid_diffusivity_separable {G : Set (E 3)} {a M L : ℝ} (ha : 0 < a)
    (c : Coefficients) {h : ℝ} (hh : 0 < h) (p : ℕ → DiffusionProfile G a M L) :
    PiecewiseSeparableDiffusivity G (c.withGridDiffusivity h p) a := by
  intro s T hs hT
  apply chain_across_time_grid hh _ hs hT
  intro k l r hl hlr hr
  obtain ⟨w,hw⟩ := (p k).normalized_scale ha
  refine ⟨hlr,w,?_⟩
  have hi : ∀ᵐ t ∂volume.restrict (Ioc l r), t ∈ Ioo l r := by
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi] with t ht
  have hi' : t/h ∈ Ico (k:ℝ) (k+1) :=
    ⟨(le_div_iff₀ hh).mpr (hl.trans ht.1.le),(div_lt_iff₀ hh).mpr (ht.2.trans_le hr)⟩
  have hind : gridIndex h t = k := Nat.floor_eq_on_Ico k (t/h) hi'
  refine ⟨a,le_rfl,ae_of_all _ (fun x => ?_)⟩
  change (p (gridIndex h t)).physical x*(w.value (squareCoordinates x))^2 = a
  rw [hind,hw]

end Cowling.Weak
