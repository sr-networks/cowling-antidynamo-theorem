module

public import Cowling.ClassicalCoefficientExtrapolation

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Two differentiable fields with equal values and differentials on a
wall have a differentiable piecewise extension through that wall. -/
theorem conductor_piecewise_derivative {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set (E n)} (ho : IsOpen G) {f g : E n → F}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hv : EqOn f g (frontier G))
    (hd : EqOn (fderiv ℝ f) (fderiv ℝ g) (frontier G)) (x : E n) :
    HasFDerivAt (G.piecewise f g) (G.piecewise (fderiv ℝ f) (fderiv ℝ g) x) x := by
  by_cases hi : x ∈ G
  · rw [piecewise_eq_of_mem _ _ _ hi]
    exact (hf x).hasFDerivAt.congr_of_eventuallyEq (mem_of_superset (ho.mem_nhds hi) (G.piecewise_eqOn f g))
  rw [piecewise_eq_of_notMem _ _ _ hi]
  by_cases hc : x ∈ closure G
  · have hwall : x ∈ frontier G := ho.frontier_eq ▸ ⟨hc,hi⟩
    have hval := (G.piecewise_eq_of_notMem f g hi).trans (hv hwall).symm
    have h₁ := (hf x).hasFDerivAt.hasFDerivWithinAt.congr (G.piecewise_eqOn f g) hval
    have h₂ := (hg x).hasFDerivAt.hasFDerivWithinAt.congr' (G.piecewise_eqOn_compl f g) hi
    rw [hd hwall] at h₁
    simpa only [union_compl_self,hasFDerivWithinAt_univ] using h₁.union h₂
  · exact (hg x).hasFDerivAt.congr_of_eventuallyEq (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hc)
      (fun y hy => G.piecewise_eq_of_notMem f g (fun h => hy (subset_closure h))))

/-- Agreement of the first two jets makes a piecewise coefficient globally
twice continuously differentiable, including at the interface. -/
theorem conductor_piecewise_c2 {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set (E n)} (ho : IsOpen G) {f g : E n → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hv : EqOn f g (frontier G)) (hd : EqOn (fderiv ℝ f) (fderiv ℝ g) (frontier G))
    (hh : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) (frontier G)) :
    ContDiff ℝ 2 (G.piecewise f g) := by
  have h₁ := conductor_piecewise_derivative ho (hf.differentiable (by decide)) (hg.differentiable (by decide)) hv hd
  have hf₁ := hf.fderiv_right (m := 1) (by decide)
  have hg₁ := hg.fderiv_right (m := 1) (by decide)
  have h₂ := conductor_piecewise_derivative ho (hf₁.differentiable (by decide)) (hg₁.differentiable (by decide)) hd hh
  apply (contDiff_succ_iff_fderiv (n := 1)).2
  refine ⟨fun x => (h₁ x).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ (G.piecewise f g) = _ from funext (fun x => (h₁ x).fderiv)]
  apply contDiff_one_iff_fderiv.2
  refine ⟨fun x => (h₂ x).differentiableAt,?_⟩
  rw [show fderiv ℝ (G.piecewise (fderiv ℝ f) (fderiv ℝ g)) = _ from funext (fun x => (h₂ x).fderiv)]
  exact Continuous.piecewise (fun x hx => hh hx) (hf₁.continuous_fderiv (by decide)) (hg₁.continuous_fderiv (by decide))

/-- The cutoff exterior extrapolation is compactly supported. Near each
wall the cutoff is identically one. -/
def ConductorReflection.exterior {n : ℕ} {G : Set (E n)} (R : ConductorReflection G) (f : E n → ℝ) (x : E n) :=
  R.cut x*wallExtrapolate R.shift f x

/-- The extension uses the given coefficient at every interior point
and the three-depth extrapolation on the vacuum side. -/
def ConductorReflection.extend {n : ℕ} {G : Set (E n)} (R : ConductorReflection G) (f : E n → ℝ) :=
  G.piecewise f (R.exterior f)

/-- The conductor extension is globally twice continuously differentiable
and agrees with the prescribed coefficient on the closed conductor. Its
support is contained in a single fixed compact set for every coefficient. -/
theorem ConductorReflection.extend_spec {n : ℕ} {G : Set (E n)} (R : ConductorReflection G)
    (ho : IsOpen G) {f : E n → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (R.extend f) ∧ EqOn (R.extend f) f (closure G) ∧
      tsupport (R.extend f) ⊆ closure G ∪ tsupport R.cut := by
  have h (j : ℝ) := hf.comp ((wall_sample_smooth R.shift_smooth j).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp))
  have hs : ContDiff ℝ 2 (R.exterior f) := (R.cut_smooth.of_le (by simp)).mul (wall_three_term_smooth (h 1) (h 2) (h 3))
  have hwall (x : E n) (hx : x ∈ frontier G) : R.exterior f x = f x ∧ fderiv ℝ (R.exterior f) x = fderiv ℝ f x ∧
      fderiv ℝ (fderiv ℝ (R.exterior f)) x = fderiv ℝ (fderiv ℝ f) x := by
    have he : R.exterior f =ᶠ[𝓝 x] wallExtrapolate R.shift f := (R.cut_wall x hx).mono (fun y hy => by simp [exterior,hy])
    obtain ⟨h₀,h₁,h₂⟩ := wall_extrapolate_jets R.shift_smooth hf (R.shift_wall x hx)
    exact ⟨he.eq_of_nhds.trans h₀,(he.fderiv_eq (𝕜 := ℝ)).trans h₁,((he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)).trans h₂⟩
  have hcont : ContDiff ℝ 2 (R.extend f) := conductor_piecewise_c2 ho hf hs
    (fun x hx => (hwall x hx).1.symm) (fun x hx => (hwall x hx).2.1.symm) (fun x hx => (hwall x hx).2.2.symm)
  refine ⟨hcont,(G.piecewise_eqOn f (R.exterior f)).closure hcont.continuous hf.continuous,?_⟩
  apply closure_minimal _ (isClosed_closure.union (isClosed_tsupport _))
  intro x hx
  by_contra! hn
  have hi : x ∉ G := fun h => hn (Or.inl (subset_closure h))
  have hc : x ∉ tsupport R.cut := fun h => hn (Or.inr h)
  apply hx
  simp only [extend,G.piecewise_eq_of_notMem _ _ hi,exterior,image_eq_zero_of_notMem_tsupport hc,zero_mul]

end Cowling
