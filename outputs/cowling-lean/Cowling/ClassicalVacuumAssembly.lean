module

public import Cowling.ClassicalMeridionalLift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem global_curl_test_inner {P H : Field} : HasGlobalCurl P H ↔
    ∀ v : Test (E 3), inner ℝ P (testField (curlTest v)) = inner ℝ H (testField v) := by
  simp only [←integral_against_test,curlTest_apply,HasGlobalCurl]

theorem revolved_source_sub (s g : E 2 → ℝ) (x : E 3) :
    revolvedSource (fun p => s p-g p) x = revolvedSource s x-revolvedSource g x := by
  ext i
  fin_cases i <;> simp [revolvedSource,mul_sub]

/-- A compact meridional field and finitely many vacuum corrections determine
one whole-space curl pair. On each vacuum region its source equals the
prescribed source there. On their complement both fields equal the original
conductor lift and its curl almost everywhere. -/
theorem assemble_meridional_curl {ι : Type*} [Fintype ι] (Ω : ι → Set (E 3)) (s : ι → E 2 → ℝ)
    (hsep : Pairwise (fun i j => Disjoint (Ω i) (Ω j))) {e : E 2 → E 2}
    (he : ContDiff ℝ 1 e) (hk : HasCompactSupport e)
    (hcor : ∀ i, let f := fun p => s i p-cavityPlanarCurl e p
      ∃ P : Field, (∀ᵐ x ∂volume, x ∉ Ω i → P x = 0) ∧ MemLp ((Ω i).indicator (revolvedSource f)) 2 volume ∧
        HasGlobalCurl P (realizedField ((Ω i).indicator (revolvedSource f)))) :
    ∃ P H : Field, HasGlobalCurl P H ∧
      (∀ᵐ x ∂volume, (∀ i, x ∉ Ω i) →
        P x = -revolvedElectric e x ∧ H x = revolvedSource (cavityPlanarCurl e) x) ∧
      ∀ i, ∀ᵐ x ∂volume, x ∈ Ω i → H x = revolvedSource (s i) x := by
  classical
  let e₀ := fun x => -revolvedElectric e x
  let h₀ := revolvedSource (cavityPlanarCurl e)
  let g := fun i => (Ω i).indicator (revolvedSource (fun p => s i p-cavityPlanarCurl e p))
  obtain ⟨he₀,hh₀,hcurl⟩ := compact_meridional_global_curl he hk
  choose p hp hm hc using hcor
  let q := fun i => realizedField (g i)
  let P₀ := realizedField e₀
  let H₀ := realizedField h₀
  let P := P₀+∑ i, p i
  let H := H₀+∑ i, q i
  have hP : ∀ᵐ x ∂volume, P x = e₀ x+∑ i, p i x := by
    filter_upwards [Lp.coeFn_add P₀ (∑ i, p i),realizedField_rep he₀,Lp.coeFn_fun_finsetSum Finset.univ p] with x h h₁ h₂
    change P x = P₀ x+(∑ i, p i : Field) x at h
    exact h.trans (congrArg₂ (·+·) h₁ h₂)
  have hH : ∀ᵐ x ∂volume, H x = h₀ x+∑ i, g i x := by
    filter_upwards [Lp.coeFn_add H₀ (∑ i, q i),realizedField_rep hh₀,Lp.coeFn_fun_finsetSum Finset.univ q,
      ae_all_iff.mpr (fun i => realizedField_rep (hm i))] with x h h₁ h₂ h₃
    change H x = H₀ x+(∑ i, q i : Field) x at h
    exact h.trans (congrArg₂ (·+·) h₁ (h₂.trans (Finset.sum_congr rfl (fun i _ => h₃ i))))
  refine ⟨P,H,global_curl_test_inner.mpr ?_,?_,?_⟩
  · intro v
    change inner ℝ (P₀+∑ i, p i) _ = inner ℝ (H₀+∑ i, q i) _
    simp only [inner_add_left,sum_inner]
    exact congrArg₂ (·+·) (global_curl_test_inner.mp hcurl v)
      (Finset.sum_congr rfl (fun i _ => global_curl_test_inner.mp (hc i) v))
  · filter_upwards [hP,hH,ae_all_iff.mpr hp] with x hx hy hz h
    rw [hx,hy,Finset.sum_eq_zero (fun i _ => hz i (h i)),
      Finset.sum_eq_zero (f := fun i => g i x) (fun i _ => indicator_of_notMem (h i) _),add_zero,add_zero]
    exact ⟨rfl,rfl⟩
  · intro i
    filter_upwards [hH] with x hx hi
    rw [hx,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · change h₀ x + (Ω i).indicator _ x = _
      rw [indicator_of_mem hi,revolved_source_sub]
      exact add_sub_cancel _ _
    · intro j _ hji
      exact indicator_of_notMem (fun hj => disjoint_left.mp (hsep hji) hj hi) _

end Cowling
