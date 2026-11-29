module

public import Cowling.ClassicalWallLevelIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem ConductorWallArea.RepresentsFlux.smul {G : Set (E 5)} {hw : SmoothBoundary G} {A : ConductorWallArea G hw}
    {X : VacuumCoreExhaustion G} {f v L N} (rep : A.RepresentsFlux f L N) (ho : IsOpen G)
    (h : X.Extension f v L) (c : ℝ) : A.RepresentsFlux (c • f) (c • L) (fun x => c*N x) := by
  intro g
  obtain ⟨u,J,k⟩ := X.extension_exists g
  have test (b : VacuumEnergyTest ⊤) : vacuumCoreFlux G J g b = vacuumExteriorFunctional G J b :=
    (k.flux_eq_exterior ho hw b).trans (vacuum_exterior_functional_apply G J b).symm
  rw [(h.smul c).flux_symmetric k,test,map_smul,←test,←h.flux_symmetric k,rep]
  simp only [smul_eq_mul]
  simp_rw [mul_left_comm (g _) c,integral_const_mul]

/-- Testing on the positive part of the shifted current controls its
normal flux on every superlevel set of the physical wall value. -/
theorem ConductorWallArea.shifted_level_flux {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    {X : VacuumCoreExhaustion G} {f v L e u J N W} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (h : X.Extension f v L) (k : X.Extension e u J) (n : A.RepresentsFlux f L N) (w : A.RepresentsFlux e J W)
    (ni : Integrable N (A.measure : Measure (E 5))) (wi : Integrable W (A.measure : Measure (E 5)))
    {z : E 5 → ℝ} (ep : ∀ᵐ x ∂(A.measure : Measure (E 5)), 0 < e x)
    (data : ∀ᵐ x ∂(A.measure : Measure (E 5)), f x = e x*z x) (s : ℝ) :
    (∫ x in {x | s < z x}, N x-s*W x ∂(A.measure : Measure (E 5))) ≤ 0 := by
  let ν : Measure (E 5) := A.measure
  let b := f+(-s) • e
  have rep := n.add_smul w ho hb h k ni wi (-s)
  have flux := (h.add (k.smul (-s))).positive_flux rep (ni.add (wi.const_mul (-s)))
  have sets : {x | 0 < b x} =ᵐ[ν] {x | s < z x} := by
    filter_upwards [ep,data] with x hp he
    apply propext
    change 0 < f x+(-s)*e x ↔ s < z x
    rw [he,show e x*z x+-s*e x = e x*(z x-s) from by ring]
    exact (mul_pos_iff_of_pos_left hp).trans sub_pos
  change (∫ x in {x | 0 < b x}, N x+-s*W x ∂ν) ≤ 0 at flux
  rw [setIntegral_congr_set sets] at flux
  simpa only [neg_mul,sub_eq_add_neg] using flux

/-- For a differentiable convex power, integrating the two signed level
estimates bounds its full nonlinear current work by a single weighted
diffusivity flux on the complete conductor wall. -/
theorem ConductorWallArea.core_convex_work {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    {X : VacuumCoreExhaustion G} {f v L e u J N W} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (h : X.Extension f v L) (k : X.Extension e u J) (n : A.RepresentsFlux f L N) (w : A.RepresentsFlux e J W)
    (ni : Integrable N (A.measure : Measure (E 5))) (wi : Integrable W (A.measure : Measure (E 5)))
    {z : E 5 → ℝ} (zc : Continuous z) (ep : ∀ᵐ x ∂(A.measure : Measure (E 5)), 0 < e x)
    (data : ∀ᵐ x ∂(A.measure : Measure (E 5)), f x = e x*z x)
    {H F P : ℝ → ℝ} (hc : Continuous H) (pos : ∀ s, 0 ≤ H s) (der : ∀ s, HasDerivAt F (H s) s)
    (pder : ∀ s, HasDerivAt P (s*H s) s) (f₀ : F 0 = 0) (p₀ : P 0 = 0) :
    (∫ x, F (z x)*N x ∂(A.measure : Measure (E 5))) ≤ ∫ x, P (z x)*W x ∂(A.measure : Measure (E 5)) := by
  let ν : Measure (E 5) := A.measure
  obtain ⟨R,est⟩ := hb.isCompact_closure.exists_bound_of_continuousOn zc.continuousOn
  have bd : ∀ᵐ x ∂ν, |z x| ≤ R := A.carried.mono (fun x hx => est x (frontier_subset_closure hx))
  have plus := positive_wall_level_work zc.measurable (bd.mono (fun _ h => (le_abs_self _).trans h))
    ni wi hc pos der pder f₀ p₀ (A.shifted_level_flux ho hb h k n w ni wi ep data)
  let Z (x : E 5) := -z x
  let V (x : E 5) := (-1:ℝ)*N x
  have negdata : ∀ᵐ x ∂ν, ((-1:ℝ) • f) x = e x*Z x := data.mono (fun x eq => by
    change (-1)*f x = e x*(-z x); rw [eq]; ring)
  have neglev := A.shifted_level_flux ho hb (h.smul (-1)) k (n.smul ho h (-1)) w (ni.const_mul (-1)) wi ep negdata
  have dneg (s : ℝ) : HasDerivAt (fun y => -F (-y)) (H (-s)) s := by
    simpa only [Function.comp_def,Pi.neg_def,mul_neg_one,neg_neg] using ((der (-s)).comp s (hasDerivAt_id' s).neg).neg
  have pneg (s : ℝ) : HasDerivAt (fun y => P (-y)) (s*H (-s)) s := by
    simpa only [Function.comp_def,mul_neg_one,neg_mul,neg_neg] using (pder (-s)).comp s (hasDerivAt_id' s).neg
  have minus := positive_wall_level_work (z := Z) (N := V) zc.neg.measurable (bd.mono (fun _ hs => (neg_le_abs _).trans hs))
    (ni.const_mul (-1)) wi (hc.comp continuous_neg) (fun s => pos (-s)) dneg pneg
    (by rw [neg_zero,f₀,neg_zero]) (by rw [neg_zero,p₀]) neglev
  let zp (x : E 5) := max 0 (z x)
  let zm (x : E 5) := -max 0 (-z x)
  have fc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)
  have pc : Continuous P := continuous_iff_continuousAt.mpr (fun x => (pder x).continuousAt)
  have zpC : Continuous zp := continuous_const.max zc
  have zmC : Continuous zm := (continuous_const.max zc.neg).neg
  have prod {a b : E 5 → ℝ} (ac : Continuous a) (bi : Integrable b ν) : Integrable (fun x => a x*b x) ν := by
    obtain ⟨B,cap⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ac.continuousOn
    exact bi.bdd_mul ac.aestronglyMeasurable (A.carried.mono (fun x hx => cap x (frontier_subset_closure hx)))
  have join (U : ℝ → ℝ) (uc : Continuous U) (zero : U 0 = 0) (a : E 5 → ℝ) (ai : Integrable a ν) :
      (∫ x, U (zp x)*a x ∂ν)+(∫ x, U (zm x)*a x ∂ν) = ∫ x, U (z x)*a x ∂ν := by
    rw [←integral_add (f := fun x => U (zp x)*a x) (g := fun x => U (zm x)*a x) (prod (uc.comp zpC) ai) (prod (uc.comp zmC) ai)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hpos : 0 ≤ z x
    · simp [zp,zm,max_eq_right hpos,max_eq_left (neg_nonpos.mpr hpos),zero]
    · have hn := le_of_not_ge hpos
      simp [zp,zm,max_eq_left hn,max_eq_right (neg_nonneg.mpr hn),zero]
  change (∫ x, -F (zm x)*((-1)*N x) ∂ν) ≤ ∫ x, P (zm x)*W x ∂ν at minus
  simp only [neg_one_mul,neg_mul_neg] at minus
  change (∫ x, F (zp x)*N x ∂ν) ≤ ∫ x, P (zp x)*W x ∂ν at plus
  rw [←join F fc f₀ N ni,←join P pc p₀ W wi]
  exact add_le_add plus minus

end Cowling
