module

public import Cowling.ClassicalVacuumCoreDensity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A density represents the signed vacuum flux when integration against
every compact test gives its variational boundary pairing. -/
def ConductorWallArea.RepresentsFlux {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (f : VacuumEnergyTest ⊤) (L : VacuumGradient) (N : E 5 → ℝ) : Prop :=
  ∀ g : VacuumEnergyTest ⊤, vacuumCoreFlux G L f g = ∫ x, g x*N x ∂(A.measure : Measure (E 5))

theorem ConductorWallArea.integrable_test_mul {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (hb : Bornology.IsBounded G) {N : E 5 → ℝ} (h : Integrable N (A.measure : Measure (E 5))) (f : VacuumEnergyTest ⊤) :
    Integrable (fun x => f x*N x) (A.measure : Measure (E 5)) := by
  obtain ⟨B,est⟩ := hb.isCompact_closure.exists_bound_of_continuousOn f.continuous.continuousOn
  exact h.bdd_mul f.continuous.aestronglyMeasurable (A.carried.mono (fun x hx => est x (frontier_subset_closure hx)))

/-- Linearity of the exterior equation lets the same chosen densities
represent every linear combination of the two physical data. -/
theorem ConductorWallArea.RepresentsFlux.add_smul {G : Set (E 5)} {hw : SmoothBoundary G}
    {A : ConductorWallArea G hw} {X : VacuumCoreExhaustion G} {f v L g u J N W}
    (hn : A.RepresentsFlux f L N) (hw' : A.RepresentsFlux g J W)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (h : X.Extension f v L) (k : X.Extension g u J)
    (ni : Integrable N (A.measure : Measure (E 5))) (wi : Integrable W (A.measure : Measure (E 5))) (s : ℝ) :
    A.RepresentsFlux (f+s • g) (L+s • J) (fun x => N x+s*W x) := by
  intro b
  obtain ⟨z,M,t⟩ := X.extension_exists b
  have form (a : VacuumEnergyTest ⊤) : vacuumCoreFlux G M b a = vacuumExteriorFunctional G M a :=
    (t.flux_eq_exterior ho hw a).trans (vacuum_exterior_functional_apply G M a).symm
  rw [(h.add (k.smul s)).flux_symmetric t,form,map_add,map_smul,←form,←form,←h.flux_symmetric t,←k.flux_symmetric t,hn b,hw' b]
  simp only [smul_eq_mul]
  simp_rw [mul_add,mul_left_comm (b _) s,integral_add (A.integrable_test_mul hb ni b) ((A.integrable_test_mul hb wi b).const_mul s),integral_const_mul]

/-- Every positive scaling of the smooth step has bounded nonnegative
derivative after multiplication by a suitable positive constant. -/
theorem vacuum_scaled_step {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ContDiff ℝ 1 (fun s : ℝ => c*Real.smoothTransition (r*s)) ∧
      (∀ x, 0 ≤ deriv (fun s : ℝ => c*Real.smoothTransition (r*s)) x) ∧
      ∀ x, |deriv (fun s : ℝ => c*Real.smoothTransition (r*s)) x| ≤ 1 := by
  let S := Real.smoothTransition
  have reg : ContDiff ℝ 1 S := Real.smoothTransition.contDiff
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn (reg.continuous_deriv (by decide)).continuousOn
  let M := max 1 B
  have mp : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have cap (s : ℝ) : |deriv S s| ≤ M := by
    by_cases hi : s ∈ Icc 0 1
    · exact (hB s hi).trans (le_max_right ..)
    · have zero : deriv S s = 0 := by
        by_cases l : s < 0
        · have eq : S =ᶠ[𝓝 s] fun _ => 0 := (gt_mem_nhds l).mono (fun y hy => Real.smoothTransition.zero_of_nonpos hy.le)
          rw [eq.deriv_eq,deriv_const]
        · have ri : 1 < s := lt_of_not_ge (fun hs => hi ⟨le_of_not_gt l,hs⟩)
          have eq : S =ᶠ[𝓝 s] fun _ => 1 := (lt_mem_nhds ri).mono (fun y hy => Real.smoothTransition.one_of_one_le hy.le)
          rw [eq.deriv_eq,deriv_const]
      rw [zero,abs_zero]; exact mp.le
  let c := 1/(r*M)
  have cp : 0 < c := one_div_pos.mpr (mul_pos hr mp)
  have der (x : ℝ) : deriv (fun s : ℝ => c*S (r*s)) x = c*(deriv S (r*x)*r) := by
    have h₁ : HasDerivAt (fun y : ℝ => r*y) r x := by simpa using (hasDerivAt_id' x).const_mul r
    exact (((reg.differentiable (by decide) (r*x)).hasDerivAt.comp x h₁).const_mul c).deriv
  have pos (x) : 0 ≤ deriv S x := Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨c,cp,contDiff_const.mul (reg.comp (contDiff_const.mul contDiff_id)),fun x => by rw [der]; exact mul_nonneg cp.le (mul_nonneg (pos _) hr.le),?_⟩
  intro x
  rw [der,abs_of_nonneg (mul_nonneg cp.le (mul_nonneg (pos _) hr.le))]
  have est := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (cap (r*x))) hr.le) cp.le
  exact est.trans_eq (by dsimp only [c]; field_simp)

/-- Integrating the normal flux over the part of the boundary with
positive Dirichlet data always gives a nonpositive number. -/
theorem VacuumCoreExhaustion.Extension.positive_flux {G : Set (E 5)} {hw : SmoothBoundary G}
    {A : ConductorWallArea G hw} {X : VacuumCoreExhaustion G} {f v L N}
    (h : X.Extension f v L) (rep : A.RepresentsFlux f L N) (ni : Integrable N (A.measure : Measure (E 5))) :
    (∫ x in {x | 0 < f x}, N x ∂(A.measure : Measure (E 5))) ≤ 0 := by
  let ν : Measure (E 5) := A.measure
  let Pset := {x | 0 < f x}
  let a (n : ℕ) := (n:ℝ)+1
  let b (n : ℕ) (x : E 5) := Real.smoothTransition (a n*f x)
  have pos (n) : 0 < a n := by dsimp [a]; positivity
  have neg (n) : (∫ x, b n x*N x ∂ν) ≤ 0 := by
    obtain ⟨c,cp,reg,dpos,dcap⟩ := vacuum_scaled_step (pos n)
    let τ := fun s : ℝ => c*Real.smoothTransition (a n*s)
    have zero : τ 0 = 0 := by simp [τ]
    have signed := h.contraction_flux reg zero dpos dcap
    rw [rep] at signed
    have eq : (fun x => vacuumCompose f τ reg zero x*N x) = fun x => c*(b n x*N x) := funext
      (fun x => mul_assoc c (b n x) (N x))
    rw [eq,integral_const_mul] at signed
    exact nonpos_of_mul_nonpos_right signed cp
  have mE : MeasurableSet Pset := measurableSet_lt measurable_const f.continuous.measurable
  rw [←integral_indicator mE]
  apply le_of_tendsto (tendsto_integral_of_dominated_convergence (fun x => |N x|) _ ni.abs _ _) (Eventually.of_forall neg)
  · intro n
    exact ((Real.smoothTransition.continuous.comp (continuous_const.mul f.continuous)).aestronglyMeasurable).mul ni.aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards with x
    by_cases hx : x ∈ Pset
    · rw [indicator_of_mem hx]
      have lim : Tendsto (fun n => a n*f x) atTop atTop := (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))).atTop_mul_const hx
      apply tendsto_const_nhds.congr'
      filter_upwards [lim.eventually_ge_atTop 1] with n hn
      rw [show b n x = 1 from Real.smoothTransition.one_of_one_le hn,one_mul]
    · rw [indicator_of_notMem hx]
      apply tendsto_const_nhds.congr
      intro n
      rw [show b n x = 0 from Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (pos n).le (le_of_not_gt hx)),zero_mul]

end Cowling
