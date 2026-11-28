module

public import Cowling.WeakBarrierEnergy

@[expose] public section

/-! Positive energy tests are obtained by closing the positive smooth tests in
the norm of the actual cylindrical gradients and angular component. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Cowling.Weak

abbrev MeridianL2 := Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict meridianHalf)

/-- The three components store the radial derivative, axial derivative and angular
term after absorbing the cylindrical volume weight into each component. -/
abbrev PoloidalJet := Fin 3 → MeridianL2

def poloidalComponents (f : ℝ × ℝ → ℝ) (i : Fin 3) (x : ℝ × ℝ) : ℝ :=
  ![Real.sqrt x.1 * meridianD (1,0) f x, Real.sqrt x.1 * meridianD (0,1) f x,
    f x / Real.sqrt x.1] i

def RepresentsPoloidalJet (f : ℝ × ℝ → ℝ) (u : PoloidalJet) : Prop :=
  ∀ i, u i =ᵐ[volume.restrict meridianHalf] poloidalComponents f i

/-- Finite cylindrical Dirichlet energy gives three square-integrable components,
including the singular angular term. -/
theorem exists_poloidal_jet {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridianHalf)
    (he : IntegrableOn (meridianEnergyDensity f) meridianHalf) :
    ∃ u : PoloidalJet, RepresentsPoloidalJet f u := by
  have hm (i : Fin 3) : MemLp (poloidalComponents f i) 2 (volume.restrict meridianHalf) := by
    have hroot : ContinuousOn (fun x : ℝ × ℝ => Real.sqrt x.1) meridianHalf :=
      (Real.continuous_sqrt.comp continuous_fst).continuousOn
    have hd (v : ℝ × ℝ) := (meridianD_regular hf (m := 1) (by norm_num) v).continuousOn
    have hc : ContinuousOn (poloidalComponents f i) meridianHalf := by
      fin_cases i
      · exact hroot.mul (hd (1,0))
      · exact hroot.mul (hd (0,1))
      · exact hf.continuousOn.div hroot (fun x hx => Real.sqrt_ne_zero'.mpr (show 0 < x.1 from hx))
    have ha := hc.aestronglyMeasurable (μ := volume) isOpen_meridianHalf.measurableSet
    apply (memLp_two_iff_integrable_sq ha).2
    apply he.mono' (ha.pow 2)
    filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with x hx
    have hr : 0 < x.1 := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold meridianEnergyDensity
    have hang : x.1*(f x/x.1)^2 = (f x)^2/x.1 := by field_simp
    have hA : 0 ≤ x.1*(meridianD (1,0) f x)^2 := mul_nonneg hr.le (sq_nonneg _)
    have hB : 0 ≤ x.1*(meridianD (0,1) f x)^2 := mul_nonneg hr.le (sq_nonneg _)
    have hC : 0 ≤ (f x)^2/x.1 := by positivity
    rw [div_pow] at hang
    fin_cases i <;> simp [poloidalComponents, mul_pow, div_pow, Real.sq_sqrt hr.le]
    all_goals nlinarith only [hang,hA,hB,hC]
  exact ⟨fun i => (hm i).toLp _, fun i => (hm i).coeFn_toLp⟩

/-- The positive cone uses convergence in all three L² components. -/
def positivePoloidalTests : Set PoloidalJet := closure {u | ∃ φ : ℝ × ℝ → ℝ,
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ meridianHalf ∧
  (∀ x, 0 ≤ φ x) ∧ RepresentsPoloidalJet φ u}

def poloidalJetPair (u v : PoloidalJet) : ℝ := ∑ i, inner ℝ (u i) (v i)

/-- For a compact test the Hilbert pairing coincides with the cylindrical form.
The derivatives of the test vanish outside its support, including at the axis. -/
theorem poloidal_jet_pair_eq {f φ : ℝ × ℝ → ℝ} {u v : PoloidalJet}
    (hu : RepresentsPoloidalJet f u) (hv : RepresentsPoloidalJet φ v) (hs : tsupport φ ⊆ meridianHalf) :
    poloidalJetPair u v = meridianForm f φ := by
  have hdir (w : ℝ × ℝ) (i : Fin 3)
      (hf : poloidalComponents f i = fun x => Real.sqrt x.1 * meridianD w f x)
      (hφ : poloidalComponents φ i = fun x => Real.sqrt x.1 * meridianD w φ x) :
      inner ℝ (u i) (v i) = ∫ x : ℝ × ℝ, (x.1*meridianD w f x)*meridianD w φ x := by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := meridianHalf)
      (f := fun x : ℝ × ℝ => (x.1*meridianD w f x)*meridianD w φ x) (by
        intro x hx
        have hn : x ∉ tsupport (meridianD w φ) := fun h => hx (hs (tsupport_fderiv_apply_subset ℝ w h))
        simp [image_eq_zero_of_notMem_tsupport hn])]
    apply integral_congr_ae
    filter_upwards [hu i, hv i, ae_restrict_mem isOpen_meridianHalf.measurableSet] with x h₁ h₂ hx
    rw [h₁,h₂,hf,hφ,Real.inner_apply]
    nlinarith only [congrArg (fun a => a*meridianD w f x*meridianD w φ x)
      (Real.sq_sqrt (show 0 < x.1 from hx).le)]
  have ha : inner ℝ (u 2) (v 2) = ∫ x : ℝ × ℝ, (f x/x.1)*φ x := by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := meridianHalf)
      (f := fun x : ℝ × ℝ => (f x/x.1)*φ x) (by
        intro x hx; simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))])]
    apply integral_congr_ae
    filter_upwards [hu 2,hv 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with x h₁ h₂ hx
    have hr : 0 < x.1 := hx
    change u 2 x = f x / Real.sqrt x.1 at h₁
    change v 2 x = φ x / Real.sqrt x.1 at h₂
    rw [Real.inner_apply,h₁,h₂]
    field_simp [Real.sqrt_ne_zero'.mpr hr]
    nlinarith only [congrArg (fun a => a*f x*φ x) (Real.sq_sqrt hr.le)]
  rw [poloidalJetPair,Fin.sum_univ_three,hdir (1,0) 0 rfl rfl,hdir (0,1) 1 rfl rfl,ha,meridianForm]

/-- A square-integrable weighted source pairs with the angular component of the
test. Its Hilbert pairing is exactly the conductor integral. -/
theorem poloidal_source_pair {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hs : D ⊆ meridianHalf)
    {b φ : ℝ × ℝ → ℝ} {g : MeridianL2} {v : PoloidalJet}
    (hg : g =ᵐ[volume.restrict meridianHalf] fun x => Real.sqrt x.1 * D.indicator b x)
    (hv : RepresentsPoloidalJet φ v) :
    IntegrableOn (fun x => b x*φ x) D ∧ inner ℝ g (v 2) = ∫ x in D, b x*φ x := by
  have he : (fun x => inner ℝ (g x) (v 2 x)) =ᵐ[volume.restrict meridianHalf]
      D.indicator (fun x => b x*φ x) := by
    filter_upwards [hg,hv 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with x h₁ h₂ hx
    have hr : 0 < x.1 := hx
    change v 2 x = φ x/Real.sqrt x.1 at h₂
    rw [Real.inner_apply,h₁,h₂]
    by_cases hm : x ∈ D
    · simp [hm]; field_simp
    · simp [hm]
  have hi := (integrable_indicator_iff hD).mp ((L2.integrable_inner g (v 2)).congr he)
  rw [IntegrableOn, Measure.restrict_restrict hD, inter_eq_left.mpr hs] at hi
  refine ⟨hi,?_⟩
  rw [L2.inner_def,integral_congr_ae he, integral_indicator hD, Measure.restrict_restrict hD, inter_eq_left.mpr hs]

/-- A compact-test comparison extends to every positive test in the energy closure.
Only square integrability of the actual weighted conductor source is required.
The conclusion controls a genuine energy-norm limit, even if its support meets the axis. -/
theorem poloidal_comparison_energy_tests {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hs : D ⊆ meridianHalf)
    {b H : ℝ × ℝ → ℝ} {g : MeridianL2} {u : PoloidalJet} (hu : RepresentsPoloidalJet H u)
    (hg : g =ᵐ[volume.restrict meridianHalf] fun x => Real.sqrt x.1 * D.indicator b x)
    (hcomp : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ meridianHalf →
      (∀ x, 0 ≤ φ x) → IntegrableOn (fun x => b x*φ x) D → (∫ x in D, b x*φ x) ≤ meridianForm H φ)
    {v : PoloidalJet} (hv : v ∈ positivePoloidalTests) :
    inner ℝ g (v 2) ≤ poloidalJetPair u v := by
  have hc : Continuous (poloidalJetPair u) := by
    unfold poloidalJetPair
    exact continuous_finsetSum _ (fun i _ => continuous_const.inner (continuous_apply i))
  have hclosed := isClosed_le (continuous_const.inner (continuous_apply (2 : Fin 3)) :
    Continuous (fun w : PoloidalJet => inner ℝ g (w 2))) hc
  apply closure_minimal _ hclosed hv
  rintro w ⟨φ,hd,hk,hsφ,hpos,hw⟩
  obtain ⟨hi,he⟩ := poloidal_source_pair hD hs hg hw
  change inner ℝ g (w 2) ≤ poloidalJetPair u w
  rw [he, poloidal_jet_pair_eq hu hw hsφ]
  exact hcomp φ hd hk hsφ hpos hi

/-- A bounded measurable scalar multiplier preserves meridional L² control. -/
theorem memLp_bounded_multiplier {X : Type*} [MeasurableSpace X] {μ : Measure X} {m f : X → ℝ}
    {M : ℝ} (hf : MemLp f 2 μ) (hm : AEStronglyMeasurable m μ) (hb : ∀ᵐ x ∂μ, |m x| ≤ M) :
    MemLp (fun x => m x*f x) 2 μ := by
  apply (hf.norm.const_mul M).mono' (hm.mul hf.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change |m x*f x| ≤ M*|f x|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Bounded conductor coefficients give an actual L² representative for the
comparison source in the angular pairing. This works up to the symmetry axis. -/
theorem exists_poloidal_source {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hs : D ⊆ meridianHalf)
    {R η₀ L : ℝ} (hR : 0 ≤ R) (hη : 0 < η₀) (hL : 0 ≤ L) (hrR : ∀ x ∈ D, x.1 ≤ R)
    {η a v : ℝ × ℝ → ℝ} (hmη : AEStronglyMeasurable η (volume.restrict D))
    (hma : AEStronglyMeasurable a (volume.restrict D)) (hmv : AEStronglyMeasurable v (volume.restrict D))
    (hco : ∀ᵐ x ∂volume.restrict D, η₀ ≤ η x ∧ |a x| ≤ L ∧ |v x| ≤ L)
    (d : ℝ) {H : ℝ × ℝ → ℝ} {u : PoloidalJet} (hu : RepresentsPoloidalJet H u) :
    ∃ g : MeridianL2, g =ᵐ[volume.restrict meridianHalf] fun x =>
      Real.sqrt x.1 * D.indicator (poloidalComparisonSource η a v d H) x := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict D
  let r := fun p : ℝ × ℝ => p.1
  have hrm : AEStronglyMeasurable r μ := continuous_fst.aestronglyMeasurable
  have hj (i : Fin 3) : MemLp (poloidalComponents H i) 2 μ :=
    ((memLp_congr_ae (hu i)).mp (Lp.memLp (u i))).mono_measure (Measure.restrict_mono_set volume hs)
  let m₁ := fun x => (d-a x)*r x^2/η x
  let m₂ := fun x => a x*r x^2/η x
  let m₃ := fun x => v x*r x/η x
  have hbounds : ∀ᵐ x ∂μ, |m₁ x| ≤ (|d|+L)*R^2/η₀ ∧ |m₂ x| ≤ L*R^2/η₀ ∧
      |m₃ x| ≤ L*R/η₀ := by
    filter_upwards [ae_restrict_mem hD,hco] with x hx hc
    have hr : 0 ≤ r x := (show 0 < x.1 from hs hx).le
    have hb := hrR x hx
    have hr₂ : r x^2 ≤ R^2 := (sq_le_sq₀ hr hR).2 hb
    have he := hη.trans_le hc.1
    have ha : |d-a x| ≤ |d|+L := (abs_sub _ _).trans (add_le_add le_rfl hc.2.1)
    simp only [m₁,m₂,m₃,abs_div,abs_mul,abs_of_pos he,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg (r x))]
    exact ⟨div_le_div₀ (by positivity) (mul_le_mul ha hr₂ (sq_nonneg _) (by positivity)) hη hc.1,
      div_le_div₀ (by positivity) (mul_le_mul hc.2.1 hr₂ (sq_nonneg _) hL) hη hc.1,
      div_le_div₀ (by positivity) (mul_le_mul hc.2.2 hb hr hL) hη hc.1⟩
  have h₁ := memLp_bounded_multiplier (m := m₁) (hj 2)
    (((aemeasurable_const.sub hma.aemeasurable).mul (hrm.aemeasurable.pow_const 2)).div hmη.aemeasurable).aestronglyMeasurable
    (hbounds.mono (fun _ h => h.1))
  have h₂ := memLp_bounded_multiplier (m := m₂) (hj 0)
    ((hma.aemeasurable.mul (hrm.aemeasurable.pow_const 2)).div hmη.aemeasurable).aestronglyMeasurable
    (hbounds.mono (fun _ h => h.2.1))
  have h₃ := memLp_bounded_multiplier (m := m₃) (hj 1)
    ((hmv.aemeasurable.mul hrm.aemeasurable).div hmη.aemeasurable).aestronglyMeasurable
    (hbounds.mono (fun _ h => h.2.2))
  let b := poloidalComparisonSource η a v d H
  have hQ : MemLp (fun x => Real.sqrt x.1*b x) 2 μ := by
    apply (memLp_congr_ae _).mp ((h₁.sub h₂).sub h₃)
    filter_upwards [ae_restrict_mem hD,hco] with x hx hc
    have hr : 0 < x.1 := hs hx
    change m₁ x*(H x/Real.sqrt x.1) - m₂ x*(Real.sqrt x.1*meridianD (1,0) H x) -
      m₃ x*(Real.sqrt x.1*meridianD (0,1) H x) = _
    dsimp only [b,poloidalComparisonSource,m₁,m₂,m₃,r]
    field_simp [Real.sqrt_ne_zero'.mpr hr, (hη.trans_le hc.1).ne']
    rw [Real.sq_sqrt hr.le]
    ring
  have hi := (memLp_indicator_iff_restrict (μ := volume) hD.nullMeasurableSet).2 hQ
  have hj' := hi.restrict meridianHalf
  refine ⟨hj'.toLp _, hj'.coeFn_toLp.trans (ae_of_all _ (fun x => ?_))⟩
  by_cases hx : x ∈ D <;> simp [hx,b]

/-- The global barrier acts on every positive energy test in the closure of the
smooth tests. The conductor source and the three barrier components are constructed
from the coefficient bounds and the geometry of the enclosing ball. -/
theorem exists_poloidal_energy_comparison {η₀ L R : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ k c rate : ℝ, 0 < k ∧ 0 < c ∧ 0 < rate ∧
    let H := fun p : ℝ × ℝ => transmissionBarrier k c p.1 p.2
    (∀ x ∈ meridianHalf, x.1^2+x.2^2 ≤ R^2 → weakPoloidalBarrier k x.1/2 ≤ H x) ∧
    ∃ u : PoloidalJet, RepresentsPoloidalJet H u ∧
    ∀ (D : Set (ℝ × ℝ)) (η a v : ℝ × ℝ → ℝ), MeasurableSet D →
      (∀ x ∈ D, x ∈ meridianHalf ∧ x.1^2+x.2^2 ≤ R^2) →
      AEStronglyMeasurable η (volume.restrict D) → AEStronglyMeasurable a (volume.restrict D) →
      AEStronglyMeasurable v (volume.restrict D) →
      (∀ᵐ x ∂volume.restrict D, η₀ ≤ η x ∧ |a x| ≤ L ∧ |v x| ≤ L) →
      ∃ g : MeridianL2, (g =ᵐ[volume.restrict meridianHalf] fun x =>
        Real.sqrt x.1 * D.indicator (poloidalComparisonSource η a v rate H) x) ∧
        ∀ w ∈ positivePoloidalTests, inner ℝ g (w 2) ≤ poloidalJetPair u w := by
  obtain ⟨k,c,d,hk,hc,hd,hfin,hlower,hcomp⟩ := exists_weak_transmission_barrier hη hL hR
  obtain ⟨u,hu⟩ := exists_poloidal_jet (transmissionBarrier_smooth hk hc) hfin
  refine ⟨k,c,d,hk,hc,hd,hlower,u,hu,?_⟩
  intro D η a v hD hdom hmη hma hmv hco
  have hs : D ⊆ meridianHalf := fun x hx => (hdom x hx).1
  have hb (x) (hx : x ∈ D) : x.1 ≤ R := by nlinarith only [(hdom x hx).2, sq_nonneg x.2,hR]
  obtain ⟨g,hg⟩ := exists_poloidal_source hD hs hR hη hL hb hmη hma hmv hco d hu
  exact ⟨g,hg,fun _ hw => poloidal_comparison_energy_tests hD hs hu hg
    (fun φ => hcomp D η a v φ hD hdom hco) hw⟩

end Cowling.Weak
