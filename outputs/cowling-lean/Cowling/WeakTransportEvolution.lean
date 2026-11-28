module

public import Cowling.WeakTransportPair

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- At almost every time the weak equation gives a Gronwall bound on the
positive excess tested with the inverse diffusivity. The spatial weight and
the signed barrier amplitude may be chosen separately at each such time. -/
theorem solution_poloidal_excess_estimate {G : Set (E 3)} (geo : Geometry G) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ k c rate C : ℝ, ∃ H : poloidalEnergySpace, 0 < k ∧ 0 < c ∧ 0 < rate ∧ 0 ≤ C ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val ∧
      (∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p) ∧
      ∀ {M : ℝ} {v : Coefficients}, a ≤ M → Admissible G v a M L →
      ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (u : poloidalEnergySpace), cylindricalCurl u = meridionalProjection (B t) →
      ∀ (w : PoloidalDiffusionScale) (d : ℝ), a ≤ d →
      (∀ᵐ x ∂volume.restrict G, v.eta (t,x)*(w.value (squareCoordinates x))^2 = d) →
      ∀ (sign m : ℝ), 0 ≤ m →
        let S := w.pivotMap G
        let R := poloidalRestriction geo
        let P := Lp.posPart (S (sign • R u.val-m • R H.val))
        inner ℝ P (S (sign • poloidalTimeSource geo v B J t+(rate*m) • R H.val)) ≤ C*‖P‖^2 := by
  obtain ⟨k,c,rate,H,g,hk,hc,ht,hrep,hcomp,hg⟩ := geometry_poloidal_transport_barrier geo ha hL
  obtain ⟨R,hR,hr⟩ := poloidalConductor_radius geo
  have hrad (x : E 3) (hx : x ∈ G) : (radiusHeight x).1 ≤ R := by
    by_cases hpos : 0 < (radiusHeight x).1
    · have h := hr _ ((poloidal_conductor_iff geo hpos).mpr hx)
      exact (sq_le_sq₀ hpos.le hR).mp (by linarith only [h,sq_nonneg (radiusHeight x).2])
    · exact (le_of_not_gt hpos).trans hR
  have hH : ∀ᵐ y ∂volume.restrict meridianHalf, 0 ≤ H.val 2 y := by
    filter_upwards [hrep 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy hh
    have hpos : 0 < y.1 := hh
    have hp : 0 < weakPoloidalBarrier k y.1 := div_pos (Real.rpow_pos_of_pos (baseBarrier_pos hk hpos) _) hpos
    have hq : 0 < exteriorProfile c y.1 y.2 := by unfold exteriorProfile; positivity
    change H.val 2 y = transmissionBarrier k c y.1 y.2/Real.sqrt y.1 at hy
    exact hy.symm ▸ (div_nonneg (parallelSum_bounds hp hq).1.le (Real.sqrt_nonneg _))
  let C := poloidalTransportCost a L R
  refine ⟨k,c,rate,C,H,hk,hc,ht,by dsimp [C,poloidalTransportCost]; positivity,hrep,fun p hp => (hcomp p hp).1,?_⟩
  intro M v hM hv B J sol hsym
  filter_upwards [sol.graph,conductorEmf_ae geo ha hL hv B J,hv.2.2.2.2.2.2,ae_restrict_mem measurableSet_Ici]
    with t hgraph he hco ht₀
  intro u hu w d hd hdif sign m hm
  let z := sign • u.val-m • H.val
  let p := positivePoloidalJet z
  let S := w.pivotMap G
  let F := conductorProbeLift geo.isOpen.measurableSet
  let P := poloidalRestriction geo p
  let Q := poloidalRestriction geo H.val
  let e := poloidalTimeSource geo v B J t
  have hpos : Lp.posPart (S (sign • poloidalRestriction geo u.val-m • Q)) = S P := by
    rw [w.posPart]
    congr 1
    change _ = poloidalRestriction geo (positivePoloidalJet z)
    rw [poloidalRestriction_posPart]; simp [z,Q]
  obtain ⟨hptest,hcur⟩ := poloidal_barrier_current geo hgraph (solution_preserves_initial_symmetry geo ha hM hL hv sol hsym ht₀) hu H sign m
  have hpair := poloidal_transport_pair_estimate geo v t (B t) (J t) (conductorEmf G v B J t) u H g w ha hL ht.le hm hrad hu hH hg he
    (hdif.and (hco.mono (fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩))) (s := sign)
  have hE : 0 ≤ poloidalJetPair p p := Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)
  obtain ⟨hHpos,hg'⟩ := hcomp p hptest
  have hpi : 0 ≤ 2*Real.pi := by positivity
  have hbudget : a*(2*Real.pi)*poloidalJetPair p p+(m*a)*(2*Real.pi)*inner ℝ g (p 2) ≤
      (d*sign)*inner ℝ (J t) (F P) := by
    change (2*Real.pi)*(poloidalJetPair p p+m*poloidalJetPair H.val p) = sign*inner ℝ (J t) (F P) at hcur
    have h₁ := mul_le_mul_of_nonneg_right hd (mul_nonneg hpi hE)
    have h₂ := mul_le_mul_of_nonneg_right hd (mul_nonneg hm (mul_nonneg hpi hHpos))
    have h₃ := mul_le_mul_of_nonneg_left hg' (mul_nonneg (mul_nonneg hm ha.le) hpi)
    nlinarith only [h₁,h₂,h₃,congrArg (d*·) hcur]
  change inner ℝ (Lp.posPart (S (sign • poloidalRestriction geo u.val-m • Q))) (S (sign • e+(rate*m) • Q)) ≤ _
  rw [hpos,map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hpow : inner ℝ (S P) (S e) = inner ℝ (F (S (S P))) (conductorEmf G v B J t) := by
    rw [w.inner_pair]; exact ContinuousLinearMap.adjoint_inner_right ..
  change sign*inner ℝ (F (S (S P))) _+(d*sign)*inner ℝ (J t) (F P)+(rate*m)*inner ℝ (S P) (S Q) ≤
    a*(2*Real.pi)*poloidalJetPair p p+(m*a)*(2*Real.pi)*inner ℝ g (p 2)+C*‖S P‖^2 at hpair
  rw [hpow]; linarith only [hpair,hbudget]

/-- A fixed spatial multiplier removes the diffusivity from the conductor time
pairing on this interval. The velocity can be any admissible meridional flow. -/
def PoloidalDiffusionScale.FactorsOn (w : PoloidalDiffusionScale) (G : Set (E 3)) (v : Coefficients) (a s T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc s T), ∃ d ≥ a, ∀ᵐ x ∂volume.restrict G, v.eta (t,x)*(w.value (squareCoordinates x))^2 = d

/-- On an interval with a fixed spatial diffusivity profile both signed
orderings propagate from the initial time for every admissible velocity. -/
theorem transport_order_on_profile {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ k c rate : ℝ, ∃ H : poloidalEnergySpace, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val ∧
      (∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p) ∧
      ∀ {v : Coefficients}, Admissible G v a M L → ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧ (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
        ∀ (s T sign A : ℝ), 0 ≤ s → s ≤ T → 0 ≤ A → ∀ w : PoloidalDiffusionScale, w.FactorsOn G v a s T →
        let R := poloidalRestriction geo
        positiveEnergy (sign • R (u s).val-A • R H.val) = 0 →
        positiveEnergy (sign • R (u T).val-(A*Real.exp (-rate*(T-s))) • R H.val) = 0 := by
  obtain ⟨k,c,rate,C,H,hk,hc,hr,_hC,hrep,hform,hpow⟩ := solution_poloidal_excess_estimate geo ha hL
  refine ⟨k,c,rate,H,hk,hc,hr,hrep,hform,?_⟩
  intro v hv B J sol hsym
  obtain ⟨u,huc,hcurl,hu⟩ := solution_identified_poloidal_evolution geo ha hM hL hv sol hsym
  refine ⟨u,huc,hcurl,?_⟩
  intro s T sign A hs hT hA w hdiff
  dsimp only
  intro hinit
  rcases eq_or_lt_of_le hT with rfl|hst
  · simpa using hinit
  let R := poloidalRestriction geo
  let q := fun t => R (u t).val
  let e := poloidalTimeSource geo v B J
  let S := w.pivotMap G
  let m := fun t => A*Real.exp (-rate*(t-s))
  let z := fun t => S (sign • q t)-m t • S (R H.val)
  let E := fun t => positiveEnergy (z t)
  have hT₀ := hs.trans_lt hst
  have hm : ContDiff ℝ 1 m := by dsimp [m]; fun_prop
  have hm' t : HasDerivAt m (-rate*m t) t := by
    have h := ((((hasDerivAt_id' t).sub_const s).const_mul (-rate)).exp.const_mul A)
    convert h using 1; dsimp [m]; ring
  have hI : Ioc s T ⊆ Ici 0 := fun _ h => hs.trans h.1.le
  have hsub : uIcc s T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT,uIcc_of_le hT₀.le]; exact Icc_subset_Icc_left hs
  obtain ⟨_,haq,hder⟩ := hu T hT₀
  change AbsolutelyContinuousOnInterval q 0 T at haq
  change ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt q (e t) t at hder
  have hds : ∀ᵐ t ∂volume.restrict (Ioc s T), HasDerivAt (fun l => S (sign • q l)) (S (sign • e t)) t := by
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left (b := T) hs) (le_refl volume)) hder] with t ht'
    exact S.hasFDerivAt.comp_hasDerivAt _ (ht'.const_smul sign)
  have hac : AbsolutelyContinuousOnInterval E s T :=
    (unaveraged_positive_energy hT (S.lipschitzWith.comp_absolutelyContinuousOnInterval ((haq.mono hsub).const_smul sign))
      hds (S (R H.val)) hm).1
  have hp := hpow hM hv sol hsym
  have hsign : ∀ᵐ t ∂volume.restrict (Icc s T), deriv E t+(-2*C)*E t ≤ 0 := by
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hds,ae_mono (Measure.restrict_mono hI (le_refl volume)) hp,hdiff,ae_restrict_mem measurableSet_Ioc]
      with t hd hsp hprof hmem
    obtain ⟨d,hd₀,hd'⟩ := hprof
    have he := ((positiveEnergy_hasFDerivAt _).comp_hasDerivAt t (hd.sub ((hm' t).smul_const (S (R H.val))))).deriv
    change deriv E t = inner ℝ (Lp.posPart (z t)) (S (sign • e t)-(-rate*m t) • S (R H.val)) at he
    have ht' := hsp (u t) (hcurl t (hI hmem)) w d hd₀ hd' sign (m t) (mul_nonneg hA (Real.exp_pos _).le)
    have hval : S (sign • q t-m t • R H.val) = z t := by simp [z]
    change inner ℝ (Lp.posPart (S (sign • q t-m t • R H.val))) (S (sign • e t+(rate*m t) • R H.val)) ≤ _ at ht'
    rw [hval,map_add] at ht'
    rw [he,neg_mul,neg_smul,sub_neg_eq_add]
    change _+(-2*C)*(‖Lp.posPart (z t)‖^2/2) ≤ 0
    simp only [map_smul] at ht' ⊢
    linarith only [ht']
  have heq t : E t = positiveEnergy (S (sign • q t-m t • R H.val)) := by simp [E,z]
  have he0 : E s = 0 := by
    rw [heq,w.energy_zero]; simpa [q,m,R] using hinit
  have hend := ac_damped_comparison (D := E) (H := fun _ => (0:ℝ)) (κ := -2*C) hT hac
    ((LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
    he0.le (hsign.mono (fun _ h => by simpa using h))
  have hlast := le_antisymm hend (show 0 ≤ E T by dsimp [E,positiveEnergy]; positivity)
  rw [heq,w.energy_zero] at hlast
  exact hlast

end Cowling.Weak
