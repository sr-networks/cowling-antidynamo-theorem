module

public import Cowling.WeakCylindrical
public import Cowling.WeakMeridianPotential

@[expose] public section

/-! The recovered energy potential satisfies the global scalar Ampère identity
on compact smooth azimuthal tests, including tests meeting the axis or any interface. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

def radialProfile (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := g (p.1^2,p.2)

def azimuthalProfile (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := p.1*radialProfile g p

/-- Both the planar profile and its physical lift have compact support. -/
theorem radialProfile_compact {g : ℝ × ℝ → ℝ} (hk : HasCompactSupport g) :
    HasCompactSupport (radialProfile g) ∧ HasCompactSupport (meridianLift g) := by
  obtain ⟨M,hM⟩ := hk.isCompact.isBounded.exists_norm_le
  let R := max M 0+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hb (s z : ℝ) (h : g (s,z) ≠ 0) : s ≤ max M 0 ∧ |z| ≤ max M 0 := by
    have hp := (hM (s,z) (subset_tsupport _ h)).trans (le_max_left M 0)
    exact ⟨(le_abs_self s).trans ((norm_fst_le (s,z)).trans hp),(norm_snd_le (s,z)).trans hp⟩
  constructor
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-R,-R)) (b := (R,R)))
    intro p hp
    obtain ⟨hr,hz⟩ := hb _ _ hp
    have hR' : max M 0 ≤ R := by dsimp [R]; linarith
    have H : |p.1| ≤ R := by
      apply (sq_le_sq₀ (abs_nonneg _) hR.le).mp
      rw [sq_abs]
      dsimp [R]; nlinarith only [hr,sq_nonneg (max M 0),le_max_right M 0]
    exact ⟨⟨(abs_le.mp H).1,(abs_le.mp (hz.trans hR')).1⟩,(abs_le.mp H).2,(abs_le.mp (hz.trans hR')).2⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 3) (Real.sqrt (max M 0+(max M 0)^2)))
    intro x hx
    obtain ⟨hr,hz⟩ := hb _ _ hx
    rw [Metric.mem_closedBall,dist_zero_right,←Real.sqrt_sq (norm_nonneg x)]
    apply Real.sqrt_le_sqrt; rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact add_le_add hr ((sq_abs (x 2)).symm.le.trans ((sq_le_sq₀ (abs_nonneg _) (le_max_right _ _)).2 hz))

def physicalProfileTest {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) : Test ℝ :=
  ⟨meridianLift g,hg.comp (show ContDiff ℝ ∞ (fun x : E 3 => (rhoSquared3 x,x 2)) by unfold rhoSquared3; fun_prop),
    (radialProfile_compact hk).2,subset_univ _⟩

theorem azimuthalProfile_derivatives {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    meridianD (1,0) (azimuthalProfile g) p = radialProfile g p+2*p.1^2*radialProfile (meridianD (1,0) g) p ∧
    meridianD (0,1) (azimuthalProfile g) p = p.1*radialProfile (meridianD (0,1) g) p := by
  have hm := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  have hf := (hg _).hasFDerivAt.comp p (hm.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)))
  have hh := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).fun_mul hf).fderiv
  change fderiv ℝ (azimuthalProfile g) p = _ at hh
  have hd : (2*p.1,(0:ℝ)) = (2*p.1) • ((1,0) : ℝ × ℝ) := by simp
  simp [meridianD,hh,radialProfile,Function.comp_apply]
  rw [hd,map_smul]; simp; ring

/-- A smooth compact physical azimuthal test has a signed cylindrical energy jet.
The scalar coefficient may take a nonzero value on the symmetry axis. -/
theorem smooth_azimuthal_jet {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    ∃ v : poloidalEnergySpace, RepresentsPoloidalJet (azimuthalProfile g) v.val := by
  let f := azimuthalProfile g
  have hf : ContDiff ℝ ∞ f := contDiff_fst.mul (hg.comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1^2,p.2)) by fun_prop))
  have hs := (radialProfile_compact hk).1
  have hfs : HasCompactSupport f := hs.mul_left
  let μ := (volume : Measure (ℝ × ℝ)).restrict meridianHalf
  have hgrad (d : ℝ × ℝ) : MemLp (fun p => Real.sqrt p.1*meridianD d f p) 2 μ :=
    (((Real.continuous_sqrt.comp continuous_fst).mul
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).memLp_of_hasCompactSupport
        (hfs.fderiv_apply ℝ d).mul_left).restrict _
  have hrad : Continuous (radialProfile g) := hg.continuous.comp (show Continuous (fun p : ℝ × ℝ => (p.1^2,p.2)) by fun_prop)
  have hang : MemLp (fun p => Real.sqrt p.1*radialProfile g p) 2 μ :=
    (((Real.continuous_sqrt.comp continuous_fst).mul hrad).memLp_of_hasCompactSupport hs.mul_left).restrict _
  have hm (i : Fin 3) : MemLp (poloidalComponents f i) 2 μ := by
    fin_cases i
    · exact hgrad _
    · exact hgrad _
    · apply (memLp_congr_ae _).mp hang
      filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with p hp
      have hr : 0 < p.1 := hp
      change Real.sqrt p.1*radialProfile g p = p.1*radialProfile g p/Real.sqrt p.1
      apply (eq_div_iff (Real.sqrt_ne_zero'.mpr hr)).2
      nlinarith only [congrArg (fun a => a*radialProfile g p) (Real.sq_sqrt hr.le)]
  let u : PoloidalJet := fun i => (hm i).toLp _
  have hu : RepresentsPoloidalJet f u := fun i => (hm i).coeFn_toLp
  exact ⟨⟨u,smooth_poloidal_energy_density (hf.of_le (by norm_num)).contDiffOn hu⟩,hu⟩

/-- The physical curl of a cylindrical energy jet has its azimuthal profile
formula already for differentiable scalar profiles. -/
theorem cylindricalCurl_profile_ae {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    {v : poloidalEnergySpace} (hv : RepresentsPoloidalJet (azimuthalProfile g) v.val) :
    cylindricalCurl v =ᵐ[volume] fun x => !₂[-x 0*meridianLift (meridianD (0,1) g) x,
      -x 1*meridianLift (meridianD (0,1) g) x,2*meridianLift g x+2*rhoSquared3 x*meridianLift (meridianD (1,0) g) x] := by
  let j := v.val
  let b := meridionalCurl j
  have h0 : (b 0 : MeridianL2) =ᵐ[volume.restrict meridianHalf] fun p => -j 1 p := Lp.coeFn_neg (j 1)
  have h1 : (b 1 : MeridianL2) =ᵐ[volume.restrict meridianHalf] fun p => j 0 p+j 2 p := Lp.coeFn_add (j 0) (j 2)
  filter_upwards [meridianLiftField_ae b,radiusHeight_quasi.ae h0,radiusHeight_quasi.ae h1,
    radiusHeight_quasi.ae (hv 0),radiusHeight_quasi.ae (hv 1),radiusHeight_quasi.ae (hv 2),
    radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hl hbr hbz hjr hjz hvv hx
  let p := radiusHeight x
  have hpos : 0 < p.1 := hx
  have hrho : p.1^2 = rhoSquared3 x := Real.sq_sqrt (by unfold rhoSquared3; positivity)
  have hcomp (f : ℝ × ℝ → ℝ) : radialProfile f p = meridianLift f x := congrArg (fun s => f (s,x 2)) hrho
  have hf := azimuthalProfile_derivatives hg p
  change meridianLiftField b x = _
  rw [hl]
  change j 0 p = Real.sqrt p.1*meridianD (1,0) (azimuthalProfile g) p at hjr
  change j 1 p = Real.sqrt p.1*meridianD (0,1) (azimuthalProfile g) p at hjz
  change j 2 p = (p.1*radialProfile g p)/Real.sqrt p.1 at hvv
  change b 0 p = -j 1 p at hbr
  change b 1 p = j 0 p+j 2 p at hbz
  change !₂[x 0/p.1*b 0 p/Real.sqrt p.1,x 1/p.1*b 0 p/Real.sqrt p.1,b 1 p/Real.sqrt p.1] = _
  rw [hbr,hbz,hjr,hjz,hvv,hf.1,hf.2,hcomp g,hcomp _,hcomp _,hrho]
  ext i
  fin_cases i <;> simp <;> field_simp [hpos.ne',Real.sqrt_ne_zero'.mpr hpos]
  ring_nf
  rw [Real.sq_sqrt hpos.le]
  ring

/-- On these tests the physical field used for energy recovery is exactly the
Cartesian curl of the azimuthal vector test used in the global weak equation. -/
theorem cylindricalCurl_smooth_test {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {v : poloidalEnergySpace} (hv : RepresentsPoloidalJet (azimuthalProfile g) v.val) :
    cylindricalCurl v = azimuthalCurlField (physicalProfileTest hg hk) := by
  let φ := physicalProfileTest hg hk
  have hphys := meridianLift_partial (hg.differentiable (by simp))
  apply Lp.ext
  filter_upwards [cylindricalCurl_profile_ae (hg.differentiable (by simp)) hv,azimuthalCurlField_ae φ] with x hx hy
  rw [hx,hy,horizontalEuler_apply]
  change _ = !₂[-x 0*spatialPartial 2 (meridianLift g) x,-x 1*spatialPartial 2 (meridianLift g) x,
    2*meridianLift g x+(x 0*spatialPartial 0 (meridianLift g) x+x 1*spatialPartial 1 (meridianLift g) x)]
  rw [(hphys x).1,(hphys x).2.1,(hphys x).2.2]
  ext i; fin_cases i <;> simp [rhoSquared3]; ring

/-- The same energy potential has admissible positive parts and satisfies the
global Ampère identity for the original current on all compact smooth azimuthal tests. -/
theorem solution_energy_potential_ampere {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧
      (∀ t v, inner ℝ (cylindricalCurl (u t)) (cylindricalCurl v) = inner ℝ (B t) (cylindricalCurl v)) ∧
      (∃ H : PoloidalJet, RepresentsPoloidalJet (fun p => transmissionBarrier k d p.1 p.2) H ∧
        ∀ t a : ℝ, positivePoloidalJet ((u t).val-a • H) ∈ positivePoloidalTests) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g),
        ∃ v : poloidalEnergySpace, RepresentsPoloidalJet (azimuthalProfile g) v.val ∧
          2*Real.pi*poloidalJetPair (u t).val v.val = inner ℝ (J t) (testField (azimuthalTest (physicalProfileTest hg hK))) := by
  obtain ⟨u,hc,hu,H,hH,hpos⟩ := solution_cylindrical_energy_potential sol hk hd
  refine ⟨u,hc,fun t => (hu t).2,⟨H,hH,fun t a => (hpos t a).1⟩,?_⟩
  filter_upwards [sol.graph] with t ht
  intro g hg hK
  obtain ⟨v,hv⟩ := smooth_azimuthal_jet hg hK
  refine ⟨v,hv,?_⟩
  rw [←cylindricalCurl_pair,(hu t).2,cylindricalCurl_smooth_test hg hK hv]
  exact (curlGraph_iff_hilbert_tests.mp ht).2.1 _
/-- The spatial barrier inequality applies to the positive part of the recovered
solution potential above any real multiple of the barrier. The conductor source
has the coefficient bounds and normalization of the global transmission problem. -/
theorem solution_positive_part_barrier_comparison {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {η₀ L R : ℝ} (hη : 0 < η₀) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ k d rate : ℝ, 0 < k ∧ 0 < d ∧ 0 < rate ∧
      ∃ (u : ℝ → poloidalEnergySpace) (H : PoloidalJet), ContinuousOn u (Ici 0) ∧
        (∀ t v, inner ℝ (cylindricalCurl (u t)) (cylindricalCurl v) = inner ℝ (B t) (cylindricalCurl v)) ∧
        RepresentsPoloidalJet (fun p => transmissionBarrier k d p.1 p.2) H ∧
        ∀ (D : Set (ℝ × ℝ)) (η a v : ℝ × ℝ → ℝ), MeasurableSet D →
          (∀ x ∈ D, x ∈ meridianHalf ∧ x.1^2+x.2^2 ≤ R^2) →
          AEStronglyMeasurable η (volume.restrict D) → AEStronglyMeasurable a (volume.restrict D) →
          AEStronglyMeasurable v (volume.restrict D) →
          (∀ᵐ x ∂volume.restrict D, η₀ ≤ η x ∧ |a x| ≤ L ∧ |v x| ≤ L) →
          ∃ g : MeridianL2, (g =ᵐ[volume.restrict meridianHalf] fun x => Real.sqrt x.1 *
            D.indicator (poloidalComparisonSource η a v rate (fun p => transmissionBarrier k d p.1 p.2)) x) ∧
            ∀ t b : ℝ, let w := positivePoloidalJet ((u t).val-b • H)
              w ∈ positivePoloidalTests ∧ inner ℝ g (w 2) ≤ poloidalJetPair H w ∧
                poloidalJetPair ((u t).val-b • H) w = poloidalJetPair w w := by
  obtain ⟨k,d,rate,hk,hd,hr,_,H,hH,hcomp⟩ := exists_poloidal_energy_comparison hη hL hR
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  have hHs := smooth_poloidal_energy_density ((transmissionBarrier_smooth hk hd).of_le (by norm_num)) hH
  refine ⟨k,d,rate,hk,hd,hr,fun t => P (B t),H,P.continuous.comp_continuousOn sol.continuous,fun t => hP _,hH,?_⟩
  intro D η a v hD hdom hmη hma hmv hco
  obtain ⟨g,hg,hb⟩ := hcomp D η a v hD hdom hmη hma hmv hco
  refine ⟨g,hg,fun t b => ?_⟩
  have h := poloidal_difference_positive_test (P (B t)).property (poloidalEnergySpace.smul_mem b hHs)
  exact ⟨h.1,hb _ h.1,h.2⟩

end Cowling.Weak
