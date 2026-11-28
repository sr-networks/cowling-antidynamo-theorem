module
public import Cowling.WeakVariationalTorsion
public import Cowling.WeakPoloidalAmpere

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology
namespace Cowling.Weak

set_option maxHeartbeats 700000 in
/-- Cartesian integration by parts for curl accepts a compactly supported C¹ probe. -/
theorem curl_pair_C1 {f v : E 3 → E 3} (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport v) :
    (∫ x, inner ℝ (f x) (curl3 v x)) = ∫ x, inner ℝ (curl3 f x) (v x) := by
  let F := fun (i : Fin 3) (x : E 3) => f x i
  let V := fun (i : Fin 3) (x : E 3) => v x i
  have dF (i : Fin 3) : ContDiff ℝ 1 (F i) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp hf
  have dV (i : Fin 3) : ContDiff ℝ 1 (V i) := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.comp hv
  have sV (i : Fin 3) : HasCompactSupport (V i) := hs.comp_left (g := (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)) (map_zero _)
  have dp {u : E 3 → ℝ} (h : ContDiff ℝ 1 u) (i : Fin 3) : Continuous (spatialPartial i u) :=
    (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi (i j k : Fin 3) : Integrable (fun x => spatialPartial i (F j) x*V k x) :=
    ((dp (dF j) i).mul (dV k).continuous).integrable_of_hasCompactSupport (sV k).mul_left
  have hj (i j k : Fin 3) : Integrable (fun x => F j x*spatialPartial i (V k) x) :=
    ((dF j).continuous.mul (dp (dV k) i)).integrable_of_hasCompactSupport ((sV k).fderiv_apply ℝ _).mul_left
  have hpair (i j k : Fin 3) : (∫ x, F j x*spatialPartial i (V k) x) = -(∫ x, spatialPartial i (F j) x*V k x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi i j k) (hj i j k)
      (((dF j).continuous.mul (dV k).continuous).integrable_of_hasCompactSupport (sV k).mul_left)
      (fun x _ => (dF j).differentiable (by simp) x) (fun x _ => (dV k).differentiable (by simp) x)
  simp only [inner_eq_dot,dot,Fin.sum_univ_three,curl3]
  change (∫ x, F 0 x*(spatialPartial 1 (V 2) x-spatialPartial 2 (V 1) x)+
      F 1 x*(spatialPartial 2 (V 0) x-spatialPartial 0 (V 2) x)+F 2 x*(spatialPartial 0 (V 1) x-spatialPartial 1 (V 0) x)) =
    ∫ x, (spatialPartial 1 (F 2) x-spatialPartial 2 (F 1) x)*V 0 x+
      (spatialPartial 2 (F 0) x-spatialPartial 0 (F 2) x)*V 1 x+(spatialPartial 0 (F 1) x-spatialPartial 1 (F 0) x)*V 2 x
  simp only [mul_sub,sub_mul]
  have six (a b c d e f : E 3 → ℝ) (ha : Integrable a) (hb : Integrable b)
      (hc : Integrable c) (hd : Integrable d) (he : Integrable e) (hf : Integrable f) :
      (∫ x, a x-b x+(c x-d x)+(e x-f x)) = (∫ x,a x)-(∫ x,b x)+
        ((∫ x,c x)-(∫ x,d x))+((∫ x,e x)-(∫ x,f x)) := by
    change (∫ x, ((a-b+(c-d)+(e-f)) x)) = _
    rw [integral_add' ((ha.sub hb).add (hc.sub hd)) (he.sub hf),integral_add' (ha.sub hb) (hc.sub hd),
      integral_sub' ha hb,integral_sub' hc hd,integral_sub' he hf]
  rw [six _ _ _ _ _ _ (hj 1 0 2) (hj 2 0 1) (hj 2 1 0) (hj 0 1 2) (hj 0 2 1) (hj 1 2 0),
    six _ _ _ _ _ _ (hi 1 2 0) (hi 2 1 0) (hi 2 0 1) (hi 0 2 1) (hi 0 1 2) (hi 1 0 2)]
  simp only [hpair]
  ring

/-- The global weak curl identity passes to C¹ probes, including probes that cross
a vacuum interface. The two L² representatives specify the probe and its curl. -/
theorem graph_pair_C1 {G : Set (E 3)} {b j V K : Field} (hg : CurlGraph G b j)
    (ha : Axisymmetric b) {v : E 3 → E 3} (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v)
    (hV : V =ᵐ[volume] v) (hK : K =ᵐ[volume] curl3 v) :
    inner ℝ b K = inner ℝ j V := by
  let S := {p : Field × Field | inner ℝ p.1 K = inner ℝ p.2 V}
  have hclosed : IsClosed S := isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  change (b,j) ∈ S
  apply hclosed.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨f,l,hf,hl,hd,_,_,hc,hb,hj⟩ := approximate_toroidal_current hg ha (half_pos he)
  refine ⟨(hf.toLp f,hl.toLp l),?_,?_⟩
  · change inner ℝ (hf.toLp f) K = inner ℝ (hl.toLp l) V
    rw [L2.inner_def,L2.inner_def]
    have h₁ := integral_congr_ae ((hf.coeFn_toLp.and hK).mono (fun x h => congrArg₂ (inner ℝ) h.1 h.2))
    have h₂ := integral_congr_ae ((hl.coeFn_toLp.and hV).mono (fun x h => congrArg₂ (inner ℝ) (h.1.trans (hc x).symm) h.2))
    exact h₁.trans ((curl_pair_C1 (hd.of_le (by simp)) hv hs).trans h₂.symm)
  · rw [dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt (hb.trans_lt (half_lt_self he)) (hj.trans_lt (half_lt_self he))

/-- The scalar coefficient is the azimuthal potential divided by
radius. Its lift to physical space is continuous in the full energy norm. -/
def poloidalCoefficient : PoloidalJet →L[ℝ] ScalarField := by
  let A : PoloidalJet →L[ℝ] MeridianField := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => MeridianL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 => ![0,ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => MeridianL2) 2] i))
  exact (physicalComponent 2).comp (meridianFieldLift.comp A)

theorem poloidalCoefficient_ae (v : PoloidalJet) :
    poloidalCoefficient v =ᵐ[volume] fun x => v 2 (radiusHeight x)/Real.sqrt (radiusHeight x).1 := by
  let p : MeridianField := WithLp.toLp 2 ![0,v 2]
  have hp : poloidalCoefficient v = physicalComponent 2 (meridianLiftField p) := by
    change physicalComponent 2 (meridianFieldLift _) = _
    congr 2
  rw [hp]
  filter_upwards [physicalComponent_ae 2 (meridianLiftField p),meridianLiftField_ae p] with x hx hy
  rw [hx,hy]; rfl

/-- A compact C¹ meridian probe supported away from the axis can be written in
squared-radius coordinates with the same regularity and compact support. -/
theorem core_squared_profile {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ meridianHalf) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ EqOn (azimuthalProfile g) f meridianHalf := by
  let p := fun y : ℝ × ℝ => (Real.sqrt y.1,y.2)
  let g := fun y : ℝ × ℝ => f (p y)/Real.sqrt y.1
  have hp : Continuous p := (Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun y => ?_),?_,?_⟩
  · by_cases h : 0 < y.1
    · have hd : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => Real.sqrt y.1) y := contDiffAt_fst.sqrt h.ne'
      exact (hf.contDiffAt.comp y (hd.prodMk contDiffAt_snd)).div hd (Real.sqrt_pos.mpr h).ne'
    · have hn : p y ∉ tsupport f := fun hh => h (Real.sqrt_pos.mp (hs hh))
      have he := hp.continuousAt (isClosed_tsupport f |>.isOpen_compl.mem_nhds hn)
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with z hz
      simp [g,image_eq_zero_of_notMem_tsupport hz]
  · let F := fun z : ℝ × ℝ => (z.1^2,z.2)
    apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image (show Continuous F by dsimp [F]; fun_prop))
    intro y hy
    have h : f (p y) ≠ 0 := fun hh => hy (by simp [g,hh])
    have hpos : 0 < Real.sqrt y.1 := hs (subset_tsupport f h)
    exact ⟨p y,subset_tsupport f h,Prod.ext (Real.sq_sqrt (Real.sqrt_pos.mp hpos).le) rfl⟩
  · intro y hy
    have hr : 0 < y.1 := hy
    simp [azimuthalProfile,radialProfile,g,p,Real.sqrt_sq hr.le]; field_simp

theorem curl_generator_mul {p : E 3 → ℝ} (hp : Differentiable ℝ p) (x : E 3) :
    curl3 (fun y => p y • rotationGenerator y) x =
      !₂[-x 0*spatialPartial 2 p x,-x 1*spatialPartial 2 p x,
        2*p x+x 0*spatialPartial 0 p x+x 1*spatialPartial 1 p x] := by
  have hd (i k : Fin 3) : spatialPartial i (fun y => p y*y k) x =
      p x*(if k=i then 1 else 0)+x k*spatialPartial i p x := by
    have h := ((hp x).hasFDerivAt.fun_mul (EuclideanSpace.proj k : E 3 →L[ℝ] ℝ).hasFDerivAt).fderiv
    change fderiv ℝ (fun y : E 3 => p y*y k) x = _ at h
    simp [spatialPartial,h,EuclideanSpace.single,eq_comm]
  have hn : (fun y => (p y • rotationGenerator y) 0) = -(fun y : E 3 => p y*y 1) := by
    funext y; change p y*(-y 1) = -(p y*y 1); ring
  have h1 : (fun y => (p y • rotationGenerator y) 1) = fun y => p y*y 0 := rfl
  have h2 : (fun y => (p y • rotationGenerator y) 2) = 0 := by funext y; change p y*0=0; simp
  have hneg (i) (a : E 3 → ℝ) : spatialPartial i (-a) x = -spatialPartial i a x := by unfold spatialPartial; rw [fderiv_neg]; rfl
  unfold curl3
  rw [hn,h1,h2]; simp only [hneg,hd]
  ext i; fin_cases i <;> simp [spatialPartial]; ring

/-- Every compact energy-core jet gives a C¹ physical azimuthal vector probe
with its actual cylindrical curl and its global scalar coefficient. -/
theorem poloidal_core_physical {v : poloidalEnergySpace} (hcore : v.val ∈ poloidalTestCore) :
    ∃ P : E 3 → E 3, ContDiff ℝ 1 P ∧ HasCompactSupport P ∧
      (cylindricalCurl v =ᵐ[volume] curl3 P) ∧
      (P =ᵐ[volume] fun x => poloidalCoefficient v.val x • rotationGenerator x) := by
  obtain ⟨f,hf,hk,hs,hw⟩ := hcore
  obtain ⟨g,hd,hK,he⟩ := core_squared_profile hf hk hs
  have hrep : RepresentsPoloidalJet (azimuthalProfile g) v.val := by
    intro i
    filter_upwards [hw i,ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy hmem
    have hloc := he.eventuallyEq_of_mem (isOpen_meridianHalf.mem_nhds hmem)
    rw [hy]
    fin_cases i <;> simp [poloidalComponents,meridianD,hloc.fderiv_eq,he hmem]
  let P := fun x => meridianLift g x • rotationGenerator x
  have hp : ContDiff ℝ 1 (meridianLift g) := hd.comp (show ContDiff ℝ 1 squareCoordinates by unfold squareCoordinates rhoSquared3; fun_prop)
  have hP : ContDiff ℝ 1 P := hp.smul (by apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> dsimp [rotationGenerator] <;> fun_prop)
  have hPk : HasCompactSupport P := (radialProfile_compact hK).2.smul_right
  have hcurl : cylindricalCurl v =ᵐ[volume] curl3 P := by
    filter_upwards [cylindricalCurl_profile_ae (hd.differentiable (by simp)) hrep] with x hx
    have h := meridianLift_partial (hd.differentiable (by simp)) x
    rw [hx,curl_generator_mul (hp.differentiable (by simp)),h.1,h.2.1,h.2.2]
    ext i; fin_cases i <;> simp [rhoSquared3]; ring
  have hcoef : poloidalCoefficient v.val =ᵐ[volume] meridianLift g := by
    filter_upwards [poloidalCoefficient_ae v.val,radiusHeight_quasi.ae (hrep 2),
      radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx hy hpos
    let y := radiusHeight x
    have h : 0 < y.1 := hpos
    have hr : y.1^2 = rhoSquared3 x := Real.sq_sqrt (rhoSquared3_nonneg x)
    change v.val 2 y = y.1*g (y.1^2,y.2)/Real.sqrt y.1 at hy
    change poloidalCoefficient v.val x = v.val 2 y/Real.sqrt y.1 at hx
    rw [hx,hy,hr]
    change _ = g (rhoSquared3 x,y.2)
    field_simp [(Real.sqrt_pos.mpr h).ne']; ring_nf; rw [Real.sq_sqrt h.le]; ring
  exact ⟨P,hP,hPk,hcurl,hcoef.mono (fun x hx => by dsimp [P]; rw [hx])⟩

/-- The weak Ampère identity holds for every finite-energy poloidal probe.
Its physical vector potential is restricted to the conductor only on the current
side of the identity. The curl pairing still includes every vacuum component. -/
theorem energy_poloidal_ampere {G : Set (E 3)} (geo : Geometry G) {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) (v : poloidalEnergySpace) :
    inner ℝ b (cylindricalCurl v) = inner ℝ j
      (boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded (poloidalCoefficient v.val)) := by
  let V := (boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded).comp poloidalCoefficient
  let S := {w : PoloidalJet | inner ℝ b (meridianFieldLift (meridionalCurlMap w)) = inner ℝ j (V w)}
  have hclosed : IsClosed S := isClosed_eq (continuous_const.inner (meridianFieldLift.continuous.comp meridionalCurlMap.continuous))
    (continuous_const.inner V.continuous)
  change v.val ∈ S
  apply closure_minimal _ hclosed v.property
  rintro w ⟨f,hf,hk,hs,hw⟩
  let v' : poloidalEnergySpace := ⟨w,poloidalTestCore.le_topologicalClosure ⟨f,hf,hk,hs,hw⟩⟩
  obtain ⟨P,hP,hPk,hcurl,hcoef⟩ := poloidal_core_physical (v := v') ⟨f,hf,hk,hs,hw⟩
  let hi := hP.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hPk
  change inner ℝ b (cylindricalCurl v') = inner ℝ j (V w)
  rw [graph_pair_C1 hg ha hP hPk hi.coeFn_toLp hcurl,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp,boundedAzimuthalLift_ae geo.isOpen.measurableSet geo.bounded (poloidalCoefficient w),
    hcoef,(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hg.vacuum] with x hx hy hz hv
  change V w x = _ at hy
  by_cases h : x ∈ G
  · rw [hx,hy,indicator_of_mem h]; exact congrArg (inner ℝ _) hz
  · rw [hv h]; simp

/-- On each good solution time the actual conductor current tests against the
positive part of either signed potential above a barrier across every interface. -/
theorem solution_positive_part_current {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (sign : ℝ) (H : poloidalEnergySpace),
        let y := sign • (u t).val-H.val
        let p := positivePoloidalJet y
        p ∈ positivePoloidalTests ∧
          2*Real.pi*(poloidalJetPair p p+poloidalJetPair H.val p) =
            sign*inner ℝ (J t) (boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded (poloidalCoefficient p)) := by
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  refine ⟨fun t => P (B t),P.continuous.comp_continuousOn sol.continuous,?_⟩
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with t hg ht
  intro s H
  let y := s • (P (B t)).val-H.val
  let p := positivePoloidalJet y
  have hy := poloidal_difference_positive_test (poloidalEnergySpace.smul_mem s (P (B t)).property) H.property
  have hsub : positivePoloidalTests ⊆ signedPoloidalTests := closure_mono (by
    rintro q ⟨f,hd,hk,hs,_,hq⟩; exact ⟨f,hd,hk,hs,hq⟩)
  have hp : p ∈ poloidalEnergySpace := hsub hy.1
  let v : poloidalEnergySpace := ⟨p,hp⟩
  have e := energy_poloidal_ampere geo hg (solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht) v
  rw [←hP (B t),cylindricalCurl_pair] at e
  refine ⟨hy.1,?_⟩
  have pair : poloidalJetPair y p = s*poloidalJetPair (P (B t)).val p-poloidalJetPair H.val p := by
    simp [poloidalJetPair,y,inner_sub_left,real_inner_smul_left,Finset.mul_sum,Finset.sum_sub_distrib]
  have htest : poloidalJetPair y p = poloidalJetPair p p := hy.2
  change 2*Real.pi*poloidalJetPair (P (B t)).val p = _ at e
  rw [←e,←htest,pair]; ring

end Cowling.Weak
