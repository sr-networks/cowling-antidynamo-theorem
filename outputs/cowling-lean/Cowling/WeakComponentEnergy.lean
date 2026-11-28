module
public import Cowling.WeakAngularExtension
public import Cowling.WeakPoloidalIdentification
public import Cowling.WeakVariationalFlux

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Cowling.Weak

theorem meridional_azimuthal_inner (x b v : E 3) :
    inner ℝ (b-azimuthalPart x b) (azimuthalPart x v) = 0 := by
  simp only [azimuthalPart,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    inner_unitCavityField,real_inner_self_eq_norm_sq,unitCavityField_norm_sq,div_eq_mul_inv,sub_self]

theorem component_inner_orthogonal (b v : Field) :
    inner ℝ (meridionalProjection b) (azimuthalProjection v) = 0 := by
  rw [L2.inner_def]; apply integral_eq_zero_of_ae
  filter_upwards [meridionalProjection_ae b,azimuthalProjection_ae v] with x hb hv
  change inner ℝ _ _ = 0; rw [hb,hv,meridional_azimuthal_inner]

theorem azimuthal_projection_fixed (b : Field) :
    azimuthalProjection (azimuthalProjection b) = azimuthalProjection b := by
  apply Lp.ext
  filter_upwards [azimuthalProjection_ae (azimuthalProjection b),azimuthalProjection_ae b] with x h k
  rw [h,k,azimuthalPart_eq_generator x (b x),generator_azimuthal_fixed]

theorem axisymmetric_azimuthal_projection {b : Field} (hb : Axisymmetric b) :
    Axisymmetric (azimuthalProjection b) := by
  have h := axisymmetricSubmodule.sub_mem hb (axisymmetric_meridional_projection hb)
  change azimuthalProjection b ∈ axisymmetricSubmodule
  simpa [meridionalProjection] using h

/-- On a fixed conductor both components of the axisymmetric magnetic field
satisfy a whole-space Maxwell estimate. Their currents include all interfaces,
and the field norm includes the exterior and every cavity. -/
theorem geometry_component_maxwell {G : Set (E 3)} (geo : Geometry G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b →
      ‖meridionalProjection b‖ ≤ C*‖azimuthalProjection j‖ ∧
      ‖azimuthalProjection b‖ ≤ C*‖meridionalProjection j‖ := by
  obtain ⟨R,hR⟩ := geometry_toroidal_current_recovery geo
  obtain ⟨P,hP,_,hpair⟩ := cylindrical_energy_potential_operator
  let V := (boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded).comp poloidalCoefficient
  let C := 1+‖R‖+‖V‖
  refine ⟨C,by dsimp [C]; linarith only [norm_nonneg R,norm_nonneg V],?_⟩
  intro b j hg ha
  let m := meridionalProjection b
  let u := P m
  have hm := axisymmetric_meridional_projection ha
  have hgraph := axisymmetric_component_graphs hg ha
  have hfix : meridionalProjection m = m := by simp [m,meridionalProjection,azimuthal_projection_fixed]
  have hcurl : cylindricalCurl u = m := (recovered_curl_eq_full_meridional hm hgraph.2.solenoidal (hpair m)).trans hfix
  have he : ‖m‖^2 = inner ℝ (azimuthalProjection j) (V u.val) := by
    have h := energy_poloidal_ampere geo hgraph.2 hm u
    rwa [hcurl,real_inner_self_eq_norm_sq] at h
  have hu : ‖u.val‖ ≤ ‖m‖ := (P.le_opNorm m).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg m)).trans_eq (one_mul _))
  have hp := he.trans_le ((real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    ((V.le_opNorm u.val).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg V))) (norm_nonneg _)))
  constructor
  · change ‖m‖ ≤ _
    by_cases hz : m = 0
    · rw [hz,norm_zero]; dsimp [C]; positivity
    · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp
      have hV : ‖V‖ ≤ C := by dsimp [C]; linarith only [norm_nonneg R]
      nlinarith only [hp,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (norm_nonneg (azimuthalProjection j))) (norm_nonneg m)]
  · rw [←hR hgraph.1 (axisymmetric_azimuthal_projection ha) (azimuthal_projection_fixed b)]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [norm_nonneg V]) (norm_nonneg _))

/-- The physical Faraday equation gives an exact energy balance for each
magnetic projection between every pair of nonnegative times. -/
theorem solution_component_energy_identities {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J} (sol : Solution G c B J) (hsym : Axisymmetric (B 0)) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    let balance (P Q : Field →L[ℝ] Field) :=
      IntegrableOn (fun r => emfPair G c B J (Q (J r)) r) (Ioc s t) ∧
      ‖P (B t)‖^2/2-‖P (B s)‖^2/2 = ∫ r in Ioc s t, emfPair G c B J (Q (J r)) r
    balance meridionalProjection azimuthalProjection ∧ balance azimuthalProjection meridionalProjection := by
  have hgraph := sol.graph.and ((ae_restrict_mem measurableSet_Ici).mono
    (fun t ht => solution_preserves_initial_symmetry geo ha hM hL hc sol hsym ht))
  have htime (P Q : Field →L[ℝ] Field)
      (hg : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (P (B r)) (Q (J r)))
      (hi : ∀ b v, inner ℝ (P b) v = inner ℝ (P b) (P v)) :
      IntegrableOn (fun r => emfPair G c B J (Q (J r)) r) (Ioc s t) ∧
      ‖P (B t)‖^2/2-‖P (B s)‖^2/2 = ∫ r in Ioc s t, emfPair G c B J (Q (J r)) r := by
    apply solution_convex_faraday_chain geo ha hM hL hc sol
      (fun r => ‖P (B r)‖^2/2) (fun r => P (B r)) (fun r => Q (J r))
      (((P.continuous.comp_continuousOn sol.continuous).norm.pow 2).div_const 2)
      (fun T hT => ((sol.currentL2 T hT).continuousLinearMap_comp Q).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))) hg _ hs ht
    intro r z _ _
    rw [hi (B r),hi (B z),map_sub,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (P (B z)) (P (B r))]
    have h := sq_nonneg ‖P (B r)-P (B z)‖
    rw [norm_sub_sq_real,real_inner_comm (P (B z)) (P (B r))] at h
    constructor <;> linarith only [h]
  constructor
  · apply htime _ _ (hgraph.mono (fun _ h => (axisymmetric_component_graphs h.1 h.2).2))
    intro b v
    change _ = inner ℝ _ (v-azimuthalProjection v)
    rw [inner_sub_right,component_inner_orthogonal,sub_zero]
  · apply htime _ _ (hgraph.mono (fun _ h => (axisymmetric_component_graphs h.1 h.2).1))
    intro b v
    have h := component_inner_orthogonal v b
    change inner ℝ (v-azimuthalProjection v) _ = 0 at h
    rw [inner_sub_left,real_inner_comm (azimuthalProjection b) v,real_inner_comm (azimuthalProjection b) (azimuthalProjection v)] at h
    linarith only [h]

theorem projected_cross_work (x vm m b j : E 3) (ω : ℝ) (hm : m = b-azimuthalPart x b) :
    let a := azimuthalPart x b
    let k := azimuthalPart x j
    let v := vm+ω • rotationGenerator x
    inner ℝ (cross3 v b) k = inner ℝ (cross3 vm m) k ∧
    cross3 v b = cross3 v m + cross3 vm a := by
  subst m
  simp only [azimuthalPart_eq_generator]
  constructor
  · simp [cross3,inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator]; ring
  · ext i; fin_cases i <;> simp [cross3,rotationGenerator] <;> ring

/-- Integration of a pointwise work estimate keeps the physical current norm
on the entire space, since the current vanishes in every vacuum component. -/
theorem integral_projected_power {G : Set (E 3)} (hm : MeasurableSet G)
    {f : E 3 → ℝ} (hi : IntegrableOn f G) {m b k : Field} {U V a : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hv : ∀ᵐ x ∂volume.restrict Gᶜ, k x = 0)
    (hb : ∀ᵐ x ∂volume.restrict G, f x ≤ U*(‖b x‖*‖k x‖)+V*(‖m x‖*‖k x‖)-a*‖k x‖^2) :
    (∫ x in G, f x) ≤ (U*‖b‖+V*‖m‖)*‖k‖-a*‖k‖^2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.memLp k).aestronglyMeasurable).mp (Lp.memLp k)
  have hp (v : Field) : Integrable (fun x => ‖v x‖*‖k x‖) volume :=
    (Lp.memLp v).norm.integrable_mul (Lp.memLp k).norm
  have hnorm : (∫ x in G, ‖k x‖^2) = ‖k‖^2 := by
    rw [←field_energy_integral,←integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hm.compl).mp hv] with x hx
    by_cases h : x ∈ G <;> simp [h,hx]
  have hpair (v : Field) : (∫ x in G, ‖v x‖*‖k x‖) ≤ ‖v‖*‖k‖ :=
    (setIntegral_le_integral (hp v) (ae_of_all _ (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans
      (field_norm_product_integral_le v k)
  have hb' := integral_mono_ae hi ((((hp b).integrableOn.const_mul U).add ((hp m).integrableOn.const_mul V)).sub
    (hsq.integrableOn.const_mul a)) hb
  change (∫ x in G, f x) ≤ ∫ x in G, U*(‖b x‖*‖k x‖)+V*(‖m x‖*‖k x‖)-a*‖k x‖^2 at hb'
  have he : (∫ x in G, U*(‖b x‖*‖k x‖)+V*(‖m x‖*‖k x‖)-a*‖k x‖^2) =
      U*(∫ x in G, ‖b x‖*‖k x‖)+V*(∫ x in G, ‖m x‖*‖k x‖)-a*‖k‖^2 := by
    rw [integral_sub (f := fun x => U*(‖b x‖*‖k x‖)+V*(‖m x‖*‖k x‖))
      (((hp b).integrableOn.const_mul U).add ((hp m).integrableOn.const_mul V)) (hsq.integrableOn.const_mul a),
      integral_add (f := fun x => U*(‖b x‖*‖k x‖)) (g := fun x => V*(‖m x‖*‖k x‖)) ((hp b).integrableOn.const_mul U) ((hp m).integrableOn.const_mul V),
      integral_const_mul,integral_const_mul,integral_const_mul,hnorm]
  rw [he] at hb'
  nlinarith only [hb',mul_le_mul_of_nonneg_left (hpair b) hU,mul_le_mul_of_nonneg_left (hpair m) hV]

/-- The meridional energy receives work only from meridional flow. The toroidal
energy receives self-transport and forcing from the meridional field. Both
estimates retain the full Joule dissipation for general space-time diffusivity. -/
theorem solution_component_power_bounds {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {c : Coefficients}, Admissible G c a M L → ∀ {B J}, Solution G c B J → Axisymmetric (B 0) →
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ U ≥ (0:ℝ),
        (∀ᵐ x ∂volume.restrict G, ‖(withoutAngularVelocity c).velocity t x‖ ≤ U) →
        let m := meridionalProjection (B t)
        let b := azimuthalProjection (B t)
        let k := azimuthalProjection (J t)
        let l := meridionalProjection (J t)
        emfPair G c B J k t ≤ U*‖m‖*‖k‖-a*‖k‖^2 ∧
        emfPair G c B J l t ≤ (U*‖b‖+V*‖m‖)*‖l‖-a*‖l‖^2 := by
  obtain ⟨V,hV,hvel⟩ := uniform_velocity_bound (η₀ := a) (η₁ := M) geo.isOpen.measurableSet geo.bounded hL
  refine ⟨V,hV,?_⟩
  intro c hc B J sol hsym
  filter_upwards [hvel c hc,hc.2.2.2.2.2.2,sol.graph,ae_restrict_mem measurableSet_Ici,
    hc.1.1.prodMk_left,hc.2.1.1.prodMk_left,hc.2.2.1.1.prodMk_left,hc.2.2.2.1.1.prodMk_left]
    with t hv hcoef hg ht hηm ham hzm hωm
  intro U hU hu
  let m := meridionalProjection (B t)
  let b := azimuthalProjection (B t)
  let k := azimuthalProjection (J t)
  let l := meridionalProjection (J t)
  let v := c.velocity t
  let u := (withoutAngularVelocity c).velocity t
  have hvmeas : AEStronglyMeasurable v (volume.restrict G) := by
    have ha := ham.aemeasurable
    have hz := hzm.aemeasurable
    have hw := hωm.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    change AEMeasurable (c.velocity t) _
    unfold Coefficients.velocity; fun_prop
  have hηb := hcoef.mono (fun x h => (abs_of_pos (ha.trans_le h.1)).symm ▸ h.2.1)
  have hE := conductor_emf_memLp hvmeas hηm hv hηb (B t) (J t)
  let power (p : Field) (x : E 3) := inner ℝ (cross3 (v x) (B t x)-c.eta (t,x) • J t x) (p x)
  have hi (p : Field) : IntegrableOn (power p) G := by
    have hp := (Lp.memLp p).restrict G
    exact (hE.norm.integrable_mul hp.norm).mono' (hE.aestronglyMeasurable.inner hp.aestronglyMeasurable)
      (ae_of_all _ (fun _ => abs_real_inner_le_norm _ _))
  have hcross (v b k : E 3) {W : ℝ} (hv : ‖v‖ ≤ W) : inner ℝ (cross3 v b) k ≤ W*(‖b‖*‖k‖) :=
    (real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_right ((norm_cross3_le ..).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (norm_nonneg _)).trans_eq (mul_assoc ..))
  have hlocal : ∀ᵐ x ∂volume.restrict G,
      power k x ≤ U*(‖m x‖*‖k x‖)-a*‖k x‖^2 ∧
      power l x ≤ U*(‖b x‖*‖l x‖)+V*(‖m x‖*‖l x‖)-a*‖l x‖^2 := by
    filter_upwards [hu,hv,hcoef,ae_restrict_of_ae (s := G) (meridionalProjection_ae (B t)),
      ae_restrict_of_ae (s := G) (azimuthalProjection_ae (B t)),ae_restrict_of_ae (s := G) (meridionalProjection_ae (J t)),
      ae_restrict_of_ae (s := G) (azimuthalProjection_ae (J t))] with x hu' hv' hc' hm hb hl hk
    change m x = _ at hm; change b x = _ at hb; change k x = _ at hk; change l x = _ at hl
    have hvs : v x = u x + c.omega (t,x) • rotationGenerator x := by
      ext i; fin_cases i <;> simp [v,u,withoutAngularVelocity,Coefficients.velocity,rotationGenerator]; ring
    have hs := projected_cross_work x (u x) (m x) (B t x) (J t x) (c.omega (t,x)) hm
    dsimp only at hs
    rw [←hvs,←hb,←hk] at hs
    have hsum : l x+k x = J t x := by rw [hl,hk,sub_add_cancel]
    have ho : inner ℝ (l x) (k x) = 0 := by rw [hl,hk,azimuthalPart_orthogonal]
    have hjk : inner ℝ (J t x) (k x) = ‖k x‖^2 := by rw [←hsum,inner_add_left,ho,zero_add,real_inner_self_eq_norm_sq]
    have hjl : inner ℝ (J t x) (l x) = ‖l x‖^2 := by
      rw [←hsum,inner_add_left,real_inner_comm (l x) (k x),ho,add_zero,real_inner_self_eq_norm_sq]
    constructor
    · simp only [power,inner_sub_left,real_inner_smul_left,hjk,hs.1]
      exact sub_le_sub (hcross (u x) (m x) (k x) hu') (mul_le_mul_of_nonneg_right hc'.1 (sq_nonneg _))
    · simp only [power,inner_sub_left,real_inner_smul_left,hjl,hs.2,inner_add_left]
      linarith only [hcross (u x) (b x) (l x) hu',hcross (v x) (m x) (l x) hv',
        mul_le_mul_of_nonneg_right hc'.1 (sq_nonneg ‖l x‖)]
  have hcomp := axisymmetric_component_graphs hg (solution_preserves_initial_symmetry geo ha hM hL hc sol hsym ht)
  constructor
  · have h := integral_projected_power geo.isOpen.measurableSet (hi k) (m := m) (b := m) hU
      (le_refl (0:ℝ)) hcomp.2.vacuum
      (hlocal.mono (fun x hx => by simpa only [zero_mul,add_zero] using hx.1))
    change (∫ x in G, power k x) ≤ U*‖m‖*‖k‖-a*‖k‖^2
    simpa only [zero_mul,add_zero] using h
  · exact integral_projected_power geo.isOpen.measurableSet (hi l) hU hV hcomp.1.vacuum (hlocal.mono (fun _ h => h.2))

end Cowling.Weak
