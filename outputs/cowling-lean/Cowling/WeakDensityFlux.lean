module
public import Cowling.WeakVariationalFlux

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

def densityFactor (ε r : ℝ) := r/(Real.sqrt (r^2+ε^2)+ε)

theorem density_factor_properties {ε : ℝ} (he : 0 < ε) : ContDiff ℝ ∞ (densityFactor ε) ∧
    (∀ r, |densityFactor ε r| ≤ 1) ∧ ∀ r, densityFactor ε r*r = massDensity ε r := by
  have hp (r : ℝ) : 0 < r^2+ε^2 := by positivity
  have hd (r : ℝ) : 0 < Real.sqrt (r^2+ε^2)+ε := by positivity
  refine ⟨contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt (fun r => (hp r).ne') |>.add contDiff_const) (fun r => (hd r).ne'),?_,?_⟩
  · intro r
    rw [densityFactor,abs_div,abs_of_pos (hd r),div_le_one (hd r)]
    have h := Real.sqrt_le_sqrt (show r^2 ≤ r^2+ε^2 by linarith only [sq_nonneg ε])
    rw [Real.sqrt_sq_eq_abs] at h; linarith only [h,he]
  · intro r; unfold densityFactor massDensity
    field_simp [(hd r).ne']; nlinarith only [Real.sq_sqrt (hp r).le]

theorem smooth_circulation_density {ε : ℝ} (he : 0 < ε) {f l : E 3 → E 3}
    (hf : ContDiff ℝ ∞ f) (hl : ContDiff ℝ ∞ l) (hcurl : curl3 f = l)
    (ha : ∀ θ x, f (rotate θ x) = rotate θ (f x)) :
    ContDiff ℝ ∞ (fun x => massDensity ε (toroidalAmplitude x (f x)) • unitCavityField x) := by
  let A := fun x => toroidalAmplitude x (f x)
  have hA : ContDiff ℝ ∞ A := by dsimp [A,toroidalAmplitude]; fun_prop
  have hp (x) : 0 < (A x)^2+(1:ℝ)^2 := by positivity
  have hs := (((density_factor_properties he).1.comp hA).mul
    (((hA.pow 2).add contDiff_const).sqrt (fun x => (hp x).ne'))).smul
      (smooth_toroidal_test (ε := 1) zero_lt_one hf hl hcurl ha)
  convert! hs using 1
  funext x
  change massDensity ε (A x) • unitCavityField x = (densityFactor ε (A x)*Real.sqrt ((A x)^2+1^2)) • (massSlope 1 (A x) • unitCavityField x)
  rw [smul_smul]
  congr 1
  rw [←(density_factor_properties he).2.2]
  change densityFactor ε (A x)*A x = (densityFactor ε (A x)*Real.sqrt ((A x)^2+1^2))*(A x/Real.sqrt ((A x)^2+1^2))
  field_simp [(Real.sqrt_pos.mpr (hp x)).ne']

/-- Every physical mode obtained by applying a scalar function to the circulation
of an axisymmetric field is itself axisymmetric and purely azimuthal. -/
theorem circulation_mode_symmetry {b v : Field} {p : ℝ → ℝ} (ha : Axisymmetric b)
    (hv : v =ᵐ[volume] fun x => p (toroidalAmplitude x (b x)) • unitCavityField x) :
    Axisymmetric v ∧ azimuthalProjection v = v := by
  constructor
  · intro θ
    filter_upwards [hv,(axialRotation_preserves_volume θ).quasiMeasurePreserving.ae (hv),ha θ] with x hx hy hrot
    rw [hx,hy,hrot,(rotate_moments θ x (b x)).2]
    change _ = axialRotation θ (_ • _)
    rw [map_smul]; congr 1
    have hρ : rhoSquared3 (rotate θ x) = rhoSquared3 x := by
      simpa [rhoSquared3,horizontalMoment,pow_two] using (rotate_moments θ x x).1
    change unitCavityField (rotate θ x) = rotate θ (unitCavityField x)
    unfold unitCavityField; rw [hρ]; ext i; fin_cases i <;> simp [rotate,div_eq_mul_inv] <;> ring
  · apply Lp.ext
    filter_upwards [azimuthalProjection_ae v,hv] with x hvx hx
    rw [hvx,hx]
    have hu : unitCavityField x = (rhoSquared3 x)⁻¹ • rotationGenerator x := by
      ext i; fin_cases i <;> simp [unitCavityField,rotationGenerator,div_eq_mul_inv] <;> ring
    rw [hu,smul_smul,generator_azimuthal_fixed]

/-- The regularized absolute circulation itself is an admissible graph field.
Its global curl is the mass slope times the meridional current. -/
theorem density_toroidal_graph {ε : ℝ} (he : 0 < ε) {G : Set (E 3)} {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) :
    ∃ v k : Field, CurlGraph G v k ∧ Axisymmetric v ∧ azimuthalProjection v = v ∧
      (v =ᵐ[volume] fun x => massDensity ε (toroidalAmplitude x (b x)) • unitCavityField x) ∧
      k =ᵐ[volume] fun x => massSlope ε (toroidalAmplitude x (b x)) • (j x-azimuthalPart x (j x)) := by
  have hf := density_factor_properties he
  have hd : Continuous (massSlope ε) := continuous_iff_continuousAt.mpr (fun s => (massDensity_hasDerivAt he s).2.continuousAt)
  let V := fun b : Field => circulationProduct _ hf.1.continuous hf.2.1 b (azimuthalProjection b)
  let K := fun p : Field × Field => circulationProduct _ hd (fun s => (massSlope_bounds he s).1) p.1 (meridionalProjection p.2)
  have hV : Continuous V := (circulationProduct_continuous _ hf.1.continuous hf.2.1).comp
    (f := fun b : Field => (b,azimuthalProjection b)) (continuous_id.prodMk azimuthalProjection.continuous)
  have hK : Continuous K := (circulationProduct_continuous _ hd (fun s => (massSlope_bounds he s).1)).comp
    (f := fun p : Field × Field => (p.1,meridionalProjection p.2)) (continuous_fst.prodMk (meridionalProjection.continuous.comp continuous_snd))
  have vcoef (v : Field) : V v =ᵐ[volume] fun x => massDensity ε (toroidalAmplitude x (v x)) • unitCavityField x := by
    filter_upwards [boundedFieldProduct_ae _ (hf.1.continuous.measurable.comp (toroidalAmplitude_measurable v))
      (fun x => hf.2.1 (toroidalAmplitude x (v x))) (azimuthalProjection v),azimuthalProjection_ae v] with x hx hv
    change V v x = _ at hx
    rw [hx,hv,azimuthalPart,smul_smul]; dsimp only [Function.comp_apply]; rw [hf.2.2]
  have kcoef (v w : Field) : K (v,w) =ᵐ[volume] fun x => massSlope ε (toroidalAmplitude x (v x)) • (w x-azimuthalPart x (w x)) := by
    filter_upwards [boundedFieldProduct_ae _ (hd.measurable.comp (toroidalAmplitude_measurable v))
      (fun x => (massSlope_bounds he (toroidalAmplitude x (v x))).1) (meridionalProjection w),meridionalProjection_ae w] with x hx hw
    change K (v,w) x = _ at hx; rw [hx,hw]; rfl
  let S := {p : Field × Field | CurlGraph univ (V p.1) (K p)}
  have hclosed : IsClosed S := (isClosed_curlGraph univ).preimage ((hV.comp continuous_fst).prodMk hK)
  have hmem : (b,j) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro d hpos
    obtain ⟨f,l,hf',hl',hs,ht,hr,hcurl,hb,hj⟩ := approximate_toroidal_current hg ha (half_pos hpos)
    let u := hf'.toLp f
    let w := hl'.toLp l
    refine ⟨(u,w),?_,?_⟩
    · apply smooth_toroidal_graph_univ
      let T := fun x => massDensity ε (toroidalAmplitude x (f x)) • unitCavityField x
      have hdiff : ∀ᵐ x ∂volume, divergence T x = 0 ∧ curl3 T x = massSlope ε (toroidalAmplitude x (f x)) • (l x-azimuthalPart x (l x)) := by
        filter_upwards [radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx
        have hρ : 0 < Real.sqrt (rhoSquared3 x) := hx
        simpa only [hcurl] using circulation_chain_derivatives _ _ (fun s => (massDensity_hasDerivAt he s).1)
          (hs.differentiable (by simp)) hr x (Real.sqrt_pos.mp hρ).ne'
      refine ⟨T,smooth_circulation_density he hs ht (funext hcurl) hr,?_,?_,hdiff.mono (fun _ h => h.1),fun x => ⟨_,rfl⟩⟩
      · filter_upwards [vcoef u,hf'.coeFn_toLp] with x hv hx
        change u x = _ at hx; rw [hv,hx]
      · filter_upwards [kcoef u w,hf'.coeFn_toLp,hl'.coeFn_toLp,hdiff] with x hk hx hy hD
        change u x = _ at hx; change w x = _ at hy; rw [hk,hx,hy,hD.2]
    · rw [dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
      exact max_lt (hb.trans_lt (half_lt_self hpos)) (hj.trans_lt (half_lt_self hpos))
  rw [hclosed.closure_eq] at hmem
  have hh : CurlGraph univ (V b) (K (b,j)) := hmem
  refine ⟨V b,K (b,j),⟨hh.solenoidal,hh.curl_eq,?_⟩,?_,?_,vcoef b,kcoef b j⟩
  · filter_upwards [ae_restrict_of_ae (s := Gᶜ) (kcoef b j),hg.vacuum] with x h hz
    simp [h,hz,azimuthalPart,toroidalAmplitude]
  · exact (circulation_mode_symmetry ha (vcoef b)).1
  · exact (circulation_mode_symmetry ha (vcoef b)).2

/-- The physical angular coefficient of a unit-mode multiple includes precisely
the inverse squared radius from the meridian mass measure. -/
theorem angularCoefficient_mode (x : E 3) (a : ℝ) :
    angularCoefficient x (a • unitCavityField x) = a*(rhoSquared3 x)⁻¹ := by
  change toroidalAmplitude x (a • unitCavityField x)/rhoSquared3 x = _
  rw [←inner_unitCavityField,real_inner_smul_left,real_inner_self_eq_norm_sq,unitCavityField_norm_sq]

theorem density_cavity_moment {G D : Set (E 3)} (geo : Geometry G)
    (hc : D ∈ toroidalCavities geo) {b j v : Field} (hg : CurlGraph G b j) (ha : Axisymmetric b)
    {ε : ℝ} (hval : v =ᵐ[volume] fun x => massDensity ε (toroidalAmplitude x (b x)) • unitCavityField x) :
    normalizedCavityMoment D v = massDensity ε (normalizedCavityMoment D b) := by
  obtain ⟨hD,ht⟩ := (mem_toroidalCavities geo).mp hc
  have hcap := (cavity_mode_memLp geo hD ht.1 ht.2).2
  have ho := (vacuumComponent_open_disjoint hD).1
  obtain ⟨x,_,rfl⟩ := hD
  obtain ⟨a,hd,hm,_⟩ := vacuum_circulation_constant ho isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (vacuumInitial_of_graph geo.isOpen.measurableSet hg) ha
  rw [normalizedCavityMoment_of_component hcap hm]
  apply normalizedCavityMoment_of_component hcap
  filter_upwards [ae_restrict_of_ae hval,hd] with y hy he
  rw [hy,he,real_inner_smul_left,real_inner_self_eq_norm_sq]

/-- A variational current functional with prescribed bulk and cavity sources can
be tested against the regularized absolute circulation of every energy field. -/
theorem prescribed_signed_density_pair {G : Set (E 3)} (geo : Geometry G) {Jw : Field}
    (hgreen : ∀ v k : Field, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v →
      inner ℝ k Jw = (∫ x in G, angularCoefficient x (v x))+
        ∑ D ∈ toroidalCavities geo, cavityCapacity D*normalizedCavityMoment D v)
    {b j : Field} (hg : CurlGraph G b j) (hb : Axisymmetric b) {ε : ℝ} (he : 0 < ε) :
        -(∫ x in G, inner ℝ (massSlope ε (toroidalAmplitude x (b x)) • (j x-azimuthalPart x (j x))) (Jw x)) =
          -(∫ x in G, massDensity ε (toroidalAmplitude x (b x)) ∂angularMeasure) -
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D b) := by
  obtain ⟨v,k,hg',ha',ht',hv,hk⟩ := density_toroidal_graph he hg hb
  have h := hgreen v k hg' ha' ht'
  have hpair : inner ℝ k Jw = ∫ x in G, inner ℝ (massSlope ε (toroidalAmplitude x (b x)) • (j x-azimuthalPart x (j x))) (Jw x) := by
    rw [L2.inner_def,←integral_indicator geo.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hk,(ae_restrict_iff' geo.isOpen.measurableSet.compl).mp hg'.vacuum] with x hx hy
    by_cases hG : x ∈ G
    · rw [indicator_of_mem hG,hx]
    · rw [indicator_of_notMem hG,hy hG,inner_zero_left]
  have hbulk : (∫ x in G, angularCoefficient x (v x)) =
      ∫ x in G, massDensity ε (toroidalAmplitude x (b x)) ∂angularMeasure := by
    rw [←integral_indicator geo.isOpen.measurableSet,←integral_indicator geo.isOpen.measurableSet,angularMeasure_integral]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    by_cases hG : x ∈ G
    · simp only [indicator_of_mem hG,hx,angularCoefficient_mode,smul_eq_mul]; ring
    · simp [hG]
  rw [hpair,hbulk] at h
  have hnodes := Finset.sum_congr (s₁ := toroidalCavities geo) rfl
    (fun D hd => congrArg (cavityCapacity D*·) (density_cavity_moment geo hd hg hb hv))
  rw [hnodes] at h
  linarith only [h]

/-- For unit diffusivity the variational weight gives an exact signed diffusion
identity at energy regularity. Every toroidal cavity contributes its capacity times
its regularized absolute circulation, with the same negative sign as the bulk. -/
theorem geometry_signed_density_diffusion {G : Set (E 3)} (geo : Geometry G) :
    ∃ W Jw : Field, CurlGraph G W Jw ∧ Axisymmetric W ∧ azimuthalProjection W = W ∧
      ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b → ∀ {ε : ℝ}, 0 < ε →
        -(∫ x in G, inner ℝ (massSlope ε (toroidalAmplitude x (b x)) • (j x-azimuthalPart x (j x))) (Jw x)) =
          -(∫ x in G, massDensity ε (toroidalAmplitude x (b x)) ∂angularMeasure) -
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D b) := by
  obtain ⟨W,Jw,hw,ha,ht,hgreen⟩ := geometry_prescribed_variational_flux geo 1 cavityCapacity
  refine ⟨W,Jw,hw,ha,ht,?_⟩
  exact fun hg hb _ he => prescribed_signed_density_pair geo
    (fun v k hv hrot hp => by simpa only [one_mul] using hgreen v k hv hrot hp) hg hb he

/-- One geometry-dependent variational profile gives the signed unit-diffusion
term for all regularization parameters at almost every time of every symmetric
finite-energy solution. -/
theorem solution_signed_density_diffusion {G : Set (E 3)} (geo : Geometry G) :
    ∃ W Jw : Field, CurlGraph G W Jw ∧ Axisymmetric W ∧ azimuthalProjection W = W ∧
      ∀ {η₀ η₁ L : ℝ}, 0 < η₀ → η₀ ≤ η₁ → 0 ≤ L → ∀ {c : Coefficients}, Admissible G c η₀ η₁ L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
        ∀ {ε : ℝ}, 0 < ε →
        -(∫ x in G, inner ℝ (massSlope ε (toroidalAmplitude x (B t x)) • (J t x-azimuthalPart x (J t x))) (Jw x)) =
          -(∫ x in G, massDensity ε (toroidalAmplitude x (B t x)) ∂angularMeasure) -
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D (B t)) := by
  obtain ⟨W,Jw,hg,ha,ht,hs⟩ := geometry_signed_density_diffusion geo
  refine ⟨W,Jw,hg,ha,ht,?_⟩
  intro η₀ η₁ L hη hupper hL c hc B J sol hb
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with t ht ht'
  exact hs ht (solution_preserves_initial_symmetry geo hη hupper hL hc sol hb ht')

end Cowling.Weak
