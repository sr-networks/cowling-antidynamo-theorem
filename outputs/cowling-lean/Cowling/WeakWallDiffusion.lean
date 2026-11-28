module
public import Cowling.WeakTorsionSign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Multiplication by a bounded spatial coefficient acts continuously on physical currents. -/
def currentMultiplier (d : E 3 → ℝ) (hm : Measurable d) {M : ℝ} (hb : ∀ x, |d x| ≤ M) :
    Field →L[ℝ] Field := by
  let T := boundedFieldProduct d hm hb
  let A : Field →ₗ[ℝ] Field := {
    toFun := T
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [boundedFieldProduct_ae d hm hb (u+v),Lp.coeFn_add u v,
        Lp.coeFn_add (T u) (T v),boundedFieldProduct_ae d hm hb u,boundedFieldProduct_ae d hm hb v]
        with x hx hy hz hu hv
      exact hx.trans (by simpa only [hy,hz,Pi.add_apply,smul_add] using congrArg₂ (·+·) hu.symm hv.symm)
    map_smul' := fun a v => by
      apply Lp.ext
      filter_upwards [boundedFieldProduct_ae d hm hb (a • v),Lp.coeFn_smul a v,
        Lp.coeFn_smul a (T v),boundedFieldProduct_ae d hm hb v] with x hx hy hz hv
      change T (a • v) x = (a • T v) x
      rw [hx,hy,hz,Pi.smul_apply,Pi.smul_apply,hv,smul_comm] }
  apply A.mkContinuous M
  intro v
  have h := boundedFieldProduct_diff d hm hb v 0
  change ‖A v-A 0‖ ≤ _ at h
  simpa using h

theorem currentMultiplier_ae (d : E 3 → ℝ) (hm : Measurable d) {M : ℝ} (hb : ∀ x, |d x| ≤ M) (j : Field) :
    currentMultiplier d hm hb j =ᵐ[volume] fun x => d x • j x :=
  boundedFieldProduct_ae d hm hb j

theorem currentMultiplier_coercive {a M : ℝ} {d : E 3 → ℝ} (hm : Measurable d)
    (hb : ∀ x, |d x| ≤ M) (ha : ∀ x, a ≤ d x) (j : Field) :
    a*‖j‖*‖j‖ ≤ inner ℝ j (currentMultiplier d hm hb j) := by
  rw [mul_assoc,←pow_two,←real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,←integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) j j).const_mul a) (L2.integrable_inner ..)
  filter_upwards [currentMultiplier_ae d hm hb j] with x hx
  rw [hx,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_right (ha x) (real_inner_self_nonneg)

/-- Clamping a measurable representative extends conductor diffusivity across the
vacuum without changing its almost-everywhere value in the conductor. -/
theorem bounded_diffusivity_representative {G : Set (E 3)} {η : E 3 → ℝ} {a M : ℝ}
    (hab : a ≤ M) (hm : AEStronglyMeasurable η (volume.restrict G))
    (hb : ∀ᵐ x ∂volume.restrict G, a ≤ η x ∧ η x ≤ M) :
    ∃ d : E 3 → ℝ, Measurable d ∧ (∀ x, a ≤ d x ∧ d x ≤ M) ∧ d =ᵐ[volume.restrict G] η := by
  refine ⟨fun x => max a (min M (hm.mk η x)),measurable_const.max (measurable_const.min hm.stronglyMeasurable_mk.measurable),
    fun x => ⟨le_max_left ..,max_le hab (min_le_left ..)⟩,?_⟩
  filter_upwards [hm.ae_eq_mk,hb] with x hx hh
  rw [←hx,min_eq_right hh.2,max_eq_right hh.1]

/-- A jointly measurable representative of the physical diffusivity obeys the
ellipticity bounds everywhere and agrees on almost every conductor slice. -/
theorem bounded_spacetime_diffusivity {G : Set (E 3)} {a M L : ℝ} (hab : a ≤ M)
    {c : Coefficients} (hc : Admissible G c a M L) :
    ∃ d : ℝ × E 3 → ℝ, Measurable d ∧ (∀ t x, a ≤ d (t,x) ∧ d (t,x) ≤ M) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (fun x => d (t,x)) =ᵐ[volume.restrict G] fun x => c.eta (t,x) := by
  let η := hc.1.1.mk c.eta
  let d := fun p => max a (min M (η p))
  have hm : Measurable d := measurable_const.max (measurable_const.min hc.1.1.stronglyMeasurable_mk.measurable)
  have hb t x : a ≤ d (t,x) ∧ d (t,x) ≤ M := ⟨le_max_left ..,max_le hab (min_le_left ..)⟩
  have he : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (fun x => d (t,x)) =ᵐ[volume.restrict G] fun x => c.eta (t,x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hc.1.1.ae_eq_mk,hc.2.2.2.2.2.2] with t ht ht'
    filter_upwards [ht,ht'] with x hx hb'
    change max a (min M (η (t,x))) = c.eta (t,x)
    change c.eta (t,x) = η (t,x) at hx
    rw [←hx,min_eq_right hb'.2.1,max_eq_right hb'.1]
  exact ⟨d,hm,hb,he⟩

/-- A normalized corrector gives the signed physical bulk and cavity losses
for every graph pair. Only conductor values of the coefficient enter the pairing. -/
theorem torsion_diffusion_of_representative {G : Set (E 3)} (geo : Geometry G)
    {η d : E 3 → ℝ} (hm : Measurable d) {M : ℝ} (hb : ∀ x, |d x| ≤ M)
    (hη : d =ᵐ[volume.restrict G] η) {w : Field} (hw : UnitToroidalTorsion geo (currentMultiplier d hm hb w))
    {b j : Field} (hg : CurlGraph G b j) (hr : Axisymmetric b) {ε : ℝ} (he : 0 < ε) :
    -(∫ x in G, η x * inner ℝ (massSlope ε (toroidalAmplitude x (b x)) • (j x-azimuthalPart x (j x))) (w x)) =
      -(∫ x in G, massDensity ε (toroidalAmplitude x (b x)) ∂angularMeasure) -
        ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D b) := by
  apply Eq.trans _ (prescribed_signed_density_pair geo hw hg hr he)
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := G) (currentMultiplier_ae d hm hb w),hη] with x hx hy
  rw [hx,hy,real_inner_smul_right]

/-- A spatially heterogeneous diffusivity gives exact signed losses at every cavity
for its variational profile. The coefficient only needs conductor a.e. bounds,
so its variation along any wall is unrestricted. -/
theorem geometry_variable_signed_diffusion {G : Set (E 3)} (geo : Geometry G)
    {η : E 3 → ℝ} {a M : ℝ} (ha : 0 < a) (hab : a ≤ M)
    (hm : AEStronglyMeasurable η (volume.restrict G))
    (hb : ∀ᵐ x ∂volume.restrict G, a ≤ η x ∧ η x ≤ M) :
    ∃ W Jw : Field, CurlGraph G W Jw ∧ Axisymmetric W ∧ azimuthalProjection W = W ∧
      ((∀ᵐ x ∂volume.restrict G, 0 ≤ toroidalAmplitude x (W x)) ∧
        ∀ D ∈ toroidalCavities geo, 0 ≤ normalizedCavityMoment D W) ∧
      ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b → ∀ {ε : ℝ}, 0 < ε →
        -(∫ x in G, η x * inner ℝ (massSlope ε (toroidalAmplitude x (b x)) • (j x-azimuthalPart x (j x))) (Jw x)) =
          -(∫ x in G, massDensity ε (toroidalAmplitude x (b x)) ∂angularMeasure) -
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D b) := by
  obtain ⟨d,hd,hb',hη⟩ := bounded_diffusivity_representative hab hm hb
  have hM x : |d x| ≤ M := (abs_of_nonneg (ha.le.trans (hb' x).1)).symm ▸ (hb' x).2
  obtain ⟨W,Jw,hg,hrot,ht,hgreen⟩ := geometry_coercive_variational_flux geo (currentMultiplier d hd hM) ha
    (currentMultiplier_coercive hd hM (fun x => (hb' x).1)) 1 cavityCapacity
  have hmj : currentMultiplier d hd hM Jw = boundedFieldProduct d hd hM Jw :=
    Lp.ext ((currentMultiplier_ae d hd hM Jw).trans (boundedFieldProduct_ae d hd hM Jw).symm)
  have hsign := variational_weighted_torsion_nonnegative geo d hd hM (fun x => ha.le.trans (hb' x).1) hg hrot ht
    (fun v k hv hvr hp => by simpa only [one_mul,hmj] using hgreen v k hv hvr hp)
  refine ⟨W,Jw,hg,hrot,ht,hsign,?_⟩
  intro b j hg' ha' ε he
  exact torsion_diffusion_of_representative geo hd hM hη
    (fun v k hv hvrot hp => by simpa only [one_mul] using hgreen v k hv hvrot hp) hg' ha' he

/-- At almost every time every weak solution admits a spatial corrector for the
actual diffusivity on that slice. All regularization scales use the same corrector. -/
theorem solution_variable_signed_diffusion {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ W Jw : Field,
      CurlGraph G W Jw ∧ Axisymmetric W ∧ azimuthalProjection W = W ∧ ∀ {ε : ℝ}, 0 < ε →
        -(∫ x in G, c.eta (t,x) * inner ℝ (massSlope ε (toroidalAmplitude x (B t x)) • (J t x-azimuthalPart x (J t x))) (Jw x)) =
          -(∫ x in G, massDensity ε (toroidalAmplitude x (B t x)) ∂angularMeasure) -
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D (B t)) := by
  filter_upwards [hc.1.1.prodMk_left,hc.2.2.2.2.2.2,sol.graph,ae_restrict_mem measurableSet_Ici] with t hm hb hg ht
  obtain ⟨W,Jw,hw,hr,hp,_,hid⟩ := geometry_variable_signed_diffusion geo ha hab hm (hb.mono (fun _ h => ⟨h.1,h.2.1⟩))
  exact ⟨W,Jw,hw,hr,hp,fun he => hid hg (solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht) he⟩

/-- If time changes the overall scale of a fixed heterogeneous diffusivity, the
same nonnegative spatial corrector gives a signed bulk and cavity bound at almost
every time. The spatial factor can vary arbitrarily along each wall. -/
theorem solution_fixed_profile_diffusion_bound {G : Set (E 3)} (geo : Geometry G)
    {d : E 3 → ℝ} {a M δ : ℝ} (ha : 0 < a) (hab : a ≤ M) (_hδ : 0 < δ)
    (hm : AEStronglyMeasurable d (volume.restrict G))
    (hb : ∀ᵐ x ∂volume.restrict G, a ≤ d x ∧ d x ≤ M) :
    ∃ W Jw : Field, CurlGraph G W Jw ∧ Axisymmetric W ∧ azimuthalProjection W = W ∧
      ((∀ᵐ x ∂volume.restrict G, 0 ≤ toroidalAmplitude x (W x)) ∧
        ∀ D ∈ toroidalCavities geo, 0 ≤ normalizedCavityMoment D W) ∧
      ∀ {a' M' L : ℝ}, 0 < a' → a' ≤ M' → 0 ≤ L → ∀ {c : Coefficients}, Admissible G c a' M' L →
      ∀ (scale : ℝ → ℝ), (∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), δ ≤ scale t ∧
        ∀ᵐ x ∂volume.restrict G, c.eta (t,x) = scale t*d x) →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ {ε : ℝ}, 0 < ε →
        -(∫ x in G, c.eta (t,x)*inner ℝ (massSlope ε (toroidalAmplitude x (B t x)) • (J t x-azimuthalPart x (J t x))) (Jw x)) ≤
          -δ*((∫ x in G, massDensity ε (toroidalAmplitude x (B t x)) ∂angularMeasure)+
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D (B t))) := by
  obtain ⟨W,Jw,hg,hr,ht,hpos,h⟩ := geometry_variable_signed_diffusion geo ha hab hm hb
  refine ⟨W,Jw,hg,hr,ht,hpos,?_⟩
  intro a' M' L ha' hab' hL c hc s hscale B J sol hrot
  filter_upwards [sol.graph,hscale,ae_restrict_mem measurableSet_Ici] with t hj ⟨hs,heq⟩ htime
  intro ε he
  let k := fun x => inner ℝ (massSlope ε (toroidalAmplitude x (B t x)) • (J t x-azimuthalPart x (J t x))) (Jw x)
  let bulk := ∫ x in G, massDensity ε (toroidalAmplitude x (B t x)) ∂angularMeasure
  let nodes := ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D (B t))
  have hp : 0 ≤ bulk := integral_nonneg (fun x => (massDensity_bounds he _).1)
  have hn : 0 ≤ nodes := Finset.sum_nonneg (fun D hD => by
    obtain ⟨hmem,hcav⟩ := (mem_toroidalCavities geo).mp hD
    exact mul_nonneg (cavity_mode_memLp geo hmem hcav.1 hcav.2).2.le (massDensity_bounds he _).1)
  have hid := h hj (solution_preserves_initial_symmetry geo ha' hab' hL hc sol hrot htime) he
  change -(∫ x in G, d x*k x) = -bulk-nodes at hid
  have hmul : (∫ x in G, c.eta (t,x)*k x) = s t*(∫ x in G, d x*k x) := by
    rw [←integral_const_mul]; apply integral_congr_ae
    filter_upwards [heq] with x hx; rw [hx,mul_assoc]
  change -(∫ x in G, c.eta (t,x)*k x) ≤ -δ*(bulk+nodes)
  rw [hmul,show (∫ x in G, d x*k x) = bulk+nodes by linarith only [hid],←neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hs) (add_nonneg hp hn)

/-- This is the smallest pointwise product of a signed wall slope with a trace
between two diffusivity bounds. Integrating it retains the adverse contribution
of the negative part of the slope. -/
def leastWallProduct (lo hi s : ℝ) := lo*s-(hi-lo)*max (-s) 0

theorem leastWallProduct_le {lo hi e : ℝ} (hlo : lo ≤ e) (hhi : e ≤ hi) (s : ℝ) :
    leastWallProduct lo hi s ≤ e*s := by
  by_cases hs : 0 ≤ s
  · simpa [leastWallProduct,max_eq_right (neg_nonpos.mpr hs)] using mul_le_mul_of_nonneg_right hlo hs
  · have h := mul_le_mul_of_nonpos_right hhi (le_of_not_ge hs)
    rw [leastWallProduct,max_eq_left (neg_nonneg.mpr (le_of_not_ge hs))]
    linarith only [h]

/-- This bound applies to a single fixed conductor-side profile and to every
elliptic measurable wall trace, including when its normal derivative changes sign. -/
theorem cavity_flux_signed_slope_lower {G D : Set (E 3)} (geo : Geometry G) {W : ToroidalTestWeight G}
    (w : ConductorWeightExtension W D) {lo hi : ℝ} (e : E 2 → ℝ)
    (hb : ∀ᵐ x ∂cavityBoundaryMeasure D, lo ≤ e x ∧ e x ≤ hi)
    (hs : Integrable (cavityNormalSlope geo w) (cavityBoundaryMeasure D))
    (he : Integrable (fun x => e x*cavityNormalSlope geo w x) (cavityBoundaryMeasure D)) :
    lo*(∫ x, cavityNormalSlope geo w x ∂cavityBoundaryMeasure D)-
      (hi-lo)*(∫ x, max (-cavityNormalSlope geo w x) 0 ∂cavityBoundaryMeasure D) ≤ cavityWeightFlux geo w e := by
  have hn : Integrable (fun x => max (-cavityNormalSlope geo w x) 0) (cavityBoundaryMeasure D) :=
    hs.neg.pos_part
  rw [←integral_const_mul,←integral_const_mul,←integral_sub (hs.const_mul lo) (hn.const_mul (hi-lo))]
  exact integral_mono_ae ((hs.const_mul lo).sub (hn.const_mul (hi-lo))) he
    (hb.mono (fun x h => leastWallProduct_le h.1 h.2 _))

/-- For measurable elliptic wall traces the signed lower bound is sharp. One
minimizing trace takes the lower diffusivity on positive slopes and the upper
diffusivity on negative slopes. -/
theorem cavity_flux_signed_slope_attained {G D : Set (E 3)} (geo : Geometry G) {W : ToroidalTestWeight G}
    (w : ConductorWeightExtension W D) {lo hi : ℝ} (hh : lo ≤ hi)
    (hs : Integrable (cavityNormalSlope geo w) (cavityBoundaryMeasure D)) :
    ∃ e : E 2 → ℝ, Measurable e ∧ (∀ x, lo ≤ e x ∧ e x ≤ hi) ∧
      Integrable (fun x => e x*cavityNormalSlope geo w x) (cavityBoundaryMeasure D) ∧
      cavityWeightFlux geo w e = lo*(∫ x, cavityNormalSlope geo w x ∂cavityBoundaryMeasure D)-
        (hi-lo)*(∫ x, max (-cavityNormalSlope geo w x) 0 ∂cavityBoundaryMeasure D) := by
  classical
  let s := cavityNormalSlope geo w
  let v := hs.aestronglyMeasurable.mk s
  let e := fun x => if 0 ≤ v x then lo else hi
  have hm : Measurable e := measurable_const.piecewise
    (measurableSet_le measurable_const hs.aestronglyMeasurable.stronglyMeasurable_mk.measurable) measurable_const
  have hn : Integrable (fun x => max (-s x) 0) (cavityBoundaryMeasure D) := hs.neg.pos_part
  have h := (hs.const_mul lo).sub (hn.const_mul (hi-lo))
  have heq : (fun x => e x*s x) =ᵐ[cavityBoundaryMeasure D] fun x => lo*s x-(hi-lo)*max (-s x) 0 := by
    filter_upwards [hs.aestronglyMeasurable.ae_eq_mk] with x hx
    change s x = v x at hx
    by_cases hp : 0 ≤ s x
    · simp [e,←hx,hp]
    · simp [e,←hx,hp,max_eq_left (neg_nonneg.mpr (le_of_not_ge hp))]; ring
  refine ⟨e,hm,fun x => by dsimp [e]; split <;> simp [hh],h.congr heq.symm,?_⟩
  change (∫ x, e x*s x ∂cavityBoundaryMeasure D) = _
  rw [integral_congr_ae heq,integral_sub (hs.const_mul lo) (hn.const_mul (hi-lo)),integral_const_mul,integral_const_mul]

end Cowling.Weak
