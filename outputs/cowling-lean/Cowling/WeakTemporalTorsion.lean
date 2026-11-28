module
public import Cowling.WeakWallDiffusion
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace Cowling.Weak

/-- A uniformly isolated minimizer in a separable metric space depends
measurably on the parameter if the energy at each fixed competitor does.
The proof selects approximate minimizers from a countable dense sequence. -/
theorem measurable_coercive_minimizer {X T : Type*} [MetricSpace X] [SecondCountableTopology X]
    [Nonempty X] [MeasurableSpace T] {F : T → X → ℝ} {u : T → X} {a : ℝ} (ha : 0 < a)
    (hm : ∀ x, Measurable (fun t => F t x)) (hc : ∀ t, Continuous (F t))
    (hl : ∀ t x, a * dist x (u t)^2 ≤ F t x-F t (u t)) : StronglyMeasurable u := by
  classical
  borelize X
  let v := denseSeq X
  have hv : DenseRange v := denseRange_denseSeq X
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hr n : 0 < r n := by dsimp [r]; positivity
  let P (n : ℕ) (t : T) (k : ℕ) := ∀ l : ℕ, F t (v k) < F t (v l)+a*r n^2
  have hex n t : ∃ k, P n t k := by
    have ht : F t (u t) < F t (u t)+a*r n^2 := by nlinarith only [mul_pos ha (sq_pos_of_pos (hr n))]
    have hO := isOpen_lt (hc t) (continuous_const (y := F t (u t)+a*r n^2))
    obtain ⟨k,hk⟩ := hv.exists_mem_open hO ⟨u t,ht⟩
    refine ⟨k,fun l => ?_⟩
    change F t (v k) < F t (u t)+a*r n^2 at hk
    linarith only [hk,hl t (v l),mul_nonneg ha.le (sq_nonneg (dist (v l) (u t)))]
  let k n t := Nat.find (hex n t)
  have hkm n : Measurable (k n) := by
    apply measurable_find
    intro i
    simp only [P,ofPred_forall]
    apply MeasurableSet.iInter
    intro l; exact measurableSet_lt (hm (v i)) ((hm (v l)).add measurable_const)
  have hp n t : F t (v (k n t)) ≤ F t (u t)+a*r n^2 :=
    hv.induction_on (u t) (isClosed_le continuous_const ((hc t).add continuous_const))
      (fun l => (Nat.find_spec (hex n t) l).le)
  apply stronglyMeasurable_of_tendsto atTop (fun n => (measurable_of_countable v |>.comp (hkm n)).stronglyMeasurable)
  apply tendsto_pi_nhds.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  apply (sq_le_sq₀ dist_nonneg (hr n).le).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  change a*dist (v (k n t)) (u t)^2 ≤ a*r n^2
  linarith only [hl t (v (k n t)),hp n t]

/-- Multiplication by a real scalar diffusivity is symmetric in the physical
current inner product. -/
theorem currentMultiplier_symmetric {d : E 3 → ℝ} (hm : Measurable d) {M : ℝ}
    (hb : ∀ x, |d x| ≤ M) (u v : Field) :
    inner ℝ u (currentMultiplier d hm hb v) = inner ℝ v (currentMultiplier d hm hb u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [currentMultiplier_ae d hm hb u,currentMultiplier_ae d hm hb v] with x hu hv
  rw [hu,hv,real_inner_smul_right,real_inner_smul_right,real_inner_comm]

/-- A fixed unit-diffusivity current represents the bulk and all cavity loads.
Coercivity bounds the change of the normalized corrector by the change of
the coefficient applied to the old current. -/
theorem torsion_current_stability {G : Set (E 3)} (geo : Geometry G) {A D : Field →L[ℝ] Field}
    {a : ℝ} (hA : ∀ k, a*‖k‖*‖k‖ ≤ inner ℝ k (A k))
    {v j w k : Field} (hv : CurlGraph G v j) (hr : Axisymmetric v) (hp : azimuthalProjection v = v)
    (hw : CurlGraph G w k) (hs : Axisymmetric w) (hq : azimuthalProjection w = w)
    (hj : UnitToroidalTorsion geo (A j)) (hk : UnitToroidalTorsion geo (D k)) :
    a*‖j-k‖ ≤ ‖(D-A) k‖ := by
  have hd : CurlGraph G (v-w) (j-k) := (curlGraphSubmodule G).sub_mem (x := (v,j)) (y := (w,k)) hv hw
  have ht : azimuthalProjection (v-w) = v-w := by rw [map_sub,hp,hq]
  have he := (hj _ _ hd (axisymmetricSubmodule.sub_mem hr hs) ht).trans (hk _ _ hd (axisymmetricSubmodule.sub_mem hr hs) ht).symm
  have hi : inner ℝ (j-k) (A (j-k)) = inner ℝ (j-k) ((D-A) k) := by
    simp only [map_sub,sub_apply,inner_sub_right,he]
  by_cases h : j-k = 0
  · simp [h]
  · have hpos : 0 < ‖j-k‖ := norm_pos_iff.mpr h
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      _ ≤ inner ℝ (j-k) (A (j-k)) := hA _
      _ ≤ ‖(D-A) k‖*‖j-k‖ := hi.trans_le ((real_inner_le_norm ..).trans_eq (mul_comm ..))

/-- For arbitrary jointly measurable elliptic diffusivity there is a strongly
measurable, uniformly energy-bounded family of exact prescribed-flux
correctors. The constants precede the entire diffusivity trajectory. -/
theorem geometry_measurable_torsion {G : Set (E 3)} (geo : Geometry G) {a M : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ × E 3 → ℝ) (hm : Measurable d)
      (hb : ∀ t x, a ≤ d (t,x) ∧ d (t,x) ≤ M),
      ∃ b j : ℝ → Field, StronglyMeasurable b ∧ StronglyMeasurable j ∧
        ∀ t, CurlGraph G (b t) (j t) ∧ Axisymmetric (b t) ∧ azimuthalProjection (b t) = b t ∧
          ‖b t‖+‖j t‖ ≤ C ∧ UnitToroidalTorsion geo (currentMultiplier (fun x => d (t,x))
            (hm.comp (measurable_const.prodMk measurable_id))
            (fun x => (abs_of_nonneg (ha.le.trans (hb t x).1)).symm ▸ (hb t x).2) (j t)) := by
  classical
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨P,hP⟩ := geometry_toroidal_current_recovery geo
  obtain ⟨v₀,j₀,hg₀,hr₀,hp₀,hj₀,_,_⟩ := geometry_nonnegative_variational_torsion geo
  let C := (‖P‖+1)*(‖j₀‖/a)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro d hm hb
  let A t := currentMultiplier (fun x => d (t,x)) (hm.comp (measurable_const.prodMk measurable_id))
    (fun x => (abs_of_nonneg (ha.le.trans (hb t x).1)).symm ▸ (hb t x).2)
  have hA t (k : Field) : a*‖k‖*‖k‖ ≤ inner ℝ k (A t k) :=
    currentMultiplier_coercive _ _ (fun x => (hb t x).1) k
  have hsym t (u v : Field) : inner ℝ u (A t v) = inner ℝ v (A t u) := currentMultiplier_symmetric _ _ _ _
  choose b j hg hr hp hgreen using fun t => geometry_coercive_variational_flux geo (A t) ha (hA t) 1 cavityCapacity
  have hu t : UnitToroidalTorsion geo (A t (j t)) := fun v k hg hr hp => by
    simpa only [one_mul] using hgreen t v k hg hr hp
  let S := {k : Field | ∃ v, CurlGraph G v k ∧ Axisymmetric v ∧ azimuthalProjection v = v}
  let f (t : ℝ) (k : S) := inner ℝ (k : Field) (A t k.val)-2*inner ℝ k.val j₀
  let u (t : ℝ) : S := ⟨j t,b t,hg t,hr t,hp t⟩
  have : Nonempty S := ⟨u 0⟩
  have hload (t) (k : S) : inner ℝ k.val (A t (j t)) = inner ℝ k.val j₀ := by
    obtain ⟨v,hv,hs,ht⟩ := k.property
    exact (hu t v k.val hv hs ht).trans (hj₀ v k.val hv hs ht).symm
  have hf (k : S) : Measurable (fun t => f t k) := by
    let z (p : ℝ × E 3) := d p*‖(k.val : Field) p.2‖^2
    have hmz : Measurable z := hm.mul ((((Lp.stronglyMeasurable k.val).measurable.comp measurable_snd).norm).pow_const 2)
    have he (t) : inner ℝ k.val (A t k.val) = ∫ x, z (t,x) := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [currentMultiplier_ae (fun x => d (t,x)) _ _ k.val] with x hx
      change A t k.val x = _ at hx
      rw [hx,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simpa only [f,he,Pi.sub_def] using hmz.stronglyMeasurable.integral_prod_right'.measurable.sub
      (measurable_const (a := 2*inner ℝ k.val j₀))
  have hcont (t) : Continuous (f t) := (continuous_subtype_val.inner ((A t).continuous.comp continuous_subtype_val)).sub
    (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  have hgap (t) (k : S) : a*dist k (u t)^2 ≤ f t k - f t (u t) := by
    have hc := hA t (k.val-j t)
    rw [map_sub,inner_sub_right,inner_sub_left,inner_sub_left,hsym t (j t) k.val,hload t k] at hc
    have hself := hload t (u t)
    change inner ℝ (j t) (A t (j t)) = inner ℝ (j t) j₀ at hself
    rw [Subtype.dist_eq,dist_eq_norm]
    change a*‖k.val-j t‖^2 ≤ (inner ℝ k.val (A t k.val)-2*inner ℝ k.val j₀)-
      (inner ℝ (j t) (A t (j t))-2*inner ℝ (j t) j₀)
    nlinarith only [hc,hself]
  have hmj : StronglyMeasurable j := continuous_subtype_val.comp_stronglyMeasurable
    (measurable_coercive_minimizer ha hf hcont hgap)
  have hfield (t) := hP (hg t) (hr t) (hp t)
  have hmb : StronglyMeasurable b := (funext hfield : (fun t => P (j t)) = b) ▸ P.continuous.comp_stronglyMeasurable hmj
  refine ⟨b,j,hmb,hmj,?_⟩
  intro t
  have hn : ‖j t‖ ≤ ‖j₀‖/a := by
    apply (le_div_iff₀ ha).mpr
    by_cases hz : j t = 0
    · simp [hz]
    · have h := (hA t (j t)).trans ((hload t (u t)).trans_le (real_inner_le_norm ..))
      change a*‖j t‖*‖j t‖ ≤ ‖j t‖*‖j₀‖ at h
      apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
      nlinarith only [h]
  refine ⟨hg t,hr t,hp t,?_,hu t⟩
  change ‖b t‖+‖j t‖ ≤ (‖P‖+1)*(‖j₀‖/a)
  rw [←hfield]
  nlinarith only [P.le_opNorm (j t),mul_le_mul_of_nonneg_left hn (norm_nonneg P),hn]

/-- The measurable correctors solve the signed diffusion identity for the
original almost-everywhere coefficient of every admissible weak solution.
Both the field and its current have geometry-uniform bounds at all times. -/
theorem admissible_measurable_signed_weight {G : Set (E 3)} (geo : Geometry G)
    {a M : ℝ} (ha : 0 < a) (hab : a ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} {c : Coefficients}, Admissible G c a M L →
      ∃ b j : ℝ → Field, StronglyMeasurable b ∧ StronglyMeasurable j ∧
        (∀ t, ‖b t‖+‖j t‖ ≤ C ∧ CurlGraph G (b t) (j t) ∧ Axisymmetric (b t) ∧ azimuthalProjection (b t) = b t) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
          ((∀ᵐ x ∂volume.restrict G, 0 ≤ toroidalAmplitude x (b t x)) ∧
            ∀ D ∈ toroidalCavities geo, 0 ≤ normalizedCavityMoment D (b t)) ∧
          ∀ {v k : Field}, CurlGraph G v k → Axisymmetric v → ∀ {ε : ℝ}, 0 < ε →
          -(∫ x in G, c.eta (t,x)*inner ℝ (massSlope ε (toroidalAmplitude x (v x)) •
            (k x-azimuthalPart x (k x))) (j t x)) =
            -(∫ x in G, massDensity ε (toroidalAmplitude x (v x)) ∂angularMeasure) -
            ∑ D ∈ toroidalCavities geo, cavityCapacity D*massDensity ε (normalizedCavityMoment D v) := by
  obtain ⟨C,hC,h⟩ := geometry_measurable_torsion (M := M) geo ha
  refine ⟨C,hC,?_⟩
  intro L c hc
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
  obtain ⟨b,j,hmb,hmj,hprofile⟩ := h d hm hb
  refine ⟨b,j,hmb,hmj,fun t => ⟨(hprofile t).2.2.2.1,(hprofile t).1,(hprofile t).2.1,(hprofile t).2.2.1⟩,?_⟩
  filter_upwards [he] with t ht
  obtain ⟨hg,hr,hp,_,hu⟩ := hprofile t
  have hs : Measurable (fun x : E 3 => d (t,x)) := hm.comp (measurable_const.prodMk measurable_id)
  have hbound (x) : |d (t,x)| ≤ M := (abs_of_nonneg (ha.le.trans (hb t x).1)).symm ▸ (hb t x).2
  have heq : currentMultiplier _ hs hbound (j t) = boundedFieldProduct _ hs hbound (j t) :=
    Lp.ext ((currentMultiplier_ae _ hs hbound (j t)).trans (boundedFieldProduct_ae _ hs hbound (j t)).symm)
  refine ⟨variational_weighted_torsion_nonnegative geo _ hs hbound (fun x => ha.le.trans (hb t x).1)
    hg hr hp (heq ▸ hu),?_⟩
  exact fun hv hrot _ hε => torsion_diffusion_of_representative geo hs hbound ht hu hv hrot hε

/-- Every strongly measurable and uniformly bounded physical field has
mean-square continuous time translations on compact intervals. This applies
to both the field and the curl of the general measurable torsion family. -/
theorem bounded_field_time_translations {f : ℝ → Field} (hm : StronglyMeasurable f) {C : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ C) (s T : ℝ) :
    Tendsto (fun h => ∫ t in Icc s T, ‖f (t+h)-f t‖^2) (𝓝 0) (𝓝 0) := by
  let D := Icc (s-1) (T+1)
  have hD : MeasurableSet D := measurableSet_Icc
  have hi : MemLp (D.indicator f) 2 volume := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr
    (MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb))
  let v : TimeField := hi.toLp _
  have hv : v =ᵐ[volume] D.indicator f := hi.coeFn_toLp
  have hzero : timeTranslate v 0 = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume 0)] with t ht
    exact ht.trans (by simp)
  have hlim : Tendsto (fun h => ‖timeTranslate v h-v‖^2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => ‖timeTranslate v h-v‖^2) := by
      have hv' := timeTranslate_continuous v
      fun_prop
    simpa only [hzero,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hc.tendsto 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall (fun h => integral_nonneg (fun _ => sq_nonneg _)))
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)] with h hh
  let z := timeTranslate v h-v
  have hz : z =ᵐ[volume] fun t => v (t+h)-v t :=
    (Lp.coeFn_sub _ _).trans ((Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume h)).sub Filter.EventuallyEq.rfl)
  have he : (∫ t in Icc s T, ‖f (t+h)-f t‖^2) = ∫ t in Icc s T, ‖z t‖^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (s := Icc s T) hv,
      ae_restrict_of_ae (s := Icc s T) ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hv),
      ae_restrict_of_ae (s := Icc s T) hz] with t ht h₁ h₂ h₃
    have hD₁ : t ∈ D := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hD₂ : t+h ∈ D := ⟨by linarith [ht.1,hh.1],by linarith [ht.2,hh.2]⟩
    change v (t+h) = _ at h₂
    rw [h₃,h₁,h₂,indicator_of_mem hD₁,indicator_of_mem hD₂]
  rw [he]
  have hi' := (memLp_two_iff_integrable_sq_norm (Lp.memLp z).aestronglyMeasurable).mp (Lp.memLp z)
  apply (setIntegral_le_integral hi' (ae_of_all _ (fun t => sq_nonneg ‖z t‖))).trans_eq
  simp_rw [←real_inner_self_eq_norm_sq]
  exact (L2.inner_def z z).symm

end Cowling.Weak
