module

public import Cowling.ClassicalHessianCZ
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal Classical
namespace Cowling
open Weak

/-- A continuous one-sided source extended by zero from a bounded conductor belongs
to every finite power space and also to the space of essentially bounded functions. -/
theorem bounded_conductor_indicator_memLp {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {Z : E 5 → ℝ} (hZ : Continuous Z) (q : ℝ≥0∞) : MemLp (G.indicator Z) q volume := by
  rw [memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet]
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hZ.continuousOn
  exact MemLp.of_bound hZ.aestronglyMeasurable M ((ae_restrict_mem ho.measurableSet).mono
    (fun x hx => hM x (subset_closure hx)))

/-- The ordinary conductor norm bounds the norm of each second derivative on any bounded
region. A single constant works for all regions, times, geometries and exponents
at least two. In particular a region can contain both sides of every cavity wall. -/
theorem poloidal_hessian_coordinate_power :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (d : PhysicalData) (_ : Geometry d.conductor)
      {K : Set (E 5)}, Bornology.IsBounded K →
      ∀ {p t : ℝ}, 2 ≤ p → 0 ≤ t → d.TransmissionRegularity → d.InteriorExtensionsAgree →
      d.VacuumHarmonicity → MatchedSpatialExtensions 2 d.conductor5 (d.w t) →
      Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) →
      ∀ i j : Fin 5,
        let H := spatialPartial j (spatialPartial i (d.w t))
        let z := laplacian (d.wInterior t)
        MemLp H (ENNReal.ofReal p) (volume.restrict K) ∧
          (eLpNorm H (ENNReal.ofReal p) (volume.restrict K)).toReal ≤
            D*p*(∫ x in d.conductor5, |z x|^p)^(1/p) := by
  obtain ⟨D,hD,est⟩ := hessian_ball_linear_estimate
  refine ⟨D,hD,?_⟩
  intro d geo K hKb p t hp ht htr hm hv hwall hfar i j H z
  let G := d.conductor5
  let w := d.w t
  have hG := d.lifted_conductor_open_bounded geo
  obtain ⟨Z,hZ,he⟩ := d.continuous_poloidal_source geo hm ht hwall
  let s := G.indicator Z
  have hs (q : ℝ≥0∞) : MemLp s q volume := bounded_conductor_indicator_memLp hG.1 hG.2 hZ q
  have inh (x : E 5) (hx : x ∈ G) : s x = z x := (indicator_of_mem hx Z).trans (he hx)
  have outh (x : E 5) (hx : x ∉ G) : s x = 0 := indicator_of_notMem hx Z
  let N := PDE.Vec 5
  let T : N → E 5 := WithLp.toLp 2
  let L : E 5 → N := WithLp.ofLp
  have hT : MeasurePreserving T volume volume := PiLp.volume_preserving_toLp (Fin 5)
  have hL : MeasurePreserving L volume volume := PiLp.volume_preserving_ofLp (Fin 5)
  have hTem : MeasurableEmbedding T := (MeasurableEquiv.toLp 2 _).measurableEmbedding
  let q := ENNReal.ofReal p
  obtain ⟨r,hr,hrg⟩ := (hKb.union hG.2).exists_pos_norm_le
  let U := PDE.euclideanBall (0 : N) (4*r)
  let V := PDE.euclideanBall (0 : N) (4*r/2)
  have hR : 0 < 4*r := by positivity
  have hsub : K ∪ G ⊆ L ⁻¹' V := by
    intro x hx
    apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (show 0 < 4*r/2 by positivity)).mpr
    rw [sub_zero,PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    change ‖x‖ < 4*r/2
    linarith only [hr,hrg x hx]
  have hVU : V ⊆ U := PDE.euclideanBall_mono (show 0 ≤ 4*r/2 by positivity) (by linarith)
  have hGU (x : N) (hx : x ∉ U) : T x ∉ G := fun h => hx (hVU (hsub (Or.inr h)))
  obtain ⟨hu,hg,hw⟩ := d.poloidal_hessian_weak_equation geo htr hm hv ht hwall hfar i
  let u := spatialPartial i w
  have hpair (a : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤) :
      (∫ x, dot (gradient u x) (gradient a x)) = ∫ x, s x*spatialPartial i a x := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := G) (f := fun x => s x*spatialPartial i a x)
      (fun x hx => by rw [outh x hx,zero_mul])]
    exact (hw a).2.2.trans (setIntegral_congr_fun hG.1.measurableSet
      (fun x hx => congrArg (· * spatialPartial i a x) (inh x hx).symm))
  obtain ⟨v,_,hvgrad,hvsol⟩ := hessian_coordinate_weak_solution i hu (hs 2) hg
    (fun a => ⟨(hw a).1,hpair a⟩) U
  let F (x : N) := (-s (T x)) • PDE.basisVec i
  have hfn (x : N) : PDE.vecEuclideanNorm (F x) = |s (T x)| := by
    simp only [F,PDE.vecEuclideanNorm_smul,PDE.vecEuclideanNorm_basisVec,abs_neg,mul_one]
  have hfq : MemLp (fun x => PDE.vecEuclideanNorm (F x)) q volume := by
    simpa only [hfn,Function.comp_apply,Real.norm_eq_abs] using ((hs q).comp_measurePreserving hT).norm
  have hcoord (k : Fin 5) : AEStronglyMeasurable (fun x => F x k) (PDE.volumeOn U) :=
    ((((hs 2).comp_measurePreserving hT).restrict U).neg.mul_const (PDE.basisVec i k)).aestronglyMeasurable
  have hfn2 (x : N) : PDE.vecNormSq (F x) = (s (T x))^2 := by
    rw [←PDE.vecEuclideanNorm_sq,hfn,sq_abs]
  obtain ⟨hH,_,hen⟩ := d.poloidal_hessian_energy geo htr hm hv ht hwall hfar
  have rowI : Integrable (fun x : N => PDE.vecNormSq (v.grad x)) := by
    simp only [hvgrad,PDE.vecNormSq_eq_sum_sq]
    apply integrable_finsetSum
    intro k _
    have hk := (hg k).comp_measurePreserving hT
    exact (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).1 hk
  have globalRow (x : N) : PDE.vecNormSq (v.grad x) ≤ hessianSquare w (T x) := by
    simp only [hvgrad,PDE.vecNormSq_eq_sum_sq,hessianSquare]
    exact Finset.sum_le_sum fun k _ => Finset.single_le_sum
      (fun l _ => sq_nonneg (spatialPartial k (spatialPartial l w) (T x))) (Finset.mem_univ i)
  have hE : (∫ x in U, PDE.vecNormSq (v.grad x)) ≤ ∫ x in U, PDE.vecNormSq (F x) := by
    calc _ ≤ ∫ x, PDE.vecNormSq (v.grad x) := setIntegral_le_integral rowI (ae_of_all _ (fun _ => PDE.vecNormSq_nonneg _))
         _ ≤ ∫ x, hessianSquare w (T x) := integral_mono rowI ((hT.integrable_comp_emb hTem).mpr hH) globalRow
         _ = ∫ x in G, z x^2 := (hT.integral_comp hTem _).trans hen
         _ = ∫ x, s x^2 := by
           rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := G) (f := fun x => s x^2)
             (fun x hx => by rw [outh x hx]; norm_num)]
           exact setIntegral_congr_fun hG.1.measurableSet (fun x hx => congrArg (· ^ (2:ℕ)) (inh x hx).symm)
         _ = ∫ x in U, PDE.vecNormSq (F x) := by
           simp only [hfn2]
           rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => (s (T x))^2)
             (fun x hx => by rw [outh _ (hGU x hx)]; norm_num)]
           exact (hT.integral_comp hTem (fun x => s x^2)).symm
  obtain ⟨hrow,Hrow⟩ := est hp hR v F hcoord (hfq.restrict U) hvsol hE
  have mrow : MeasurableSet V := (PDE.isOpen_euclideanBall _ _).measurableSet
  have pull := hL.restrict_preimage mrow
  have hdom (x : E 5) : |H x| ≤ PDE.vecEuclideanNorm (v.grad (L x)) := by
    simpa only [hvgrad] using PDE.abs_apply_le_vecEuclideanNorm (v.grad (L x)) j
  have hmeasure : volume.restrict K ≤ volume.restrict (L ⁻¹' V) :=
    Measure.restrict_mono ((subset_union_left (t := G)).trans hsub) le_rfl
  have hrowK := (hrow.comp_measurePreserving pull).mono_measure hmeasure
  have hmH : Measurable H := measurable_fderiv_apply_const ℝ u _
  have hmaj (x : E 5) : ‖H x‖ ≤ ‖PDE.vecEuclideanNorm (v.grad (L x))‖ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)] using hdom x
  refine ⟨hrowK.of_le hmH.aestronglyMeasurable (ae_of_all _ hmaj),?_⟩
  have hh : eLpNorm H q (volume.restrict K) ≤ eLpNorm (fun x => PDE.vecEuclideanNorm (v.grad x)) q (PDE.volumeOn V) := by
    rw [← eLpNorm_comp_measurePreserving (p := q) hrow.aestronglyMeasurable pull]
    exact (eLpNorm_mono hmH.aestronglyMeasurable hmaj).trans (eLpNorm_mono_measure _ hmeasure)
  have hFbound : PDE.euclideanFieldLpNormOn U q F (hfq.restrict U) ≤
      (∫ x in G, |z x|^p)^(1/p) := by
    change (eLpNorm _ q (volume.restrict U)).toReal ≤ _
    apply (ENNReal.toReal_mono hfq.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
    have heNorm : eLpNorm (fun x => PDE.vecEuclideanNorm (F x)) q volume = eLpNorm s q volume := by
      simp only [hfn,←Real.norm_eq_abs]
      change eLpNorm (fun x => ‖(s ∘ T) x‖) q volume = _
      rw [eLpNorm_norm _ ((hs q).comp_measurePreserving hT).aestronglyMeasurable]
      exact eLpNorm_comp_measurePreserving (hs q).aestronglyMeasurable hT
    have hp0 : 0 < p := by linarith
    rw [heNorm,PDE.toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv hp0 (hs q)]
    apply le_of_eq
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := G) (f := fun x => ‖s x‖^p)
      (fun x hx => by rw [outh x hx,norm_zero,Real.zero_rpow hp0.ne'])]
    exact setIntegral_congr_fun hG.1.measurableSet (fun x hx => by rw [inh x hx,Real.norm_eq_abs])
  exact ((ENNReal.toReal_mono hrow.eLpNorm_ne_top hh).trans Hrow).trans
    (mul_le_mul_of_nonneg_left hFbound (mul_nonneg (zero_le_one.trans hD) (by linarith)))

end Cowling
