module
public import Cowling.WeakToroidalDissipation

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace Cowling.Weak

theorem circulationProduct_zero (a : ℝ → ℝ) (ha : Continuous a) {C : ℝ}
    (hb : ∀ r, |a r| ≤ C) (h : a 0 = 1) (v : Field) : circulationProduct a ha hb 0 v = v := by
  apply Lp.ext
  filter_upwards [boundedFieldProduct_ae _ (ha.measurable.comp (toroidalAmplitude_measurable 0))
    (fun x => hb (toroidalAmplitude x ((0 : Field) x))) v] with x hx
  change circulationProduct a ha hb 0 v x = _ at hx
  simp [hx,toroidalAmplitude,h]

theorem circulationProduct_smul (a : ℝ → ℝ) (ha : Continuous a) {C : ℝ}
    (hb : ∀ r, |a r| ≤ C) (b v : Field) (s : ℝ) :
    circulationProduct a ha hb b (s • v) = s • circulationProduct a ha hb b v := by
  let g := fun x => a (toroidalAmplitude x (b x))
  have hm : Measurable g := ha.measurable.comp (toroidalAmplitude_measurable b)
  have hbound x : |g x| ≤ C := hb _
  apply Lp.ext
  filter_upwards [boundedFieldProduct_ae g hm hbound (s • v),boundedFieldProduct_ae g hm hbound v,
    Lp.coeFn_smul s v,Lp.coeFn_smul s (circulationProduct a ha hb b v)] with x hx hy hz hu
  change circulationProduct a ha hb b (s • v) x = _ at hx
  change circulationProduct a ha hb b v x = _ at hy
  rw [hx,hu,hz]; simp only [Pi.smul_apply,hy]; exact smul_comm _ _ _

theorem continuous_circulation_scale (a : ℝ → ℝ) (ha : Continuous a) {C : ℝ}
    (hb : ∀ r, |a r| ≤ C) (b v : Field) :
    Continuous (fun s : ℝ => circulationProduct a ha hb (s • b) v) := by
  let p : ℝ → Field × Field := fun s => (s • b,v)
  have hp : Continuous p := (continuous_id.smul continuous_const).prodMk continuous_const
  exact (circulationProduct_continuous a ha hb).comp (f := p) hp

/-- The toroidal magnetic field has exactly the meridional current as its global
distributional curl. The complementary pair satisfies the same graph conditions.
Both statements include the conductor interfaces. -/
theorem axisymmetric_component_graphs {G : Set (E 3)} {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) :
    CurlGraph G (azimuthalProjection b) (meridionalProjection j) ∧
      CurlGraph G (meridionalProjection b) (azimuthalProjection j) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  let F := fun s : ℝ => circulationProduct _ (mass_multipliers h1).1.1 (mass_multipliers h1).1.2 (s • b) (azimuthalProjection b)
  let K := fun s : ℝ => circulationProduct _ (mass_multipliers h1).2.1 (mass_multipliers h1).2.2 (s • b) (meridionalProjection j)
  have hmem (s : ℝ) (hs : s ≠ 0) : (F s,K s) ∈ curlGraphSubmodule G := by
    have hsG : CurlGraph G (s • b) (s • j) := (curlGraphSubmodule G).smul_mem s (x := (b,j)) hg
    have hsA : Axisymmetric (s • b) := axisymmetricSubmodule.smul_mem s ha
    have hn := nonlinear_toroidal_graph h1 hsG hsA
    have hsF : nonlinearToroidalTest h1 (s • b) = s • F s := by
      unfold nonlinearToroidalTest; rw [map_smul,circulationProduct_smul]
    have hsK : nonlinearToroidalCurrent h1 (s • b) (s • j) = s • K s := by
      unfold nonlinearToroidalCurrent; rw [map_smul,circulationProduct_smul]
    rw [hsF,hsK] at hn
    have hdiv := (curlGraphSubmodule G).smul_mem s⁻¹ (x := s • (F s,K s)) hn
    simpa [smul_smul,hs] using hdiv
  have hF : Continuous F := continuous_circulation_scale (massFactor 1) (mass_multipliers h1).1.1 (mass_multipliers h1).1.2 b (azimuthalProjection b)
  have hK : Continuous K := continuous_circulation_scale (massCurvature 1) (mass_multipliers h1).2.1 (mass_multipliers h1).2.2 b (meridionalProjection j)
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hg₀ : CurlGraph G (F 0) (K 0) := (isClosed_curlGraph G).mem_of_tendsto
    (((hF.prodMk hK).tendsto 0).comp hs) (Eventually.of_forall (fun n => hmem (s n) (by dsimp [s]; positivity)))
  have hzF : F 0 = azimuthalProjection b := by
    dsimp only [F]; rw [zero_smul]; apply circulationProduct_zero; norm_num [massFactor]
  have hzK : K 0 = meridionalProjection j := by
    dsimp only [K]; rw [zero_smul]; apply circulationProduct_zero; norm_num [massCurvature]
  rw [hzF,hzK] at hg₀
  refine ⟨hg₀,?_⟩
  have hsub : CurlGraph G (b-azimuthalProjection b) (j-meridionalProjection j) :=
    (curlGraphSubmodule G).sub_mem (x := (b,j)) (y := (azimuthalProjection b,meridionalProjection j)) hg hg₀
  simpa [meridionalProjection] using hsub

end Cowling.Weak
