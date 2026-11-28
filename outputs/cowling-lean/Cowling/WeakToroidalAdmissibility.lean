module

public import Cowling.WeakToroidalTestLimit

@[expose] public section

/-! The regularized unsigned-mass test belongs to the whole-space physical curl graph.
Its current vanishes in every vacuum region. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Cowling.Weak

def nonlinearToroidalTest {ε : ℝ} (he : 0 < ε) (b : Field) : Field :=
  circulationProduct _ (mass_multipliers he).1.1 (mass_multipliers he).1.2 b (azimuthalProjection b)

def nonlinearToroidalCurrent {ε : ℝ} (he : 0 < ε) (b j : Field) : Field :=
  circulationProduct _ (mass_multipliers he).2.1 (mass_multipliers he).2.2 b (meridionalProjection j)

theorem nonlinearToroidalTest_ae {ε : ℝ} (he : 0 < ε) (b : Field) :
    nonlinearToroidalTest he b =ᵐ[volume] fun x => toroidalTestValue ε x (b x) := by
  filter_upwards [boundedFieldProduct_ae _ ((mass_multipliers he).1.1.measurable.comp (toroidalAmplitude_measurable b))
    (fun x => (mass_multipliers he).1.2 (toroidalAmplitude x (b x))) (azimuthalProjection b),azimuthalProjection_ae b] with x h ha
  change nonlinearToroidalTest he b x = _ at h
  rw [h,ha,azimuthalPart,smul_smul,toroidalTestValue]
  congr 1
  change (Real.sqrt ((toroidalAmplitude x (b x))^2+ε^2))⁻¹*toroidalAmplitude x (b x) = toroidalAmplitude x (b x)/_
  ring

theorem nonlinearToroidalCurrent_ae {ε : ℝ} (he : 0 < ε) (b j : Field) :
    nonlinearToroidalCurrent he b j =ᵐ[volume] fun x => toroidalTestCurrent ε x (b x) (j x) := by
  filter_upwards [boundedFieldProduct_ae _ ((mass_multipliers he).2.1.measurable.comp (toroidalAmplitude_measurable b))
    (fun x => (mass_multipliers he).2.2 (toroidalAmplitude x (b x))) (meridionalProjection j),meridionalProjection_ae j] with x h ha
  change nonlinearToroidalCurrent he b j x = _ at h
  rw [h,ha]; rfl

theorem nonlinearToroidalTest_continuous {ε : ℝ} (he : 0 < ε) : Continuous (nonlinearToroidalTest he) := by
  let f := fun b : Field => (b,azimuthalProjection b)
  have hf : Continuous f := continuous_id.prodMk azimuthalProjection.continuous
  change Continuous ((fun p : Field × Field => circulationProduct (massFactor ε) (mass_multipliers he).1.1 (mass_multipliers he).1.2 p.1 p.2) ∘ f)
  exact (circulationProduct_continuous (massFactor ε) (mass_multipliers he).1.1 (mass_multipliers he).1.2).comp hf

theorem nonlinearToroidalCurrent_continuous {ε : ℝ} (he : 0 < ε) :
    Continuous (fun p : Field × Field => nonlinearToroidalCurrent he p.1 p.2) :=
  (circulationProduct_continuous _ (mass_multipliers he).2.1 (mass_multipliers he).2.2).comp
    (continuous_fst.prodMk (meridionalProjection.continuous.comp continuous_snd))

/-- These representatives describe a smooth tangential field and its distributional derivatives. -/
def SmoothToroidalPair (b j : Field) : Prop :=
  ∃ f : E 3 → E 3, ContDiff ℝ ∞ f ∧ b =ᵐ[volume] f ∧ j =ᵐ[volume] curl3 f ∧
    (∀ᵐ x ∂volume, divergence f x = 0) ∧ ∀ x, ∃ a : ℝ, f x = a • unitCavityField x

theorem smooth_nonlinear_pair {ε : ℝ} (he : 0 < ε) {b j : Field} {f l : E 3 → E 3}
    (hf : b =ᵐ[volume] f) (hj : j =ᵐ[volume] l) (hfs : ContDiff ℝ ∞ f) (hls : ContDiff ℝ ∞ l)
    (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (hcurl : ∀ x, curl3 f x = l x) :
    SmoothToroidalPair (nonlinearToroidalTest he b) (nonlinearToroidalCurrent he b j) := by
  let T := fun x => toroidalTestValue ε x (f x)
  have hd : ∀ᵐ x ∂volume, divergence T x = 0 ∧ curl3 T x = toroidalTestCurrent ε x (f x) (l x) := by
    filter_upwards [radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx
    have hp : 0 < Real.sqrt (rhoSquared3 x) := hx
    simpa only [hcurl] using toroidal_test_derivatives he (hfs.differentiable (by simp)) hrot x (Real.sqrt_pos.mp hp).ne'
  refine ⟨T,smooth_toroidal_test he hfs hls (funext hcurl) hrot,?_,?_,hd.mono (fun _ h => h.1),?_⟩
  · filter_upwards [nonlinearToroidalTest_ae he b,hf] with x h hi
    change nonlinearToroidalTest he b x = toroidalTestValue ε x (f x)
    rw [h,hi]
  · filter_upwards [nonlinearToroidalCurrent_ae he b j,hf,hj,hd] with x h hi hj' h₁
    rw [h,hi,hj',h₁.2]
  · intro x
    exact ⟨massSlope ε (toroidalAmplitude x (f x)),rfl⟩

/-- Smooth toroidal fields approximate the nonlinear test and its actual current together.
Each approximating test is tangential to the circles about the axis. -/
theorem approximate_nonlinear_toroidal_test {ε : ℝ} (he : 0 < ε) {G : Set (E 3)} {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) :
    ∃ F K : ℕ → Field, Tendsto F atTop (𝓝 (nonlinearToroidalTest he b)) ∧
      Tendsto K atTop (𝓝 (nonlinearToroidalCurrent he b j)) ∧ ∀ n, SmoothToroidalPair (F n) (K n) := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  have hlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f l hf hl hfs hls hrot hcurl hb hj using (fun n => approximate_toroidal_current hg ha (hd n))
  let F := fun n => (hf n).toLp (f n)
  let J := fun n => (hl n).toLp (l n)
  have hF : Tendsto F atTop (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb hlim)
  have hJ : Tendsto J atTop (𝓝 j) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hj hlim)
  refine ⟨fun n => nonlinearToroidalTest he (F n),fun n => nonlinearToroidalCurrent he (F n) (J n),?_,?_,?_⟩
  · exact ((nonlinearToroidalTest_continuous he).tendsto b).comp hF
  · let q := fun n => (F n,J n)
    let N := fun p : Field × Field => nonlinearToroidalCurrent he p.1 p.2
    have hq : Tendsto q atTop (𝓝 (b,j)) := hF.prodMk_nhds hJ
    change Tendsto (N ∘ q) atTop (𝓝 (N (b,j)))
    exact ((nonlinearToroidalCurrent_continuous he).tendsto (b,j)).comp hq
  · intro n
    exact smooth_nonlinear_pair he (hf n).coeFn_toLp (hl n).coeFn_toLp (hfs n) (hls n) (hrot n) (hcurl n)

theorem smooth_toroidal_graph_univ {b j : Field} (hs : SmoothToroidalPair b j) : CurlGraph univ b j := by
  obtain ⟨f,hsm,hf,hk,hd,_⟩ := hs
  obtain ⟨hdiv,hcurl⟩ := smooth_curl_div_pair hsm
  refine ⟨fun p => ?_,fun v => ?_,by simp⟩
  · calc
     _ = ∫ x, inner ℝ (f x) (gradient p x) := integral_congr_ae (hf.mono (fun _ h => congrArg (fun z => inner ℝ z _) h))
     _ = _ := (hdiv p).trans (by
       rw [neg_eq_zero]
       exact integral_eq_zero_of_ae (hd.mono (fun x h => by change divergence f x*p x = 0; rw [h,zero_mul])))
  · calc
     _ = ∫ x, inner ℝ (f x) (curl3 v x) := integral_congr_ae (hf.mono (fun _ h => congrArg (fun z => inner ℝ z _) h))
     _ = ∫ x, inner ℝ (curl3 f x) (v x) := hcurl v
     _ = _ := integral_congr_ae (hk.mono (fun _ h => congrArg (fun z => inner ℝ z _) h.symm))

/-- The nonlinear test and its stated current form a physical graph pair at every
axisymmetric spatial graph pair, including the axis and all conductor interfaces. -/
theorem nonlinear_toroidal_graph {ε : ℝ} (he : 0 < ε) {G : Set (E 3)} {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) :
    CurlGraph G (nonlinearToroidalTest he b) (nonlinearToroidalCurrent he b j) := by
  obtain ⟨F,K,hF,hK,hs⟩ := approximate_nonlinear_toroidal_test he hg ha
  have hn (n) : CurlGraph univ (F n) (K n) := smooth_toroidal_graph_univ (hs n)
  have hg' := (isClosed_curlGraph univ).mem_of_tendsto (hF.prodMk_nhds hK) (Eventually.of_forall hn)
  refine ⟨hg'.solenoidal,hg'.curl_eq,?_⟩
  filter_upwards [ae_restrict_of_ae (s := Gᶜ) (nonlinearToroidalCurrent_ae he b j),hg.vacuum] with x h hx
  simp [h,hx,toroidalTestCurrent,azimuthalPart,toroidalAmplitude]

end Cowling.Weak
