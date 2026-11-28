module

public import Cowling.WeakStreamBound
public import Cowling.WeakInitialWindow
public import Cowling.WeakPoloidalBarrierTime
public import Cowling.WeakToroidalCurrent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- On every fixed ball the recovered potential of an axisymmetric global curl
graph pair is bounded almost everywhere by the square root of radius times the
sum of the physical field and current norms. -/
theorem graph_local_poloidal_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Set (E 3)} {b j : Field}, CurlGraph G b j → Axisymmetric b →
      ∀ {u : poloidalEnergySpace}, cylindricalCurl u = meridionalProjection b →
      ∀ᵐ p ∂volume.restrict meridianHalf, p.1^2+p.2^2 ≤ R^2 →
        |poloidalValue u.val p| ≤ C*(‖b‖+‖j‖)*Real.sqrt p.1 := by
  obtain ⟨C,hC,hbound⟩ := smooth_local_stream_bound hR
  refine ⟨C,hC,?_⟩
  intro G b j hg hr u hu
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hep (n) : 0 < ε n := by dsimp [ε]; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f l hf hl hfs _hls hrot hdiv hcurl hb hj using (fun n => approximate_solenoidal_field_and_curl hg hr (hep n))
  let F := fun n => (hf n).toLp (f n)
  let J := fun n => (hl n).toLp (l n)
  let A := fun n => ‖F n‖+‖J n‖+ε n
  have hcF : Tendsto F atTop (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb he0)
  have hcJ : Tendsto J atTop (𝓝 j) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hj he0)
  have hA : Tendsto A atTop (𝓝 (‖b‖+‖j‖)) := by simpa [A] using (hcF.norm.add hcJ.norm).add he0
  have hAp n : 0 < A n := add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hep n)
  obtain ⟨P,_,hleft,_⟩ := cylindrical_energy_potential_operator
  let U := fun v : Field => P (meridionalProjection v)
  have hU : Continuous U := P.continuous.comp meridionalProjection.continuous
  have hUb : U b = u := by change P (meridionalProjection b) = _; rw [←hu,hleft]
  have henergy {g : E 3 → E 3} (h : MemLp g 2 volume) : (∫ x, ‖g x‖^2) = ‖h.toLp g‖^2 := by
    rw [←field_energy_integral]
    exact integral_congr_ae (h.coeFn_toLp.symm.mono (fun x hx => congrArg (fun v : E 3 => ‖v‖^2) hx))
  have hseq n : ∀ᵐ p ∂volume.restrict meridianHalf, p.1^2+p.2^2 ≤ R^2 →
      |poloidalValue (U (F n)).val p| ≤ C*A n*Real.sqrt p.1 := by
    obtain ⟨v,hv,hv'⟩ := smooth_stream_recovery (hfs n) (hf n) (hrot n) (hdiv n)
    have he : U (F n) = v := by change P (meridionalProjection (F n)) = _; rw [←hv',hleft]
    rw [he]
    have hjl : curl3 (f n) = l n := funext (hcurl n)
    have h₁ : (∫ x, ‖f n x‖^2) ≤ A n^2 := by
      rw [henergy (hf n)]
      apply (sq_le_sq₀ (norm_nonneg _) (hAp n).le).mpr
      change ‖F n‖ ≤ ‖F n‖+‖J n‖+ε n
      linarith only [norm_nonneg (J n),hep n]
    have h₂ : (∫ x, ‖curl3 (f n) x‖^2) ≤ A n^2 := by
      rw [hjl,henergy (hl n)]
      apply (sq_le_sq₀ (norm_nonneg _) (hAp n).le).mpr
      change ‖J n‖ ≤ ‖F n‖+‖J n‖+ε n
      linarith only [norm_nonneg (F n),hep n]
    have H := hbound (hfs n) (hrot n) (hdiv n) (hf n) (hjl ▸ hl n) (hAp n) h₁ h₂
    filter_upwards [hv 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with p hp hpos
    intro hloc
    have hp₀ : 0 < p.1 := hpos
    change v.val 2 p = streamPotential _ p/Real.sqrt p.1 at hp
    rw [poloidalValue,hp,show Real.sqrt p.1*(streamPotential (fun y => f n (meridianLine y) 2) p/Real.sqrt p.1) = streamPotential _ p by field_simp [(Real.sqrt_pos.mpr hp₀).ne']]
    exact H p hp₀ hloc
  have hconv : Tendsto (fun n => (U (F n)).val) atTop (𝓝 u.val) := by
    rw [←hUb]; exact continuous_subtype_val.continuousAt.tendsto.comp (hU.continuousAt.tendsto.comp hcF)
  have hpart := (tendsto_pi_nhds.mp hconv) (2 : Fin 3)
  obtain ⟨m,hm,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hpart).exists_seq_tendsto_ae
  filter_upwards [hpoint,ae_all_iff.mpr hseq] with p hp hseq'
  intro hloc
  have hv : Tendsto (fun n => |poloidalValue (U (F (m n))).val p|) atTop (𝓝 |poloidalValue u.val p|) :=
    ((tendsto_const_nhds (x := Real.sqrt p.1)).mul hp).abs
  have hB : Tendsto (fun n => C*A (m n)*Real.sqrt p.1) atTop (𝓝 (C*(‖b‖+‖j‖)*Real.sqrt p.1)) :=
    (tendsto_const_nhds.mul (hA.comp hm.tendsto_atTop)).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hv hB (fun n => hseq' (m n) hloc)

/-- On a bounded physical ball both profiles in the transmission barrier
dominate a common positive multiple of the square root of radius. -/
theorem transmission_barrier_lower_on_ball {R k c : ℝ} (hR : 0 < R) (hk : 0 < k) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ {r z : ℝ}, 0 < r → r^2+z^2 ≤ R^2 →
      d*Real.sqrt r ≤ transmissionBarrier k c r z := by
  let a := (k*Real.exp (-k*R^2))^(3/4 : ℝ)
  let b := c/(1+R^2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨min a b/2,by positivity,?_⟩
  intro r z hr h
  let P := weakPoloidalBarrier k r
  let Q := exteriorProfile c r z
  let m := min a b*Real.sqrt r
  have hm : 0 < m := mul_pos (lt_min ha hb) (Real.sqrt_pos.mpr hr)
  have hrR := (sq_le_sq₀ hr.le hR.le).mp (by linarith only [h,sq_nonneg z])
  have hP : m ≤ P := (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)).trans
    (weakPoloidalBarrier_sqrt_bounds hk hr hrR).1
  have hQ : m ≤ Q := by
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)).trans
    change (c/(1+R^2))*Real.sqrt r ≤ c*Real.sqrt r/(1+r^2+z^2)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [h])
  change min a b/2*Real.sqrt r ≤ P*Q/(P+Q)
  apply (le_div_iff₀ (add_pos (hm.trans_le hP) (hm.trans_le hQ))).mpr
  calc
    _ = m/2*(P+Q) := by dsimp [m]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hQ (hm.le.trans hP),mul_le_mul_of_nonneg_right hP (hm.le.trans hQ)]

/-- Every finite-energy solution with symmetric initial data has a time in its
first unit interval at which its recovered potential is dominated in the
conductor by the transmission barrier times the initial field norm. All
constants precede the coefficients, initial data and solution. -/
theorem solution_initial_poloidal_barrier {G : Set (E 3)} (geo : Geometry G) {a M L k c : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hk : 0 < k) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {v : Coefficients}, Admissible G v a M L →
      ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∀ P : ℝ → Prop, (∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 1), P r) →
      ∃ s ∈ Ioo (0:ℝ) 1, P s ∧ CurlGraph G (B s) (J s) ∧ ‖B s‖+‖J s‖ ≤ K*‖B 0‖ ∧
        ∀ {u : poloidalEnergySpace}, cylindricalCurl u = meridionalProjection (B s) →
          ∀ᵐ x ∂volume.restrict G, |poloidalValue u.val (radiusHeight x)| ≤
            (K*‖B 0‖)*transmissionBarrier k c (radiusHeight x).1 (radiusHeight x).2 := by
  obtain ⟨R,hR,hball⟩ := geo.bounded.exists_pos_norm_le
  obtain ⟨C,hC,hbound⟩ := graph_local_poloidal_bound hR
  obtain ⟨d,hd,hbar⟩ := transmission_barrier_lower_on_ball hR hk hc
  obtain ⟨Q,N,hQ,hN,hwin⟩ := solution_initial_window geo ha hM hL
  let U := Real.sqrt (Real.exp (2*Q))+Real.sqrt N
  have hU : 0 < U := add_pos (Real.sqrt_pos.mpr (Real.exp_pos _)) (Real.sqrt_pos.mpr hN)
  let K := max U (C*U/d)
  have hUK : U ≤ K := le_max_left ..
  have hCK : C*U/d ≤ K := le_max_right ..
  refine ⟨K,hU.trans_le hUK,?_⟩
  intro v hv B J sol hsym P hP
  obtain ⟨hE,_,hJ⟩ := hwin hv sol
  obtain ⟨s,hs,hsP,hg,hj⟩ := hJ P hP
  have he : ‖B s‖^2 ≤ Real.exp (2*Q)*‖B 0‖^2 := by
    apply (hE s hs.1.le).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hQ (sub_nonneg.mpr hs.2.le)])
  have hnorm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 ≤ y*‖B 0‖^2) : x ≤ Real.sqrt y*‖B 0‖ := by
    apply (sq_le_sq₀ hx (by positivity)).mp
    rwa [mul_pow,Real.sq_sqrt hy]
  have hBJ : ‖B s‖+‖J s‖ ≤ U*‖B 0‖ := by
    rw [show U*‖B 0‖ = Real.sqrt (Real.exp (2*Q))*‖B 0‖+Real.sqrt N*‖B 0‖ from add_mul ..]
    exact add_le_add (hnorm (norm_nonneg _) (Real.exp_pos _).le he) (hnorm (norm_nonneg _) hN.le hj)
  refine ⟨s,hs,hsP,hg,hBJ.trans (mul_le_mul_of_nonneg_right hUK (norm_nonneg _)),?_⟩
  intro u hu
  have hsp := hbound hg (solution_preserves_initial_symmetry geo ha hM hL hv sol hsym hs.1.le) hu
  filter_upwards [ae_restrict_of_ae (radiusHeight_quasi.ae hsp),
    ae_restrict_of_ae (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)),
    ae_restrict_mem geo.isOpen.measurableSet] with x hx hp hG
  let r := (radiusHeight x).1
  let z := (radiusHeight x).2
  have hr : 0 < r := hp
  have hdis : r^2+z^2 ≤ R^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr (hball x hG)
    rw [norm3_sq] at h
    change (Real.sqrt (rhoSquared3 x))^2+(x 2)^2 ≤ R^2
    rwa [Real.sq_sqrt (rhoSquared3_nonneg x)]
  apply (hx hdis).trans
  calc
    _ ≤ C*(U*‖B 0‖)*Real.sqrt r := by gcongr
    _ = (C*U/d*‖B 0‖)*(d*Real.sqrt r) := by field_simp [hd.ne']
    _ ≤ (C*U/d*‖B 0‖)*transmissionBarrier k c r z := mul_le_mul_of_nonneg_left (hbar hr hdis) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (norm_nonneg _))
      ((mul_nonneg hd.le (Real.sqrt_nonneg r)).trans (hbar hr hdis))

/-- For piecewise separable diffusivity and vanishing meridional flow the
all-time two-sided comparison follows directly from finite initial energy.
Differential rotation can depend on both space and time. -/
theorem solution_diffusion_poloidal_decay {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ k c rate K : ℝ, 0 < k ∧ 0 < c ∧ 0 < rate ∧ 0 < K ∧
      ∀ {v : Coefficients}, Admissible G v a M L → PiecewiseSeparablePoloidalDiffusion G v a →
      ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∃ s ∈ Ioo (0:ℝ) 1, ∃ u : ℝ → poloidalEnergySpace,
        (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
        ∀ t ≥ s, ∀ᵐ p ∂volume.restrict meridianHalf, |poloidalValue (u t).val p| ≤
          (K*‖B 0‖)*Real.exp (-rate*(t-s))*transmissionBarrier k c p.1 p.2 := by
  obtain ⟨k,c,rate,hk,hc,hr,hprop⟩ := diffusion_barrier_all_times geo ha
  obtain ⟨K,hK,hstart⟩ := solution_initial_poloidal_barrier geo ha hM hL hk hc
  refine ⟨k,c,rate,K,hk,hc,hr,hK,?_⟩
  intro v hv hsep B J sol hsym
  obtain ⟨u,hcurl,h⟩ := hprop hM hL hv hsep sol hsym
  obtain ⟨s,hs,_,_,_,hinit⟩ := hstart hv sol hsym (fun _ => True) (ae_of_all _ (fun _ => trivial))
  have hi := hinit (hcurl s hs.1.le)
  have hA := mul_nonneg hK.le (norm_nonneg (B 0))
  have hu := h s 1 _ hs.1.le hA (hi.mono (fun x hx => by simpa only [one_mul] using (le_abs_self _).trans hx))
  have hl := h s (-1) _ hs.1.le hA (hi.mono (fun x hx => by simpa only [neg_one_mul] using (neg_le_abs _).trans hx))
  refine ⟨s,hs,u,hcurl,?_⟩
  intro t ht
  filter_upwards [hu t ht,hl t ht] with p hp hn
  simp only [one_mul,neg_one_mul] at hp hn
  exact abs_le.mpr ⟨neg_le.mp hn,hp⟩

end Cowling.Weak
