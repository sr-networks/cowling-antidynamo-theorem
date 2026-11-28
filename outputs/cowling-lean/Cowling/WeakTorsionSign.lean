module
public import Cowling.WeakDensityFlux

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Cowling.Weak

/-- This is the physical weak torsion equation with a unit bulk source and
outward total flux equal to the capacity of each toroidal cavity. -/
def UnitToroidalTorsion {G : Set (E 3)} (geo : Geometry G) (j : Field) : Prop :=
  ∀ v k : Field, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v →
    inner ℝ k j = (∫ x in G, angularCoefficient x (v x))+
      ∑ D ∈ toroidalCavities geo, cavityCapacity D*normalizedCavityMoment D v

/-- Testing the torsion equation with regularized absolute circulation forces
the profile and every cavity value to be nonnegative. -/
theorem variational_weighted_torsion_nonnegative {G : Set (E 3)} (geo : Geometry G) {b j : Field}
    (d : E 3 → ℝ) (hd : Measurable d) {M : ℝ} (hb : ∀ x, |d x| ≤ M) (hd₀ : ∀ x, 0 ≤ d x)
    (hg : CurlGraph G b j) (ha : Axisymmetric b) (ht : azimuthalProjection b = b)
    (hs : UnitToroidalTorsion geo (boundedFieldProduct d hd hb j)) :
    (∀ᵐ x ∂volume.restrict G, 0 ≤ toroidalAmplitude x (b x)) ∧
      ∀ D ∈ toroidalCavities geo, 0 ≤ normalizedCavityMoment D b := by
  let A := fun x => toroidalAmplitude x (b x)
  let R := fun x => (rhoSquared3 x)⁻¹
  let C := fun D => normalizedCavityMoment D b
  let s := toroidalCavities geo
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n) : 0 < ε n := by dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcap (D) (hd : D ∈ s) : 0 < cavityCapacity D := by
    obtain ⟨hm,hc⟩ := (mem_toroidalCavities geo).mp hd
    exact (cavity_mode_memLp geo hm hc.1 hc.2).2
  have hself := hs b j hg ha ht
  change inner ℝ j (boundedFieldProduct d hd hb j) = (∫ x in G, A x/rhoSquared3 x)+∑ D ∈ s, cavityCapacity D*C D at hself
  simp_rw [div_eq_inv_mul] at hself
  have hbd (n) : (∫ x in G, R x*massDensity (ε n) (A x))+
      ∑ D ∈ s, cavityCapacity D*massDensity (ε n) (C D) ≤ inner ℝ j (boundedFieldProduct d hd hb j) := by
    obtain ⟨v,k,hg',ha',ht',hv,hk⟩ := density_toroidal_graph (he n) hg ha
    have hp := hs v k hg' ha' ht'
    have hi : (∫ x in G, angularCoefficient x (v x)) = ∫ x in G, R x*massDensity (ε n) (A x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := G) hv] with x hx
      rw [hx,angularCoefficient_mode]; exact mul_comm _ _
    rw [hi,Finset.sum_congr (s₁ := s) rfl (fun D hd => congrArg (cavityCapacity D*·)
      (density_cavity_moment geo hd hg ha hv))] at hp
    have hnorm : ∀ᵐ x ∂volume, ‖k x‖ ≤ ‖j x‖ := by
      filter_upwards [hk] with x hx
      rw [hx,norm_smul,Real.norm_eq_abs]
      have h₁ := mul_le_mul_of_nonneg_right (massSlope_bounds (he n) (A x)).1 (norm_nonneg (j x-azimuthalPart x (j x)))
      apply h₁.trans; rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith only [azimuthalPart_energy x (j x),sq_nonneg ‖azimuthalPart x (j x)‖]
    rw [←hp,L2.inner_def,L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner ..) (L2.integrable_inner ..)
    filter_upwards [hnorm,boundedFieldProduct_ae d hd hb j] with x hx hdj
    rw [hdj,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (hd₀ x)
  let : IsFiniteMeasure (volume.restrict G) := ⟨by rw [Measure.restrict_apply_univ]; exact geo.bounded.measure_lt_top⟩
  obtain ⟨q,hq,_⟩ := toroidal_angular_current_bound hg ha
  have hi : IntegrableOn (fun x => R x*A x) G := ((Lp.memLp q).restrict G).integrable (by norm_num) |>.congr
    ((ae_restrict_of_ae (s := G) hq).mono (fun x hx => by rw [hx]; exact div_eq_inv_mul ..))
  have hr (x) : 0 ≤ R x := inv_nonneg.mpr (rhoSquared3_nonneg x)
  have hiabs : IntegrableOn (fun x => R x*|A x|) G := by
    simpa only [IntegrableOn,abs_mul,abs_of_nonneg (hr _)] using hi.abs
  have hbulk : Tendsto (fun n => ∫ x in G, R x*massDensity (ε n) (A x)) atTop (𝓝 (∫ x in G, R x*|A x|)) := by
    apply weighted_unsigned_mass_limit he hε (toroidalAmplitude_measurable b).aestronglyMeasurable
      (by dsimp [R,rhoSquared3]; fun_prop)
    simpa only [IntegrableOn,A,abs_of_nonneg (hr _)] using hiabs
  have hpoint (a : ℝ) : Tendsto (fun n => massDensity (ε n) a) atTop (𝓝 |a|) := by
    have hh : Continuous (fun y => massDensity y a) := by unfold massDensity; fun_prop
    simpa [massDensity,Real.sqrt_sq_eq_abs,Function.comp_def] using (hh.tendsto 0).comp hε
  have hsum := tendsto_finsetSum s (fun D _ => (hpoint (C D)).const_mul (cavityCapacity D))
  have hle := le_of_tendsto' (hbulk.add hsum) hbd
  rw [hself] at hle
  let gap := fun D => cavityCapacity D*(|C D|-C D)
  have hn D (hd : D ∈ s) : 0 ≤ gap D := mul_nonneg (hcap D hd).le (sub_nonneg.mpr (le_abs_self _))
  have hsum' : ∑ D ∈ s, gap D = (∑ D ∈ s, cavityCapacity D*|C D|)-∑ D ∈ s, cavityCapacity D*C D := by
    simp only [gap,mul_sub,Finset.sum_sub_distrib]
  have hpos : ∀ᵐ x ∂volume.restrict G, 0 ≤ R x*|A x|-R x*A x :=
    ae_of_all _ (fun x => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (hr x)))
  have hzero : (∫ x in G, R x*|A x|-R x*A x) = 0 ∧ ∑ D ∈ s, gap D = 0 := by
    have hp := integral_nonneg_of_ae hpos
    change 0 ≤ ∫ x in G, R x*|A x|-R x*A x at hp
    rw [integral_sub hiabs hi] at hp ⊢
    have hh := Finset.sum_nonneg hn
    change (∫ x in G, R x*|A x|)+(∑ D ∈ s, cavityCapacity D*|C D|) ≤
      (∫ x in G, R x*A x)+∑ D ∈ s, cavityCapacity D*C D at hle
    constructor <;> linarith only [hp,hh,hsum',hle]
  refine ⟨?_,?_⟩
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hpos (hiabs.sub hi)).mp hzero.1
    filter_upwards [hz,ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hx hρ
    have hρ' : 0 < Real.sqrt (rhoSquared3 x) := hρ
    have hR : 0 < R x := inv_pos.mpr (Real.sqrt_pos.mp hρ')
    change R x*|A x|-R x*A x = 0 at hx
    rw [←mul_sub] at hx
    exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hR.ne'))
  · intro D hd
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero.2 D hd
    exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hcap D hd).ne'))

theorem variational_torsion_nonnegative {G : Set (E 3)} (geo : Geometry G) {b j : Field}
    (hg : CurlGraph G b j) (ha : Axisymmetric b) (ht : azimuthalProjection b = b)
    (hs : UnitToroidalTorsion geo j) :
    (∀ᵐ x ∂volume.restrict G, 0 ≤ toroidalAmplitude x (b x)) ∧
      ∀ D ∈ toroidalCavities geo, 0 ≤ normalizedCavityMoment D b := by
  have hb (x : E 3) : |(1:ℝ)| ≤ 1 := by norm_num
  apply variational_weighted_torsion_nonnegative geo (fun _ => 1) measurable_const hb (fun _ => zero_le_one) hg ha ht
  have h : boundedFieldProduct (fun _ => 1) measurable_const hb j = j := by
    apply Lp.ext
    simpa only [one_smul] using boundedFieldProduct_ae (fun _ => 1) measurable_const hb j
  rwa [h]

/-- Every allowed geometry has a nonnegative variational torsion profile with
positive capacity flux on each off-axis cavity. Adding one to its scalar amplitude
gives a weight bounded below by one in the conductor and at every cavity. -/
theorem geometry_nonnegative_variational_torsion {G : Set (E 3)} (geo : Geometry G) :
    ∃ b j : Field, CurlGraph G b j ∧ Axisymmetric b ∧ azimuthalProjection b = b ∧ UnitToroidalTorsion geo j ∧
      (∀ᵐ x ∂volume.restrict G, 0 ≤ toroidalAmplitude x (b x)) ∧ ∀ D ∈ toroidalCavities geo, 0 ≤ normalizedCavityMoment D b := by
  obtain ⟨b,j,hg,ha,ht,hs⟩ := geometry_prescribed_variational_flux geo 1 cavityCapacity
  have he : UnitToroidalTorsion geo j := fun v k hv hrot hp => by simpa only [one_mul] using hs v k hv hrot hp
  exact ⟨b,j,hg,ha,ht,he,variational_torsion_nonnegative geo hg ha ht he⟩

end Cowling.Weak
