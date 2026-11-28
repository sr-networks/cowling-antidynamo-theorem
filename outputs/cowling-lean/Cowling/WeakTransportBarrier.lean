module

public import Cowling.WeakPoloidalStart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal
namespace Cowling.Weak

/-- Products of meridian components divided by radius have exactly the physical
volume pairing. The apparent singularity is canceled by the radial Jacobian. -/
def meridianPairDensity (f g : MeridianL2) (x : E 3) : ℝ :=
  let y := radiusHeight x
  f y*g y/y.1

theorem meridian_pair_integral (f g : MeridianL2) :
    Integrable (meridianPairDensity f g) ∧ (∫ x, meridianPairDensity f g x) = 2*Real.pi*inner ℝ f g := by
  let F := fun y : ℝ × ℝ => f y*g y/y.1
  have hF : Measurable F := ((Lp.stronglyMeasurable f).measurable.mul (Lp.stronglyMeasurable g).measurable).div measurable_fst
  have he : (fun y : ℝ × ℝ => y.1*F y) =ᵐ[volume.restrict meridianHalf] fun y => inner ℝ (f y) (g y) := by
    filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy
    change y.1*(f y*g y/y.1) = g y*f y
    field_simp [(show 0 < y.1 from hy).ne']
  have hi : Integrable (fun y : ℝ × ℝ => y.1*F y) (volume.restrict meridianHalf) := (L2.integrable_inner f g).congr he.symm
  refine ⟨?_,?_⟩
  · apply (integrable_map_measure hF.aestronglyMeasurable radiusHeight_continuous.measurable.aemeasurable).mp
    rw [radiusHeight_volume_map]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_withDensity_iff_integrable_smul₀' (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
    apply hi.congr
    filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy
    change y.1*F y = (ENNReal.ofReal y.1).toReal*F y
    rw [ENNReal.toReal_ofReal (show 0 ≤ y.1 from le_of_lt hy)]
  · change (∫ x, F (radiusHeight x)) = _
    rw [cylindrical_scalar_integral hF,integral_congr_ae he,L2.inner_def]

def jetEnergyDensity (p : PoloidalJet) (x : E 3) : ℝ := ∑ i, meridianPairDensity (p i) (p i) x

theorem jet_energy_density (p : PoloidalJet) :
    Integrable (jetEnergyDensity p) ∧ (∫ x, jetEnergyDensity p x) = 2*Real.pi*poloidalJetPair p p ∧
    ∀ x, 0 ≤ jetEnergyDensity p x := by
  have h i := meridian_pair_integral (p i) (p i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (h i).1),?_,?_⟩
  · unfold jetEnergyDensity poloidalJetPair
    rw [integral_finsetSum Finset.univ (fun i _ => (h i).1),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).2)
  · intro x
    exact Finset.sum_nonneg (fun i _ => div_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _))

/-- This source bounds the adverse sign of every permitted meridional drift
acting on the fixed barrier. The components include the cylindrical weights. -/
def poloidalBarrierLoad (L rate : ℝ) (H : PoloidalJet) (y : ℝ × ℝ) : ℝ :=
  rate*y.1*H 2 y+L*(y.1*|H 0 y+H 2 y|+|H 1 y|)

theorem geometry_poloidal_transport_barrier {G : Set (E 3)} (geo : Geometry G) {a L : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ k c rate : ℝ, ∃ H : poloidalEnergySpace, ∃ g : MeridianL2, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val ∧
      (∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p ∧ inner ℝ g (p 2) ≤ poloidalJetPair H.val p) ∧
      (∀ᵐ x ∂volume, let y := radiusHeight x
        g y = (poloidalConductor G).indicator (fun z => z.1/a*poloidalBarrierLoad L rate H.val z) y) := by
  obtain ⟨R,hR,hr⟩ := poloidalConductor_radius geo
  let D := poloidalConductor G
  obtain ⟨k,c,rate,hk,hc,hd,_,H,hrep,hcomp⟩ := exists_poloidal_energy_comparison ha hL hR
  have hE := smooth_poloidal_energy_density ((transmissionBarrier_smooth hk hc).of_le (by norm_num)) hrep
  let b := fun y => if 0 ≤ H 0 y+H 2 y then -L else L
  let v := fun y => if 0 ≤ H 1 y then -L else L
  have hm (i : Fin 3) := (Lp.stronglyMeasurable (H i)).measurable
  have hmb : Measurable b := measurable_const.ite (measurableSet_le measurable_const ((hm 0).add (hm 2))) measurable_const
  have hmv : Measurable v := measurable_const.ite (measurableSet_le measurable_const (hm 1)) measurable_const
  obtain ⟨g,hg,hbound⟩ := hcomp D (fun _ => a) b v (poloidalConductor_open geo).measurableSet
    (fun y hy => ⟨hy.1,hr y hy⟩) aestronglyMeasurable_const hmb.aestronglyMeasurable hmv.aestronglyMeasurable
    (ae_of_all _ (fun y => by dsimp [b,v]; split_ifs <;> simp [abs_of_nonneg hL]))
  refine ⟨k,c,rate,⟨H,hE⟩,g,hk,hc,hd,hrep,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,hzero⟩ := hcomp ∅ (fun _ => a) 0 0 MeasurableSet.empty (by simp)
      aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const (by simp)
    have he : z = 0 := by
      apply Lp.ext
      filter_upwards [hz,Lp.coeFn_zero ℝ 2 (volume.restrict meridianHalf)] with y hy h
      rw [hy,h]; simp
    exact ⟨by simpa only [he,inner_zero_left] using hzero p hp,hbound p hp⟩
  · apply radiusHeight_quasi.ae (p := fun y => g y = D.indicator (fun z => z.1/a*poloidalBarrierLoad L rate H z) y)
    filter_upwards [hg,hrep 0,hrep 1,hrep 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with y h hr hz hv' hy
    let U := fun y : ℝ × ℝ => transmissionBarrier k c y.1 y.2
    have hpos : 0 < y.1 := hy
    have hs := Real.sq_sqrt hpos.le
    have hs' := Real.sqrt_pos.mpr hpos
    change H 0 y = Real.sqrt y.1*meridianD (1,0) U y at hr
    change H 1 y = Real.sqrt y.1*meridianD (0,1) U y at hz
    change H 2 y = U y/Real.sqrt y.1 at hv'
    have hrad : Real.sqrt y.1*(y.1*meridianD (1,0) U y+U y) = y.1*(H 0 y+H 2 y) := by
      rw [hr,hv']; field_simp [hs'.ne']; linear_combination (U y)*hs
    have hab : -(b y)*(H 0 y+H 2 y) = L*|H 0 y+H 2 y| := by
      dsimp [b]; split_ifs with hn
      · rw [abs_of_nonneg hn,neg_neg]
      · rw [abs_of_neg (lt_of_not_ge hn)]; ring
    have hav : -(v y)*H 1 y = L*|H 1 y| := by
      dsimp [v]; split_ifs with hn
      · rw [abs_of_nonneg hn,neg_neg]
      · rw [abs_of_neg (lt_of_not_ge hn)]; ring
    rw [h]
    change Real.sqrt y.1*D.indicator (poloidalComparisonSource _ _ _ _ U) y = D.indicator _ y
    by_cases hm : y ∈ D
    · rw [indicator_of_mem hm,indicator_of_mem hm]
      change Real.sqrt y.1*(y.1/a*(rate*U y-b y*y.1*meridianD (1,0) U y-v y*meridianD (0,1) U y-b y*U y)) =
        y.1/a*(rate*y.1*H 2 y+L*(y.1*|H 0 y+H 2 y|+|H 1 y|))
      have hval : Real.sqrt y.1*U y = y.1*H 2 y := by rw [hv']; field_simp [hs'.ne']; linear_combination (U y)*hs
      linear_combination (y.1/a)*(rate*hval-b y*hrad + v y*hz + y.1*hab + hav)
    · simp [hm]

end Cowling.Weak
