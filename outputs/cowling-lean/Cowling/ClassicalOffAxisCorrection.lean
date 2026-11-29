module

public import Cowling.ClassicalReflectedVacuum

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A prescribed smooth global conductor lift supplies the baseline curl.
The cavity Faraday equation forces the residual from that curl to have zero
integral and yields a whole-space correction supported inside the cavity. -/
theorem off_axis_correction_from_period (c : CavityFamily)
    (cap : c.FinitePositiveCapacities) {t : ℝ} (j : Fin c.count)
    (ho : IsOpen (c.crossSection j)) (hb : Bornology.IsBounded (c.crossSection j)) (hc : IsConnected (c.crossSection j))
    (hw : Weak.SmoothBoundary (c.crossSection j))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ p ∈ c.crossSection j, δ ≤ p 0)
    {e : E 2 → E 2} (he : ContDiff ℝ 1 e)
    (period : (∫ p in c.crossSection j, cavityPlanarCurl e p) = c.capacity j * deriv (c.amplitude j) t) :
    let Ω := revolvedDomain (c.crossSection j)
    let f := fun p => deriv (c.amplitude j) t/p 0-cavityPlanarCurl e p
    ∃ P : Field, (∀ᵐ x ∂volume, x ∉ Ω → P x = 0) ∧ MemLp (Ω.indicator (revolvedSource f)) 2 volume ∧
      HasGlobalCurl P (realizedField (Ω.indicator (revolvedSource f))) := by
  let D := c.crossSection j
  let a := deriv (c.amplitude j) t
  let s := fun p : E 2 => a/p 0
  let f := fun p => s p-cavityPlanarCurl e p
  have hei := cavity_planar_curl_continuous he
  have hi := cavity_continuous_integrable hb hei
  have hs' : IntegrableOn s D := by
    change Integrable (fun p : E 2 => a/p 0) (volume.restrict (c.crossSection j))
    simpa only [div_eq_mul_inv] using ((cap j).1).const_mul a
  have hfm : Measurable f := (measurable_const.div (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.measurable).sub hei.measurable
  obtain ⟨K,hK⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hei.continuousOn
  have hM : ∀ᵐ p ∂volume.restrict D, |f p| ≤ |a|/δ+|K| := by
    apply ae_restrict_of_forall_mem ho.measurableSet
    intro p hp
    apply (abs_sub _ _).trans
    apply add_le_add _ ((hK _ (subset_closure hp)).trans (le_abs_self K))
    change |a/p 0| ≤ _
    rw [abs_div,abs_of_pos (hδ.trans_le (hgap _ hp))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hgap _ hp)
  have hz : (∫ p in D, f p) = 0 := by
    change (∫ p in D, s p-cavityPlanarCurl e p) = 0
    rw [integral_sub hs' hi,period]
    simp only [s,div_eq_mul_inv,integral_const_mul]
    change a*c.capacity j-c.capacity j*a = 0
    ring
  have hD : (c.crossSection j) ∩ positiveMeridian = c.crossSection j := inter_eq_left.mpr (fun p hp => hδ.trans_le (hgap p hp))
  simpa only [hD] using revolved_vacuum_correction ho hb hc hw hfm (hs'.sub hi)
    (add_nonneg (div_nonneg (abs_nonneg _) hδ.le) (abs_nonneg _)) hM hz

/-- The oriented curve Faraday equation supplies the required cavity period. -/
theorem off_axis_vacuum_curl_correction (d : PhysicalData) (c : CavityFamily)
    (hlaw : c.FaradayEquation d) {t : ℝ} (ht : 0 < t) (j : Fin c.count) (hs : Axisymmetric5 (d.wInterior t))
    (ho : IsOpen (c.crossSection j)) (hb : Bornology.IsBounded (c.crossSection j)) (hc : IsConnected (c.crossSection j))
    (hw : Weak.SmoothBoundary (c.crossSection j)) (hγ : RepresentsCavityBoundary (c.crossSection j) (c.curve j))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ p ∈ c.crossSection j, δ ≤ p 0)
    (hreg : ∀ k u, u ∈ Icc (0:ℝ) 1 → let p := c.curve j k u
      p 0 ≠ 0 ∧ DifferentiableAt ℝ (d.wInterior t) (meridionalPoint p) ∧ DifferentiableAt ℝ (d.qInterior t) (meridionalPoint p))
    {e : E 2 → E 2} (he : ContDiff ℝ 1 e)
    (hmatch : ∀ k u, u ∈ Icc (0:ℝ) 1 → e (c.curve j k u) = d.cavityWallElectric t (c.curve j k u)) :
    let Ω := revolvedDomain (c.crossSection j)
    let f := fun p => deriv (c.amplitude j) t/p 0-cavityPlanarCurl e p
    ∃ P : Field, (∀ᵐ x ∂volume, x ∉ Ω → P x = 0) ∧ MemLp (Ω.indicator (revolvedSource f)) 2 volume ∧
      HasGlobalCurl P (realizedField (Ω.indicator (revolvedSource f))) := by
  apply off_axis_correction_from_period c hlaw.1 j ho hb hc hw hδ hgap he
  rw [(hγ e he).2]
  apply Eq.trans _ (cavity_electric_period d c hlaw ht j hs hreg).symm
  apply Finset.sum_congr rfl
  intro k _
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  rw [←physical_cavity_wall_line]
  unfold cavityLine
  rw [hmatch _ _ hu]

end Cowling
