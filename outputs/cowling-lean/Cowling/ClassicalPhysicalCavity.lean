module

public import Cowling.ClassicalCavityTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- The meridional wall value is the positive Ohm electric field evaluated
at azimuth zero, in radial and axial coordinates. -/
def PhysicalData.cavityWallElectric (d : PhysicalData) (t : ℝ) (p : E 2) : E 2 :=
  !₂[-(d.toroidalElectric t (meridianPhysical p) 0),-(d.toroidalElectric t (meridianPhysical p) 2)]

theorem physical_cavity_wall_line (d : PhysicalData) (t : ℝ) (γ : ℝ → E 2) (s : ℝ) :
    cavityLine (d.cavityWallElectric t) γ s =
      electricLineIntegrand (fun x => -d.toroidalElectric t x) γ s := rfl

theorem physical_cavity_wall_regular (d : PhysicalData) (t : ℝ) (p : E 2)
    (hw : ContDiffAt ℝ 2 (d.wInterior t) (meridionalPoint p))
    (hq : ContDiffAt ℝ 2 (d.qInterior t) (meridionalPoint p))
    (hcoef : ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (meridionalPoint p)) :
    ContDiffAt ℝ 1 (d.cavityWallElectric t) p := by
  let x := meridianPhysical p
  rw [←meridian_physical_lift p] at hw hq hcoef
  have hq₁ := hq.of_le (m := 1) (by decide)
  have hz := (hcoef (d.vz t) (by simp)).mul hq₁
  have ha := (hcoef (d.a t) (by simp)).mul hq₁
  have hT : ContDiffAt ℝ 1 (meridionalTransport (fun z => d.vz t z*d.qInterior t z)
      (fun z => d.a t z*d.qInterior t z)) x := by
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.neg.mul (physical_slice_contDiffAt hz)
    · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.neg.mul (physical_slice_contDiffAt hz)
    · exact physical_flux_contDiffAt ha
  have hE : ContDiffAt ℝ 1 (d.toroidalElectric t) x :=
    (hT.add ((physical_slice_contDiffAt (hcoef (d.omega t) (by simp))).smul
      (Weak.wall_gradient_contDiffAt (physical_flux_contDiffAt hw) (by decide)))).sub
      ((physical_slice_contDiffAt (hcoef (d.eta t) (by simp))).smul (local_poloidal_reconstruction hq))
  have hmer : ContDiff ℝ 1 meridianPhysical := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> dsimp [meridianPhysical] <;> fun_prop
  have hcomp := hE.comp p hmer.contDiffAt
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcomp).neg
  · exact ((EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcomp).neg

/-- One-sided smooth profile extensions defined near a compact wall can be
cut off to give a single global lift with the same wall values. -/
theorem cavity_compact_wall_lift {S : Set (E 2)} (hS : IsCompact S) {v : E 2 → E 2}
    (h : ∀ x ∈ S, ContDiffAt ℝ 1 v x) : ∃ w : E 2 → E 2, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ EqOn w v S := by
  let U := interior {x | ContDiffAt ℝ 1 v x}
  have hSU : S ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr ((h x hx).eventually (by decide))
  obtain ⟨r,hr,hsub⟩ := hS.exists_cthickening_subset_open isOpen_interior hSU
  obtain ⟨β,hβ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (s := thickening r S) isOpen_thickening hS.isClosed (self_subset_thickening hr S)
  have hts : tsupport β ⊆ U := by
    rw [tsupport,hsupp]
    exact (closure_thickening_subset_cthickening r S).trans hsub
  have hβc : HasCompactSupport β := hS.cthickening.of_isClosed_subset (isClosed_tsupport β) (by
    rw [tsupport,hsupp]
    exact closure_thickening_subset_cthickening r S)
  refine ⟨fun x => β x • v x,contDiff_iff_contDiffAt.mpr ?_,hβc.smul_right,fun x hx => by dsimp only; rw [(hone x).mp hx,one_smul]⟩
  intro x
  by_cases hx : x ∈ tsupport β
  · exact hβ.contDiffAt.smul (show ContDiffAt ℝ 1 v x from interior_subset (hts hx))
  · apply (contDiffAt_const (c := (0 : E 2))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change β y = 0 at hy
    simp [hy]

/-- The compact extension agrees with the given profile on the entire closed wall. -/
theorem cavity_wall_lift {S : Set (E 2)} (hS : IsCompact S) {v : E 2 → E 2}
    (h : ∀ x ∈ S, ContDiffAt ℝ 1 v x) : ∃ w : E 2 → E 2, ContDiff ℝ 1 w ∧ EqOn w v S := by
  obtain ⟨w,hw,_,hm⟩ := cavity_compact_wall_lift hS h
  exact ⟨w,hw,hm⟩

/-- At each positive time the cavity circulation law and classical conductor
profiles construct a square-integrable meridional vacuum electric field in an
off-axis cavity. The distributional Green identity prescribes the actual
signed conductor trace on every wall curve, including nonconstant tests. -/
theorem physical_cavity_electric_trace (d : PhysicalData) (c : CavityFamily)
    (hlaw : c.FaradayEquation d) (hv : c.VacuumToroidalValues d) {t : ℝ} (ht : 0 < t)
    (j : Fin c.count) (hs : Axisymmetric5 (d.wInterior t))
    (ho : IsOpen (c.crossSection j)) (hbd : Bornology.IsBounded (c.crossSection j))
    (hc : IsConnected (c.crossSection j)) (hw : Weak.SmoothBoundary (c.crossSection j))
    (hγ : RepresentsCavityBoundary (c.crossSection j) (c.curve j))
    (hwall : ∀ k u, u ∈ Icc (0:ℝ) 1 → c.curve j k u ∈ frontier (c.crossSection j))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ p ∈ closure (c.crossSection j), δ ≤ p 0)
    (hext : ∀ p ∈ c.crossSection j, meridionalPoint p ∉ closure d.conductor5)
    (hreg : ∀ p ∈ frontier (c.crossSection j),
      ContDiffAt ℝ 2 (d.wInterior t) (meridionalPoint p) ∧ ContDiffAt ℝ 2 (d.qInterior t) (meridionalPoint p) ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (meridionalPoint p)) :
    ∃ e : E 2 → E 2, HasCavityElectricTrace (c.crossSection j) (c.curve j)
      (fun p => deriv (fun s => d.toroidalField s (meridianPhysical p) 1) t) e (d.cavityWallElectric t) := by
  let D := c.crossSection j
  let s := fun p => deriv (fun u => d.toroidalField u (meridianPhysical p) 1) t
  have pos (p) (hp : p ∈ closure D) := hδ.trans_le (hgap p hp)
  obtain ⟨hi,hperiod⟩ := physical_cavity_faraday_compatibility d c hlaw hv ht j hs ho.measurableSet
    (fun p hp => ⟨pos p (subset_closure hp),hext p hp⟩) (fun k u hu => by
      have hp := hwall k u hu
      obtain ⟨h₁,h₂,_⟩ := hreg _ hp
      exact ⟨(pos _ (frontier_subset_closure hp)).ne',h₁.differentiableAt (by decide),h₂.differentiableAt (by decide)⟩)
  have hb : ∀ᵐ p ∂volume.restrict D, |s p| ≤ |deriv (c.amplitude j) t|/δ := by
    apply ae_restrict_of_forall_mem ho.measurableSet
    intro p hp
    have hr := pos p (subset_closure hp)
    change |deriv _ _| ≤ _
    rw [(cavity_azimuthal_time_derivative d c hv ht (hlaw.2 j t ht).1 hr hp (hext p hp)).deriv,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hgap p (subset_closure hp))
  have hcompact : IsCompact (frontier D) := hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨w,hwd,hagree⟩ := cavity_wall_lift hcompact (fun p hp =>
    physical_cavity_wall_regular d t p (hreg p hp).1 (hreg p hp).2.1 (hreg p hp).2.2)
  have hline (k) (u) (hu : u ∈ Icc (0:ℝ) 1) :
      cavityLine w (c.curve j k) u = cavityLine (d.cavityWallElectric t) (c.curve j k) u := by
    unfold cavityLine
    rw [hagree (hwall k u hu)]
  have hper' : (∫ p in D, s p) = ∑ k, ∫ u in Icc (0:ℝ) 1, cavityLine w (c.curve j k) u := by
    apply hperiod.trans
    apply Finset.sum_congr rfl
    intro k _
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => (hline k u hu).symm)
  obtain ⟨e,hel,hid⟩ := cavity_electric_of_circulation ho hbd hc hw hγ hi
    (div_nonneg (abs_nonneg _) hδ.le) hb hwd hper'
  refine ⟨e,hel,?_⟩
  intro φ
  have hsum : (∑ k, ∫ u in Icc (0:ℝ) 1, φ (c.curve j k u)*cavityLine w (c.curve j k) u) =
      ∑ k, ∫ u in Icc (0:ℝ) 1, φ (c.curve j k u)*cavityLine (d.cavityWallElectric t) (c.curve j k) u := by
    apply Finset.sum_congr rfl
    intro k _
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => congrArg (_*·) (hline k u hu))
  rw [←hsum]
  exact hid φ

end Cowling
