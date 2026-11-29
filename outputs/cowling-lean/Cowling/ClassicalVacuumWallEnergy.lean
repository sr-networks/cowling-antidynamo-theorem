module

public import Cowling.ClassicalVacuumAgreement
public import Cowling.ClassicalMoser
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Mul

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A classical exterior Dirichlet solution has local one-sided second
derivatives on each wall and tends to zero at exterior infinity. -/
structure ClassicalDirichletProfile (G : Set (E 5)) (b : E 5 → ℝ) where
  value : E 5 → ℝ
  harmonic : VacuumHarmonicExtension (closure G)ᶜ b value
  regularAtWall : ∀ x ∈ frontier G, SmoothSideAt 2 value (closure (closure G)ᶜ) x

theorem VacuumHarmonicExtension.congr_datum {n : ℕ} {D : Set (E n)} {f g H : E n → ℝ}
    (h : VacuumHarmonicExtension D f H) (he : EqOn f g (frontier D)) : VacuumHarmonicExtension D g H :=
  { h with boundary := fun x hx => (h.boundary x hx).trans (he hx) }

/-- The continuous representative of the trace gives the derivative into
the vacuum. Only its values on the wall enter the surface integral. -/
def ClassicalDirichletProfile.normalDerivative {G : Set (E 5)} {hw : SmoothBoundary G} {b : E 5 → ℝ}
    (H : ClassicalDirichletProfile G b) (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) : E 5 → ℝ :=
  Classical.choose (A.normal_trace_exists ho hb H.regularAtWall)

theorem ClassicalDirichletProfile.normalDerivative_spec {G : Set (E 5)} {hw : SmoothBoundary G} {b : E 5 → ℝ}
    (H : ClassicalDirichletProfile G b) (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    Continuous (H.normalDerivative A ho hb) ∧ ∀ x : ↥(frontier G),
      HasVacuumNormalTrace H.value x (smoothWallNormal hw x) (H.normalDerivative A ho hb x) :=
  Classical.choose_spec (A.normal_trace_exists ho hb H.regularAtWall)

theorem ConductorWallArea.integrable_continuous {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (hb : Bornology.IsBounded G) {u : E n → ℝ} (hu : Continuous u) :
    Integrable u (A.measure : Measure (E n)) := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hu.continuousOn
  exact memLp_one_iff_integrable.mp (MemLp.of_bound hu.aestronglyMeasurable M
    (A.carried.mono (fun x hx => hM x (frontier_subset_closure hx))))

/-- The actual classical surface integral of the normal derivative is
nonpositive for data nonnegative on the conductor. Local one-sided
regularity of the datum suffices to build the required compact lift. -/
theorem ClassicalDirichletProfile.total_flux_nonpos {G : Set (E 5)} {hw : SmoothBoundary G} {b : E 5 → ℝ}
    (H : ClassicalDirichletProfile G b) (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hreg : ∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) (hpos : ∀ x ∈ closure G, 0 ≤ b x) :
    (∫ x, H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5))) ≤ 0 := by
  obtain ⟨F,hF,he⟩ := compact_smooth_side_representative hb.isCompact_closure hreg
  have hFb : EqOn F b (closure G) := fun x hx => (he x hx).self_of_nhdsWithin hx
  obtain ⟨one,f,U,_,_,_,_,_,hU,h1,hf,_,hK,hsgn⟩ := bounded_vacuum_total_flux hb hF
    (fun x hx => (hFb hx).symm ▸ hpos x hx)
  have hwall : EqOn b f (frontier (closure G)ᶜ) := by
    rw [smooth_vacuum_frontier ho hw]
    exact fun x hx => (hFb (frontier_subset_closure hx)).symm.trans (hf (hU (frontier_subset_closure hx))).symm
  have h := A.variational_surface ho hK (H.harmonic.congr_datum hwall) H.regularAtWall
    (H.normalDerivative_spec A ho hb).2 one
  rw [h] at hsgn
  convert hsgn using 1
  apply integral_congr_ae
  filter_upwards [A.carried] with x hx
  rw [h1 (hU (frontier_subset_closure hx)),one_mul]

/-- Local regularity on the conductor side supplies a compact global lift
with the given values on the closed conductor. -/
theorem smooth_side_compact_wall_lift {G : Set (E 5)} {b : E 5 → ℝ} (hb : Bornology.IsBounded G)
    (hreg : ∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) : ∃ f : VacuumEnergyTest ⊤, EqOn f b (closure G) := by
  obtain ⟨F,hF,he⟩ := compact_smooth_side_representative hb.isCompact_closure hreg
  obtain ⟨f,U,_,hU,hf⟩ := vacuum_compact_datum hb hF
  exact ⟨f,fun x hx => (hf (hU hx)).trans ((he x hx).self_of_nhdsWithin hx)⟩

/-- The signed surface energy of the classical normal derivative equals
the finite integral of the squared classical gradient in the union of all
vacuum components. -/
theorem ClassicalDirichletProfile.surface_energy {G : Set (E 5)} {hw : SmoothBoundary G} {b : E 5 → ℝ}
    (H : ClassicalDirichletProfile G b) (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hreg : ∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) :
    IntegrableOn (fun x => ‖gradient H.value x‖^2) (closure G)ᶜ volume ∧
    -(∫ x, b x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5))) = ∫ x in (closure G)ᶜ, ‖gradient H.value x‖^2 := by
  let D : TopologicalSpace.Opens (E 5) := ⟨(closure G)ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨f,hf⟩ := smooth_side_compact_wall_lift hb hreg
  obtain ⟨u,J,hJ⟩ := vacuum_energy_extension_exists D f
  have he := H.harmonic.congr_datum (g := (f : E 5 → ℝ)) (by rw [smooth_vacuum_frontier ho hw]; exact hf.symm.mono frontier_subset_closure)
  have hgrad := hJ.classical_gradient he
  have hsq : (fun x => ‖J x‖^2) =ᵐ[volume.restrict (closure G)ᶜ] fun x => ‖gradient H.value x‖^2 :=
    hgrad.mono (fun x hx => congrArg (fun y : E 5 => ‖y‖^2) hx)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp J).aestronglyMeasurable).mp (Lp.memLp J)
  refine ⟨hi.integrableOn.congr hsq,?_⟩
  have h := A.variational_surface ho hJ he H.regularAtWall (H.normalDerivative_spec A ho hb).2 f
  have hwall : (∫ x, f x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5))) =
      ∫ x, b x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5)) :=
    integral_congr_ae (A.carried.mono (fun x hx => congrArg (· * H.normalDerivative A ho hb x) (hf (frontier_subset_closure hx))))
  rw [←hwall,←h,hJ.flux_energy.1,neg_neg]
  exact integral_congr_ae hsq

/-- Interchanging two classical Dirichlet data leaves their wall pairing
unchanged. This identity holds on the complete conductor boundary with
the normal directed into the vacuum on each component. -/
theorem ClassicalDirichletProfile.surface_symmetry {G : Set (E 5)} {hw : SmoothBoundary G} {b c : E 5 → ℝ}
    (H : ClassicalDirichletProfile G b) (L : ClassicalDirichletProfile G c)
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hbreg : ∀ x ∈ closure G, SmoothSideAt 1 b (closure G) x) (hcreg : ∀ x ∈ closure G, SmoothSideAt 1 c (closure G) x) :
    (∫ x, c x*H.normalDerivative A ho hb x ∂(A.measure : Measure (E 5))) =
      ∫ x, b x*L.normalDerivative A ho hb x ∂(A.measure : Measure (E 5)) := by
  let D : TopologicalSpace.Opens (E 5) := ⟨(closure G)ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨f,hf⟩ := smooth_side_compact_wall_lift hb hbreg
  obtain ⟨g,hg⟩ := smooth_side_compact_wall_lift hb hcreg
  obtain ⟨u,J,hJ⟩ := vacuum_energy_extension_exists D f
  obtain ⟨v,K,hK⟩ := vacuum_energy_extension_exists D g
  have he := H.harmonic.congr_datum (g := (f : E 5 → ℝ)) (by rw [smooth_vacuum_frontier ho hw]; exact hf.symm.mono frontier_subset_closure)
  have hl := L.harmonic.congr_datum (g := (g : E 5 → ℝ)) (by rw [smooth_vacuum_frontier ho hw]; exact hg.symm.mono frontier_subset_closure)
  have h := vacuum_energy_flux_symmetric hJ hK
  rw [A.variational_surface ho hJ he H.regularAtWall (H.normalDerivative_spec A ho hb).2 g,
    A.variational_surface ho hK hl L.regularAtWall (L.normalDerivative_spec A ho hb).2 f] at h
  exact (integral_congr_ae (A.carried.mono (fun x hx => congrArg (· * H.normalDerivative A ho hb x) (hg (frontier_subset_closure hx)).symm))).trans
    (h.trans (integral_congr_ae (A.carried.mono (fun x hx => congrArg (· * L.normalDerivative A ho hb x) (hf (frontier_subset_closure hx))))))

/-- The regularized real power equals the power of the Moser magnitude. -/
def moserPower (ε p s : ℝ) : ℝ := (s^2+ε^2)^(p/2)

theorem moser_power_magnitude (ε p s : ℝ) : moserPower ε p s = moserMagnitude ε s ^ p := by
  rw [moserPower,moserMagnitude,Real.sqrt_eq_rpow,←Real.rpow_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  congr 1
  ring

theorem moser_power_smooth {ε : ℝ} (hε : 0 < ε) (p : ℝ) : ContDiff ℝ ∞ (moserPower ε p) :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)).ne')

theorem moser_power_convex (ε : ℝ) {p : ℝ} (hp : 2 ≤ p) : ConvexOn ℝ univ (moserPower ε p) := by
  let f (x : ℝ) := x^2+ε^2
  have hbase : ConvexOn ℝ univ f := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).add_const _
  have hn x : 0 ≤ f x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpow := convexOn_rpow (show 1 ≤ p/2 by linarith)
  refine ⟨convex_univ,fun x hx y hy a b ha hb hab => ?_⟩
  exact (Real.rpow_le_rpow (hn _) (hbase.2 hx hy ha hb hab) (by linarith : 0 ≤ p/2)).trans
    (hpow.2 (hn x) (hn y) ha hb hab)

/-- Multiplication of the power derivative by its argument costs a single
factor of the real exponent, uniformly in the positive regularization. -/
theorem moser_power_slope {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) (s : ℝ) :
    |s*deriv (moserPower ε p) s| ≤ p*moserPower ε p s := by
  let b := s^2+ε^2
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hc : HasDerivAt (fun z : ℝ => z^2+ε^2) (2*s) s := by
    simpa using ((hasDerivAt_pow 2 s).add_const (ε^2))
  have hd : deriv (moserPower ε p) s = 2*s*(p/2)*b^(p/2-1) := (hc.rpow_const (Or.inl hb.ne')).deriv
  have he : b^(p/2-1)*b = b^(p/2) := by rw [Real.rpow_sub_one hb.ne',div_mul_cancel₀ _ hb.ne']
  have h₁ : s*(2*s*(p/2)*b^(p/2-1)) = p*(b^(p/2-1)*s^2) := by ring
  rw [hd,h₁,abs_of_nonneg (mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg hb.le _) (sq_nonneg s)))]
  change _ ≤ p*b^(p/2)
  rw [←he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) (Real.rpow_nonneg hb.le _)) (by linarith)

/-- For the lifted poloidal current the full signed boundary term in the
regularized power test costs only a factor proportional to the exponent.
The geometric constant is uniform over time and all positive regularizations. -/
theorem PhysicalData.regularized_poloidal_wall_energy (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η₀ η₁ K : ℝ}, UniformSpatialBounds d η₀ η₁ K → ∀ t, 0 ≤ t →
      let z := laplacian (d.wInterior t)
      (∀ x ∈ closure d.conductor5, SmoothSideAt 1 z (closure d.conductor5) x) →
      ∀ {ε p : ℝ}, 0 < ε → 2 ≤ p →
      ∀ (_Hη : ClassicalDirichletProfile d.conductor5 (d.eta t))
        (Hz : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*z x))
        (_HΦ : ClassicalDirichletProfile d.conductor5 (fun x => d.eta t x*moserPower ε p (z x))),
      let hn := d.lifted_conductor_open_bounded geo
      (∫ x, deriv (moserPower ε p) (z x)*Hz.normalDerivative A hn.1 hn.2 x ∂(A.measure : Measure (E 5))) ≤
        C*K*(p+1)*(∫ x, moserPower ε p (z x) ∂(A.measure : Measure (E 5))) := by
  obtain ⟨C,hC,hdiff⟩ := d.diffusivity_normal_flux_bound geo
  refine ⟨C,hC,?_⟩
  intro η₀ η₁ K hc t ht z hz ε p hε hp Hη Hz HΦ hn
  let Φ := moserPower ε p
  let qη := Hη.normalDerivative A hn.1 hn.2
  let qz := Hz.normalDerivative A hn.1 hn.2
  let qΦ := HΦ.normalDerivative A hn.1 hn.2
  have hΦ : ContDiff ℝ ∞ Φ := moser_power_smooth hε p
  have hpos (x : ℝ) : 0 ≤ Φ x := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  obtain ⟨F,hF,he⟩ := compact_smooth_side_representative hn.2.isCompact_closure hz
  have heF : EqOn F z (closure d.conductor5) := fun x hx => (he x hx).self_of_nhdsWithin hx
  have hdatum : ∀ x ∈ closure d.conductor5, SmoothSideAt 1 (fun y => d.eta t y*Φ (z y)) (closure d.conductor5) x := by
    intro x hx
    refine ⟨fun y => d.eta t y*Φ (F y),((hc.eta_c2 t ht).1.contDiffAt.of_le (by decide)).mul
      ((hΦ.of_le (by simp) : ContDiff ℝ 1 Φ).contDiffAt.comp x hF.contDiffAt),?_⟩
    filter_upwards [he x hx] with y hy using congrArg (fun v => d.eta t y*Φ v) hy
  have hneg := HΦ.total_flux_nonpos A hn.1 hn.2 hdatum (fun x hx => mul_nonneg (hc.eta0_pos.le.trans (hc.ellipticity t ht x hx).1) (hpos _))
  have hpoint (x : E 5) (hx : x ∈ frontier d.conductor5) :
      deriv Φ (z x)*qz x ≤ qΦ x+C*K*(p+1)*Φ (z x) := by
    let y : ↥(frontier d.conductor5) := ⟨x,hx⟩
    have h := d.poloidal_weighted_boundary_flux geo hc ht (moser_power_convex ε hp)
      Hη.harmonic Hz.harmonic HΦ.harmonic y (hΦ.differentiable (by simp) _).hasDerivAt
      ((Hη.normalDerivative_spec A hn.1 hn.2).2 y) ((Hz.normalDerivative_spec A hn.1 hn.2).2 y)
      ((HΦ.normalDerivative_spec A hn.1 hn.2).2 y)
    have hη : |qη x| ≤ C*K := hdiff hc t ht Hη.harmonic y ((Hη.normalDerivative_spec A hn.1 hn.2).2 y)
    have habs : |z x*deriv Φ (z x)-Φ (z x)| ≤ (p+1)*Φ (z x) := calc
      _ ≤ |z x*deriv Φ (z x)|+|Φ (z x)| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg (hpos _)]; linarith only [moser_power_slope hε hp (z x)]
    change deriv Φ (z x)*qz x ≤ qΦ x+(z x*deriv Φ (z x)-Φ (z x))*qη x at h
    have hb : (z x*deriv Φ (z x)-Φ (z x))*qη x ≤ ((p+1)*Φ (z x))*(C*K) := (le_abs_self ((z x*deriv Φ (z x)-Φ (z x))*qη x)).trans (by
      rw [abs_mul]
      exact mul_le_mul habs hη (abs_nonneg _) (mul_nonneg (by linarith) (hpos _)))
    linarith only [h,hb]
  have hw : ∀ᵐ x ∂(A.measure : Measure (E 5)), F x = z x := A.carried.mono (fun x hx => heF (frontier_subset_closure hx))
  have hInt : Integrable (fun x => Φ (z x)) (A.measure : Measure (E 5)) :=
    (A.integrable_continuous hn.2 (hΦ.continuous.comp hF.continuous)).congr (hw.mono (fun x hx => congrArg Φ hx))
  have hleft : Integrable (fun x => deriv Φ (z x)*qz x) (A.measure : Measure (E 5)) :=
    (A.integrable_continuous hn.2 (((hΦ.continuous_deriv (by simp)).comp hF.continuous).mul (Hz.normalDerivative_spec A hn.1 hn.2).1)).congr
      (hw.mono (fun x hx => congrArg (fun v => deriv Φ v*qz x) hx))
  have hq := A.integrable_continuous hn.2 (HΦ.normalDerivative_spec A hn.1 hn.2).1
  have hint := integral_mono_ae hleft (hq.add (hInt.const_mul (C*K*(p+1)))) (A.carried.mono hpoint)
  change (∫ x, deriv Φ (z x)*qz x ∂(A.measure : Measure (E 5))) ≤ _
  change _ ≤ ∫ x, qΦ x+C*K*(p+1)*Φ (z x) ∂(A.measure : Measure (E 5)) at hint
  rw [integral_add hq (hInt.const_mul _),integral_const_mul] at hint
  change (∫ x, qΦ x ∂(A.measure : Measure (E 5))) ≤ 0 at hneg
  linarith only [hint,hneg]

end Cowling
