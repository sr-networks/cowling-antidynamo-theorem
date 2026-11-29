module

public import Cowling.ClassicalVacuumComparison
public import Cowling.ClassicalVacuumBoundary
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A harmonic extension agrees with its Dirichlet datum on every boundary
component and tends to zero along the vacuum at infinity. -/
structure VacuumHarmonicExtension {n : ℕ} (D : Set (E n)) (b u : E n → ℝ) : Prop where
  continuous : ContinuousOn u (closure D)
  regular : ∀ y ∈ D, ContDiffAt ℝ 2 u y
  harmonic : ∀ y ∈ D, laplacian u y = 0
  boundary : ∀ y ∈ frontier D, u y = b y
  infinity : Tendsto u (vacuumInfinity D) (𝓝 0)

theorem VacuumHarmonicExtension.sub {n : ℕ} {D : Set (E n)} {b c u v : E n → ℝ}
    (h : VacuumHarmonicExtension D b u) (k : VacuumHarmonicExtension D c v) :
    VacuumHarmonicExtension D (fun y => b y-c y) (fun y => u y-v y) where
  continuous := h.continuous.sub k.continuous
  regular := fun y hy => (h.regular y hy).sub (k.regular y hy)
  harmonic := fun y hy => by rw [cartesian_laplacian_sub (h.regular y hy) (k.regular y hy),h.harmonic y hy,k.harmonic y hy,sub_zero]
  boundary := fun y hy => by rw [h.boundary y hy,k.boundary y hy]
  infinity := by simpa only [sub_zero] using h.infinity.sub k.infinity

theorem VacuumHarmonicExtension.const_mul {n : ℕ} {D : Set (E n)} {b u : E n → ℝ}
    (h : VacuumHarmonicExtension D b u) (a : ℝ) :
    VacuumHarmonicExtension D (fun y => a*b y) (fun y => a*u y) where
  continuous := continuousOn_const.mul h.continuous
  regular := fun y hy => contDiffAt_const.mul (h.regular y hy)
  harmonic := fun y hy => by rw [cartesian_laplacian_const_mul (h.regular y hy),h.harmonic y hy,mul_zero]
  boundary := fun y hy => by rw [h.boundary y hy]
  infinity := by simpa only [mul_zero] using h.infinity.const_mul a

theorem VacuumHarmonicExtension.nonneg {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    {b u : E n → ℝ} (h : VacuumHarmonicExtension D b u) (hb : ∀ y ∈ frontier D, 0 ≤ b y) :
    ∀ y ∈ closure D, 0 ≤ u y :=
  vacuum_minimum ho h.continuous h.regular (fun y hy => (h.harmonic y hy).le)
    (fun y hy => (h.boundary y hy).symm ▸ hb y hy) h.infinity le_rfl

/-- The Dirichlet data and the decay at infinity fix a harmonic extension
uniquely on the entire closed vacuum. -/
theorem VacuumHarmonicExtension.unique {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    {b u v : E n → ℝ} (h : VacuumHarmonicExtension D b u) (k : VacuumHarmonicExtension D b v) :
    EqOn u v (closure D) := by
  intro y hy
  exact le_antisymm (sub_nonneg.mp ((k.sub h).nonneg ho (fun y _ => by simp only [sub_self,le_refl]) y hy))
    (sub_nonneg.mp ((h.sub k).nonneg ho (fun y _ => by simp only [sub_self,le_refl]) y hy))

/-- The sign convention takes the derivative along a ray entering the vacuum.
Only the restriction of the extension to this half-ray enters the derivative. -/
def HasVacuumNormalTrace {n : ℕ} (u : E n → ℝ) (x v : E n) (q : ℝ) : Prop :=
  HasDerivWithinAt (fun r : ℝ => u (x+r • v)) q (Ici 0) 0

theorem vacuum_trace_at_zero_minimum {n : ℕ} {D : Set (E n)} {x v : E n} {u : E n → ℝ}
    {q : ℝ} (hdir : ∀ᶠ s in 𝓝[>] (0:ℝ), x+s • v ∈ D) (h : ∀ y ∈ closure D, 0 ≤ u y)
    (hz : u x = 0) (hd : HasVacuumNormalTrace u x v q) : 0 ≤ q := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hd.mono Ioi_subset_Ici_self)
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin,hdir] with s hp hy
  simp only [slope_def_field,zero_smul,add_zero,hz,sub_zero]
  exact div_nonneg (h _ (subset_closure hy)) (le_of_lt hp)

/-- The harmonic extension of the constant boundary value one has a
nonpositive derivative into the vacuum, including on the exterior boundary. -/
theorem vacuum_unit_trace_nonpos {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    {u : E n → ℝ} (h : VacuumHarmonicExtension D (fun _ => 1) u) {x v : E n}
    (hx : x ∈ frontier D) (hdir : ∀ᶠ s in 𝓝[>] (0:ℝ), x+s • v ∈ D)
    {q : ℝ} (hd : HasVacuumNormalTrace u x v q) : q ≤ 0 := by
  have hL (y : E n) (hy : y ∈ D) : laplacian (fun z => 1-u z) y ≤ 0 := by
    have hc (i : Fin n) : spatialPartial i (fun _ : E n => (1:ℝ)) = fun _ => 0 := by
      funext z
      simp [spatialPartial]
    rw [cartesian_laplacian_sub contDiffAt_const (h.regular y hy),h.harmonic y hy,sub_zero]
    simp [laplacian,hc,spatialPartial]
  have hfar : Tendsto (fun y => 1-u y) (vacuumInfinity D) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h.infinity
  have hpos := vacuum_minimum ho (continuousOn_const.sub h.continuous)
    (fun y hy => contDiffAt_const.sub (h.regular y hy)) hL
    (fun y hy => by change 0 ≤ 1-u y; rw [h.boundary y hy]; norm_num) hfar zero_le_one
  have hn : HasVacuumNormalTrace (fun y => 1-u y) x v (0-q) := (hasDerivWithinAt_const _ _ _).sub hd
  exact sub_nonneg.mp (vacuum_trace_at_zero_minimum hdir hpos (by change 1-u x = 0; rw [h.boundary x hx]; norm_num) hn)

theorem convex_boundary_tangent {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ) {a m : ℝ}
    (ha : HasDerivAt Φ m a) (b : ℝ) : 0 ≤ Φ b-Φ a-m*(b-a) := by
  rcases lt_trichotomy a b with hab|rfl|hba
  · have h := hΦ.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hab ha
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hab)] at h
    linarith
  · simp
  · have h := hΦ.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) hba ha
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hba)] at h
    nlinarith only [h]

/-- The weighted convexity inequality for the exterior Dirichlet-to-Neumann
derivatives follows from harmonicity and the Dirichlet traces of the three
extensions. The weight may vary along each cavity or exterior wall. -/
theorem vacuum_weighted_convex_flux {n : ℕ} [NeZero n] {D : Set (E n)} (ho : IsOpen D)
    {η z uη uz uΦ : E n → ℝ} {Φ : ℝ → ℝ} (hη : ∀ y ∈ frontier D, 0 ≤ η y)
    (hΦ : ConvexOn ℝ univ Φ) (hE : VacuumHarmonicExtension D η uη)
    (hZ : VacuumHarmonicExtension D (fun y => η y*z y) uz)
    (hP : VacuumHarmonicExtension D (fun y => η y*Φ (z y)) uΦ)
    {x v : E n} (hx : x ∈ frontier D) (hdir : ∀ᶠ s in 𝓝[>] (0:ℝ), x+s • v ∈ D)
    {m sη sz sΦ : ℝ} (hm : HasDerivAt Φ m (z x)) (dη : HasVacuumNormalTrace uη x v sη)
    (dz : HasVacuumNormalTrace uz x v sz) (dΦ : HasVacuumNormalTrace uΦ x v sΦ) :
    m*sz ≤ sΦ+(z x*m-Φ (z x))*sη := by
  let c := Φ (z x)-m*z x
  have H := (hP.sub (hZ.const_mul m)).sub (hE.const_mul c)
  have Hpos := H.nonneg ho (fun y hy => calc
    0 ≤ η y*(Φ (z y)-Φ (z x)-m*(z y-z x)) :=
      mul_nonneg (hη y hy) (convex_boundary_tangent hΦ hm (z y))
    _ = _ := by dsimp only [c]; ring)
  have Hzero : uΦ x-m*uz x-c*uη x = 0 := by
    rw [hP.boundary x hx,hZ.boundary x hx,hE.boundary x hx]
    dsimp only [c]
    ring
  have Hd : HasVacuumNormalTrace (fun y => uΦ y-m*uz y-c*uη y) x v (sΦ-m*sz-c*sη) :=
    (dΦ.sub (dz.const_mul m)).sub (dη.const_mul c)
  have h := vacuum_trace_at_zero_minimum hdir Hpos Hzero Hd
  dsimp only [c] at h
  linarith only [h]

end Cowling
