module

public import Cowling.Reconstruction
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite-energy Faraday problem

The field and its current are elements of the actual whole-space real L² space.
Distributional spatial derivatives are specified by testing smooth functions.
The global time law admits tests that carry flux in a vacuum cavity.
The two propositions at the end state Theorem 2. Their proofs are combined in
`Cowling.Weak.weak_theorem_two` in the `WeakEnergyTheorem` module.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The magnetic Hilbert space before imposing the divergence and vacuum constraints is
the space of square-integrable vector fields on physical space, modulo equality almost everywhere. -/
abbrev Field := Lp (E 3) 2 (volume : Measure (E 3))

/-- The spatial tests are smooth compactly supported functions on physical space. -/
abbrev Test (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  TestFunction (⊤ : TopologicalSpace.Opens (E 3)) X ⊤

/-- A field is globally solenoidal when it annihilates every compactly supported gradient. -/
def Solenoidal (B : Field) : Prop :=
  ∀ φ : Test ℝ, (∫ x, inner ℝ (B x) (gradient φ x)) = 0

/-- A curl graph pair has an L² distributional curl that vanishes outside the conductor. -/
structure CurlGraph (G : Set (E 3)) (B J : Field) : Prop where
  solenoidal : Solenoidal B
  curl_eq : ∀ φ : Test (E 3),
    (∫ x, inner ℝ (B x) (curl3 φ x)) = ∫ x, inner ℝ (J x) (φ x)
  vacuum : ∀ᵐ x ∂volume.restrict Gᶜ, J x = 0

/-- At the initial time the curl can be a distribution supported on the closed conductor. -/
def VacuumInitial (G : Set (E 3)) (B : Field) : Prop :=
  Solenoidal B ∧ ∀ φ : Test (E 3), tsupport (φ : E 3 → E 3) ⊆ (closure G)ᶜ →
    (∫ x, inner ℝ (B x) (curl3 φ x)) = 0

/-- Axial rotations act on physical points and on vector components by the same matrix. -/
def rotate (θ : ℝ) (x : E 3) : E 3 :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1,
     Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- Axial symmetry of a square-integrable field is equality almost everywhere for each rotation. -/
def Axisymmetric (B : Field) : Prop :=
  ∀ θ : ℝ, ∀ᵐ x ∂volume, B (rotate θ x) = rotate θ (B x)

/-- The smooth boundary is locally a regular zero level set with a specified interior side. -/
def SmoothBoundary {n : ℕ} (G : Set (E n)) : Prop :=
  ∀ x ∈ frontier G, ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧
    ∃ f : E n → ℝ, ContDiffOn ℝ ∞ f U ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
      ∀ y ∈ U, (y ∈ G ↔ f y < 0)

/-- This is the family of all connected components of the open vacuum. -/
def vacuumComponents (G : Set (E 3)) : Set (Set (E 3)) :=
  {D | ∃ x ∈ (closure G)ᶜ, D = connectedComponentIn (closure G)ᶜ x}

/-- These conditions specify the fixed geometry, including separation from the axis
for a bounded vacuum component that contains no axis point. -/
structure Geometry (G : Set (E 3)) : Prop where
  isOpen : IsOpen G
  bounded : Bornology.IsBounded G
  connected : IsConnected G
  rotational : ∀ θ x, rotate θ x ∈ G ↔ x ∈ G
  physicalBoundary : SmoothBoundary G
  liftedBoundary : SmoothBoundary (physicalSlice ⁻¹' G)
  finiteVacuum : (vacuumComponents G).Finite
  separated : ∀ D ∈ vacuumComponents G, ∀ S ∈ vacuumComponents G, D ≠ S →
    Disjoint (closure D) (closure S)
  axisOrGap : ∀ D ∈ vacuumComponents G, Bornology.IsBounded D →
    (∃ x ∈ D, rhoSquared3 x = 0) ∨ ∃ r > 0, ∀ x ∈ closure D, r ≤ rhoSquared3 x

/-- The velocity is stored by its radial quotient, vertical component and angular velocity. -/
structure Coefficients where
  eta : ℝ × E 3 → ℝ
  a : ℝ × E 3 → ℝ
  vz : ℝ × E 3 → ℝ
  omega : ℝ × E 3 → ℝ

/-- This Cartesian formula for velocity also gives its regular value on the axis. -/
def Coefficients.velocity (c : Coefficients) (t : ℝ) (x : E 3) : E 3 :=
  !₂[c.a (t,x) * x 0 - c.omega (t,x) * x 1,
     c.a (t,x) * x 1 + c.omega (t,x) * x 0, c.vz (t,x)]

/-- The coefficients have measurable representatives and are invariant under rotation in the conductor. -/
def MeasurableAxisScalar (G : Set (E 3)) (f : ℝ × E 3 → ℝ) : Prop :=
  AEStronglyMeasurable f ((volume.restrict (Ici (0 : ℝ))).prod (volume.restrict G)) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict G,
      f (t, rotate θ x) = f (t,x)

/-- Uniform spatial control is imposed on the distributional gradient inside the conductor. -/
def SpatialGradientBound (G : Set (E 3)) (f : ℝ × E 3 → ℝ) (L : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ g : E 3 → E 3,
    AEStronglyMeasurable g (volume.restrict G) ∧
    (∀ᵐ x ∂volume.restrict G, ‖g x‖ ≤ L) ∧
    ∀ φ : Test ℝ, tsupport (φ : E 3 → ℝ) ⊆ G → ∀ i : Fin 3,
      (∫ x in G, f (t,x) * spatialPartial i φ x) = -(∫ x in G, g x i * φ x)

/-- The lower diffusivity, upper diffusivity and spatial bounds are shared by a family of models. -/
def Admissible (G : Set (E 3)) (c : Coefficients) (η₀ η₁ L : ℝ) : Prop :=
  MeasurableAxisScalar G c.eta ∧ MeasurableAxisScalar G c.a ∧
  MeasurableAxisScalar G c.vz ∧ MeasurableAxisScalar G c.omega ∧
  SpatialGradientBound G c.eta L ∧ SpatialGradientBound G c.omega L ∧
  ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ᵐ x ∂volume.restrict G,
    η₀ ≤ c.eta (t,x) ∧ c.eta (t,x) ≤ η₁ ∧
    |c.a (t,x)| ≤ L ∧ |c.vz (t,x)| ≤ L ∧ |c.omega (t,x)| ≤ L

/-- The Faraday pairing integrates the conductor electromotive term against the curl of the test. -/
def emfPair (G : Set (E 3)) (c : Coefficients) (B J : ℝ → Field)
    (K : Field) (t : ℝ) : ℝ :=
  ∫ x in G, inner ℝ (cross3 (c.velocity t x) (B t x) - c.eta (t,x) • J t x) (K x)

/-- A weak solution is continuous in the global L² norm and satisfies the integrated
Faraday identity against every global curl graph pair on every nonnegative time interval. -/
structure Solution (G : Set (E 3)) (c : Coefficients) (B J : ℝ → Field) : Prop where
  continuous : ContinuousOn B (Ici 0)
  currentL2 : ∀ T : ℝ, 0 < T → MemLp J 2 (volume.restrict (Icc 0 T))
  graph : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), CurlGraph G (B t) (J t)
  faraday : ∀ F K : Field, CurlGraph G F K → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    IntegrableOn (emfPair G c B J K) (Ioc s t) ∧
    inner ℝ (B t) F - inner ℝ (B s) F = ∫ τ in Ioc s t, emfPair G c B J K τ

/-- The physical toroidal field with unit cavity amplitude equals the azimuthal unit
vector divided by the radius away from the axis. -/
def unitCavityField (x : E 3) : E 3 :=
  !₂[-x 1 / rhoSquared3 x, x 0 / rhoSquared3 x, 0]

/-- The physical three-dimensional cavity capacity includes the azimuthal factor of two pi. -/
def cavityCapacity (D : Set (E 3)) : ℝ := ∫ x in D, ‖unitCavityField x‖ ^ 2

/-- The squared physical unit mode has the inverse squared radius as its density. -/
theorem unitCavityField_norm_sq (x : E 3) :
    ‖unitCavityField x‖ ^ 2 = (rhoSquared3 x)⁻¹ := by
  by_cases h : rhoSquared3 x = 0
  · simp [unitCavityField, h]
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp [unitCavityField, dot, Fin.sum_univ_succ]
  field_simp [h]
  unfold rhoSquared3
  ring

/-- A measurable cavity of finite positive volume separated from the axis has a
finite integrable unit-mode density and a strictly positive physical capacity. -/
theorem cavity_capacity_finite_positive {D : Set (E 3)} (hD : MeasurableSet D)
    (hvol : 0 < volume D) (hfin : volume D ≠ ⊤) {d : ℝ} (hd : 0 < d)
    (hgap : ∀ x ∈ D, d ≤ rhoSquared3 x) :
    IntegrableOn (fun x => ‖unitCavityField x‖ ^ 2) D ∧ 0 < cavityCapacity D := by
  simp only [cavityCapacity, unitCavityField_norm_sq]
  have hi : IntegrableOn (fun x => (rhoSquared3 x)⁻¹) D := by
    have hconst : IntegrableOn (fun _ : E 3 => d⁻¹) D := integrableOn_const hfin
    apply hconst.mono'
    · apply Measurable.aestronglyMeasurable
      unfold rhoSquared3
      fun_prop
    · filter_upwards [ae_restrict_mem hD] with x hx
      have hρ := hd.trans_le (hgap x hx)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      exact inv_anti₀ hd (hgap x hx)
  refine ⟨hi, (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).2 ?_⟩
  · filter_upwards [ae_restrict_mem hD] with x hx
    exact (inv_pos.mpr (hd.trans_le (hgap x hx))).le
  · apply hvol.trans_le
    apply measure_mono
    intro x hx
    exact ⟨ne_of_gt (inv_pos.mpr (hd.trans_le (hgap x hx))), hx⟩

/-- A field has amplitude A in a cavity if it agrees there almost everywhere with its toroidal mode.
For a field with a poloidal part, this predicate applies to its toroidal projection. -/
def CarriesMode (D : Set (E 3)) (B : Field) (A : ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict D, B x = A • unitCavityField x

/-- The amplitude of the toroidal component can also be specified by a scalar pairing,
which allows an arbitrary poloidal component in the same cavity. -/
def HasToroidalComponent (D : Set (E 3)) (B : Field) (A : ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict D, inner ℝ (B x) (unitCavityField x) = A * ‖unitCavityField x‖ ^ 2

theorem component_of_mode {D : Set (E 3)} {B : Field} {A : ℝ}
    (h : CarriesMode D B A) : HasToroidalComponent D B A := by
  filter_upwards [h] with x hx
  rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- The L² energy of a toroidal mode in a cavity has its actual geometric capacity as coefficient. -/
theorem cavity_energy_of_mode {D : Set (E 3)} {B : Field} {A : ℝ}
    (h : CarriesMode D B A) :
    (∫ x in D, ‖B x‖ ^ 2) = A ^ 2 * cavityCapacity D := by
  calc
    _ = ∫ x in D, A ^ 2 * ‖unitCavityField x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      simp [hx, norm_smul, mul_pow]
    _ = _ := integral_const_mul _ _

/-- A test selects a single cavity when its vacuum part is the unit mode there and zero
on all other vacuum components. Its conductor extension is free subject to the curl graph. -/
structure SelectsCavity (G D : Set (E 3)) (F : Field) : Prop where
  unitMode : ∀ᵐ x ∂volume.restrict D, F x = unitCavityField x
  elsewhere : ∀ᵐ x ∂volume, x ∉ G → x ∉ D → F x = 0

/-- The conductor term is the actual volume pairing with a test field. -/
def conductorPair (G : Set (E 3)) (B F : Field) : ℝ := ∫ x in G, inner ℝ (B x) (F x)

/-- The cavity moment pairs the whole magnetic field with the physical unit toroidal mode
inside the cavity. Its definition applies to an arbitrary field in the energy space. -/
def cavityMoment (D : Set (E 3)) (B : Field) : ℝ := ∫ x in D, inner ℝ (B x) (unitCavityField x)

/-- Splitting the global pairing retains the full cavity moment even before identifying
the pointwise spatial form of the toroidal field. -/
theorem pair_selecting_cavity_moment {G D : Set (E 3)} (hG : MeasurableSet G)
    (hD : MeasurableSet D) (hsep : Disjoint G D) {B F : Field} (hf : SelectsCavity G D F) :
    inner ℝ B F = conductorPair G B F + cavityMoment D B := by
  classical
  let p := fun x : E 3 => inner ℝ (B x) (F x)
  have hi : Integrable p volume := L2.integrable_inner B F
  have hsplit : p =ᵐ[volume] fun x => G.indicator p x + D.indicator p x := by
    filter_upwards [hf.elsewhere] with x hx
    by_cases hg : x ∈ G
    · have hd : x ∉ D := Set.disjoint_left.mp hsep hg
      simp [hg, hd]
    · by_cases hd : x ∈ D
      · simp [hg, hd]
      · simp [p, hg, hd, hx hg hd]
  have hnode : (∫ x in D, p x) = cavityMoment D B := integral_congr_ae
    (hf.unitMode.mono (fun x he => congrArg (fun v => inner ℝ (B x) v) he))
  calc
    inner ℝ B F = ∫ x, p x := L2.inner_def B F
    _ = ∫ x, (G.indicator p x + D.indicator p x) := integral_congr_ae hsplit
    _ = (∫ x in G, p x) + ∫ x in D, p x := by
      rw [integral_add (hi.indicator hG) (hi.indicator hD), integral_indicator hG,
        integral_indicator hD]
    _ = _ := by rw [hnode]; rfl

/-- A toroidal component of amplitude A contributes A times its capacity to the moment. -/
theorem cavityMoment_of_component {D : Set (E 3)} {B : Field} {A : ℝ}
    (ha : HasToroidalComponent D B A) : cavityMoment D B = A * cavityCapacity D :=
  (integral_congr_ae ha).trans (integral_const_mul _ _)

/-- Splitting the global Hilbert pairing retains precisely the selected cavity amplitude. -/
theorem pair_selecting_cavity {G D : Set (E 3)} (hG : MeasurableSet G)
    (hD : MeasurableSet D) (hsep : Disjoint G D) {B F : Field} {A : ℝ}
    (hf : SelectsCavity G D F) (ha : HasToroidalComponent D B A) :
    inner ℝ B F = conductorPair G B F + A * cavityCapacity D := by
  rw [pair_selecting_cavity_moment hG hD hsep hf, cavityMoment_of_component ha]

/-- The integrated global Faraday law determines the flux increment in one cavity,
including the compensating conductor pairing, without differentiating a boundary trace. -/
theorem faraday_one_cavity {G D : Set (E 3)} (hG : MeasurableSet G)
    (hD : MeasurableSet D) (hsep : Disjoint G D) {c : Coefficients}
    {B J : ℝ → Field} (h : Solution G c B J) {F K : Field} (hk : CurlGraph G F K)
    (hf : SelectsCavity G D F) {s t Aₛ Aₜ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hₛ : HasToroidalComponent D (B s) Aₛ) (hₜ : HasToroidalComponent D (B t) Aₜ) :
    cavityCapacity D * (Aₜ - Aₛ) =
      (∫ τ in Ioc s t, emfPair G c B J K τ) -
      (conductorPair G (B t) F - conductorPair G (B s) F) := by
  have he := (h.faraday F K hk s t hs hst).2
  rw [pair_selecting_cavity hG hD hsep hf hₜ,
    pair_selecting_cavity hG hD hsep hf hₛ] at he
  linarith only [he]

/-- Two conductor extensions of a test carrying the same unit cavity mode give the
same integrated total flux when their conductor storage terms are included. -/
theorem cavity_flux_independent_of_extension {G D : Set (E 3)} (hG : MeasurableSet G)
    (hD : MeasurableSet D) (hsep : Disjoint G D) {c : Coefficients}
    {B J : ℝ → Field} (h : Solution G c B J) {F₁ K₁ F₂ K₂ : Field}
    (hk₁ : CurlGraph G F₁ K₁) (hf₁ : SelectsCavity G D F₁)
    (hk₂ : CurlGraph G F₂ K₂) (hf₂ : SelectsCavity G D F₂)
    {s t Aₛ Aₜ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hₛ : HasToroidalComponent D (B s) Aₛ) (hₜ : HasToroidalComponent D (B t) Aₜ) :
    (∫ τ in Ioc s t, emfPair G c B J K₁ τ) -
        (conductorPair G (B t) F₁ - conductorPair G (B s) F₁) =
    (∫ τ in Ioc s t, emfPair G c B J K₂ τ) -
        (conductorPair G (B t) F₂ - conductorPair G (B s) F₂) :=
  (faraday_one_cavity hG hD hsep h hk₁ hf₁ hs hst hₛ hₜ).symm.trans
    (faraday_one_cavity hG hD hsep h hk₂ hf₂ hs hst hₛ hₜ)

/-- A common initial-energy estimate passes to the limit in the physical L² norm.
Both the initial data and the fields at positive times may vary with the approximation. -/
theorem decay_of_strong_limit {B : ℝ → Field} {Bn : ℕ → ℝ → Field} {K σ : ℝ}
    (hconv : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => Bn n t) atTop (𝓝 (B t)))
    (hbound : ∀ n t, 0 ≤ t → ‖Bn n t‖ ^ 2 ≤ K * Real.exp (-σ * t) * ‖Bn n 0‖ ^ 2) :
    ∀ t, 0 ≤ t → ‖B t‖ ^ 2 ≤ K * Real.exp (-σ * t) * ‖B 0‖ ^ 2 := by
  intro t ht
  exact le_of_tendsto_of_tendsto' ((hconv t ht).norm.pow 2)
    (tendsto_const_nhds.mul ((hconv 0 le_rfl).norm.pow 2)) (fun n => hbound n t ht)

/-- The existence and uniqueness target quantifies over all compatible L² initial fields.
Uniqueness compares the magnetic fields on their physical time domain. -/
def WellPosednessTarget : Prop :=
  ∀ (G : Set (E 3)), Geometry G → ∀ (η₀ η₁ L : ℝ), 0 < η₀ → η₀ ≤ η₁ → 0 ≤ L →
  ∀ c, Admissible G c η₀ η₁ L → ∀ B₀ : Field, Axisymmetric B₀ → VacuumInitial G B₀ →
    ∃ B J : ℝ → Field, B 0 = B₀ ∧ Solution G c B J ∧
      ∀ B' J', B' 0 = B₀ → Solution G c B' J' → EqOn B B' (Ici 0)

/-- The uniform decay statement puts the constants before the coefficient functions, solutions
and initial fields, so it specifies uniform exponential stability in initial energy. -/
def WeakEnergyTheoremTarget : Prop :=
  ∀ (G : Set (E 3)), Geometry G → ∀ (η₀ η₁ L : ℝ), 0 < η₀ → η₀ ≤ η₁ → 0 ≤ L →
  ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ c, Admissible G c η₀ η₁ L →
    ∀ B J, Solution G c B J → Axisymmetric (B 0) →
      ∀ t : ℝ, 0 ≤ t → ‖B t‖ ^ 2 ≤ K * Real.exp (-σ * t) * ‖B 0‖ ^ 2

end Cowling.Weak
