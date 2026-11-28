module

public import Cowling.WeakPoloidalRecovery
public import Cowling.WeakToroidalFlux

@[expose] public section

/-! A smooth physical toroidal test has the form (-y ψ, x ψ, 0). Its circulation
is ρ²ψ. One test may carry independent constants on the bounded vacuum components. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The toroidal magnetic amplitude is the pairing with the azimuthal generator. -/
def toroidalAmplitude (x v : E 3) := x 0*v 1-x 1*v 0

def horizontalMoment (x v : E 3) := x 0*v 0+x 1*v 1

theorem azimuthalTest_pair (v : E 3) (φ : Test ℝ) (x : E 3) :
    inner ℝ v (azimuthalTest φ x) = toroidalAmplitude x v * φ x := by
  rw [inner_eq_dot,dot,Fin.sum_univ_three]
  change v 0*(-(x 1*φ x))+v 1*(x 0*φ x)+v 2*0 = _
  unfold toroidalAmplitude; ring

/-- The regular Cartesian version of the scalar toroidal Faraday integrand includes
transport, differential rotation and both meridional current components. -/
def toroidalBulk (c : Coefficients) (t : ℝ) (x b j : E 3) (φ : Test ℝ) : ℝ :=
  let Z := 2*φ x+horizontalEuler φ x
  let T := partialTest 2 φ x
  toroidalAmplitude x b*(c.a (t,x)*Z+c.vz (t,x)*T) -
    c.omega (t,x)*(horizontalMoment x b*Z+rhoSquared3 x*b 2*T) +
    c.eta (t,x)*(horizontalMoment x j*T-j 2*Z)

theorem toroidalBulk_eq (c : Coefficients) (t : ℝ) (x b j : E 3) (φ : Test ℝ) :
    inner ℝ (cross3 (c.velocity t x) b - c.eta (t,x) • j) (curl3 (azimuthalTest φ) x) =
      toroidalBulk c t x b j φ := by
  rw [curl_azimuthalTest,inner_eq_dot,dot,Fin.sum_univ_three]
  simp [toroidalBulk, cross3,Coefficients.velocity,toroidalAmplitude,horizontalMoment,rhoSquared3]
  ring

theorem azimuthalTest_solenoidal (φ : Test ℝ)
    (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    Solenoidal (testField (azimuthalTest φ)) := by
  intro g
  have h (i j : Fin 3) (hne : i ≠ j) : testPair (coordTimes j φ) (partialTest i g) =
      -testPair (coordTimes j (partialTest i φ)) g := by
    rw [testPair_partial]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [partial_coordTimes]
    change ((if i = j then (1 : ℝ) else 0)*φ x+x j*partialTest i φ x)*g x = (x j*partialTest i φ x)*g x
    simp [hne]
  have he : testPair (coordTimes 0 (partialTest 1 φ)) g = testPair (coordTimes 1 (partialTest 0 φ)) g := by
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (· * g x) (hrot x)
  have hf : (∫ x, inner ℝ (testField (azimuthalTest φ) x) (gradient g x)) =
      testPair (coordTimes 0 φ) (partialTest 1 g) - testPair (coordTimes 1 φ) (partialTest 0 g) := by
    unfold testPair
    rw [←integral_sub (test_product_integrable _ _) (test_product_integrable _ _)]
    apply integral_congr_ae
    filter_upwards [testField_eq_ae (azimuthalTest φ)] with x hx
    rw [hx,inner_eq_dot,dot,Fin.sum_univ_three]
    change -(x 1*φ x)*(partialTest 0 g x)+(x 0*φ x)*(partialTest 1 g x)+0*(partialTest 2 g x) = _
    change _ = (x 0*φ x)*(partialTest 1 g x)-(x 1*φ x)*(partialTest 0 g x)
    ring
  rw [hf,h 1 0 (by decide),h 0 1 (by decide),he,sub_self]

/-- These are matching test values, with zero in the remaining open vacuum components.
All the selected cavity values may be specified at once. -/
structure ToroidalTraces {n : ℕ} (G : Set (E 3)) (D : Fin n → Set (E 3)) (k : Fin n → ℝ) (φ : Test ℝ) : Prop where
  components : ∀ j, D j ∈ vacuumComponents G
  disjoint : Pairwise fun i j => Disjoint (D i) (D j)
  offAxis : ∀ j x, x ∈ D j → rhoSquared3 x ≠ 0
  matching : ∀ j x, x ∈ D j → rhoSquared3 x*φ x = k j
  other : ∀ S ∈ vacuumComponents G, (∀ j, S ≠ D j) → ∀ x ∈ S, φ x = 0

theorem azimuthalTest_cavity_value {x : E 3} {k : ℝ} (φ : Test ℝ) (hr : rhoSquared3 x ≠ 0)
    (hk : rhoSquared3 x*φ x = k) : azimuthalTest φ x = k • unitCavityField x := by
  rw [←hk]
  ext i
  fin_cases i
  · change -(x 1*φ x) = (rhoSquared3 x*φ x)*(-x 1/rhoSquared3 x)
    field_simp
  · change x 0*φ x = (rhoSquared3 x*φ x)*(x 0/rhoSquared3 x)
    field_simp
  · simp [azimuthalTest,vectorTest,unitCavityField]; rfl

theorem curl3_scalar_multiple (k : ℝ) (f : E 3 → E 3) (x : E 3) :
    curl3 (fun y => k • f y) x = k • curl3 f x := by
  have hc (j : Fin 3) : (fun y => (k • f y) j) = k • fun y => f y j := rfl
  unfold curl3 spatialPartial
  simp only [hc, fderiv_const_smul_field,Pi.smul_apply,smul_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- Smooth toroidal tests with matching cavity values belong to the original global
curl graph, so they may be inserted in the Faraday equation of every weak solution. -/
theorem toroidal_test_graph {n : ℕ} {G : Set (E 3)} (geo : Geometry G) {D : Fin n → Set (E 3)}
    {k : Fin n → ℝ} {φ : Test ℝ} (tr : ToroidalTraces G D k φ)
    (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    CurlGraph G (testField (azimuthalTest φ)) (azimuthalCurlField φ) := by
  refine ⟨azimuthalTest_solenoidal φ hrot,?_,?_⟩
  · intro τ
    have h₁ := integral_congr_ae ((testField_eq_ae (azimuthalTest φ)).mono (fun x hx =>
      congrArg (fun v => inner ℝ v (curl3 τ x)) hx))
    have h₂ := integral_congr_ae ((testField_eq_ae (curlTest (azimuthalTest φ))).mono (fun x hx =>
      congrArg (fun v => inner ℝ v (τ x)) (hx.trans (curlTest_apply _ x))))
    exact h₁.trans ((integral_test_curl _ _).trans h₂.symm)
  · have hfr : ∀ᵐ x ∂volume, x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
    apply (ae_restrict_iff' geo.isOpen.measurableSet.compl).2
    filter_upwards [hfr,testField_eq_ae (curlTest (azimuthalTest φ))] with x hbd hx
    intro hG
    have hxv : x ∈ (closure G)ᶜ := fun h => hbd (geo.isOpen.frontier_eq.symm ▸ ⟨h,hG⟩)
    let S := connectedComponentIn (closure G)ᶜ x
    have hS : S ∈ vacuumComponents G := ⟨x,hxv,rfl⟩
    have hn : ∀ᶠ p in 𝓝 x, p ∈ S := (vacuumComponent_open_disjoint hS).1.mem_nhds (mem_connectedComponentIn hxv)
    change testField (curlTest (azimuthalTest φ)) x = _
    rw [hx,curlTest_apply]
    by_cases h : ∃ j, S = D j
    · obtain ⟨j,hj⟩ := h
      have hloc : (azimuthalTest φ : E 3 → E 3) =ᶠ[𝓝 x] fun p => k j • unitCavityField p :=
        hn.mono (fun p hp => azimuthalTest_cavity_value φ (tr.offAxis j p (hj ▸ hp)) (tr.matching j p (hj ▸ hp)))
      rw [curl3_congr_near hloc,curl3_scalar_multiple,curl_unitCavityField (tr.offAxis j x (hj ▸ mem_connectedComponentIn hxv)),smul_zero]
    · have hloc : (azimuthalTest φ : E 3 → E 3) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hn] with y hy
        have hz := tr.other S hS (fun j hj => h ⟨j,hj⟩) y hy
        ext i
        fin_cases i
        · change -(y 1*φ y) = 0
          rw [hz]; ring
        · change y 0*φ y = 0
          rw [hz]; ring
        · rfl
      rw [curl3_congr_near hloc]
      simp [curl3,spatialPartial]

/-- The toroidal test pairing includes the conductor amplitude and one magnetic
moment for each cavity. The cavity moments have physical three-dimensional normalization. -/
def toroidalStorage {n : ℕ} (G : Set (E 3)) (D : Fin n → Set (E 3)) (k : Fin n → ℝ)
    (B : Field) (φ : Test ℝ) : ℝ :=
  (∫ x in G, toroidalAmplitude x (B x)*φ x) + ∑ j, k j*cavityMoment (D j) B

theorem toroidal_storage_eq {n : ℕ} {G : Set (E 3)} (geo : Geometry G) {D : Fin n → Set (E 3)}
    {k : Fin n → ℝ} {φ : Test ℝ} (tr : ToroidalTraces G D k φ) (B : Field) :
    inner ℝ B (testField (azimuthalTest φ)) = toroidalStorage G D k B φ := by
  let p := fun x : E 3 => toroidalAmplitude x (B x)*φ x
  have hpair : (fun x => inner ℝ (B x) (testField (azimuthalTest φ) x)) =ᵐ[volume] p :=
    (testField_eq_ae _).mono (fun x hx => (congrArg (inner ℝ (B x)) hx).trans (azimuthalTest_pair _ φ _))
  have hi := (L2.integrable_inner B (testField (azimuthalTest φ))).congr hpair
  have hD j := (vacuumComponent_open_disjoint (tr.components j)).1.measurableSet
  have hfr : ∀ᵐ x ∂volume, x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have hsplit : p =ᵐ[volume] fun x => G.indicator p x + ∑ j, (D j).indicator p x := by
    filter_upwards [hfr] with x hbd
    by_cases hx : x ∈ G
    · have hn (j) : x ∉ D j := fun h => (Set.disjoint_left.mp (vacuumComponent_open_disjoint (tr.components j)).2) hx h
      simp [hx,hn]
    rw [indicator_of_notMem hx,zero_add]
    by_cases h : ∃ j, x ∈ D j
    · obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j,indicator_of_mem hj]
      · intro i _ hne
        exact indicator_of_notMem (fun hi => (Set.disjoint_left.mp (tr.disjoint hne)) hi hj) _
      · simp
    · have hn : ∀ j, x ∉ D j := fun j hj => h ⟨j,hj⟩
      have hxv : x ∈ (closure G)ᶜ := fun h' => hbd (geo.isOpen.frontier_eq.symm ▸ ⟨h',hx⟩)
      let S := connectedComponentIn (closure G)ᶜ x
      have hS : S ∈ vacuumComponents G := ⟨x,hxv,rfl⟩
      have hxs : x ∈ S := mem_connectedComponentIn hxv
      have hz := tr.other S hS (fun j hh => hn j (hh ▸ hxs)) x hxs
      simp [hn,p,hz]
  have hnode j : (∫ x in D j, p x) = k j*cavityMoment (D j) B := by
    rw [cavityMoment, ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hD j)] with x hx
    change toroidalAmplitude x (B x)*φ x = _
    rw [←azimuthalTest_pair,azimuthalTest_cavity_value φ (tr.offAxis j x hx) (tr.matching j x hx),real_inner_smul_right]
  rw [L2.inner_def,integral_congr_ae hpair,integral_congr_ae hsplit,
    integral_add (hi.indicator geo.isOpen.measurableSet) (integrable_finsetSum _ (fun j _ => hi.indicator (hD j))),
    integral_indicator geo.isOpen.measurableSet,integral_finsetSum _ (fun j _ => hi.indicator (hD j))]
  simp_rw [integral_indicator (hD _),hnode]
  rfl

/-- Every original weak solution satisfies the signed scalar toroidal balance for
all smooth axisymmetric toroidal tests with matching cavity values. The shear is
kept in divergence form and the diffusive flux is the physical current. -/
theorem solution_toroidal_balance {n : ℕ} {G : Set (E 3)} (geo : Geometry G) {D : Fin n → Set (E 3)}
    {k : Fin n → ℝ} {φ : Test ℝ} (tr : ToroidalTraces G D k φ)
    (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let flux := fun τ => ∫ x in G, toroidalBulk c τ x (B τ x) (J τ x) φ
    IntegrableOn flux (Ioc s t) ∧
      toroidalStorage G D k (B t) φ-toroidalStorage G D k (B s) φ = ∫ τ in Ioc s t, flux τ := by
  have h := sol.faraday _ _ (toroidal_test_graph geo tr hrot) s t hs hst
  have he (τ : ℝ) : emfPair G c B J (azimuthalCurlField φ) τ =
      ∫ x in G, toroidalBulk c τ x (B τ x) (J τ x) φ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (μ := volume) (testField_eq_ae (curlTest (azimuthalTest φ)))] with x hx
    change azimuthalCurlField φ x = _ at hx
    rw [hx,curlTest_apply,toroidalBulk_eq]
  simp_rw [show emfPair G c B J (azimuthalCurlField φ) = _ from funext he,
    toroidal_storage_eq geo tr] at h
  exact h

/-- The amplitude's weak axial derivative is minus the radial current moment.
This distributional identity holds across the physical interfaces. -/
theorem toroidal_axial_derivative {G : Set (E 3)} {B J : Field} (hg : CurlGraph G B J)
    (φ : Test ℝ) (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    (∫ x, horizontalMoment x (J x)*φ x) = ∫ x, toroidalAmplitude x (B x)*partialTest 2 φ x := by
  let F := vectorTest ![coordTimes 0 φ,coordTimes 1 φ,0]
  have hc (x) : curl3 F x = !₂[-x 1*partialTest 2 φ x,x 0*partialTest 2 φ x,0] := by
    have h₀ : (fun y => F y 0) = (coordTimes 0 φ : E 3 → ℝ) := rfl
    have h₁ : (fun y => F y 1) = (coordTimes 1 φ : E 3 → ℝ) := rfl
    have h₂ : (fun y => F y 2) = 0 := rfl
    unfold curl3; rw [h₀,h₁,h₂]
    simp only [show ∀ i j, spatialPartial i (coordTimes j φ) x = partialTest i (coordTimes j φ) x from fun _ _ => rfl,
      partial_coordTimes, show ∀ i, spatialPartial i (0 : E 3 → ℝ) x = 0 by simp [spatialPartial]]
    ext i
    fin_cases i <;> simp [hrot x]
  have hJ : (∫ x, inner ℝ (J x) (F x)) = ∫ x, horizontalMoment x (J x)*φ x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_eq_dot,dot,Fin.sum_univ_three]
    change J x 0*(x 0*φ x)+J x 1*(x 1*φ x)+J x 2*0 = _
    unfold horizontalMoment; ring
  rw [←hJ,←hg.curl_eq F]
  apply integral_congr_ae
  filter_upwards with x
  rw [hc,inner_eq_dot,dot,Fin.sum_univ_three]
  simp [toroidalAmplitude]; ring

/-- The circulation test is the smooth Cartesian scalar ρ²ψ. -/
def circulationTest (φ : Test ℝ) : Test ℝ :=
  coordTimes 0 (coordTimes 0 φ) + coordTimes 1 (coordTimes 1 φ)

theorem circulationTest_apply (φ : Test ℝ) (x : E 3) :
    circulationTest φ x = rhoSquared3 x*φ x := by
  change x 0*(x 0*φ x)+x 1*(x 1*φ x) = _
  unfold rhoSquared3; ring

/-- Axial symmetry expresses every derivative of the circulation test in terms
of the radial and axial scalar derivatives without division by the radius. -/
theorem circulationTest_gradient (φ : Test ℝ) (x : E 3)
    (hrot : x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    gradient (circulationTest φ) x =
      !₂[x 0*(2*φ x+horizontalEuler φ x),x 1*(2*φ x+horizontalEuler φ x),
        rhoSquared3 x*partialTest 2 φ x] := by
  ext i
  change partialTest i (circulationTest φ) x = _
  simp only [circulationTest,partialTest_add_value,partial_coordTimes]
  have hh : horizontalEuler φ x = x 0*partialTest 0 φ x+x 1*partialTest 1 φ x := rfl
  have hcoord (j : Fin 3) : coordTimes j φ x = x j*φ x := rfl
  fin_cases i <;> simp [hh,rhoSquared3,hcoord]
  · linear_combination -(x 1)*hrot
  · linear_combination (x 0)*hrot
  · ring

/-- The vertical current is the radial weak derivative of the toroidal amplitude
in the cylindrical normalization. The formula uses the global distributional curl. -/
theorem toroidal_radial_derivative {G : Set (E 3)} {B J : Field} (hg : CurlGraph G B J)
    (φ : Test ℝ) (hrot : ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    (∫ x, rhoSquared3 x*J x 2*φ x) = -(∫ x, toroidalAmplitude x (B x)*(2*φ x+horizontalEuler φ x)) := by
  let χ := circulationTest φ
  let F := vectorTest ![0,0,χ]
  have hc (x) : curl3 F x = !₂[x 1*(2*φ x+horizontalEuler φ x),-x 0*(2*φ x+horizontalEuler φ x),0] := by
    have h₀ : (fun y => F y 0) = 0 := rfl
    have h₁ : (fun y => F y 1) = 0 := rfl
    have h₂ : (fun y => F y 2) = (χ : E 3 → ℝ) := rfl
    have hgrad (i : Fin 3) := congrArg (fun v : E 3 => v i) (circulationTest_gradient φ x (hrot x))
    unfold curl3; rw [h₀,h₁,h₂]
    have hz (i : Fin 3) : spatialPartial i (0 : E 3 → ℝ) x = 0 := by simp [spatialPartial]
    have hA : spatialPartial 0 χ x = x 0*(2*φ x+horizontalEuler φ x) := hgrad 0
    have hB : spatialPartial 1 χ x = x 1*(2*φ x+horizontalEuler φ x) := hgrad 1
    simp [hz,hA,hB,neg_mul]
  have hJ : (∫ x, inner ℝ (J x) (F x)) = ∫ x, rhoSquared3 x*J x 2*φ x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_eq_dot,dot,Fin.sum_univ_three]
    change J x 0*0+J x 1*0+J x 2*circulationTest φ x = _
    rw [circulationTest_apply]; ring
  rw [←hJ,←hg.curl_eq F,←integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [hc,inner_eq_dot,dot,Fin.sum_univ_three]
  simp [toroidalAmplitude]; ring

/-- Rotation enters the scalar toroidal balance through the magnetic field paired
with the gradient of the circulation test. This identity also holds on the axis. -/
theorem toroidal_shear_eq_gradient (φ : Test ℝ) (x b : E 3)
    (hrot : x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    inner ℝ b (gradient (circulationTest φ) x) =
      horizontalMoment x b*(2*φ x+horizontalEuler φ x)+rhoSquared3 x*b 2*partialTest 2 φ x := by
  rw [circulationTest_gradient φ x hrot,inner_eq_dot,dot,Fin.sum_univ_three]
  simp [horizontalMoment]; ring

end Cowling.Weak
