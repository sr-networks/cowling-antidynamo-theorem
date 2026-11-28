module

public import Cowling.WeakPoloidalAmpere

@[expose] public section

/-! Finite families of bounded off-axis cavities admit a single smooth scalar
toroidal test for any prescribed vector of circulation values. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cowling.Weak

theorem rotate_inverse (θ : ℝ) (x : E 3) : rotate (-θ) (rotate θ x) = x := by
  ext i
  fin_cases i <;> simp [rotate]
  · nlinarith only [congrArg (fun a => a*x 0) (Real.sin_sq_add_cos_sq θ)]
  · nlinarith only [congrArg (fun a => a*x 1) (Real.sin_sq_add_cos_sq θ)]

theorem rotate_vacuum_component {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    {x : E 3} (hx : x ∈ D) (θ : ℝ) : rotate θ x ∈ D := by
  obtain ⟨y,hy,rfl⟩ := hD
  let O := (closure G)ᶜ
  have hcont (a : ℝ) : Continuous (rotate a) := by unfold rotate; fun_prop
  have hv (a : ℝ) : MapsTo (rotate a) (closure G) (closure G) :=
    (show MapsTo (rotate a) G G from fun p hp => (geo.rotational a p).2 hp).closure (hcont a)
  have hxO := connectedComponentIn_subset O y hx
  have hs : range (fun a => rotate a x) ⊆ O := by
    rintro _ ⟨a,rfl⟩ h
    apply hxO; simpa only [rotate_inverse] using hv (-a) h
  have hθ : IsPreconnected (range (fun a => rotate a x)) := (isConnected_range (by unfold rotate; fun_prop)).isPreconnected
  have hx' : x ∈ range (fun a => rotate a x) := ⟨0,by ext i; fin_cases i <;> simp [rotate]⟩
  rw [connectedComponentIn_eq hx]
  exact hθ.subset_connectedComponentIn hx' hs ⟨θ,rfl⟩

def meridianSection (p : ℝ × ℝ) : E 3 := !₂[Real.sqrt p.1,0,p.2]

theorem meridianSection_on_orbit (x : E 3) : ∃ θ, meridianSection (rhoSquared3 x,x 2) = rotate θ x := by
  let z : ℂ := ⟨x 0,x 1⟩
  have hnorm : ‖z‖ = Real.sqrt (rhoSquared3 x) := by simp [Complex.norm_def,z,Complex.normSq_apply,rhoSquared3,pow_two]
  have hc : ‖z‖*Real.cos z.arg = x 0 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖*Real.sin z.arg = x 1 := Complex.norm_mul_sin_arg z
  refine ⟨-z.arg,?_⟩
  ext i
  fin_cases i <;> simp [meridianSection,rotate]
  · rw [←hnorm,←hc,←hs]
    nlinarith only [congrArg (fun a => a*‖z‖) (Real.sin_sq_add_cos_sq z.arg)]
  · rw [←hc,←hs]; ring

/-- Restricting a compact cutoff to a fixed meridian gives a smooth test after
division by squared radius whenever its closed support avoids the axis. -/
theorem unit_circulation_profile (χ : Test ℝ)
    (haxis : ∀ x ∈ tsupport (χ : E 3 → ℝ), 0 < rhoSquared3 x) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ p, g p = χ (meridianSection p)/p.1 := by
  let g := fun p : ℝ × ℝ => χ (meridianSection p)/p.1
  have hcont : Continuous meridianSection := by unfold meridianSection; fun_prop
  have hout {p : ℝ × ℝ} (hp : p.1 ≤ 0) : meridianSection p ∉ tsupport (χ : E 3 → ℝ) := by
    intro h
    have hh := haxis _ h
    simp [meridianSection,rhoSquared3,Real.sqrt_eq_zero_of_nonpos hp] at hh
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun p => ?_),?_,fun _ => rfl⟩
  · by_cases hp : 0 < p.1
    · have hs : ContDiffAt ℝ ∞ meridianSection p := by
        unfold meridianSection
        apply (contDiffAt_piLp 2).mpr
        intro i
        fin_cases i
        · exact contDiffAt_fst.sqrt hp.ne'
        · exact contDiffAt_const
        · exact contDiffAt_snd
      exact (χ.contDiff.contDiffAt.comp p hs).div contDiffAt_fst hp.ne'
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have he := (notMem_tsupport_iff_eventuallyEq.mp (hout (le_of_not_gt hp))).comp_tendsto hcont.continuousAt.tendsto
      filter_upwards [he] with q hq
      change χ (meridianSection q)/q.1 = 0
      change χ (meridianSection q) = 0 at hq
      rw [hq,zero_div]
  · obtain ⟨M,hM⟩ := χ.hasCompactSupport.isCompact.isBounded.exists_norm_le
    let R := max M 0
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ((0:ℝ),-R)) (b := (R^2,R)))
    intro p hp
    change χ (meridianSection p)/p.1 ≠ 0 at hp
    have hn : χ (meridianSection p) ≠ 0 := fun h => hp (by rw [h,zero_div])
    have hx := subset_tsupport _ hn
    have hr : 0 < p.1 := lt_of_not_ge (fun h => hout h hx)
    have hb := (hM _ hx).trans (le_max_left M 0)
    have h₁ : Real.sqrt p.1 ≤ R := (le_abs_self _).trans ((PiLp.norm_apply_le (meridianSection p) 0).trans hb)
    have h₂ : |p.2| ≤ R := (PiLp.norm_apply_le (meridianSection p) 2).trans hb
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (le_max_right M 0)).2 h₁
    rw [Real.sq_sqrt hr.le] at hsq
    exact ⟨⟨hr.le,(abs_le.mp h₂).1⟩,hsq,(abs_le.mp h₂).2⟩

/-- The trace class contains tests realizing every finite vector of prescribed
circulations. The same physical scalar test vanishes in every other vacuum component. -/
theorem exists_invariant_matching_toroidal_test {n : ℕ} {G : Set (E 3)} (geo : Geometry G) (D : Fin n → Set (E 3))
    (hc : ∀ j, D j ∈ vacuumComponents G) (hb : ∀ j, Bornology.IsBounded (D j))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (ha : ∀ j x, x ∈ D j → rhoSquared3 x ≠ 0)
    (k : Fin n → ℝ) : ∃ φ : Test ℝ, ToroidalTraces G D k φ ∧
      (∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) ∧ ∀ θ x, φ (rotate θ x) = φ x := by
  classical
  choose χ hχ haxis hother using fun j => exists_cavity_cutoff geo (hc j) (hb j) (ha j)
  choose g hsm hK hprofile using fun j => unit_circulation_profile (χ j) (haxis j)
  let f := fun p : ℝ × ℝ => ∑ j, k j*g j p
  have hf : ContDiff ℝ ∞ f := ContDiff.sum (fun j _ => contDiff_const.mul (hsm j))
  have hk : HasCompactSupport f := by
    have he : f = ∑ j, (fun p => k j*g j p) := by ext p; simp [f]
    rw [he]
    exact HasCompactSupport.finset_sum (fun j _ => (hK j).mul_left)
  let φ := physicalProfileTest hf hk
  have hφ (x : E 3) : φ x = ∑ j, k j*(χ j (meridianSection (rhoSquared3 x,x 2))/rhoSquared3 x) := by
    change (∑ j, k j*g j (rhoSquared3 x,x 2)) = _
    exact Finset.sum_congr rfl (fun j _ => congrArg (k j*·) (hprofile j (rhoSquared3 x,x 2)))
  have hwhere {S : Set (E 3)} (hS : S ∈ vacuumComponents G) {x : E 3} (hx : x ∈ S) :
      meridianSection (rhoSquared3 x,x 2) ∈ S := by
    obtain ⟨θ,he⟩ := meridianSection_on_orbit x
    rw [he]; exact rotate_vacuum_component geo hS hx _
  refine ⟨φ,⟨hc,hdis,ha,?_,?_⟩,?_,?_⟩
  · intro j x hx
    have hs := hwhere (hc j) hx
    rw [hφ,Finset.sum_eq_single j]
    · rw [(hχ j _ (subset_closure hs)).self_of_nhds]; field_simp [ha j x hx]
    · intro i _ hne
      have hd : D j ≠ D i := fun he => (Set.disjoint_left.mp (hdis hne)) (he ▸ hx) hx
      have hn := Set.disjoint_left.mp (hother i (D j) (hc j) hd) (subset_closure hs)
      rw [image_eq_zero_of_notMem_tsupport hn,zero_div,mul_zero]
    · simp
  · intro S hS hn x hx
    rw [hφ]
    exact Finset.sum_eq_zero (fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (hother j S hS (hn j)) (subset_closure (hwhere hS hx))),zero_div,mul_zero])
  · intro x
    have h := meridianLift_partial (hf.differentiable (by simp)) x
    change x 0*spatialPartial 1 (meridianLift f) x = x 1*spatialPartial 0 (meridianLift f) x
    rw [h.1,h.2.1]; ring
  · intro θ x
    have hr : rhoSquared3 (rotate θ x) = rhoSquared3 x := by
      simp only [rhoSquared3,rotate,Matrix.cons_val_zero,Matrix.cons_val_one,WithLp.ofLp_toLp]
      nlinarith only [congrArg (fun a => a*((x 0)^2+(x 1)^2)) (Real.sin_sq_add_cos_sq θ)]
    change f (rhoSquared3 (rotate θ x),x 2) = f (rhoSquared3 x,x 2)
    rw [hr]

theorem exists_matching_toroidal_test {n : ℕ} {G : Set (E 3)} (geo : Geometry G) (D : Fin n → Set (E 3))
    (hc : ∀ j, D j ∈ vacuumComponents G) (hb : ∀ j, Bornology.IsBounded (D j))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (ha : ∀ j x, x ∈ D j → rhoSquared3 x ≠ 0)
    (k : Fin n → ℝ) : ∃ φ : Test ℝ, ToroidalTraces G D k φ ∧
      ∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x := by
  obtain ⟨φ,hφ,hd,_⟩ := exists_invariant_matching_toroidal_test geo D hc hb hdis ha k
  exact ⟨φ,hφ,hd⟩

/-- Independent cavity circulation values can be used in the signed Faraday
balance for every weak solution and for all nonnegative endpoint times. -/
theorem solution_prescribed_cavity_balance {n : ℕ} {G : Set (E 3)} (geo : Geometry G) (D : Fin n → Set (E 3))
    (hc : ∀ j, D j ∈ vacuumComponents G) (hb : ∀ j, Bornology.IsBounded (D j))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (ha : ∀ j x, x ∈ D j → rhoSquared3 x ≠ 0)
    (k : Fin n → ℝ) : ∃ φ : Test ℝ, ToroidalTraces G D k φ ∧
      ∀ {c : Coefficients} {B J : ℝ → Field}, Solution G c B J → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        let flux := fun τ => ∫ x in G, toroidalBulk c τ x (B τ x) (J τ x) φ
        IntegrableOn flux (Ioc s t) ∧ toroidalStorage G D k (B t) φ-toroidalStorage G D k (B s) φ =
          ∫ τ in Ioc s t, flux τ := by
  obtain ⟨φ,hφ,hrot⟩ := exists_matching_toroidal_test geo D hc hb hdis ha k
  exact ⟨φ,hφ,fun sol _ _ hs hst => solution_toroidal_balance geo hφ hrot sol hs hst⟩
end Cowling.Weak
