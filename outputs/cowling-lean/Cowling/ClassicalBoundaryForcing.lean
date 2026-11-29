module

public import Cowling.ClassicalVacuumPowerMass
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A surface pairing estimate for smooth ambient scalar tests extends to
continuous tests by uniform approximation on the compact wall. -/
theorem ConductorWallArea.pair_bound_continuous {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (hb : Bornology.IsBounded G) {g : E 5 → ℝ} (hg : Continuous g) {q k : ℝ} (hq : 0 < q)
    (h : ∀ f : E 5 → ℝ, ContDiff ℝ ∞ f →
      |∫ x, f x*g x ∂(A.measure : Measure (E 5))| ≤ k*(∫ x, |f x|^q ∂(A.measure : Measure (E 5)))^(1/q)) :
    ∀ f : E 5 → ℝ, Continuous f →
      |∫ x, f x*g x ∂(A.measure : Measure (E 5))| ≤ k*(∫ x, |f x|^q ∂(A.measure : Measure (E 5)))^(1/q) := by
  intro f hf
  let ν : Measure (E 5) := A.measure
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε' (n : ℕ) : ε n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  choose b hsm hdist _ using fun n => hf.exists_contDiff_approx ⊤ (ε := fun _ => ε n) continuous_const (fun _ => hε n)
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (x : E 5) : Tendsto (fun n => b n x) atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n x).le) he₀)
  have habs (n : ℕ) (x : E 5) : |b n x| ≤ |f x|+1 := by
    have he : |b n x-f x| ≤ 1 := (hdist n x).le.trans (hε' n)
    calc
      _ = |b n x-f x+f x| := by rw [sub_add_cancel]
      _ ≤ |b n x-f x|+|f x| := abs_add_le ..
      _ ≤ _ := by linarith only [he]
  have hpow : Continuous (fun z : ℝ => |z|^q) := (Real.continuous_rpow_const hq.le).comp continuous_abs
  have hpair : Tendsto (fun n => ∫ x, b n x*g x ∂ν) atTop (𝓝 (∫ x, f x*g x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (|f x|+1)*|g x|)
      (fun n => ((hsm n).continuous.mul hg).aestronglyMeasurable) (A.integrable_continuous hb ((hf.abs.add continuous_const).mul hg.abs))
    · intro n
      exact ae_of_all _ (fun x => by change ‖b n x*g x‖ ≤ _; rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right (habs n x) (abs_nonneg _))
    · exact ae_of_all _ (fun x => (hlim x).mul_const (g x))
  have hpower : Tendsto (fun n => ∫ x, |b n x|^q ∂ν) atTop (𝓝 (∫ x, |f x|^q ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (|f x|+1)^q)
      (fun n => (hpow.comp (hsm n).continuous).aestronglyMeasurable)
      (A.integrable_continuous hb ((Real.continuous_rpow_const hq.le).comp (hf.abs.add continuous_const)))
    · intro n
      exact ae_of_all _ (fun x => by change ‖|b n x|^q‖ ≤ _; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact Real.rpow_le_rpow (abs_nonneg _) (habs n x) hq.le)
    · exact ae_of_all _ (fun x => (hpow.tendsto _).comp (hlim x))
  have hc := ((Real.continuous_rpow_const (one_div_nonneg.mpr hq.le)).tendsto _).comp hpower
  exact le_of_tendsto_of_tendsto' hpair.abs (hc.const_mul k) (fun n => h _ (hsm n))

/-- For a continuous boundary flux the conjugate-power surface pairing
controls its full power norm. The smooth test class suffices, including
where the flux changes sign or vanishes. -/
theorem ConductorWallArea.flux_norm_of_smooth_pair_bound {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (hb : Bornology.IsBounded G) {g : E 5 → ℝ} (hg : Continuous g) {p q k : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) (hk : 0 ≤ k)
    (h : ∀ f : E 5 → ℝ, ContDiff ℝ ∞ f →
      |∫ x, f x*g x ∂(A.measure : Measure (E 5))| ≤ k*(∫ x, |f x|^q ∂(A.measure : Measure (E 5)))^(1/q)) :
    (∫ x, |g x|^p ∂(A.measure : Measure (E 5)))^(1/p) ≤ k := by
  let ν : Measure (E 5) := A.measure
  let f (x : E 5) := g x * |g x|^(p-2)
  have hf : Continuous f := hg.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp hg.abs)
  have he (x : E 5) : f x*g x = |g x|^p ∧ |f x|^q = |g x|^p := by
    by_cases hz : g x = 0
    · simp [f,hz,Real.zero_rpow hpq.pos.ne',Real.zero_rpow hpq.symm.pos.ne']
    let t := |g x|
    have ht : 0 < t := abs_pos.mpr hz
    have H₁ : t^(p-2)*t^2 = t^p := by
      rw [←Real.rpow_two t,←Real.rpow_add ht]; congr 1; ring
    have H₂ : t*t^(p-2) = t^(p-1) := by
      calc
        _ = t^(1:ℝ)*t^(p-2) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add ht]; congr 1; ring
    constructor
    · calc
        _ = t^(p-2)*(g x)^2 := by dsimp only [t,f]; ring
        _ = t^(p-2)*t^2 := by rw [show t^2 = (g x)^2 from sq_abs _]
        _ = _ := H₁
    · change |g x * t^(p-2)|^q = t^p
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.le _),show |g x| = t from rfl,H₂,←Real.rpow_mul ht.le,hpq.sub_one_mul_conj]
  let X := ∫ x, |g x|^p ∂ν
  have hX : 0 ≤ X := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hx := A.pair_bound_continuous hb hg hpq.symm.pos h f hf
  simp_rw [(fun x => (he x).1),(fun x => (he x).2)] at hx
  change |X| ≤ k*X^(1/q) at hx
  rw [abs_of_nonneg hX] at hx
  change X^(1/p) ≤ k
  by_cases hz : X = 0
  · rwa [hz,Real.zero_rpow hpq.one_div_ne_zero]
  have hX' := lt_of_le_of_ne hX (Ne.symm hz)
  apply le_of_mul_le_mul_right (a := X^(1/q)) _ (Real.rpow_pos_of_pos hX' _)
  rw [←Real.rpow_add hX',show 1/p+1/q = 1 from by simpa only [one_div] using hpq.inv_add_inv_eq_one,Real.rpow_one]
  exact hx

/-- If smooth wall data admit classical Dirichlet solutions regular up to
the wall, the normal forcing of any compact scalar has an actual power-norm
bound by its vacuum Laplacian. One geometric constant works for every
real exponent at least two. -/
theorem ConductorWallArea.poisson_normal_flux_bound {G K : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hn : G.Nonempty) (hK : IsCompact K)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile G b)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {F : E 5 → ℝ} (L : ClassicalDirichletProfile G F),
      ContDiff ℝ 2 F → HasCompactSupport F → (∀ x ∈ (closure G)ᶜ, x ∉ K → laplacian F x = 0) →
      (∫ x, |fderiv ℝ F x (A.normal x)-L.normalDerivative A ho hb x|^p ∂(A.measure : Measure (E 5)))^(1/p) ≤
        C*(∫ x in K ∩ (closure G)ᶜ, |laplacian F x|^p)^(1/p) := by
  obtain ⟨C,hC,h⟩ := A.poisson_source_pair_bound ho hb hn hK
  refine ⟨C,hC,?_⟩
  intro p hp F L hF hk hs
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith only [hp])
  let g (x : E 5) := fderiv ℝ F x (A.normal x)-L.normalDerivative A ho hb x
  have hg : Continuous g := ((hF.continuous_fderiv (by decide)).clm_apply A.normal_continuous).sub (L.normalDerivative_spec A ho hb).1
  apply A.flux_norm_of_smooth_pair_bound hb hg hp hpq (mul_nonneg (zero_le_one.trans hC)
    (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _))
  intro b hsm
  obtain ⟨H⟩ := hext b hsm
  have hpair := h hpq H L hF hk hs (fun x _ => ⟨b,hsm.contDiffAt.of_le (by simp),EventuallyEq.rfl⟩)
  convert hpair using 1
  ring

end Cowling
