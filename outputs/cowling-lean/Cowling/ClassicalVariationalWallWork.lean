module

public import Cowling.ClassicalVacuumConvexFlux
public import Cowling.ClassicalMoserDiffusion
public import Cowling.ClassicalUniformExtension

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The diffusivity has a compact lift whose variational flux is uniformly
bounded against the surface integral of the absolute test. The constant
uses only the fixed conductor geometry and the spatial coefficient bound. -/
theorem PhysicalData.diffusivity_core_flux (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η₀ η₁ k t : ℝ}, UniformSpatialBounds d η₀ η₁ k → 0 ≤ t →
      ∃ e : VacuumEnergyTest ⊤, ContDiff ℝ 2 (e : E 5 → ℝ) ∧ EqOn e (d.eta t) (closure d.conductor5) ∧
      ∀ {X : VacuumCoreExhaustion d.conductor5} {u J}, X.Extension e u J → ∀ b : VacuumEnergyTest ⊤,
        |vacuumCoreFlux d.conductor5 J e b| ≤ B*k*(∫ x, |b x| ∂(A.measure : Measure (E 5))) := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have hn : d.conductor5.Nonempty := ⟨liftPhysical x,(d.mem_lift_conductor geo x).mpr hx⟩
  obtain ⟨T,K,C,hK,hC,extend⟩ := smooth_conductor_uniform_c2_extension ho geo.liftedBoundary hb
  obtain ⟨D,hD,flux⟩ := A.core_flux_integral_bound ho hb hn hK
  refine ⟨(1+D)*5*C,mul_pos (mul_pos (by linarith) (by norm_num)) (zero_lt_one.trans_le hC),?_⟩
  intro η₀ η₁ k t hc ht
  obtain ⟨agree,supp,reg⟩ := extend hc.bound_nonneg (hc.eta_c2 t ht)
  let e : VacuumEnergyTest ⊤ := ⟨T (d.eta t),reg.1.of_le (by decide),hK.of_isClosed_subset (isClosed_tsupport _) supp,subset_univ _⟩
  have k₀ : 0 ≤ C*k := mul_nonneg (zero_le_one.trans hC) hc.bound_nonneg
  refine ⟨e,reg.1,agree,?_⟩
  intro X u J ext b
  have normal (y : E 5) (hy : y ∈ frontier d.conductor5) : |fderiv ℝ (e : E 5 → ℝ) y (A.normal y)| ≤ 5*(C*k) := by
    let p : ↥(frontier d.conductor5) := ⟨y,hy⟩
    have g : ‖gradient e y‖ ≤ 5*(C*k) := lifted_norm_of_coordinate_bound k₀ ((reg.2 y (mem_univ _)).2.1)
    have n : ‖A.normal y‖ = 1 := (congrArg norm (A.normal_eq p)).trans (smooth_wall_normal_ray geo.liftedBoundary p).1
    rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply]
    exact (abs_real_inner_le_norm ..).trans (by rwa [n,mul_one])
  have lap (y : E 5) (_ : y ∈ K ∩ (closure d.conductor5)ᶜ) : |laplacian e y| ≤ 5*(C*k) := by
    calc _ ≤ ∑ i, |spatialPartial i (spatialPartial i (e : E 5 → ℝ)) y| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : Fin 5, C*k := Finset.sum_le_sum (fun i _ => (reg.2 y (mem_univ _)).2.2 i i)
         _ = _ := by simp
  have est := flux ext reg.1 (fun y _ hy => cartesian_laplacian_zero_off (fun h => hy (supp h)))
    (show 0 ≤ 5*(C*k) by positivity) normal lap b
  exact est.trans_eq (by ring)

/-- The variational normal density of the weighted current satisfies the
regularized Moser wall estimate. The proof applies the signed level
inequality and tests the diffusivity with the convex remainder. -/
theorem ConductorWallArea.variational_moser_work {G : Set (E 5)} {hw : SmoothBoundary G} (A : ConductorWallArea G hw)
    {X : VacuumCoreExhaustion G} {f v L e u J N W} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (h : X.Extension f v L) (k : X.Extension e u J) (n : A.RepresentsFlux f L N) (w : A.RepresentsFlux e J W)
    (ni : Integrable N (A.measure : Measure (E 5))) (wi : Integrable W (A.measure : Measure (E 5)))
    (z : VacuumEnergyTest ⊤) (ep : ∀ᵐ x ∂(A.measure : Measure (E 5)), 0 < e x)
    (data : ∀ᵐ x ∂(A.measure : Measure (E 5)), f x = e x*z x)
    {B : ℝ} (hB : 0 ≤ B) (flux : ∀ b : VacuumEnergyTest ⊤, |vacuumCoreFlux G J e b| ≤ B*∫ x, |b x| ∂(A.measure : Measure (E 5)))
    {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p) :
    (∫ x, deriv (moserPower ε p) (z x)*N x ∂(A.measure : Measure (E 5))) ≤
      B*(p+1)*(∫ x, moserPower ε p (z x) ∂(A.measure : Measure (E 5))) := by
  let Φ := moserPower ε p
  let F := deriv Φ
  let H := deriv F
  let P (s : ℝ) := s*F s-Φ s+Φ 0
  let ν : Measure (E 5) := A.measure
  have reg : ContDiff ℝ ∞ Φ := moser_power_smooth hε p
  have fc : ContDiff ℝ 1 F := (contDiff_infty_iff_deriv.mp reg).2.of_le (by simp)
  have pc : ContDiff ℝ 1 P := ((contDiff_id.mul fc).sub (reg.of_le (by simp))).add contDiff_const
  have p₀ : P 0 = 0 := by simp [P]
  have f₀ : F 0 = 0 := by simp [F,Φ,moser_power_deriv_eq hε]
  have pd (s : ℝ) : HasDerivAt P (s*H s) s := by
    have d := ((((hasDerivAt_id' s).mul ((fc.differentiable (by decide) s).hasDerivAt)).sub
      ((reg.differentiable (by simp) s).hasDerivAt)).add_const (Φ 0))
    convert d using 1; dsimp [P,F,H]; ring
  have pos (s) : 0 ≤ H s := (mul_nonneg (by norm_num) (sq_nonneg _)).trans (moser_power_diffusion_lower hε hp s)
  have est := A.core_convex_work ho hb h k n w ni wi z.continuous ep data (fc.continuous_deriv (by decide)) pos
    (fun s => (fc.differentiable (by decide) s).hasDerivAt) pd f₀ p₀
  let b := vacuumCompose z P pc p₀
  have wall : (∫ x, P (z x)*W x ∂ν) = vacuumCoreFlux G J e b := (w b).symm
  have Φpos (s : ℝ) : 0 ≤ Φ s := Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _
  have cost (s : ℝ) : |P s| ≤ (p+1)*Φ s := by
    have η := moser_power_slope hε hp s
    have mono : Φ 0 ≤ Φ s := by
      change (0^2+ε^2)^(p/2) ≤ (s^2+ε^2)^(p/2)
      simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
    change |s*F s-Φ s+Φ 0| ≤ _
    rw [show s*F s-Φ s+Φ 0 = s*F s-(Φ s-Φ 0) from by ring]
    have bnd := (abs_sub _ _).trans (add_le_add η (show |Φ s-Φ 0| ≤ Φ s from
      (abs_of_nonneg (sub_nonneg.mpr mono)).trans_le (sub_le_self _ (Φpos 0))))
    exact bnd.trans_eq (by ring)
  rw [wall] at est
  apply (est.trans (le_abs_self _)).trans ((flux b).trans _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [←integral_const_mul]
  exact integral_mono (A.integrable_continuous hb (pc.continuous.comp z.continuous).abs)
    (A.integrable_continuous hb (continuous_const.mul (reg.continuous.comp z.continuous))) (fun x => cost (z x))

end Cowling
