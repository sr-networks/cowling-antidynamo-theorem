module
public import Cowling.WeakRotationTraces

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Classical
open scoped Topology

namespace Cowling.Weak

/-- A meridional field gives the full shear pairing because an axisymmetric
circulation test has zero derivative in the azimuthal direction. -/
theorem meridional_shear_pair (φ : Test ℝ) (x b : E 3)
    (hr : x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) :
    inner ℝ (b-azimuthalPart x b) (gradient (circulationTest φ) x) =
      horizontalMoment x b*(2*φ x+horizontalEuler φ x)+rhoSquared3 x*b 2*partialTest 2 φ x := by
  rw [inner_sub_left,toroidal_shear_eq_gradient φ x b hr,azimuthalPart,real_inner_smul_left,circulationTest_gradient φ x hr]
  have hz (u v : ℝ) : inner ℝ (unitCavityField x) (!₂[x 0*u,x 1*u,v] : E 3) = 0 := by
    rw [inner_eq_dot,dot,Fin.sum_univ_three]
    simp [unitCavityField,div_eq_mul_inv]; ring
  rw [hz,mul_zero,sub_zero]

theorem circulationTest_vacuum_sum {G : Set (E 3)} {n : ℕ} {D : Fin n → Set (E 3)} {k : Fin n → ℝ}
    {φ : Test ℝ} (tr : ToroidalTraces G D k φ) {χ : Fin n → Test ℝ}
    (hχ : ∀ j S, S ∈ vacuumComponents G → ∀ x ∈ S, χ j x = if S = D j then 1 else 0) :
    EqOn (circulationTest φ) (∑ j, k j • χ j : Test ℝ) (closure G)ᶜ := by
  intro x hx
  let S := connectedComponentIn (closure G)ᶜ x
  have hs : S ∈ vacuumComponents G := ⟨x,hx,rfl⟩
  have hxs : x ∈ S := mem_connectedComponentIn hx
  have he : (∑ j, k j • χ j : Test ℝ) x = ∑ j, k j*χ j x := by
    simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [he,circulationTest_apply]
  by_cases h : ∃ i, S = D i
  · obtain ⟨i,hi⟩ := h
    rw [tr.matching i x (hi ▸ hxs),Finset.sum_eq_single i]
    · simp [hχ i S hs x hxs,hi]
    · intro j _ hji
      have hne : S ≠ D j := fun hj => Set.disjoint_left.mp (tr.disjoint hji) (hj ▸ hxs) (hi ▸ hxs)
      simp [hχ j S hs x hxs,hne]
    · simp
  · have hn : ∀ j, S ≠ D j := fun j hj => h ⟨j,hj⟩
    rw [tr.other S hs hn x hxs,mul_zero]
    exact (Finset.sum_eq_zero (fun j _ => by simp [hχ j S hs x hxs,hn j])).symm

/-- On each good time slice the original scalar Faraday shear splits into
the conductor source and the signed rotational flux of each selected cavity. -/
theorem solution_signed_rotation {G : Set (E 3)} (geo : Geometry G) {n : ℕ}
    (D : Fin n → Set (E 3)) (hcav : ∀ i, D i ∈ vacuumComponents G) (htor : ∀ i, isToroidalCavity (D i)) :
    ∃ (χ : Fin n → Test ℝ) (C : ℝ), (∀ j S, S ∈ vacuumComponents G → ∀ x ∈ S, χ j x = if S = D j then 1 else 0) ∧
      0 ≤ C ∧ ∀ {η₀ η₁ L}, 0 < η₀ → η₀ ≤ η₁ → 0 ≤ L →
      ∀ {c : Coefficients}, Admissible G c η₀ η₁ L → ∀ {B J}, Solution G c B J → Axisymmetric (B 0) →
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ g, RotationSlice G (fun x => c.omega (t,x)) g L ∧
        let Ω := fun x => c.omega (t,x)
        let m := meridionalProjection (B t)
        ((∫ x in G, |rotationSource m g x|)+∑ i, |rotationNode G Ω g m (χ i)| ≤ C*L*‖m‖) ∧
        ∀ (k : Fin n → ℝ) (φ : Test ℝ), ToroidalTraces G D k φ →
          (∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) →
          -(∫ x in G, Ω x*(horizontalMoment x (B t x)*(2*φ x+horizontalEuler φ x)+rhoSquared3 x*(B t x) 2*partialTest 2 φ x)) =
            (∫ x in G, circulationTest φ x*rotationSource m g x)+∑ i, k i*rotationNode G Ω g m (χ i) := by
  obtain ⟨χ,hχ⟩ := exists_rotation_selectors geo D hcav htor
  obtain ⟨C,hC,hbound⟩ := rotation_forcing_bound geo χ
  refine ⟨χ,C,hχ,hC,?_⟩
  intro η₀ η₁ L hη hupper hL c hc B J sol h₀
  filter_upwards [admissible_rotation_slices hc,sol.graph,ae_restrict_mem measurableSet_Ici] with t ⟨g,sl⟩ hg htime
  let m := meridionalProjection (B t)
  have hm := (axisymmetric_component_graphs hg (solution_preserves_initial_symmetry geo hη hupper hL hc sol h₀ htime)).2.solenoidal
  refine ⟨g,sl,(hbound L hL _ g sl.value_measurable sl.grad_measurable sl.value_bound sl.grad_bound m).2,?_⟩
  intro k φ tr hr
  have he := smooth_rotation_shear_split geo sl hL hm χ k (circulationTest φ) (circulationTest_vacuum_sum tr hχ)
  refine Eq.trans ?_ he
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := G) (meridionalProjection_ae (B t))] with x hx
  rw [hx,meridional_shear_pair φ x (B t x) (hr x)]

/-- Suppressing angular velocity leaves exactly meridional transport and diffusion
in the smooth toroidal Faraday integrand. -/
def withoutAngularVelocity (c : Coefficients) : Coefficients := {c with omega := fun _ => 0}

theorem choose_at_good_times {α β : Type*} [Nonempty β] {l : Filter α} {P : α → β → Prop}
    (h : ∀ᶠ t in l, ∃ b, P t b) : ∃ f : α → β, ∀ᶠ t in l, P t (f t) := by
  refine ⟨fun t => if ht : ∃ b, P t b then ht.choose else Classical.arbitrary β,?_⟩
  filter_upwards [h] with t ht
  simpa only [dite_eq_left ht] using ht.choose_spec

/-- The signed bulk and cavity rotation sources enter the original weak equation
on every time interval. The whole right-hand side is an integrable time function. -/
theorem solution_signed_faraday {G : Set (E 3)} (geo : Geometry G) {n : ℕ} (D : Fin n → Set (E 3))
    (hcav : ∀ i, D i ∈ vacuumComponents G) (htor : ∀ i, isToroidalCavity (D i)) :
    ∃ (χ : Fin n → Test ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ {η₀ η₁ L}, 0 < η₀ → η₀ ≤ η₁ → 0 ≤ L → ∀ {c : Coefficients}, Admissible G c η₀ η₁ L →
      ∀ {B J}, Solution G c B J → Axisymmetric (B 0) → ∃ g : ℝ → E 3 → E 3,
        (∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), RotationSlice G (fun x => c.omega (t,x)) (g t) L ∧
          let m := meridionalProjection (B t)
          (∫ x in G, |rotationSource m (g t) x|)+∑ i, |rotationNode G (fun x => c.omega (t,x)) (g t) m (χ i)| ≤ C*L*‖m‖) ∧
        ∀ {k : Fin n → ℝ} {φ : Test ℝ}, ToroidalTraces G D k φ →
          (∀ x : E 3, x 0*partialTest 1 φ x = x 1*partialTest 0 φ x) →
          ∀ s t, 0 ≤ s → s ≤ t →
            let power := fun r =>
              let m := meridionalProjection (B r)
              (∫ x in G, toroidalBulk (withoutAngularVelocity c) r x (B r x) (J r x) φ)+
              (∫ x in G, circulationTest φ x*rotationSource m (g r) x)+
              ∑ i, k i*rotationNode G (fun x => c.omega (r,x)) (g r) m (χ i)
            IntegrableOn power (Ioc s t) ∧ toroidalStorage G D k (B t) φ-toroidalStorage G D k (B s) φ =
              ∫ r in Ioc s t, power r := by
  obtain ⟨χ,C,_,hC,hsigned⟩ := solution_signed_rotation geo D hcav htor
  refine ⟨χ,C,hC,?_⟩
  intro η₀ η₁ L hη hupper hL c hc B J sol h₀
  obtain ⟨g,hg⟩ := choose_at_good_times (hsigned hη hupper hL hc sol h₀)
  refine ⟨g,hg.mono (fun r h => ⟨h.1,h.2.1⟩),?_⟩
  intro k φ tr hr s t hs hst
  obtain ⟨hi,he⟩ := solution_toroidal_balance geo tr hr sol hs hst
  have hh := conductorEmf_ae geo hη hL hc B J
  have hsub : Ioc s t ⊆ Ici 0 := fun x hx => hs.trans hx.1.le
  have hx := ae_mono (Measure.restrict_mono hsub (le_refl volume)) (hg.and hh)
  suffices heq : (fun r => ∫ x in G, toroidalBulk c r x (B r x) (J r x) φ) =ᵐ[volume.restrict (Ioc s t)] _ by
    exact ⟨hi.congr heq,he.trans (integral_congr_ae heq)⟩
  filter_upwards [hx] with r ⟨hsl,hE⟩
  let Ω := fun x => c.omega (r,x)
  let S := fun x => Ω x*(horizontalMoment x (B r x)*(2*φ x+horizontalEuler φ x)+rhoSquared3 x*(B r x) 2*partialTest 2 φ x)
  let f := fun x => toroidalBulk c r x (B r x) (J r x) φ
  have hf : IntegrableOn f G := by
    apply (L2.integrable_inner (𝕜 := ℝ) (conductorEmf G c B J r) (azimuthalCurlField φ)).integrableOn.congr
    filter_upwards [ae_restrict_of_ae (s := G) hE,ae_restrict_of_ae (s := G) (testField_eq_ae (curlTest (azimuthalTest φ))),
      ae_restrict_mem geo.isOpen.measurableSet] with x hx hy hG
    change azimuthalCurlField φ x = _ at hy
    rw [hx,hy,conductorEmfFun,indicator_of_mem hG,curlTest_apply]; apply toroidalBulk_eq
  obtain ⟨Q,_,hQ⟩ := rotation_cutoff_bound (circulationTest φ)
  obtain ⟨_,_,hV⟩ := conductor_norm_integral_bound geo
  have hsme : (fun x => Ω x*inner ℝ (B r x) (gradient (circulationTest φ) x)) = S := by
    funext x; rw [toroidal_shear_eq_gradient φ x (B r x) (hr x)]
  have hS : IntegrableOn S G := by
    rw [←hsme]
    apply Integrable.bdd_mul (c := L) _ hsl.1.value_measurable hsl.1.value_bound
    apply ((hV (B r)).1.const_mul Q).mono' (((Lp.memLp (B r)).restrict G).aestronglyMeasurable.inner
      (gradTest (circulationTest φ)).contDiff.continuous.aestronglyMeasurable)
    filter_upwards with x
    apply (abs_real_inner_le_norm _ _).trans
    rw [mul_comm Q]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hQ x)
  have hp : (fun x => toroidalBulk (withoutAngularVelocity c) r x (B r x) (J r x) φ) = fun x => f x+S x := by
    funext x; simp [withoutAngularVelocity,toroidalBulk,f,S,Ω]; ring
  dsimp only
  rw [hp,integral_add hf hS]
  have h := hsl.2.2 k φ tr hr
  change -(∫ x in G, S x) = _ at h
  dsimp only [f]; linarith only [h]

/-- A bounded amplitude controls the signed sum by the total absolute bulk and
node forcing. The conductor pairing is integrable for measurable amplitudes. -/
theorem rotation_multiplier_bound {G : Set (E 3)} {ι : Type*} [Fintype ι] {f ψ : E 3 → ℝ}
    {M : ℝ} (hf : IntegrableOn f G) (hm : AEStronglyMeasurable ψ (volume.restrict G))
    (hb : ∀ᵐ x ∂volume.restrict G, |ψ x| ≤ M) (a q : ι → ℝ) (ha : ∀ i, |a i| ≤ M) :
    IntegrableOn (fun x => ψ x*f x) G ∧
      |(∫ x in G, ψ x*f x)+∑ i, a i*q i| ≤ M*((∫ x in G, |f x|)+∑ i, |q i|) := by
  refine ⟨hf.bdd_mul hm hb,?_⟩
  have hbulk : |∫ x in G, ψ x*f x| ≤ M*(∫ x in G, |f x|) := by
    rw [←integral_const_mul]
    apply abs_integral_le_integral_abs.trans (integral_mono_ae (hf.bdd_mul hm hb).abs (hf.abs.const_mul M) ?_)
    filter_upwards [hb] with x hx
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hsum : |∑ i, a i*q i| ≤ M*∑ i, |q i| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)))
  exact (abs_add_le ..).trans ((add_le_add hbulk hsum).trans_eq (mul_add ..).symm)

/-- For the actual regularized sign test, the split rotational sources have a
bound independent of the regularization scale, time, and the solution. -/
theorem solution_nonlinear_rotation_bound {G : Set (E 3)} (geo : Geometry G) {n : ℕ}
    (D : Fin n → Set (E 3)) (hcav : ∀ i, D i ∈ vacuumComponents G) (ht : ∀ i, isToroidalCavity (D i)) :
    ∃ (χ : Fin n → Test ℝ) (C : ℝ), (∀ i S, S ∈ vacuumComponents G → ∀ x ∈ S, χ i x = if S = D i then 1 else 0) ∧
      0 ≤ C ∧ ∀ {η₀ η₁ L : ℝ}, 0 ≤ L → ∀ {c}, Admissible G c η₀ η₁ L → ∀ B : ℝ → Field,
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ g, RotationSlice G (fun x => c.omega (t,x)) g L ∧
        ∀ (W : ToroidalTestWeight G) (R : Fin n → ℝ), (∀ i, ∀ᵐ x ∂volume.restrict (D i), W.value x = R i) →
        ∀ {ε : ℝ}, 0 < ε →
          let m := meridionalProjection (B t)
          |(∫ x in G, (W.value x*massSlope ε (toroidalAmplitude x (B t x)))*rotationSource m g x)+
            ∑ i, (R i*massSlope ε (normalizedCavityMoment (D i) (B t)))*rotationNode G (fun x => c.omega (t,x)) g m (χ i)| ≤
              W.bound*(C*L*‖m‖) := by
  obtain ⟨χ,hχ⟩ := exists_rotation_selectors geo D hcav ht
  obtain ⟨C,hC,hbound⟩ := rotation_forcing_bound geo χ
  refine ⟨χ,C,hχ,hC,?_⟩; intro η₀ η₁ L hL c hc B
  filter_upwards [admissible_rotation_slices hc] with t ⟨g,sl⟩
  refine ⟨g,sl,?_⟩; intro W R hR ε he
  let m := meridionalProjection (B t)
  obtain ⟨hf,hf'⟩ := hbound L hL _ g sl.value_measurable sl.grad_measurable sl.value_bound sl.grad_bound m
  have hW : 0 ≤ W.bound := (abs_nonneg _).trans (W.value_bound 0)
  have hs (v a : ℝ) (hv : |v| ≤ W.bound) : |v*massSlope ε a| ≤ W.bound := by
    rw [abs_mul]
    exact (mul_le_mul hv (massSlope_bounds he a).1 (abs_nonneg _) hW).trans_eq (mul_one _)
  have hnode (i) : |R i| ≤ W.bound := by
    have hD := hcav i
    obtain ⟨y,hy,hcomp⟩ := hD
    have hn : (D i).Nonempty := ⟨y,hcomp.symm ▸ mem_connectedComponentIn hy⟩
    have : NeZero (volume.restrict (D i)) := ⟨fun h => ((vacuumComponent_open_disjoint (hcav i)).1.measure_pos volume hn).ne' (Measure.restrict_eq_zero.mp h)⟩
    obtain ⟨x,hx⟩ := (hR i).exists; exact hx ▸ W.value_bound x
  let ψ := fun x => W.value x*massSlope ε (toroidalAmplitude x (B t x))
  have hm : Measurable ψ := W.value_measurable.mul ((continuous_iff_continuousAt.mpr (fun a =>
    (massDensity_hasDerivAt he a).2.continuousAt)).measurable.comp (toroidalAmplitude_measurable (B t)))
  exact (rotation_multiplier_bound hf hm.aestronglyMeasurable (ae_of_all _ (fun x => hs _ _ (W.value_bound x)))
    (fun i => R i*massSlope ε (normalizedCavityMoment (D i) (B t))) _ (fun i => hs _ _ (hnode i))).2.trans (mul_le_mul_of_nonneg_left hf' hW)

end Cowling.Weak
