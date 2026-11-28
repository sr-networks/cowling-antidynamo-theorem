module

public import Cowling.WeakAngularExtension
public import Cowling.WeakTransportDecay
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- A stationary diffusivity is specified on the meridian. Its physical gradient
satisfies the original distributional bound inside the conductor. -/
structure DiffusionProfile (G : Set (E 3)) (a M L : ℝ) where
  value : ℝ × ℝ → ℝ
  measurable : Measurable value
  bounds : ∀ y, value y ∈ Icc a M
  gradient : ∃ g : E 3 → E 3, AEStronglyMeasurable g (volume.restrict G) ∧
    (∀ᵐ x ∂volume.restrict G, ‖g x‖ ≤ L) ∧
    ∀ φ : Test ℝ, tsupport (φ : E 3 → ℝ) ⊆ G → ∀ i : Fin 3,
      (∫ x in G, value (squareCoordinates x)*spatialPartial i φ x) = -(∫ x in G, g x i*φ x)

def DiffusionProfile.physical {G : Set (E 3)} {a M L : ℝ} (p : DiffusionProfile G a M L)
    (x : E 3) : ℝ := p.value (squareCoordinates x)

theorem DiffusionProfile.measurable_physical {G : Set (E 3)} {a M L : ℝ} (p : DiffusionProfile G a M L) :
    Measurable p.physical := p.measurable.comp squareCoordinates_continuous.measurable

theorem DiffusionProfile.rotation {G : Set (E 3)} {a M L : ℝ} (p : DiffusionProfile G a M L)
    (θ : ℝ) (x : E 3) : p.physical (rotate θ x) = p.physical x := by
  have hr : rhoSquared3 (rotate θ x) = rhoSquared3 x := by
    simpa [rhoSquared3,horizontalMoment,pow_two] using (rotate_moments θ x x).1
  change p.value (rhoSquared3 (rotate θ x),x 2) = p.value (rhoSquared3 x,x 2)
  rw [hr]

/-- Each stationary profile has a positive scale which exactly cancels its
spatial factor in the poloidal comparison. -/
theorem DiffusionProfile.normalized_scale {G : Set (E 3)} {a M L : ℝ} (p : DiffusionProfile G a M L)
    (ha : 0 < a) : ∃ w : PoloidalDiffusionScale, ∀ x, p.physical x*(w.value (squareCoordinates x))^2 = a := by
  have hp y := ha.trans_le (p.bounds y).1
  let w : PoloidalDiffusionScale := {
    value := fun y => Real.sqrt (a/p.value y)
    measurable := Real.continuous_sqrt.measurable.comp (measurable_const.div p.measurable)
    bounds := fun y => ⟨Real.sqrt_pos.mpr (div_pos ha (hp y)),Real.sqrt_le_one.mpr
      ((div_le_one (hp y)).mpr (p.bounds y).1)⟩ }
  refine ⟨w,fun x => ?_⟩
  change p.value _*(Real.sqrt (a/p.value _))^2 = a
  rw [Real.sq_sqrt (div_pos ha (hp _)).le,mul_comm,div_mul_cancel₀ _ (hp _).ne']

/-- Almost every time slice of an admissible diffusivity has a measurable
meridian representative with the original ellipticity and gradient bounds. -/
theorem admissible_diffusion_profiles {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ p : DiffusionProfile G a M L,
      p.physical =ᵐ[volume.restrict G] fun x => c.eta (t,x) := by
  obtain ⟨C,hC⟩ := geometry_bounded_lipschitz_extension geo
  filter_upwards [hc.1.1.prodMk_left,hc.1.2,hc.2.2.2.2.1,hc.2.2.2.2.2.2] with t hm hrot hd hb
  obtain ⟨g,hg,hgb,hparts⟩ := hd
  have hs : RotationSlice G (fun x => c.eta (t,x)) g (max M L) :=
    ⟨hm,hg,hb.mono (fun _ h => (abs_of_pos (ha.trans_le h.1)).symm ▸ h.2.1.trans (le_max_left ..)),
      hgb.mono (fun _ h => h.trans (le_max_right ..)),hparts⟩
  obtain ⟨f,hf,_,he⟩ := hC (hL.trans (le_max_right ..)) hs
  let q := fun y => max a (min M (f (meridianSection y)))
  have hmsec : Continuous meridianSection := by unfold meridianSection; fun_prop
  have hq : Measurable q := measurable_const.max (measurable_const.min (hf.continuous.comp hmsec).measurable)
  have heq : (fun x => q (squareCoordinates x)) =ᵐ[volume.restrict G] fun x => c.eta (t,x) := by
    filter_upwards [meridian_fold_represents geo hf.continuous he hrot,hb] with x hx h
    dsimp only [q]
    rw [hx,min_eq_right h.2.1,max_eq_right h.1]
  refine ⟨⟨q,hq,fun y => ⟨le_max_left ..,max_le hM (min_le_left ..)⟩,g,hg,hgb,?_⟩,heq⟩
  intro φ hφ i
  exact (integral_congr_ae (heq.mono (fun _ h => congrArg (· * _) h))).trans (hparts φ hφ i)

end Cowling.Weak
