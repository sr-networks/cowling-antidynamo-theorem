module

public import Cowling.ClassicalExterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling

/-- A horizontal direction orthogonal to the lifted radius has zero directional
 derivative for any differentiable axisymmetric scalar, including at zero radius. -/
theorem lifted_tangent_derivative {u : E 5 → ℝ} (hs : Axisymmetric5 u) {z v : E 5}
    (hd : DifferentiableAt ℝ u z) (hor : ∑ k : Fin 4, z k.castSucc*v k.castSucc = 0) (h4 : v 4 = 0) :
    fderiv ℝ u z v = 0 := by
  have heq (s : ℝ) : u (z+s•v) = u (z-s•v) := by
    apply hs
    · have hdiff : rhoSquared5 (z+s•v)-rhoSquared5 (z-s•v) =
          4*s*(∑ k : Fin 4, z k.castSucc*v k.castSucc) := by
        rw [rhoSquared5,rhoSquared5,←Finset.sum_sub_distrib,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        change (z k.castSucc+s*v k.castSucc)^2-(z k.castSucc-s*v k.castSucc)^2 = _
        ring
      linarith only [hdiff,congrArg (fun q : ℝ => 4*s*q) hor]
    · change z 4+s*v 4=z 4-s*v 4
      simp [h4]
  have hp : HasDerivAt (fun s : ℝ => z+s•v) v 0 := by
    simpa only [Pi.add_def,zero_add,one_smul] using (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hn : HasDerivAt (fun s : ℝ => z-s•v) (-v) 0 := by
    simpa only [Pi.sub_def,zero_sub,one_smul] using (hasDerivAt_const (0:ℝ) z).sub ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hplus : HasDerivAt (fun s : ℝ => u (z+s•v)) ((fderiv ℝ u z) v) 0 :=
    (by simpa only [zero_smul,add_zero] using hd.hasFDerivAt :
      HasFDerivAt u (fderiv ℝ u z) (z+(0:ℝ)•v)).comp_hasDerivAt 0 hp
  have hminus : HasDerivAt (fun s : ℝ => u (z-s•v)) ((fderiv ℝ u z) (-v)) 0 :=
    (by simpa only [zero_smul,sub_zero] using hd.hasFDerivAt :
      HasFDerivAt u (fderiv ℝ u z) (z-(0:ℝ)•v)).comp_hasDerivAt 0 hn
  simp only [heq] at hplus
  have h := hplus.unique hminus
  rw [map_neg] at h
  linarith only [h]

/-- Opposite displacements in a direction tangent to a lifted radius have the
same squared radius and height. The derivative of an axisymmetric scalar in
each such direction therefore vanishes, including on the axis. -/
theorem lifted_angular_derivative {u : E 5 → ℝ} (hs : Axisymmetric5 u) {z : E 5}
    (hd : DifferentiableAt ℝ u z) (i j : Fin 4) :
    z i.castSucc*spatialPartial j.castSucc u z-z j.castSucc*spatialPartial i.castSucc u z = 0 := by
  let e := fun k : Fin 4 => EuclideanSpace.single k.castSucc (1:ℝ)
  let v := z i.castSucc • e j-z j.castSucc • e i
  have hv (k : Fin 4) : v k.castSucc =
      (if j=k then z i.castSucc else 0)-(if i=k then z j.castSucc else 0) := by
    by_cases h : j=k <;> by_cases h' : i=k <;> simp [v,e,EuclideanSpace.single,h,h']
  have hor : ∑ k : Fin 4, z k.castSucc*v k.castSucc = 0 := by
    simp only [hv,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib]
    simp [mul_comm]
  have h4 : v 4 = 0 := by
    have h (k : Fin 4) : k.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last k
    simp [v,e,EuclideanSpace.single,h]
  simpa only [v,e,map_sub,map_smul,smul_eq_mul,spatialPartial] using lifted_tangent_derivative hs hd hor h4

/-- Differentiating the vanishing angular derivative gives the relations
between the Hessian and the first derivatives in every horizontal plane. -/
theorem lifted_angular_second_derivative {u : E 5 → ℝ} (hs : Axisymmetric5 u) {z : E 5}
    (hd : ContDiffAt ℝ 2 u z) (i j : Fin 4) (k : Fin 5) :
    (if i.castSucc = k then 1 else 0)*spatialPartial j.castSucc u z+
      z i.castSucc*spatialPartial k (spatialPartial j.castSucc u) z -
      ((if j.castSucc = k then 1 else 0)*spatialPartial i.castSucc u z+
       z j.castSucc*spatialPartial k (spatialPartial i.castSucc u) z) = 0 := by
  let F := fun x : E 5 => x i.castSucc*spatialPartial j.castSucc u x-x j.castSucc*spatialPartial i.castSucc u x
  have h0 : F =ᶠ[𝓝 z] fun _ => 0 :=
    (hd.eventually (by decide)).mono (fun x hx => lifted_angular_derivative hs (hx.differentiableAt (by decide)) i j)
  have hp (l : Fin 4) : DifferentiableAt ℝ (spatialPartial l.castSucc u) z :=
    (((hd.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide))
  let P := fun l : Fin 4 => (EuclideanSpace.proj l.castSucc : E 5 →L[ℝ] ℝ)
  have hf := (((P i).hasFDerivAt.mul (hp j).hasFDerivAt).sub ((P j).hasFDerivAt.mul (hp i).hasFDerivAt)).fderiv
  change fderiv ℝ F z = _ at hf
  have hv := congrArg (fun A : E 5 →L[ℝ] ℝ => A (EuclideanSpace.single k 1)) (hf.symm.trans h0.fderiv_eq)
  simp [P,spatialPartial,EuclideanSpace.single,eq_comm,ite_mul] at hv ⊢
  linarith only [hv]


/-- The physical slice is a linear map. It inserts two zero horizontal coordinates. -/
def physicalLiftLinear : E 3 →L[ℝ] E 5 :=
  (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)+
  (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)+
  (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 4 1)

theorem physicalLiftLinear_apply (x : E 3) : physicalLiftLinear x = liftPhysical x := by
  ext i
  fin_cases i <;> simp [physicalLiftLinear,liftPhysical]

/-- The physical horizontal directions retain their index, and the vertical
physical direction is the fifth direction of the lifted equation. -/
def physicalDirection : Fin 3 → Fin 5 := ![0,1,4]

theorem physicalLiftLinear_single (i : Fin 3) :
    physicalLiftLinear (EuclideanSpace.single i 1) = EuclideanSpace.single (physicalDirection i) 1 := by
  rw [physicalLiftLinear_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [liftPhysical,physicalDirection]

theorem differentiableAt_physical_slice {u : E 5 → ℝ} {x : E 3} (h : DifferentiableAt ℝ u (liftPhysical x)) :
    DifferentiableAt ℝ (fun y => u (liftPhysical y)) x := by
  simpa only [Function.comp_def,physicalLiftLinear_apply] using
    (show DifferentiableAt ℝ u (physicalLiftLinear x) from (physicalLiftLinear_apply x) ▸ h).comp x physicalLiftLinear.differentiableAt

theorem physical_slice_partial {u : E 5 → ℝ} {x : E 3} (h : DifferentiableAt ℝ u (liftPhysical x)) (k : Fin 3) :
    spatialPartial k (fun y => u (liftPhysical y)) x = spatialPartial (physicalDirection k) u (liftPhysical x) := by
  have hd : DifferentiableAt ℝ u (physicalLiftLinear x) := by rwa [physicalLiftLinear_apply]
  have hchain := (hd.hasFDerivAt.comp x physicalLiftLinear.hasFDerivAt).fderiv
  simp only [Function.comp_def,physicalLiftLinear_apply] at hchain
  unfold spatialPartial
  rw [hchain,ContinuousLinearMap.comp_apply,physicalLiftLinear_single]

/-- This product rule differentiates a Cartesian coordinate times a lifted potential. -/
theorem physical_coord_partial {u : E 5 → ℝ} {x : E 3} (h : DifferentiableAt ℝ u (liftPhysical x)) (i k : Fin 3) :
    spatialPartial k (fun y => y i * u (liftPhysical y)) x =
      x i*spatialPartial (physicalDirection k) u (liftPhysical x)+u (liftPhysical x)*(if i=k then 1 else 0) := by
  have hcoord : spatialPartial k (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) x = (if i=k then 1 else 0) := by
    unfold spatialPartial
    rw [(EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).fderiv]
    simp [EuclideanSpace.single]
  exact (Weak.partial_mul (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiableAt
    (differentiableAt_physical_slice h) k).trans (by rw [physical_slice_partial h,hcoord]; rfl)

theorem physical_neg_coord_partial {u : E 5 → ℝ} {x : E 3} (h : DifferentiableAt ℝ u (liftPhysical x)) (i k : Fin 3) :
    spatialPartial k (fun y => -(y i) * u (liftPhysical y)) x =
      -(x i*spatialPartial (physicalDirection k) u (liftPhysical x)+u (liftPhysical x)*(if i=k then 1 else 0)) := by
  simp only [neg_mul]
  change (fderiv ℝ (-(fun y : E 3 => y i*u (liftPhysical y))) x) (EuclideanSpace.single k 1) = _
  rw [fderiv_neg]
  exact congrArg Neg.neg (physical_coord_partial h i k)

/-- The physical curl of the toroidal field reconstructed from a single lift
is exactly the poloidal reconstruction of that same lift, even at the axis. -/
theorem curl_toroidal_reconstruction {u : E 5 → ℝ} {x : E 3} (hu : DifferentiableAt ℝ u (liftPhysical x)) :
    curl3 (PhysicalData.toroidalFrom u) x = PhysicalData.poloidalFrom u x := by
  have h₀ : (fun y => PhysicalData.toroidalFrom u y 0) = fun y => -y 1*u (liftPhysical y) := rfl
  have h₁ : (fun y => PhysicalData.toroidalFrom u y 1) = fun y => y 0*u (liftPhysical y) := rfl
  have h₂ : (fun y => PhysicalData.toroidalFrom u y 2) = (0 : E 3 → ℝ) := rfl
  have hz (k : Fin 3) : spatialPartial k (0 : E 3 → ℝ) x = 0 := by simp [spatialPartial]
  simp only [curl3,h₀,h₁,h₂,hz,physical_coord_partial hu,physical_neg_coord_partial hu]
  ext k
  fin_cases k <;> simp [PhysicalData.poloidalFrom,physicalDirection]
  ring


theorem lifted_partial_differentiableAt {u : E 5 → ℝ} {y : E 5} (h : ContDiffAt ℝ 2 u y) (i : Fin 5) :
    DifferentiableAt ℝ (spatialPartial i u) y :=
  ((h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)

theorem cartesian_mixed_partials_at {n : ℕ} {u : E n → ℝ} {y : E n} (h : ContDiffAt ℝ 2 u y) (i j : Fin n) :
    spatialPartial i (spatialPartial j u) y = spatialPartial j (spatialPartial i u) y := by
  have hd := (h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold spatialPartial
  simp only [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,
    ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem lifted_mixed_partials {u : E 5 → ℝ} {y : E 5} (h : ContDiffAt ℝ 2 u y) (i j : Fin 5) :
    spatialPartial i (spatialPartial j u) y = spatialPartial j (spatialPartial i u) y :=
  cartesian_mixed_partials_at h i j

/-- The derivative of the axial field contains the Hessian of the lifted
potential and the derivatives of the two horizontal coordinate factors. -/
theorem physical_axial_partial {u : E 5 → ℝ} {x : E 3} (h : ContDiffAt ℝ 2 u (liftPhysical x)) (k : Fin 3) :
    let y := liftPhysical x
    spatialPartial k (fun p => PhysicalData.poloidalFrom u p 2) x =
      2*spatialPartial (physicalDirection k) u y+
      (x 0*spatialPartial (physicalDirection k) (spatialPartial 0 u) y+
        spatialPartial 0 u y*(if (0:Fin 3)=k then 1 else 0))+
      (x 1*spatialPartial (physicalDirection k) (spatialPartial 1 u) y+
        spatialPartial 1 u y*(if (1:Fin 3)=k then 1 else 0)) := by
  let A := fun p : E 3 => (2:ℝ)*u (liftPhysical p)
  let H := fun (i : Fin 3) (j : Fin 5) (p : E 3) => p i*spatialPartial j u (liftPhysical p)
  have hu := h.differentiableAt (by decide)
  have hA : DifferentiableAt ℝ A x := (differentiableAt_const (2:ℝ)).mul (differentiableAt_physical_slice hu)
  have hH i j : DifferentiableAt ℝ (H i j) x :=
    (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiableAt.mul (differentiableAt_physical_slice (lifted_partial_differentiableAt h j))
  have ha : spatialPartial k A x = 2*spatialPartial (physicalDirection k) u (liftPhysical x) := by
    have hz : spatialPartial k (fun _ : E 3 => (2:ℝ)) x = 0 := by simp [spatialPartial]
    have hprod := Weak.partial_mul (differentiableAt_const (2:ℝ)) (differentiableAt_physical_slice hu) k
    simpa only [A,hz,physical_slice_partial hu,mul_zero,add_zero] using hprod
  change (fderiv ℝ (A+H 0 0+H 1 1) x) (EuclideanSpace.single k 1) = _
  rw [fderiv_add (hA.add (hH 0 0)) (hH 1 1),fderiv_add hA (hH 0 0)]
  change spatialPartial k A x+spatialPartial k (H 0 0) x+spatialPartial k (H 1 1) x = _
  rw [ha]
  simp only [H,physical_coord_partial (lifted_partial_differentiableAt h _)]

/-- The curl of the physical poloidal field is azimuthal, and its azimuthal
component equals minus the cylindrical radius times the lifted Laplacian.
The Cartesian formula also holds at zero radius. -/
theorem curl_poloidal_reconstruction {u : E 5 → ℝ} (hs : Axisymmetric5 u) {x : E 3}
    (hd : ContDiffAt ℝ 2 u (liftPhysical x)) :
    curl3 (PhysicalData.poloidalFrom u) x = (-laplacian u (liftPhysical x)) • Weak.rotationGenerator x := by
  have h₀ : (fun p => PhysicalData.poloidalFrom u p 0) = fun p => -p 0*spatialPartial 4 u (liftPhysical p) := rfl
  have h₁ : (fun p => PhysicalData.poloidalFrom u p 1) = fun p => -p 1*spatialPartial 4 u (liftPhysical p) := rfl
  have h := lifted_angular_second_derivative hs hd
  have hxx := h 0 1 0
  have hyy := h 0 1 1
  have hx₂ := h 0 2 2
  have hx₃ := h 0 3 3
  have hy₂ := h 1 2 2
  have hy₃ := h 1 3 3
  have hz := h 0 1 4
  have hxy := lifted_mixed_partials hd 0 1
  have hxz := lifted_mixed_partials hd 0 4
  have hyz := lifted_mixed_partials hd 1 4
  simp only [curl3,h₀,h₁,physical_neg_coord_partial (lifted_partial_differentiableAt hd 4),physical_axial_partial hd]
  ext i
  fin_cases i <;> norm_num [physicalDirection,Weak.rotationGenerator,laplacian,Fin.sum_univ_succ,liftPhysical] at *
  · linarith only [hxx,hy₂,hy₃,congrArg (fun q : ℝ => x 0*q) hxy]
  · linarith only [hyy,hx₂,hx₃,congrArg (fun q : ℝ => x 1*q) hxy]
  · linarith only [hz,congrArg (fun q : ℝ => x 1*q) hxz,congrArg (fun q : ℝ => x 0*q) hyz]


/-- The one-sided conductor current is the sum of an azimuthal multiple of
the lifted poloidal Laplacian and the poloidal reconstruction of the toroidal
potential. Orthogonality gives an exact identity for its squared norm. -/
theorem classical_current_decomposition (d : PhysicalData) {t : ℝ} {x : E 3}
    (hrot : Axisymmetric5 (d.wInterior t)) (hw : ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x))
    (hq : DifferentiableAt ℝ (d.qInterior t) (liftPhysical x)) :
    let z := laplacian (d.wInterior t) (liftPhysical x)
    let T := PhysicalData.poloidalFrom (d.qInterior t) x
    d.conductorCurrent t x = (-z) • Weak.rotationGenerator x+T ∧
    ‖d.conductorCurrent t x‖^2 = rhoSquared3 x*z^2+‖T‖^2 := by
  let W := PhysicalData.poloidalFrom (d.wInterior t)
  let Q := PhysicalData.toroidalFrom (d.qInterior t)
  have hW₀ := differentiableAt_physical_slice (hw.differentiableAt (by decide))
  have hW₁ i := differentiableAt_physical_slice (lifted_partial_differentiableAt hw i)
  have hQ := differentiableAt_physical_slice hq
  have hW (i : Fin 3) : DifferentiableAt ℝ (fun y => W y i) x := by
    fin_cases i <;> dsimp only [W,PhysicalData.poloidalFrom]
    · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).differentiableAt.neg.mul (hW₁ 4)
    · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).differentiableAt.neg.mul (hW₁ 4)
    · exact (((differentiableAt_const (2:ℝ)).mul hW₀).add
        ((EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).differentiableAt.mul (hW₁ 0))).add
          ((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).differentiableAt.mul (hW₁ 1))
  have hq' (i : Fin 3) : DifferentiableAt ℝ (fun y => Q y i) x := by
    fin_cases i
    · exact (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).differentiableAt.neg.mul hQ
    · exact (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ).differentiableAt.mul hQ
    · exact differentiableAt_const (0:ℝ)
  have hP (i k : Fin 3) : spatialPartial k (fun y => d.interiorMagneticField t y i) x =
      spatialPartial k (fun y => W y i) x+spatialPartial k (fun y => Q y i) x := by
    change fderiv ℝ ((fun y => W y i)+(fun y => Q y i)) x (EuclideanSpace.single k 1) = _
    rw [fderiv_add (hW i) (hq' i)]
    rfl
  have he : d.conductorCurrent t x = curl3 W x + curl3 Q x := by
    ext i
    fin_cases i <;> simp [PhysicalData.conductorCurrent,curl3,hP] <;> ring
  rw [show curl3 W x = _ from curl_poloidal_reconstruction hrot hw,
    show curl3 Q x = _ from curl_toroidal_reconstruction hq] at he
  refine ⟨he,?_⟩
  rw [he]
  have hgen : PhysicalData.toroidalFrom (fun _ => 1) x = Weak.rotationGenerator x := by
    simp [PhysicalData.toroidalFrom,Weak.rotationGenerator]
  have horth := PhysicalData.poloidalFrom_inner_toroidalFrom (d.qInterior t) (fun _ => 1) x
  rw [hgen,real_inner_comm] at horth
  have ho := norm_add_sq_eq_norm_sq_add_norm_sq_real (x := (-laplacian (d.wInterior t) (liftPhysical x)) • Weak.rotationGenerator x)
    (y := PhysicalData.poloidalFrom (d.qInterior t) x) (by rw [real_inner_smul_left,horth,mul_zero])
  simpa only [←sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,Weak.rotationGenerator_norm_sq,mul_comm] using ho


/-- Projecting the one-sided classical current onto the azimuthal direction
gives the physical integral of the squared lifted Laplacian with its exact
cylindrical weight. This identity includes finiteness of the integral. -/
theorem classical_laplacian_current_integral (d : PhysicalData) {t : ℝ} {J : Weak.Field}
    (hG : MeasurableSet d.conductor) (hrot : Axisymmetric5 (d.wInterior t))
    (hJ : J =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t))
    (hreg : ∀ x ∈ d.conductor, ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧
      DifferentiableAt ℝ (d.qInterior t) (liftPhysical x)) :
    let f := fun x : E 3 => rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2
    IntegrableOn f d.conductor ∧ (∫ x in d.conductor, f x) = ‖Weak.azimuthalProjection J‖^2 := by
  classical
  let f := fun x : E 3 => rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2
  have he : (fun x => ‖Weak.azimuthalProjection J x‖^2) =ᵐ[volume] d.conductor.indicator f := by
    filter_upwards [Weak.azimuthalProjection_ae J,hJ] with x hp hj
    rw [hp,hj,Weak.azimuthalPart_norm_sq]
    by_cases hx : x ∈ d.conductor
    · simp only [indicator_of_mem hx]
      let z := laplacian (d.wInterior t) (liftPhysical x)
      have h := (classical_current_decomposition d hrot (hreg x hx).1 (hreg x hx).2).1
      have ha : Weak.toroidalAmplitude x (d.conductorCurrent t x) = -z*rhoSquared3 x := by
        rw [h]
        simp [Weak.toroidalAmplitude,Weak.rotationGenerator,PhysicalData.poloidalFrom,rhoSquared3,z]
        ring
      rw [ha]
      change (rhoSquared3 x)⁻¹*(-z*rhoSquared3 x)^2 = rhoSquared3 x*z^2
      by_cases hz : rhoSquared3 x = 0
      · simp [hz]
      · field_simp
    · simp [hx,Weak.toroidalAmplitude]
  have hm := Lp.memLp (Weak.azimuthalProjection J)
  have hi := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr he
  exact ⟨(integrable_indicator_iff hG).mp hi,
    (integral_indicator hG).symm.trans ((integral_congr_ae he.symm).trans (Weak.field_energy_integral _))⟩

/-- The squared classical poloidal Laplacian, with its physical cylindrical
weight, decays exponentially after integration over any sliding unit time slab.
The starting energy can be arbitrary. -/
theorem classical_laplacian_window_decay (d : PhysicalData) (geo : Weak.Geometry d.conductor)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Weak.Coefficients}
    (hc : Weak.Admissible d.conductor c a M L) {B J : ℝ → Weak.Field}
    (sol : Weak.Solution d.conductor c B J) (hs : Weak.Axisymmetric (B 0)) (hrot : d.AxisymmetricData)
    (hJ : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), J t =ᵐ[volume] d.conductor.indicator (d.conductorCurrent t))
    (hreg : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ x ∈ d.conductor,
      ContDiffAt ℝ 2 (d.wInterior t) (liftPhysical x) ∧ DifferentiableAt ℝ (d.qInterior t) (liftPhysical x)) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), ∫ x in d.conductor, rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2)
        ≤ C*Real.exp (-σ*s)*‖B 0‖^2 := by
  obtain ⟨C,σ,hC,hσ,hwin⟩ := Weak.current_unit_window_decay geo ha hM hL
  refine ⟨C,σ,hC,hσ,?_⟩
  intro s hs₀
  let I := Ioc s (s+1)
  have hμ := Measure.restrict_mono (show I ⊆ Ici (0:ℝ) from fun _ z => hs₀.trans z.1.le) (le_refl volume)
  have hm := (sol.currentL2 (s+1) (by linarith)).mono_measure
    (Measure.restrict_mono (show I ⊆ Icc (0:ℝ) (s+1) from fun _ z => ⟨hs₀.trans z.1.le,z.2⟩) (le_refl volume))
  have hmeas := Weak.azimuthalProjection.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable
  have hle t : ‖Weak.azimuthalProjection (J t)‖^2 ≤ ‖J t‖^2 := by
    linarith only [Weak.physical_component_energy_split (J t),sq_nonneg ‖Weak.meridionalProjection (J t)‖]
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hip : IntegrableOn (fun t => ‖Weak.azimuthalProjection (J t)‖^2) I := by
    refine hi.mono' (hmeas.norm.pow 2) (ae_of_all _ (fun t => ?_))
    change ‖‖Weak.azimuthalProjection (J t)‖^2‖ ≤ ‖J t‖^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖Weak.azimuthalProjection (J t)‖)]
    exact hle t
  have he : (fun t => ∫ x in d.conductor, rhoSquared3 x*(laplacian (d.wInterior t) (liftPhysical x))^2)
      =ᵐ[volume.restrict I] (fun t => ‖Weak.azimuthalProjection (J t)‖^2) := by
    filter_upwards [ae_mono hμ hJ,ae_mono hμ hreg,ae_restrict_mem measurableSet_Ioc] with t hj hr ht
    exact (classical_laplacian_current_integral d geo.isOpen.measurableSet
      (hrot t (hs₀.trans ht.1.le)).2.2.1 hj hr).2
  exact (integral_congr_ae he).le.trans ((integral_mono_ae hip hi (ae_of_all _ hle)).trans (hwin hc sol hs s hs₀))

end Cowling
