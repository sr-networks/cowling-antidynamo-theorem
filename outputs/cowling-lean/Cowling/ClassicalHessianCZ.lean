module

public import Cowling.ClassicalHessianNative
public import EllipticRegularity.CalderonZygmund.IdentityBall
public import PDEFoundation.Measure.ForcingScale

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace Cowling

/-- On a ball of finite positive volume the mean norm differs from the ordinary norm
by the inverse p-th root of its volume. -/
theorem hessian_mean_norm {U : Set (PDE.Vec 5)} {F : PDE.Vec 5 → PDE.Vec 5}
    {p : ℝ} (hp : 0 < p) (hU : volume U < ⊤)
    (hraw : MemLp (fun x => PDE.vecEuclideanNorm (F x)) (ENNReal.ofReal p) (PDE.volumeOn U))
    (hmean : MemLp (fun x => PDE.vecEuclideanNorm (F x)) (ENNReal.ofReal p) (PDE.normalizedVolumeOn U)) :
    PDE.euclideanFieldLpMeanNormOn U _ F hmean =
      (volume U).toReal ^ (-(1 / p)) * PDE.euclideanFieldLpNormOn U _ F hraw := by
  rw [PDE.euclideanFieldLpMeanNormOn, PDE.lpMeanNormOn_eq_toReal,
    PDE.euclideanFieldLpNormOn, PDE.lpNormOn_eq_toReal,
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hU,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ← Real.rpow_neg_eq_inv_rpow]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le]

/-- The local Calderón–Zygmund estimate has at most linear growth in the real exponent.
The energy hypothesis controls the low-exponent term by the same forcing, and comparing
the volumes of the two concentric balls removes the means from the conclusion. -/
theorem hessian_ball_linear_estimate :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {p R : ℝ}, 2 ≤ p → 0 < R →
      let U := PDE.euclideanBall (0 : PDE.Vec 5) R
      let V := PDE.euclideanBall (0 : PDE.Vec 5) (R/2)
      ∀ (u : PDE.H1Function U) (F : PDE.Vec 5 → PDE.Vec 5),
      (∀ i : Fin 5, AEStronglyMeasurable (fun x => F x i) (PDE.volumeOn U)) →
      ∀ (hF : MemLp (fun x => PDE.vecEuclideanNorm (F x)) (ENNReal.ofReal p) (PDE.volumeOn U)),
      PDE.IsWeakDivergenceFormSolutionOn (fun _ => (1 : PDE.Mat 5)) U u 0 F →
      (∫ x in U, PDE.vecNormSq (u.grad x)) ≤ (∫ x in U, PDE.vecNormSq (F x)) →
      ∃ hg : MemLp (fun x => PDE.vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (PDE.volumeOn V),
        PDE.euclideanFieldLpNormOn V _ u.grad hg ≤ D*p*PDE.euclideanFieldLpNormOn U _ F hF := by
  obtain ⟨C, hC, hcz⟩ := PDE.exists_calderonZygmund_identity_ball_constants 5 (by decide)
  refine ⟨2*C, by linarith, ?_⟩
  intro p R hp hR U V u F hcoord hF hsol hE
  have hp0 : 0 < p := by linarith
  have hc0 : 0 < C := by linarith
  have closeId : ∀ᵐ _x ∂PDE.volumeOn U, PDE.IsMatrixPerturbationLE (1/(C*p)) (1 : PDE.Mat 5) 1 := by
    refine Filter.Eventually.of_forall (fun _ v => ?_)
    have hzero : PDE.matVecMul ((1 : PDE.Mat 5)-1) v = 0 := by
      change ((1 : PDE.Mat 5)-1).mulVec v = 0
      simp
    rw [hzero, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg (by positivity) (PDE.vecEuclideanNorm_nonneg _)
  have hcoeff (i j : Fin 5) : AEMeasurable (fun _ : PDE.Vec 5 => (1 : PDE.Mat 5) i j) (PDE.volumeOn U) := aemeasurable_const
  obtain ⟨_, hg, hbound⟩ := hcz p hp R hR (0 : PDE.Vec 5) (fun _ => (1 : PDE.Mat 5)) hcoeff closeId u F hcoord hF hsol
  refine ⟨hg, ?_⟩
  have hVR : 0 < R/2 := by positivity
  have hUfin : volume U < ⊤ := lt_top_iff_ne_top.mpr (PDE.volume_euclideanBall_ne_top (0 : PDE.Vec 5) hR.le)
  have hVfin : volume V < ⊤ := lt_top_iff_ne_top.mpr (PDE.volume_euclideanBall_ne_top (0 : PDE.Vec 5) hVR.le)
  have hUpos : 0 < (volume U).toReal := ENNReal.toReal_pos (PDE.volume_euclideanBall_pos (0 : PDE.Vec 5) hR).ne' hUfin.ne
  have hVpos : 0 < (volume V).toReal := ENNReal.toReal_pos (PDE.volume_euclideanBall_pos (0 : PDE.Vec 5) hVR).ne' hVfin.ne
  have hVU : V ⊆ U := PDE.euclideanBall_mono hVR.le (by linarith)
  have hvol := ENNReal.toReal_mono hUfin.ne (measure_mono hVU)
  have hen : Real.sqrt (PDE.integralAverage U (fun x => PDE.vecNormSq (u.grad x))) ≤
      Real.sqrt (PDE.integralAverage U (fun x => PDE.vecNormSq (F x))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr ENNReal.toReal_nonneg))
  have hf2 := PDE.sqrt_integralAverage_vecNormSq_euclideanBall_le_euclideanFieldLpNormOn hp
    (0 : PDE.Vec 5) hR (V := U) Subset.rfl hF
  rw [hessian_mean_norm hp0 hVfin hg, hessian_mean_norm hp0 hUfin hF] at hbound
  let M := PDE.euclideanFieldLpNormOn U _ F hF
  let N := PDE.euclideanFieldLpNormOn V _ u.grad hg
  let A := (volume U).toReal
  let B := (volume V).toReal
  let e := 1/p
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hnon : 0 ≤ A ^ (-e)*M := mul_nonneg (Real.rpow_nonneg hUpos.le _) hM
  have h2 : Real.sqrt (PDE.integralAverage U (fun x => PDE.vecNormSq (u.grad x))) ≤ A ^ (-e)*M := by
    simpa only [A, e, M, neg_div] using hen.trans hf2
  have hh : B ^ (-e)*N ≤ C*((1+p)*(A ^ (-e)*M)) := by
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ hc0.le
    linarith only [h2]
  have hBA : B^e ≤ A^e := Real.rpow_le_rpow hVpos.le hvol he
  have cancelA : A^e*A^(-e) = 1 := by rw [← Real.rpow_add hUpos]; simp
  have cancelB : B^e*B^(-e) = 1 := by rw [← Real.rpow_add hVpos]; simp
  calc N = B^e*(B^(-e)*N) := by rw [←mul_assoc,cancelB,one_mul]
       _ ≤ B^e*(C*((1+p)*(A^(-e)*M))) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hVpos.le _)
       _ ≤ A^e*(C*((1+p)*(A^(-e)*M))) := mul_le_mul_of_nonneg_right hBA (mul_nonneg hc0.le (mul_nonneg (by linarith) hnon))
       _ = C*(1+p)*M := by calc
           _ = (A^e*A^(-e))*(C*(1+p)*M) := by ring
           _ = _ := by rw [cancelA,one_mul]
       _ ≤ (2*C)*p*M := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hc0.le (show 0 ≤ p-1 by linarith)]) hM

end Cowling
