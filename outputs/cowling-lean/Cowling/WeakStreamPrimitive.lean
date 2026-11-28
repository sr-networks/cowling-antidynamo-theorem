module

public import Cowling.WeakMeridionalProjection

@[expose] public section

/-! A radial primitive recovers both physical components of a smooth solenoidal
meridional field. A boundary square controls its energy up to each finite radius. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- This regular coefficient is the radial average of the vertical field. The azimuthal
potential is the radius times this coefficient and is smooth across radius zero. -/
def streamCoefficient (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ a in Icc (0:ℝ) 1, a*d (p.1*a,p.2)

def streamPotential (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.1*streamCoefficient d p

theorem streamCoefficient_smooth {d : ℝ × ℝ → ℝ} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (streamCoefficient d) := by
  apply smooth_meridian_average (F := fun p : (ℝ × ℝ) × ℝ => p.2*d (p.1.1*p.2,p.1.2))
  exact contDiff_snd.mul (hd.comp (show ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.1.1*p.2,p.1.2)) by fun_prop))

theorem streamPotential_smooth {d : ℝ × ℝ → ℝ} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (streamPotential d) := contDiff_fst.mul (streamCoefficient_smooth hd)

theorem stream_flux_primitive (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p.1*streamPotential d p = ∫ s in 0..p.1, s*d (s,p.2) := by
  rw [streamPotential,streamCoefficient,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (fun s => s*d (s,p.2)) p.1 0
  simp only [mul_zero,mul_one,add_zero,smul_eq_mul] at h
  rw [←h]
  congr 1
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

theorem meridianD_radius_mul {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    meridianD (1,0) (fun q => q.1*f q) p = f p+p.1*meridianD (1,0) f p ∧
    meridianD (0,1) (fun q => q.1*f q) p = p.1*meridianD (0,1) f p := by
  have h := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).fun_mul (hf p).hasFDerivAt).fderiv
  change fderiv ℝ (fun q : ℝ × ℝ => q.1*f q) p (1,0) = _ ∧ fderiv ℝ (fun q : ℝ × ℝ => q.1*f q) p (0,1) = _
  change fderiv ℝ (fun q : ℝ × ℝ => q.1*f q) p = _ at h
  simp [h,meridianD,add_comm]

/-- The cylindrical divergence equation determines the axial derivative of the
primitive. The integration constant vanishes because the flux primitive is zero on the axis. -/
theorem streamPotential_recovers {b d : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
    (hdiv : ∀ p : ℝ × ℝ, b p+p.1*meridianD (1,0) b p+p.1*meridianD (0,1) d p = 0) :
    ∀ p ∈ meridianHalf, -meridianD (0,1) (streamPotential d) p = b p ∧
      meridianD (1,0) (streamPotential d) p+streamPotential d p/p.1 = d p := by
  let u := streamPotential d
  let A := fun p : ℝ × ℝ => p.1*u p
  have hu : ContDiff ℝ ∞ u := streamPotential_smooth hd
  have hA : ContDiff ℝ ∞ A := contDiff_fst.mul hu
  have hdz : ContDiff ℝ ∞ (meridianD (0,1) A) := (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hAr : meridianD (1,0) A = fun p => p.1*d p := by
    rw [show A = fun p : ℝ × ℝ => ∫ s in 0..p.1, s*d (s,p.2) from funext (stream_flux_primitive d)]
    exact (smooth_meridian_primitive 0 (contDiff_fst.mul hd)).2
  let g := fun p : ℝ × ℝ => meridianD (0,1) A p+p.1*b p
  have hg : ContDiff ℝ ∞ g := hdz.add (contDiff_fst.mul hb)
  have hgr (p : ℝ × ℝ) : meridianD (1,0) g p = 0 := by
    have hdiff := ((hdz.differentiable (by simp) p).hasFDerivAt.add
      ((contDiff_fst.mul hb).differentiable (by simp) p).hasFDerivAt).fderiv
    change (fderiv ℝ (fun p : ℝ × ℝ => meridianD (0,1) A p+p.1*b p) p) (1,0) = _
    change fderiv ℝ (fun p : ℝ × ℝ => meridianD (0,1) A p+p.1*b p) p = _ at hdiff
    rw [hdiff,add_apply]
    change meridianD (1,0) (meridianD (0,1) A) p+meridianD (1,0) (fun q => q.1*b q) p = _
    rw [meridian_mixed_partials hA,hAr,(meridianD_radius_mul (hd.differentiable (by simp)) p).2,
      (meridianD_radius_mul (hb.differentiable (by simp)) p).1]
    linarith only [hdiv p]
  have hex (p : ℝ × ℝ) : g p = 0 := by
    have hs : Differentiable ℝ (fun r : ℝ => g (r,p.2)) := (hg.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const _))
    have he := is_const_of_deriv_eq_zero hs (fun r =>
      ((meridianD_slices (hg.differentiable (by simp) (r,p.2))).1.symm.trans (hgr (r,p.2)))) p.1 0
    change g p = g (0,p.2) at he
    rw [he]
    change meridianD (0,1) (fun q => q.1*u q) (0,p.2)+0*b (0,p.2) = _
    rw [(meridianD_radius_mul (hu.differentiable (by simp)) _).2]
    ring
  intro p hp
  have hr : 0 < p.1 := hp
  have hz := hex p
  change meridianD (0,1) (fun q => q.1*u q) p+p.1*b p = 0 at hz
  rw [(meridianD_radius_mul (hu.differentiable (by simp)) p).2] at hz
  have h := congrFun hAr p
  change meridianD (1,0) (fun q => q.1*u q) p = p.1*d p at h
  rw [(meridianD_radius_mul (hu.differentiable (by simp)) p).1] at h
  change -meridianD (0,1) u p = b p ∧ meridianD (1,0) u p+u p/p.1 = d p
  constructor
  · nlinarith only [hz,hr]
  · field_simp [hr.ne']; linarith only [h]

/-- This signed meridian parametrization is smooth on the entire plane. -/
def meridianLine (p : ℝ × ℝ) : E 3 :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 2 1

theorem meridianLine_coords (p : ℝ × ℝ) : meridianLine p = !₂[p.1,0,p.2] := by
  ext i
  fin_cases i <;> simp [meridianLine,EuclideanSpace.single]

theorem meridianLine_pullback {f : E 3 → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    meridianD (1,0) (f ∘ meridianLine) p = spatialPartial 0 f (meridianLine p) ∧
    meridianD (0,1) (f ∘ meridianLine) p = spatialPartial 2 f (meridianLine p) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 (1:ℝ) : E 3) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 2 (1:ℝ) : E 3)
  have h := ((hf _).hasFDerivAt.comp p (L.hasFDerivAt (x := p))).fderiv
  change fderiv ℝ (f ∘ meridianLine) p = _ at h
  simp [meridianD,spatialPartial,h,L,meridianLine]

/-- Differentiating the rotation law on a meridian relates the transverse Cartesian
derivative to the radial field. The identity also holds at radius zero. -/
theorem meridian_transverse_derivative {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (p : ℝ × ℝ) :
    p.1*spatialPartial 1 (fun x => f x 1) (meridianLine p) = f (meridianLine p) 0 := by
  let e (i : Fin 3) : E 3 := EuclideanSpace.single i 1
  let x := meridianLine p
  have heq : (fun θ => rotate θ x) = fun θ => (Real.cos θ*p.1) • e 0 +
      (Real.sin θ*p.1) • e 1+p.2 • e 2 := by
    funext θ; ext i
    fin_cases i <;> simp [x,meridianLine_coords,rotate,e,EuclideanSpace.single]
  have hc : HasDerivAt (fun θ => rotate θ x) (p.1 • e 1) 0 := by
    rw [heq]
    simpa using (((((Real.hasDerivAt_cos 0).mul_const p.1).smul_const (e 0)).add
      (((Real.hasDerivAt_sin 0).mul_const p.1).smul_const (e 1))).add_const (p.2 • e 2))
  have h0 : rotate 0 x = x := by ext i; fin_cases i <;> simp [rotate]
  have h := (((EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ).differentiable.comp hf) _).hasFDerivAt.comp_hasDerivAt 0 hc
  have he : (fun θ => f (rotate θ x) 1) = fun θ => Real.sin θ*f x 0+Real.cos θ*f x 1 := by
    funext θ; rw [hrot]; rfl
  change HasDerivAt (fun θ => f (rotate θ x) 1) ((fderiv ℝ (fun y => f y 1) (rotate 0 x)) (p.1 • e 1)) 0 at h
  rw [he,h0,map_smul] at h
  have h' := ((Real.hasDerivAt_sin 0).mul_const (f x 0)).add ((Real.hasDerivAt_cos 0).mul_const (f x 1))
  simpa [e,spatialPartial] using h.unique h'

/-- A smooth axisymmetric Cartesian field of zero divergence satisfies the full
cylindrical compatibility equation for its radial and vertical components. -/
theorem meridian_divergence_of_rotation {f : E 3 → E 3} (hf : Differentiable ℝ f)
    (hrot : ∀ θ x, f (rotate θ x) = rotate θ (f x)) (hdiv : ∀ x, divergence f x = 0)
    (p : ℝ × ℝ) :
    f (meridianLine p) 0+p.1*meridianD (1,0) (fun q => f (meridianLine q) 0) p+
      p.1*meridianD (0,1) (fun q => f (meridianLine q) 2) p = 0 := by
  have h (i : Fin 3) := meridianLine_pullback (f := fun x => f x i)
    ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).differentiable.comp hf) p
  have h₁ := (h 0).1
  have h₂ := (h 2).2
  change meridianD (1,0) (fun q => f (meridianLine q) 0) p = _ at h₁
  change meridianD (0,1) (fun q => f (meridianLine q) 2) p = _ at h₂
  rw [h₁,h₂,←meridian_transverse_derivative hf hrot p]
  have hzero := hdiv (meridianLine p)
  simp only [divergence,Fin.sum_univ_three] at hzero
  linarith only [congrArg (fun s => p.1*s) hzero]

/-- A boundary square is the entire difference between the integrated curl energy
and the three cylindrical derivative terms. This identity keeps the boundary at finite radius. -/
theorem radial_square_balance {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hw : Continuous w)
    (huw : ∀ p : ℝ × ℝ, u p = p.1*w p) (R z : ℝ) :
    let ur := meridianD (1,0) u
    let uz := meridianD (0,1) u
    (∫ r in 0..R, r*((ur (r,z))^2+(uz (r,z))^2+(w (r,z))^2))+(u (R,z))^2 =
      ∫ r in 0..R, r*((ur (r,z)+w (r,z))^2+(uz (r,z))^2) := by
  let ur := meridianD (1,0) u
  let uz := meridianD (0,1) u
  have hc (v : ℝ × ℝ) : Continuous (fun r : ℝ => meridianD v u (r,z)) :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.comp (continuous_id.prodMk continuous_const)
  have hur : Continuous (fun r : ℝ => ur (r,z)) := hc _
  have huz : Continuous (fun r : ℝ => uz (r,z)) := hc _
  have hws : Continuous (fun r : ℝ => w (r,z)) := hw.comp (continuous_id.prodMk continuous_const)
  have hus : Continuous (fun r : ℝ => u (r,z)) := hu.continuous.comp (continuous_id.prodMk continuous_const)
  have hds (r : ℝ) : HasDerivAt (fun s : ℝ => u (s,z)^2) (2*u (r,z)*ur (r,z)) r := by
    have hdf : Differentiable ℝ (fun s : ℝ => u (s,z)) :=
      (hu.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const _))
    have he := (meridianD_slices (hu.differentiable (by simp) (r,z))).1
    simpa [ur,he,Pi.pow_def] using (hdf r).hasDerivAt.pow 2
  have hdI : IntervalIntegrable (fun r => 2*u (r,z)*ur (r,z)) volume 0 R :=
    ((continuous_const.mul hus).mul hur).intervalIntegrable _ _
  have hsq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hds r) hdI
  have heI : IntervalIntegrable (fun r => r*(ur (r,z)^2+uz (r,z)^2+w (r,z)^2)) volume 0 R :=
    (continuous_id.mul (((hur.pow 2).add (huz.pow 2)).add (hws.pow 2))).intervalIntegrable _ _
  have hfun : (fun r => r*((ur (r,z)+w (r,z))^2+uz (r,z)^2)) =
      fun r => r*(ur (r,z)^2+uz (r,z)^2+w (r,z)^2)+2*u (r,z)*ur (r,z) := by
    funext r; rw [huw (r,z)]; dsimp; ring
  change _ = ∫ r in 0..R, r*((ur (r,z)+w (r,z))^2+uz (r,z)^2)
  rw [hfun,intervalIntegral.integral_add heI hdI,hsq,huw (0,z)]
  simp [ur,uz]

/-- Bounds on every finite radial interval give a global meridional energy bound
by monotone convergence in radius and Tonelli's theorem in height. -/
theorem meridian_radial_exhaustion {e k : ℝ × ℝ → ℝ} (he : Continuous e) (hk : Continuous k)
    (he₀ : ∀ p ∈ meridianHalf, 0 ≤ e p) (hk₀ : ∀ p ∈ meridianHalf, 0 ≤ k p)
    (h : ∀ (n : ℕ) (z : ℝ), (∫ r in 0..(n:ℝ), e (r,z)) ≤ ∫ r in 0..(n:ℝ), k (r,z)) :
    (∫⁻ p in meridianHalf, ENNReal.ofReal (e p)) ≤ ∫⁻ p in meridianHalf, ENNReal.ofReal (k p) := by
  let S := fun n : ℕ => Ioc (0:ℝ) (n:ℝ)
  have hS : (⋃ n, S n) = Ioi (0:ℝ) := by
    ext r; constructor
    · intro hr; obtain ⟨n,hn⟩ := mem_iUnion.mp hr; exact hn.1
    · intro hr; obtain ⟨n,hn⟩ := exists_nat_gt r; exact mem_iUnion.mpr ⟨n,hr,hn.le⟩
  have hd : Directed (· ⊆ ·) S := (show Monotone S from fun i j hij => Ioc_subset_Ioc_right (by exact_mod_cast hij)).directed_le
  have hs (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hpos : ∀ p ∈ meridianHalf, 0 ≤ f p) (n : ℕ) (z : ℝ) :
      (∫⁻ r in S n, ENNReal.ofReal (f (r,z))) = ENNReal.ofReal (∫ r in 0..(n:ℝ), f (r,z)) := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    apply (ofReal_integral_eq_lintegral_ofReal _ _).symm
    · exact ((hf.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hpos (r,z) hr.1)
  have hhalf : meridianHalf = Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [meridianHalf]
  rw [hhalf,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod_symm (fun p => ENNReal.ofReal (e p)) (ENNReal.measurable_ofReal.comp he.measurable).aemeasurable,
    lintegral_prod_symm (fun p => ENNReal.ofReal (k p)) (ENNReal.measurable_ofReal.comp hk.measurable).aemeasurable]
  apply lintegral_mono; intro z
  dsimp only
  rw [←hS,setLIntegral_iUnion_of_directed _ hd,setLIntegral_iUnion_of_directed _ hd]
  exact iSup_mono (fun n => (hs e he he₀ n z).trans_le ((ENNReal.ofReal_le_ofReal (h n z)).trans_eq (hs k hk hk₀ n z).symm))

/-- A smooth stream primitive of finite physical curl energy belongs to the
completed signed jet space, including its angular energy at the axis and at infinity. -/
theorem finite_energy_stream_jet {b d : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
    (hdiv : ∀ p : ℝ × ℝ, b p+p.1*meridianD (1,0) b p+p.1*meridianD (0,1) d p = 0)
    (hE : IntegrableOn (fun p : ℝ × ℝ => p.1*((d p)^2+(b p)^2)) meridianHalf) :
    ∃ v : poloidalEnergySpace, RepresentsPoloidalJet (streamPotential d) v.val := by
  let u := streamPotential d
  let w := streamCoefficient d
  have hu : ContDiff ℝ ∞ u := streamPotential_smooth hd
  have hw : Continuous w := (streamCoefficient_smooth hd).continuous
  let e := fun p : ℝ × ℝ => p.1*((meridianD (1,0) u p)^2+(meridianD (0,1) u p)^2+(w p)^2)
  let k := fun p : ℝ × ℝ => p.1*((d p)^2+(b p)^2)
  have hc (v : ℝ × ℝ) : Continuous (meridianD v u) := ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have he : Continuous e := continuous_fst.mul ((((hc _).pow 2).add ((hc _).pow 2)).add (hw.pow 2))
  have hk : Continuous k := continuous_fst.mul ((hd.continuous.pow 2).add (hb.continuous.pow 2))
  have he₀ (p) (hp : p ∈ meridianHalf) : 0 ≤ e p := mul_nonneg (show 0 ≤ p.1 from le_of_lt hp) (by positivity)
  have hk₀ (p) (hp : p ∈ meridianHalf) : 0 ≤ k p := mul_nonneg (show 0 ≤ p.1 from le_of_lt hp) (by positivity)
  have hquot (p) (hp : p ∈ meridianHalf) : u p/p.1 = w p := mul_div_cancel_left₀ _ (ne_of_gt hp)
  have hbd (n : ℕ) (z : ℝ) : (∫ r in 0..(n:ℝ), e (r,z)) ≤ ∫ r in 0..(n:ℝ), k (r,z) := by
    have h := radial_square_balance hu hw (fun _ => rfl) (n:ℝ) z
    have heq : (∫ r in 0..(n:ℝ), r*((meridianD (1,0) u (r,z)+w (r,z))^2+(meridianD (0,1) u (r,z))^2)) =
        ∫ r in 0..(n:ℝ), k (r,z) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n),intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hp : (r,z) ∈ meridianHalf := hr.1
      obtain ⟨hz,hv⟩ := streamPotential_recovers hb hd hdiv (r,z) hp
      change -meridianD (0,1) u (r,z) = _ at hz
      change meridianD (1,0) u (r,z)+u (r,z)/(r,z).1 = _ at hv
      rw [hquot _ hp] at hv
      change r*((meridianD (1,0) u (r,z)+w (r,z))^2+(meridianD (0,1) u (r,z))^2) = r*(d (r,z)^2+b (r,z)^2)
      rw [hv,←hz,neg_sq]
    change (∫ r in 0..(n:ℝ), e (r,z))+u (n,z)^2 = _ at h
    rw [heq] at h
    linarith only [h,sq_nonneg (u (n,z))]
  have hfinite : IntegrableOn e meridianHalf := by
    refine ⟨he.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem isOpen_meridianHalf.measurableSet he₀)]
    apply (meridian_radial_exhaustion he hk he₀ hk₀ hbd).trans_lt
    have hki := hE.hasFiniteIntegral
    exact (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem isOpen_meridianHalf.measurableSet hk₀)).mp hki
  have hI : IntegrableOn (meridianEnergyDensity u) meridianHalf := hfinite.congr
    (ae_restrict_of_forall_mem isOpen_meridianHalf.measurableSet (fun p hp => by
      change _ = p.1*(_+_+(u p/p.1)^2); rw [hquot _ hp]))
  obtain ⟨j,hj⟩ := exists_poloidal_jet (hu.of_le (by norm_num)).contDiffOn hI
  exact ⟨⟨j,smooth_poloidal_energy_density (hu.of_le (by norm_num)).contDiffOn hj⟩,hj⟩

end Cowling.Weak
