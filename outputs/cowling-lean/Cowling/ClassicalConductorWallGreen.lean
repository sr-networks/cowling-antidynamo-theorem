module

public import Cowling.ClassicalConductorCurrentRegularity
public import Cowling.ClassicalVacuumTransportPair
public import Cowling.ClassicalVacuumGreenTests

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Where all transport coefficients vanish locally, their first and second
derivatives and the volume forcing vanish together. -/
theorem poloidal_forcing_zero_off {V : E 5 → E 5} {a w : E 5 → ℝ} {x : E 5}
    (va : ∀ i, x ∉ tsupport (fun y => V y i)) (aa : x ∉ tsupport a) :
    poloidalLaplacianForcing V a w x = 0 := by
  have g {f : E 5 → ℝ} (h : x ∉ tsupport f) : gradient f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => h (cartesian_gradient_support f hz))
  simp only [poloidalLaplacianForcing,fun i => g (va i),fun i => cartesian_laplacian_zero_off (va i),
    g aa,cartesian_laplacian_zero_off aa,←inner_eq_dot,inner_zero_left,mul_zero,zero_mul,Finset.sum_const_zero,sub_zero]

/-- The signed error in the physical current flux agrees with a compact vacuum
volume source for every smooth harmonic test. The time pairing uses the conductor
traces and the spatial transport identity uses two vacuum derivatives. -/
theorem PhysicalData.current_green_from_conductor_derivatives (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary) (hm : d.InteriorExtensionsAgree)
    (htr : d.TransmissionRegularity) (hp : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (wreg : d.PoloidalConductorRegularity)
    (far : ∀ s > (0:ℝ), Tendsto (d.w s) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0))
    {t : ℝ} (ht : 0 < t) (hη : ContDiff ℝ 2 (d.eta t)) (hV : ContDiff ℝ 2 (d.liftedVelocity t))
    (ha : ContDiff ℝ 2 (d.a t)) {β : E 5 → ℝ} (hβ : ContDiff ℝ 2 β) (hk : HasCompactSupport β)
    (one : ∀ x ∈ frontier d.conductor5, β =ᶠ[𝓝 x] fun _ => 1) :
    let K := tsupport β
    let D := (closure d.conductor5)ᶜ
    let z := laplacian (d.wInterior t)
    let V (y : E 5) := β y • d.liftedVelocity t y
    let a (y : E 5) := β y*d.a t y
    ∃ E C : Cowling.E 5 → ℝ, ContDiff ℝ 2 E ∧ (∀ x ∈ K ∩ D, E =ᶠ[𝓝 x] d.w t) ∧ Continuous C ∧
      EqOn C (fun x => d.eta t x*fderiv ℝ z x (A.normal x)+
        (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x) (frontier d.conductor5) ∧
      ∀ f : VacuumEnergyTest ⊤, EqOn f (fun x => d.eta t x*z x) (frontier d.conductor5) →
        ∀ h : Cowling.E 5 → ℝ, ContDiff ℝ ∞ h → VacuumHarmonicExtension D h h →
          (∫ x, h x*C x ∂(A.measure : Measure (Cowling.E 5)))-(∫ x, f x*fderiv ℝ h x (A.normal x) ∂(A.measure : Measure (Cowling.E 5))) =
          ∫ x in K ∩ D, h x*poloidalLaplacianForcing V a E x := by
  intro K D z V a
  let G := d.conductor5
  let I := d.wInterior t
  let Ut (x : E 5) := deriv (fun s => d.wInterior s x) t
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  have od : IsOpen D := isClosed_closure.isOpen_compl
  have Γ : IsCompact (frontier G) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨i,hi,inside⟩ := compact_smooth_side_representative (S := univ) hb.isCompact_closure (H := I)
    (fun x hx => (show SmoothSideAt 3 I univ x from ⟨I,(wreg.spatial t ht x hx).of_le (by decide),EventuallyEq.rfl⟩))
  have ei {x : E 5} (hx : x ∈ closure G) : i =ᶠ[𝓝 x] I := by simpa only [nhdsWithin_univ] using inside x hx
  obtain ⟨U,hU,timeRep⟩ := compact_smooth_side_representative (S := univ) hb.isCompact_closure (H := Ut)
    (fun x hx => (show SmoothSideAt 1 Ut univ x from ⟨Ut,(wreg.joint t ht x hx).point.lower.point.temporal,EventuallyEq.rfl⟩))
  have et {x : E 5} (hx : x ∈ closure G) : U =ᶠ[𝓝 x] Ut := by simpa only [nhdsWithin_univ] using timeRep x hx
  obtain ⟨e,he,outside⟩ := d.parabolic_vacuum_representative geo htr (wreg.parabolic t ht) (hk.union Γ)
  have out (x : E 5) (hx : x ∈ K ∩ D) : e =ᶠ[𝓝 x] d.w t := by
    have h := outside x ⟨Or.inl hx.1,subset_closure hx.2⟩
    rwa [nhdsWithin_eq_nhds.mpr (mem_of_superset (od.mem_nhds hx.2) subset_closure)] at h
  have jets {x : E 5} (hx : x ∈ frontier G) : i x = e x ∧ gradient i x = gradient e x := by
    have glob := (htr t ht.le).1.contDiffAt (x := x)
    have j := open_side_first_jet ho (frontier_subset_closure hx) (hi.contDiffAt.of_le (by decide)) glob
      (show i =ᶠ[𝓝[G] x] d.w t from by
        filter_upwards [(ei (frontier_subset_closure hx)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hz
        exact hy.trans (hm t ht.le y (subset_closure hz)).1)
    have hxD : x ∈ closure D := frontier_subset_closure ((smooth_vacuum_frontier ho geo.liftedBoundary).symm ▸ hx)
    have eq := outside x ⟨Or.inr hx,hxD⟩
    have k := open_side_first_jet od hxD (he.contDiffAt.of_le (by decide)) glob
      (eq.filter_mono (nhdsWithin_mono _ subset_closure))
    refine ⟨j.1.trans k.1.symm,(InnerProductSpace.toDual ℝ (E 5)).injective ?_⟩
    rw [cartesian_gradient_dual,cartesian_gradient_dual,j.2,k.2]
  let Z := laplacian i
  let Φ (x : E 5) := d.eta t x*Z x
  let P := poloidalTransport V a i
  let C (x : E 5) := fderiv ℝ Φ x (A.normal x)-inner ℝ (A.normal x) (V x)*Z x
  have vc : ContDiff ℝ 2 V := hβ.smul hV
  have ac : ContDiff ℝ 2 a := hβ.mul ha
  have zc : ContDiff ℝ 1 Z := contDiff_iff_contDiffAt.mpr (fun _ => cartesian_laplacian_c1_at hi.contDiffAt)
  have fc : ContDiff ℝ 1 Φ := (hη.of_le (by decide)).mul zc
  have pc : ContDiff ℝ 1 P := contDiff_iff_contDiffAt.mpr fun x =>
    poloidal_transport_regularity (vc.contDiffAt.of_le (by decide)) (ac.contDiffAt.of_le (by decide)) (hi.contDiffAt.of_le (by decide))
  have cc : Continuous C := ((fc.continuous_fderiv (by decide)).clm_apply A.normal_continuous).sub
    ((A.normal_continuous.inner vc.continuous).mul zc.continuous)
  have eZ {x : E 5} (hx : x ∈ closure G) : Z =ᶠ[𝓝 x] z :=
    (eventually_eventually_nhds.mpr (ei hx)).mono (fun _ h => cartesian_laplacian_congr_near h)
  have eΦ {x : E 5} (hx : x ∈ closure G) : Φ =ᶠ[𝓝 x] (fun y => d.eta t y*z y) := by
    filter_upwards [eZ hx] with y hy using congrArg (d.eta t y*·) hy
  have eP {x : E 5} (hx : x ∈ frontier G) : P =ᶠ[𝓝 x] poloidalTransport (d.liftedVelocity t) (d.a t) I := by
    filter_upwards [one x hx,eventually_eventually_nhds.mpr (ei (frontier_subset_closure hx))] with y h₁ h₂
    change i =ᶠ[𝓝 y] I at h₂
    dsimp only [P,V,a]
    rw [poloidal_transport_scale,h₁,one_mul]
    dsimp only [poloidalTransport]; rw [h₂.fderiv_eq,h₂.eq_of_nhds]
  have sameV {x : E 5} (hx : x ∈ frontier G) : V x = d.liftedVelocity t x := by
    dsimp only [V]; rw [(one x hx).eq_of_nhds,one_smul]
  have trace {x : E 5} (hx : x ∈ frontier G) : Φ x = U x+P x ∧ fderiv ℝ Φ x = fderiv ℝ U x+fderiv ℝ P x := by
    have j := d.conductor_current_first_jet geo hp ht hx (wreg.joint t ht _ (frontier_subset_closure hx))
      (hη.contDiffAt.of_le (by decide)) (hV.contDiffAt.of_le (by decide)) (ha.contDiffAt.of_le (by decide))
    have cl := frontier_subset_closure hx
    have eq : (fun y => U y+P y) =ᶠ[𝓝 x] fun y => Ut y+poloidalTransport (d.liftedVelocity t) (d.a t) I y := by
      filter_upwards [et cl,eP hx] with y hy hz using congrArg₂ (·+·) hy hz
    refine ⟨(eΦ cl).eq_of_nhds.trans (j.1.trans eq.eq_of_nhds.symm),?_⟩
    exact (eΦ cl).fderiv_eq.trans (j.2.trans (eq.fderiv_eq.symm.trans
      (fderiv_fun_add (hU.differentiable (by decide) x) (pc.differentiable (by decide) x))))
  refine ⟨e,C,he,out,cc,?_,?_⟩
  · intro x hx
    have cl := frontier_subset_closure hx
    change fderiv ℝ Φ x (A.normal x)-inner ℝ (A.normal x) (V x)*Z x = _
    rw [(eΦ cl).fderiv_eq,fderiv_fun_mul (hη.differentiable (by decide) x)
      ((cartesian_laplacian_c1_at (wreg.joint t ht x cl).point.spatial).differentiableAt_one),
      add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,sameV hx,(eZ cl).eq_of_nhds]
    ring
  intro f data h hreg harm
  have hr : ContDiff ℝ 2 h := hreg.of_le (by simp)
  have sa : tsupport a ⊆ K := tsupport_mul_subset_left
  have sv (j : Fin 5) : tsupport (fun x => V x j) ⊆ K := tsupport_mul_subset_left (f := β) (g := fun x => d.liftedVelocity t x j)
  let ν : Measure (E 5) := A.measure
  let Q (x : E 5) := fderiv ℝ h x (A.normal x)
  let Nu (x : E 5) := fderiv ℝ U x (A.normal x)
  let Np (x : E 5) := fderiv ℝ P x (A.normal x)-inner ℝ (A.normal x) (V x)*Z x
  let R := poloidalLaplacianForcing V a e
  have qc : Continuous Q := (hr.continuous_fderiv (by decide)).clm_apply A.normal_continuous
  have nc : Continuous Nu := (hU.continuous_fderiv (by decide)).clm_apply A.normal_continuous
  have np : Continuous Np := ((pc.continuous_fderiv (by decide)).clm_apply A.normal_continuous).sub
    ((A.normal_continuous.inner vc.continuous).mul zc.continuous)
  have htime := d.harmonic_wall_time_pair geo A hm htr hv wreg.parabolic
    (fun s hs x hx => (wreg.joint s hs x (frontier_subset_closure hx)).point.lower) far ht hreg harm
  have tzero : (∫ x, h x*Nu x-U x*Q x ∂ν) = 0 := by
    rw [integral_sub (f := fun x => h x*Nu x) (g := fun x => U x*Q x) (A.integrable_continuous hb (hr.continuous.mul nc))
      (A.integrable_continuous hb (hU.continuous.mul qc)),sub_eq_zero]
    refine (integral_congr_ae (A.carried.mono (fun x hx => ?_))).trans (htime.trans (integral_congr_ae (A.carried.mono (fun x hx => ?_))))
    · exact congrArg (h x*·) (congrArg (fun L : E 5 →L[ℝ] ℝ => L (A.normal x)) (et (frontier_subset_closure hx)).fderiv_eq)
    · exact congrArg (·*Q x) (et (frontier_subset_closure hx)).eq_of_nhds.symm
  have tr := A.exterior_transport_pair ho hb hi he ac vc hr hk sa sv (fun _ hx => (jets hx).1) (fun _ hx => (jets hx).2)
    (fun x hxD hxK => (cartesian_laplacian_congr_near (out x ⟨hxK,hxD⟩)).trans (hv t ht.le x hxD)) harm.harmonic
  have cut : (∫ x in D, h x*R x) = ∫ x in K ∩ D, h x*R x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero od.measurableSet inter_subset_right
    intro x hx
    have outK : x ∉ K := fun hxK => hx.2 ⟨hxK,hx.1⟩
    rw [show R x = 0 from poloidal_forcing_zero_off (fun j hs => outK (sv j hs)) (fun hs => outK (sa hs)),mul_zero]
  change (∫ x in D, h x*R x) = ∫ x, h x*Np x-P x*Q x ∂ν at tr
  rw [←cut,tr,←zero_add (∫ x, h x*Np x-P x*Q x ∂ν),←tzero,
    ←integral_add (f := fun x => h x*Nu x-U x*Q x) (g := fun x => h x*Np x-P x*Q x)
      (A.integrable_continuous hb ((hr.continuous.mul nc).sub (hU.continuous.mul qc)))
      (A.integrable_continuous hb ((hr.continuous.mul np).sub (pc.continuous.mul qc)))]
  rw [←integral_sub (f := fun x => h x*C x) (g := fun x => f x*Q x) (A.integrable_continuous hb (hr.continuous.mul cc))
    (A.integrable_continuous hb (f.continuous.mul qc))]
  apply integral_congr_ae (A.carried.mono _)
  intro x hx
  have ef : f x = Φ x := (data hx).trans (eΦ (frontier_subset_closure hx)).eq_of_nhds.symm
  dsimp only [C,Nu,Np]
  rw [ef,(trace hx).1,(trace hx).2,add_apply]; ring

end Cowling
