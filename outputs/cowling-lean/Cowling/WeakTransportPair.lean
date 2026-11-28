module

public import Cowling.WeakTransportProbes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

theorem poloidal_conductor_iff {G : Set (E 3)} (geo : Geometry G) {x : E 3} (hr : 0 < (radiusHeight x).1) :
    radiusHeight x ∈ poloidalConductor G ↔ x ∈ G := by
  have hρ : (radiusHeight x).1^2 = rhoSquared3 x := Real.sq_sqrt (rhoSquared3_nonneg x)
  change (radiusHeight x ∈ meridianHalf ∧ meridianSection ((radiusHeight x).1^2,x 2) ∈ G) ↔ _
  rw [hρ,and_iff_right (show radiusHeight x ∈ meridianHalf from hr)]
  exact squareCoordinates_mem_conductor geo x

/-- The physical weak equation tested on the weighted positive excess absorbs
arbitrary bounded meridional velocity. The global Dirichlet form retains
every conductor interface and all components of the vacuum. -/
theorem poloidal_transport_pair_estimate {G : Set (E 3)} (geo : Geometry G)
    (c : Coefficients) (t : ℝ) (b j e : Field) (u H : poloidalEnergySpace) (g : MeridianL2)
    (w : PoloidalDiffusionScale) {a L R d rate s m : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (ht : 0 ≤ rate) (hm : 0 ≤ m)
    (hR : ∀ x ∈ G, (radiusHeight x).1 ≤ R) (hu : cylindricalCurl u = meridionalProjection b)
    (hH : ∀ᵐ y ∂volume.restrict meridianHalf, 0 ≤ H.val 2 y)
    (hg : ∀ᵐ x ∂volume, let y := radiusHeight x
      g y = (poloidalConductor G).indicator (fun z => z.1/a*poloidalBarrierLoad L rate H.val z) y)
    (he : e =ᵐ[volume] G.indicator (fun x => cross3 (c.velocity t x) (b x)-c.eta (t,x) • j x))
    (hc : ∀ᵐ x ∂volume.restrict G, c.eta (t,x)*(w.value (squareCoordinates x))^2 = d ∧
      |c.a (t,x)| ≤ L ∧ |c.vz (t,x)| ≤ L) :
    let p := positivePoloidalJet (s • u.val-m • H.val)
    let S := w.pivotMap G
    let F := conductorProbeLift geo.isOpen.measurableSet
    let P := poloidalRestriction geo p
    let Q := poloidalRestriction geo H.val
    s*inner ℝ (F (S (S P))) e+(d*s)*inner ℝ j (F P)+(rate*m)*inner ℝ (S P) (S Q) ≤
      a*(2*Real.pi)*poloidalJetPair p p+(m*a)*(2*Real.pi)*inner ℝ g (p 2)+poloidalTransportCost a L R*‖S P‖^2 := by
  let p := positivePoloidalJet (s • u.val-m • H.val)
  let S := w.pivotMap G
  let F := conductorProbeLift geo.isOpen.measurableSet
  let P := poloidalRestriction geo p
  let Q := poloidalRestriction geo H.val
  let C := poloidalTransportCost a L R
  let X := fun x : E 3 => inner ℝ (F (S (S P)) x) (e x)
  let Y := fun x : E 3 => inner ℝ (j x) (F P x)
  let Z := fun x : E 3 => inner ℝ (F (S P) x) (F (S Q) x)
  let N := fun x : E 3 => ‖F (S P) x‖^2
  obtain ⟨hjet,hjetI,hjet₀⟩ := jet_energy_density p
  obtain ⟨hgi,hgI⟩ := meridian_pair_integral g (p 2)
  have hni : Integrable N := (memLp_two_iff_integrable_sq_norm (Lp.memLp (F (S P))).aestronglyMeasurable).mp (Lp.memLp _)
  have hiX : Integrable X := L2.integrable_inner _ _
  have hiY : Integrable Y := L2.integrable_inner _ _
  have hiZ : Integrable Z := L2.integrable_inner _ _
  have hI (f g h : E 3 → ℝ) (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (k l n : ℝ) :
      Integrable (fun x => k*f x+l*g x+n*h x) ∧
      (∫ x, k*f x+l*g x+n*h x) = k*(∫ x, f x)+l*(∫ x, g x)+n*(∫ x, h x) := by
    refine ⟨((hf.const_mul _).add (hg.const_mul _)).add (hh.const_mul _),?_⟩
    rw [integral_add (f := fun x => k*f x+l*g x) ((hf.const_mul k).add (hg.const_mul l)) (hh.const_mul n),
      integral_add (hf.const_mul k) (hg.const_mul l),integral_const_mul,integral_const_mul,integral_const_mul]
  have hA := hI X Y Z hiX hiY hiZ s (d*s) (rate*m)
  have hB := hI (jetEnergyDensity p) (meridianPairDensity g (p 2)) N hjet hgi hni a (m*a) C
  have hh : (∫ x, s*X x+(d*s)*Y x+(rate*m)*Z x) ≤
      ∫ x, a*jetEnergyDensity p x+(m*a)*meridianPairDensity g (p 2) x+C*N x := by
    apply integral_mono_ae hA.1 hB.1
    filter_upwards [he,hg,weighted_poloidal_probes geo w p,weighted_poloidal_probes geo w H.val,
      (ae_restrict_iff' geo.isOpen.measurableSet).mp hc,recovered_poloidal_moments hu,radiusHeight_quasi.ae hH,
      radiusHeight_quasi.ae (positive_poloidal_drift_split u.val H.val s m),
      radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x he' hg' hp hQ hc' hb hH' hsp hpos
    let y := radiusHeight x
    let W := w.value (squareCoordinates x)
    have hr : 0 < y.1 := hpos
    have hw : W ∈ Icc (0:ℝ) 1 := ⟨(w.bounds _).1.le,(w.bounds _).2⟩
    obtain ⟨hp₀,hp₁,hp₂⟩ := hp
    obtain ⟨hQ₀,hQ₁,_⟩ := hQ
    change F P x = _ at hp₀
    change F (S P) x = W • F P x at hp₁
    change F (S (S P)) x = W^2 • F P x at hp₂
    change F Q x = _ at hQ₀
    change F (S Q) x = W • F Q x at hQ₁
    change g y = _ at hg'
    dsimp only [X,Y,Z,N]
    rw [hp₂,hp₁,hQ₁,hp₀,hQ₀,he']
    by_cases hx : x ∈ G
    · simp only [indicator_of_mem hx]
      obtain ⟨hd,hb',hv⟩ := hc' hx
      have hmem := (poloidal_conductor_iff geo hr).mpr hx
      rw [indicator_of_mem hmem] at hg'
      have hjE : jetEnergyDensity p x = ((p 0 y)^2+(p 1 y)^2+(p 2 y)^2)/y.1 := by
        simp only [jetEnergyDensity,Fin.sum_univ_three,meridianPairDensity,y]; ring
      have hgE : a*meridianPairDensity g (p 2) x = p 2 y*poloidalBarrierLoad L rate H.val y := by
        change a*(g y*p 2 y/y.1) = _
        change g y = y.1/a*poloidalBarrierLoad L rate H.val y at hg'
        rw [hg']; field_simp [ha.ne',hr.ne']
      have hsq := poloidal_test_inner p p x W hr
      rw [real_inner_self_eq_norm_sq] at hsq
      rw [poloidal_test_emf c t x (b x) (j x) p u.val W d s hr hd hb.1 hb.2,poloidal_test_inner p H.val x W hr,hsq,hjE,
        mul_assoc m a (meridianPairDensity g (p 2) x),hgE]
      have h := poloidal_excess_transport ha hL hr (hR x hx) hw hb' hv ht hm
        (fun i => u.val i y) (fun i => H.val i y) (fun i => p i y) hH' hsp.1 hsp.2
      dsimp only [poloidalBarrierLoad,C]
      convert h using 1 <;> ring
    · have hmem : y ∉ poloidalConductor G := mt (poloidal_conductor_iff geo hr).mp hx
      rw [indicator_of_notMem hmem] at hg'
      have hgz : meridianPairDensity g (p 2) x = 0 := by change g y*p 2 y/y.1 = 0; rw [hg']; simp
      simp only [indicator_of_notMem hx,smul_zero,inner_zero_right,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
        mul_zero,add_zero,hgz]
      exact mul_nonneg ha.le (hjet₀ x)
  rw [hA.2,hB.2,hgI,hjetI] at hh
  have hZ : (∫ x, Z x) = inner ℝ (S P) (S Q) := (L2.inner_def _ _).symm.trans (F.inner_map_map ..)
  have hN : (∫ x, N x) = ‖S P‖^2 := by change (∫ x, ‖F (S P) x‖^2) = _; rw [field_energy_integral,F.norm_map]
  rw [hZ,hN] at hh
  change s*inner ℝ (F (S (S P))) e+(d*s)*inner ℝ j (F P)+(rate*m)*inner ℝ (S P) (S Q) ≤ _
  simpa only [X,Y,←L2.inner_def,mul_assoc] using hh

end Cowling.Weak
