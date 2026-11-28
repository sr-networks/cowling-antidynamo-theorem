module
public import Cowling.WeakVariationalTorsion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Classical
open scoped Topology

namespace Cowling.Weak

def toroidalCavities {G : Set (E 3)} (geo : Geometry G) :=
  geo.finiteVacuum.toFinset.filter isToroidalCavity

theorem mem_toroidalCavities {G D : Set (E 3)} (geo : Geometry G) :
    D ∈ toroidalCavities geo ↔ D ∈ vacuumComponents G ∧ isToroidalCavity D := by
  simp [toroidalCavities]

/-- If the field vanishes in each absorbing vacuum component, its essential
support lies in the bounded union of the conductor and the toroidal cavities. -/
theorem cavity_union_support {G : Set (E 3)} (geo : Geometry G) (v : Field)
    (hv : ∀ {D}, D ∈ vacuumComponents G → ¬isToroidalCavity D → ∀ᵐ x ∂volume, x ∈ D → v x = 0) :
    ∀ᵐ x ∂volume, x ∉ G ∪ ⋃ D ∈ toroidalCavities geo, D → v x = 0 := by
  have hall : ∀ᵐ x ∂volume, ∀ D ∈ vacuumComponents G, ¬isToroidalCavity D → x ∈ D → v x = 0 := by
    apply (ae_ball_iff geo.finiteVacuum.countable).mpr
    intro D hD; by_cases h : isToroidalCavity D
    · exact ae_of_all _ (fun _ hn => False.elim (hn h))
    · exact (hv hD h).mono (fun _ hh _ => hh)
  have hfr : ∀ᵐ x ∂volume, x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  filter_upwards [hall,hfr] with x hx hb hn
  have hG : x ∉ G := fun h => hn (Or.inl h)
  have hO : x ∈ (closure G)ᶜ := fun h => hb (geo.isOpen.frontier_eq.symm ▸ ⟨h,hG⟩)
  let D := connectedComponentIn (closure G)ᶜ x
  have hD : D ∈ vacuumComponents G := ⟨x,hO,rfl⟩
  have hmem : x ∈ D := mem_connectedComponentIn hO
  exact hx D hD (fun hh => hn (Or.inr (mem_iUnion₂.mpr ⟨D,(mem_toroidalCavities geo).mpr ⟨hD,hh⟩,hmem⟩))) hmem

/-- The support of any physical toroidal graph field lies in the bounded union
of the conductor and its off-axis cavities, up to a set of volume zero. -/
theorem toroidal_graph_support {G : Set (E 3)} (geo : Geometry G) {v k : Field}
    (hg : CurlGraph G v k) (ha : Axisymmetric v) (ht : azimuthalProjection v = v) :
    ∀ᵐ x ∂volume, x ∉ G ∪ ⋃ D ∈ toroidalCavities geo, D → v x = 0 := by
  have hv {D} (hD : D ∈ vacuumComponents G) (hn : ¬isToroidalCavity D) :
      ∀ᵐ x ∂volume, x ∈ D → v x = 0 := by
    have ho := (vacuumComponent_open_disjoint hD).1
    have hxaxis : ∃ x ∈ D, rhoSquared3 x = 0 := by
      by_cases hb : Bornology.IsBounded D
      · by_contra! hh; exact hn ⟨hb,hh⟩
      · exact unbounded_vacuum_meets_axis geo.bounded hD hb
    obtain ⟨x,_,rfl⟩ := hD
    obtain ⟨a,h,_,hz⟩ := vacuum_circulation_constant ho isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (vacuumInitial_of_graph geo.isOpen.measurableSet hg) ha
    rw [hz hxaxis] at h
    apply (ae_restrict_iff' ho.measurableSet).mp
    have hproj := azimuthalProjection_ae v
    rw [ht] at hproj
    filter_upwards [ae_restrict_of_ae hproj,h] with y hy hzero
    rw [hy,azimuthalPart,hzero,zero_smul]
  exact cavity_union_support geo v hv

/-- The angular coefficient recovers a toroidal field whose support lies in
a bounded measurable region. -/
theorem bounded_angular_recovery {U : Set (E 3)} (hU : MeasurableSet U) (hb : Bornology.IsBounded U)
    {w : ScalarField} {v : Field} (hw : w =ᵐ[volume] fun x => angularCoefficient x (v x))
    (ht : azimuthalProjection v = v) (hz : ∀ᵐ x ∂volume, x ∉ U → v x = 0) :
    boundedAzimuthalLift hU hb w = v := by
  apply Lp.ext
  have hv := azimuthalProjection_ae v
  rw [ht] at hv
  filter_upwards [boundedAzimuthalLift_ae hU hb w,hw,hv,hz] with x hx hy hpart hzero
  by_cases h : x ∈ U
  · rw [hx,indicator_of_mem h,hy,←azimuthalPart_eq_generator,←hpart]
  · rw [hx,indicator_of_notMem h,hzero h]

/-- One bounded linear operator recovers every axisymmetric toroidal graph
field from its current on the fixed geometry. -/
theorem geometry_toroidal_current_recovery {G : Set (E 3)} (geo : Geometry G) :
    ∃ P : Field →L[ℝ] Field, ∀ {v k}, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v → P k = v := by
  let s := toroidalCavities geo
  let U := G ∪ ⋃ D ∈ s, D
  have hcomp {D} (h : D ∈ s) := (mem_toroidalCavities geo).mp h
  have hU : MeasurableSet U := (geo.isOpen.union (isOpen_biUnion (fun D h => (vacuumComponent_open_disjoint (hcomp h).1).1))).measurableSet
  have hb : Bornology.IsBounded U := geo.bounded.union ((Bornology.isBounded_biUnion_finset s).mpr (fun D h => (hcomp h).2.1))
  obtain ⟨A,_,hA⟩ := angular_current_operator G
  exact ⟨(boundedAzimuthalLift hU hb).comp (A.comp (physicalComponent 2)),fun hg ha ht =>
    bounded_angular_recovery hU hb (hA hg ha) ht (toroidal_graph_support geo hg ha ht)⟩

def regionUnit (D : Set (E 3)) : ScalarField :=
  if h : MeasurableSet D ∧ volume D ≠ ⊤ then
    (memLp_indicator_const 2 h.1.nullMeasurableSet (1:ℝ) (Or.inr h.2)).toLp _ else 0

theorem regionUnit_pair {D : Set (E 3)} (hm : MeasurableSet D) (hf : volume D ≠ ⊤) (q : ScalarField) :
    inner ℝ q (regionUnit D) = ∫ x in D, q x := by
  have h := (memLp_indicator_const 2 hm.nullMeasurableSet (1:ℝ) (Or.inr hf)).coeFn_toLp
  rw [regionUnit,dite_eq_left ⟨hm,hf⟩,L2.inner_def,←integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases hh : x ∈ D <;> simp [hx,hh]

set_option maxHeartbeats 700000 in
/-- A coercive diffusion operator on currents admits a torsion profile with any
prescribed total conormal on each toroidal cavity. The variational identity
holds on the full toroidal curl graph. -/
theorem geometry_coercive_variational_flux {G : Set (E 3)} (geo : Geometry G)
    (M : Field →L[ℝ] Field) {a : ℝ} (ha₀ : 0 < a)
    (hM : ∀ j, a*‖j‖*‖j‖ ≤ inner ℝ j (M j))
    (source : ℝ) (flux : Set (E 3) → ℝ) :
    ∃ b j : Field, CurlGraph G b j ∧ Axisymmetric b ∧ azimuthalProjection b = b ∧
      ∀ v k : Field, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v →
        inner ℝ k (M j) = source*(∫ x in G, angularCoefficient x (v x))+
          ∑ D ∈ toroidalCavities geo, flux D*normalizedCavityMoment D v := by
  let s := toroidalCavities geo
  let U := G ∪ ⋃ D ∈ s, D
  have hcomp {D} (h : D ∈ s) := (mem_toroidalCavities geo).mp h
  have hU : MeasurableSet U := (geo.isOpen.union (isOpen_biUnion (fun D h => (vacuumComponent_open_disjoint (hcomp h).1).1))).measurableSet
  have hbU : Bornology.IsBounded U := geo.bounded.union ((Bornology.isBounded_biUnion_finset s).mpr (fun D h => (hcomp h).2.1))
  obtain ⟨L,_,hL⟩ := angular_current_operator G
  let A := L.comp (physicalComponent 2)
  let P := (boundedAzimuthalLift hU hbU).comp A
  let pairMap := P.prod (ContinuousLinearMap.id ℝ Field)
  let S := (curlGraphSubmodule G).comap pairMap.toLinearMap ⊓ axisymmetricSubmodule.comap P.toLinearMap
  have hclosed : IsClosed (S : Set Field) :=
    ((isClosed_curlGraph G).preimage pairMap.continuous).inter (axisymmetric_closed.preimage P.continuous)
  have : CompleteSpace S := hclosed.completeSpace_coe
  let F := source • regionUnit G + ∑ D ∈ s, (flux D/cavityCapacity D) • regionUnit D
  let T := S.orthogonalProjectionOnto.comp (M.comp S.subtypeL)
  let form := (innerSL ℝ).comp T
  have hform (u v : S) : form u v = inner ℝ (v : Field) (M u) := by
    change inner ℝ (S.starProjection (M u)) (v : Field) = _
    rw [S.inner_starProjection_left_eq_right,S.starProjection_eq_self_iff.mpr v.property,real_inner_comm]
  have hc : IsCoercive form := ⟨a,ha₀,fun u => (hM u).trans_eq (hform u u).symm⟩
  let target := S.orthogonalProjectionOnto (A.adjoint F)
  let u := hc.continuousLinearEquivOfBilin.symm target
  let j : Field := u.val
  have hj : j ∈ S := u.property
  refine ⟨P j,j,hj.1,hj.2,?_,?_⟩
  · apply Lp.ext
    filter_upwards [azimuthalProjection_ae (P j),boundedAzimuthalLift_ae hU hbU (A j)] with x hx hy
    change P j x = _ at hy
    rw [hx,hy]; by_cases h : x ∈ U
    · rw [indicator_of_mem h,generator_azimuthal_fixed]
    · rw [indicator_of_notMem h]; simp [azimuthalPart,toroidalAmplitude]
  · intro v k hg ha ht
    have hrec := hL hg ha
    change A k =ᵐ[volume] _ at hrec
    have hpk : P k = v := bounded_angular_recovery hU hbU hrec ht (toroidal_graph_support geo hg ha ht)
    have hs : k ∈ S := ⟨show CurlGraph G (P k) k by rwa [hpk],show Axisymmetric (P k) by rwa [hpk]⟩
    have hG : inner ℝ (A k) (regionUnit G) = ∫ x in G, angularCoefficient x (v x) :=
      (regionUnit_pair geo.isOpen.measurableSet geo.bounded.measure_lt_top.ne _).trans (integral_congr_ae (ae_restrict_of_ae hrec))
    have hD (D) (hd : D ∈ s) : inner ℝ (A k) (regionUnit D) = cavityMoment D v := by
      obtain ⟨hcomp,htor⟩ := hcomp hd
      rw [regionUnit_pair (vacuumComponent_open_disjoint hcomp).1.measurableSet htor.1.measure_lt_top.ne,cavityMoment]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := D) hrec] with x hx
      rw [hx,inner_unitCavityField]; rfl
    have hsolve := hc.continuousLinearEquivOfBilin_apply u (⟨k,hs⟩ : S)
    rw [hform] at hsolve
    have hvalue : hc.continuousLinearEquivOfBilin u = target := hc.continuousLinearEquivOfBilin.apply_symm_apply _
    rw [hvalue] at hsolve
    change inner ℝ (S.starProjection (A.adjoint F)) k = inner ℝ k (M j) at hsolve
    have hrep : inner ℝ k (M j) = inner ℝ (A k) F := by
      rw [←hsolve,S.inner_starProjection_left_eq_right,S.starProjection_eq_self_iff.mpr hs]
      exact (real_inner_comm ..).trans (ContinuousLinearMap.adjoint_inner_right A k F)
    rw [hrep]
    dsimp only [F]; rw [inner_add_right,real_inner_smul_right,hG,inner_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D hd; rw [real_inner_smul_right,hD D hd,normalizedCavityMoment]; ring

/-- Unit diffusivity gives the prescribed-flux profile for the unweighted physical graph. -/
theorem geometry_prescribed_variational_flux {G : Set (E 3)} (geo : Geometry G)
    (source : ℝ) (flux : Set (E 3) → ℝ) :
    ∃ b j : Field, CurlGraph G b j ∧ Axisymmetric b ∧ azimuthalProjection b = b ∧
      ∀ v k : Field, CurlGraph G v k → Axisymmetric v → azimuthalProjection v = v →
        inner ℝ k j = source*(∫ x in G, angularCoefficient x (v x))+
          ∑ D ∈ toroidalCavities geo, flux D*normalizedCavityMoment D v :=
  geometry_coercive_variational_flux geo (ContinuousLinearMap.id ℝ Field) zero_lt_one
    (fun j => by simp [pow_two]) source flux

end Cowling.Weak
