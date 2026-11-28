module

public import Cowling.WeakGlobalExistence
public import Cowling.WeakConductorEvolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- Solenoidal fields perpendicular to the magnetic curl graph vanish inside
the conductor. Compactly supported tests can be projected without changing their curl. -/
theorem graph_orthogonal_vanishes_inside {G : Set (E 3)} (hG : IsOpen G) {b : Field}
    (hb : Solenoidal b) (horth : b ∈ (graphMagnetic G).rangeᗮ) :
    ∀ᵐ x ∂volume, x ∈ G → b x = 0 := by
  have hcoord (i : Fin 3) : ∀ᵐ x ∂volume, x ∈ G → b x i = 0 := by
    apply hG.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).comp_memLp b).locallyIntegrable (by norm_num) |>.locallyIntegrableOn _)
    intro g hg hk hs
    let v : Test (E 3) := ⟨fun x => g x • EuclideanSpace.single i (1:ℝ),hg.smul contDiff_const,hk.smul_right,subset_univ _⟩
    have hz : ∀ᵐ x ∂volume.restrict Gᶜ, curl3 v x = 0 := by
      filter_upwards [ae_restrict_mem hG.measurableSet.compl] with x hx
      have hnear : (v : E 3 → E 3) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))] with y hy
        change g y • (EuclideanSpace.single i (1:ℝ) : E 3) = 0
        simp [hy]
      exact (curl3_congr_near hnear).trans (by simp [curl3,spatialPartial])
    obtain ⟨F,hF,hp⟩ := solenoidal_faraday_test v hz
    have hmem : F ∈ (graphMagnetic G).range := ⟨faradayGraphTest hF,rfl⟩
    have ho : inner ℝ b (testField v) = 0 := (hp b hb).symm.trans ((real_inner_comm F b).trans (horth F hmem))
    rw [←integral_against_test] at ho
    change (∫ x, g x • b x i) = 0
    simpa only [v,TestFunction.coe_mk,real_inner_smul_right,EuclideanSpace.inner_single_right,one_mul,
      RCLike.star_def,conj_trivial,smul_eq_mul] using ho
  filter_upwards [ae_all_iff.mpr hcoord] with x hx h
  ext i
  exact hx i h

/-- Every solenoidal finite-energy field supported in the closed conductor is
a magnetic-norm limit of global graph fields. Tangential interface jumps are allowed. -/
theorem supported_solenoidal_in_graph_closure {G : Set (E 3)} (hG : IsOpen G) {b : Field}
    (hb : Solenoidal b) (hs : ∀ᵐ x ∂volume.restrict Gᶜ, b x = 0) :
    b ∈ closure (range (graphMagnetic G)) := by
  let K := (graphMagnetic G).range
  change b ∈ K.topologicalClosure
  rw [←K.orthogonal_orthogonal_eq_closure]
  intro q hq
  let : CompleteSpace solenoidalSpace := isClosed_solenoidalSpace.completeSpace_coe
  let p := solenoidalSpace.starProjection q
  have hp : Solenoidal p := (mem_solenoidalSpace _).mp (solenoidalSpace.orthogonalProjectionOnto q).property
  have hpair {F : Field} (hF : Solenoidal F) : inner ℝ F p = inner ℝ F q := by
    change inner ℝ F (solenoidalSpace.starProjection q) = _
    rw [←solenoidalSpace.inner_starProjection_left_eq_right,
      solenoidalSpace.starProjection_eq_self_iff.mpr ((mem_solenoidalSpace F).mpr hF)]
  have ho : p ∈ Kᗮ := by
    intro F hf
    obtain ⟨u,rfl⟩ := hf
    exact (hpair (faradayGraph_pair u).solenoidal).trans (hq _ (LinearMap.mem_range_self _ _))
  have hi := graph_orthogonal_vanishes_inside hG hp ho
  rw [real_inner_comm b q,←hpair hb,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hi,(ae_restrict_iff' hG.measurableSet.compl).mp hs] with x hin hout
  by_cases hx : x ∈ G
  · simp [hin hx]
  · simp [hout hx]

/-- Matching any graph field throughout open vacuum suffices for a compatible
magnetic datum to belong to the closure, since the remaining field lies in the conductor. -/
theorem vacuum_match_in_graph_closure {G : Set (E 3)} (geo : Geometry G) {b F J : Field}
    (hb : Solenoidal b) (hg : CurlGraph G F J)
    (hm : ∀ᵐ x ∂volume, x ∈ (closure G)ᶜ → b x = F x) : b ∈ closure (range (graphMagnetic G)) := by
  let K := (graphMagnetic G).range.topologicalClosure
  have hsol : Solenoidal (b-F) := (mem_solenoidalSpace _).mp
    (solenoidalSpace.sub_mem ((mem_solenoidalSpace _).mpr hb) ((mem_solenoidalSpace _).mpr hg.solenoidal))
  have hz : ∀ᵐ x ∂volume.restrict Gᶜ, (b-F) x = 0 := by
    have hfr : ∀ᵐ x ∂volume, x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
    filter_upwards [ae_restrict_of_ae (s := Gᶜ) (Lp.coeFn_sub b F),ae_restrict_of_ae (s := Gᶜ) hm,
      ae_restrict_of_ae (s := Gᶜ) hfr,ae_restrict_mem geo.isOpen.measurableSet.compl] with x hx h hfr' hG
    have hv : x ∈ (closure G)ᶜ := fun hcl => hfr' (geo.isOpen.frontier_eq.symm ▸ ⟨hcl,hG⟩)
    change (b-F : Field) x = 0
    rw [hx,Pi.sub_apply,h hv,sub_self]
  have hdiff : b-F ∈ K := supported_solenoidal_in_graph_closure geo.isOpen hsol hz
  have hbase : F ∈ K := (graphMagnetic G).range.le_topologicalClosure ⟨faradayGraphTest hg,rfl⟩
  change b ∈ K
  simpa only [sub_add_cancel] using K.add_mem hdiff hbase

end Cowling.Weak
