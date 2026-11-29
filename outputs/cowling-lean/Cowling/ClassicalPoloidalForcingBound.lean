module

public import Cowling.ClassicalUniformExtension
public import Cowling.ClassicalTransportRepresentative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The potential and its first two spatial derivatives are evaluated
on the specified side of a conductor wall. -/
def poloidalPotentialJet {n : ℕ} (w : E n → ℝ) (x : E n) : ℝ :=
  |w x|+(∑ i, |spatialPartial i w x|)+∑ j, ∑ i, |spatialPartial i (spatialPartial j w) x|

theorem poloidal_potential_jet_nonneg {n : ℕ} (w : E n → ℝ) (x : E n) : 0 ≤ poloidalPotentialJet w x := by
  unfold poloidalPotentialJet
  positivity

theorem poloidal_potential_jet_continuousAt {n : ℕ} {w : E n → ℝ} {x : E n} (hw : ContDiffAt ℝ 2 w x) :
    ContinuousAt (poloidalPotentialJet w) x := by
  have hp (i : Fin n) := cartesian_partial_regular hw (m := 1) (by decide) i
  have hpp (i j : Fin n) := (cartesian_partial_regular (hp j) (m := 0) (by decide) i).continuousAt
  exact (hw.continuousAt.abs.add (tendsto_finsetSum _ (fun i _ => (hp i).continuousAt.abs))).add
    (tendsto_finsetSum _ (fun j _ => tendsto_finsetSum _ (fun i _ => (hpp i j).abs)))

theorem poloidal_potential_jet_continuous {n : ℕ} {w : E n → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (poloidalPotentialJet w) := continuous_iff_continuousAt.mpr (fun _ => poloidal_potential_jet_continuousAt hw.contDiffAt)

theorem poloidal_potential_jet_congr {n : ℕ} {w u : E n → ℝ} {x : E n} (h : w =ᶠ[𝓝 x] u) :
    poloidalPotentialJet w x = poloidalPotentialJet u x := by
  simp only [poloidalPotentialJet,h.eq_of_nhds,fun i => (cartesian_partial_congr_near h i).eq_of_nhds,
    fun i j => (cartesian_partial_congr_near (cartesian_partial_congr_near h j) i).eq_of_nhds]

/-- The poloidal volume forcing is bounded pointwise by the potential
through order two and the spatial coefficient bound. -/
theorem poloidal_forcing_pointwise {n : ℕ} {V : E n → E n} {a w : E n → ℝ} {x : E n} {M : ℝ}
    (hM : 0 ≤ M) (hV : ∀ j, CoordinateC2BoundAt (fun y => V y j) x M) (ha : CoordinateC2BoundAt a x M) :
    |poloidalLaplacianForcing V a w x| ≤ (6+3*(n:ℝ))*M*poloidalPotentialJet w x := by
  let P := ∑ i, |spatialPartial i w x|
  let H := ∑ j, ∑ i, |spatialPartial i (spatialPartial j w) x|
  let J := poloidalPotentialJet w x
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hJ : J = |w x|+P+H := rfl
  have h0 : |w x| ≤ J := by linarith only [hP,hH,hJ]
  have hp : P ≤ J := by linarith only [abs_nonneg (w x),hH,hJ]
  have hh : H ≤ J := by linarith only [abs_nonneg (w x),hP,hJ]
  have hnm : 0 ≤ (n:ℝ)*M := by positivity
  have hlap {f : E n → ℝ} (h : CoordinateC2BoundAt f x M) : |laplacian f x| ≤ (n:ℝ)*M := by
    calc |laplacian f x| ≤ ∑ i, |spatialPartial i (spatialPartial i f) x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum (fun i _ => h.2.2 i i)
         _ = _ := by simp
  have hdot {f g : E n → ℝ} (h : CoordinateC2BoundAt f x M) :
      |dot (gradient f x) (gradient g x)| ≤ M*∑ i, |spatialPartial i g x| := by
    calc |dot (gradient f x) (gradient g x)| ≤ ∑ i, |spatialPartial i f x*spatialPartial i g x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ i, M*|spatialPartial i g x| := Finset.sum_le_sum (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (abs_nonneg _))
         _ = _ := (Finset.mul_sum ..).symm
  let X := ∑ j, dot (gradient (fun y => V y j) x) (gradient (spatialPartial j w) x)
  let Y := ∑ j, spatialPartial j w x*laplacian (fun y => V y j) x
  let Z := dot (gradient a x) (gradient w x)
  have hX : |X| ≤ M*J := by
    calc |X| ≤ ∑ j, |dot (gradient (fun y => V y j) x) (gradient (spatialPartial j w) x)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ j, M*∑ i, |spatialPartial i (spatialPartial j w) x| := Finset.sum_le_sum (fun j _ => hdot (g := spatialPartial j w) (hV j))
         _ = M*H := (Finset.mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hh hM
  have hY : |Y| ≤ (n:ℝ)*M*J := by
    calc |Y| ≤ ∑ j, |spatialPartial j w x*laplacian (fun y => V y j) x| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ j, |spatialPartial j w x| * ((n:ℝ)*M) := Finset.sum_le_sum (fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hlap (hV j)) (abs_nonneg _))
         _ = P*((n:ℝ)*M) := (Finset.sum_mul ..).symm
         _ ≤ J*((n:ℝ)*M) := mul_le_mul_of_nonneg_right hp hnm
         _ = _ := mul_comm ..
  have hZ : |Z| ≤ M*J := (hdot (g := w) ha).trans (mul_le_mul_of_nonneg_left hp hM)
  have hW : |laplacian a x*w x| ≤ (n:ℝ)*M*J := by
    rw [abs_mul]
    exact mul_le_mul (hlap ha) h0 (abs_nonneg _) hnm
  change |-2*X-Y-4*Z-2*laplacian a x*w x| ≤ (6+3*(n:ℝ))*M*J
  rw [mul_assoc (2:ℝ) (laplacian a x)]
  have h := (abs_sub (-2*X-Y-4*Z) (2*(laplacian a x*w x))).trans (add_le_add ((abs_sub (-2*X-Y) (4*Z)).trans
    (add_le_add (abs_sub (-2*X) Y) le_rfl)) le_rfl)
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
  rw [abs_mul] at hW
  linarith only [h,hX,hY,hZ,hW]

/-- On any fixed compact part of the open vacuum, the physical potential
has a common smooth exterior representative through second order, up to
every wall and independently of how the potential is continued inside. -/
theorem PhysicalData.vacuum_potential_on_compact (d : PhysicalData) (geo : Geometry d.conductor)
    (htx : d.TransmissionRegularity) {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t)
    (hr : ∀ x ∈ (closure d.conductor5)ᶜ, ContDiffAt ℝ 3 (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x))
    {K : Set (E 5)} (hK : IsCompact K) :
    ∃ u : E 5 → ℝ, ContDiff ℝ 2 u ∧ ∀ x ∈ K ∩ (closure d.conductor5)ᶜ, u =ᶠ[𝓝 x] d.w t := by
  let D := (closure d.conductor5)ᶜ
  have hD : IsOpen D := isClosed_closure.isOpen_compl
  have hG := (d.lifted_conductor_open_bounded geo).1
  have space (x : E 5) : ContDiffAt ℝ 3 (fun z : E 5 => (t,z)) x := contDiffAt_const.prodMk contDiffAt_id
  have hside (x : E 5) (hx : x ∈ K ∩ closure D) : SmoothSideAt 2 (d.w t) (closure D) x := by
    by_cases hi : x ∈ D
    · exact ⟨d.w t,((hr x hi).comp (g := fun m : ℝ × E 5 => d.w m.1 m.2) x (space x)).of_le (by decide),EventuallyEq.rfl⟩
    have hΓ : x ∈ frontier d.conductor5 := (smooth_vacuum_frontier hG geo.liftedBoundary) ▸ (hD.frontier_eq.symm ▸ ⟨hx.2,hi⟩)
    obtain ⟨W,hW,he⟩ := hs.exterior ⟨x,hΓ⟩
    have hloc := d.poloidal_vacuum_first_jets htx ht (hW.of_le (by decide)) he
    refine ⟨fun y => W (t,y),(hW.comp x (space x)).of_le (by decide),?_⟩
    filter_upwards [((space x).continuousAt.tendsto.eventually hloc).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hyc
    exact (hy hyc).1
  obtain ⟨u,hu,he⟩ := compact_smooth_side_representative (hK.inter_right (isClosed_closure (s := D))) hside
  refine ⟨u,hu,?_⟩
  intro x hx
  have h := he x ⟨hx.1,subset_closure hx.2⟩
  rwa [nhdsWithin_eq_nhds.mpr (mem_of_superset (hD.mem_nhds hx.2) subset_closure)] at h

end Cowling
