module

public import Cowling.ClassicalConductorSpatialBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem SpatialCoefficientExtension.axisymmetric {d : PhysicalData} (S : SpatialCoefficientExtension d)
    (hs : d.AxisymmetricData) : S.data.AxisymmetricData := by
  intro t ht
  obtain ⟨w,q,W,Q,_,_,_,o⟩ := hs t ht
  exact ⟨w,q,W,Q,S.eta.symmetric t ht,S.a.symmetric t ht,S.vz.symmetric t ht,o⟩

/-- Measurability in time and space is tested on the physical conductor, where
the chosen spatial representatives agree with the original coefficient values. -/
theorem SpatialCoefficientExtension.measurable {d : PhysicalData} (S : SpatialCoefficientExtension d)
    (geo : Geometry d.conductor) (hm : d.MeasurableCoefficients) : S.data.MeasurableCoefficients := by
  have rep {f : ℝ → E 5 → ℝ} (r : SpatialCoefficientRepresentative (closure d.conductor5) f)
      (hf : f ∈ [d.eta,d.a,d.vz,d.omega]) : AEStronglyMeasurable
      (fun p : ℝ × E 3 => r.value p.1 (liftPhysical p.2)) ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict d.conductor)) := by
    apply (hm f hf).congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod geo.isOpen.measurableSet)] with p hp
    exact (r.agrees p.1 hp.1 _ (subset_closure ((d.mem_lift_conductor geo p.2).mpr hp.2))).eq_of_nhds.symm
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact rep S.eta (by simp)
  · exact rep S.a (by simp)
  · exact rep S.vz (by simp)
  · exact hm d.omega (by simp)

theorem cartesian_divergence_congr_near {n : ℕ} {F H : E n → E n} {x : E n} (eq : F =ᶠ[𝓝 x] H) :
    divergence F x = divergence H x := by
  apply Finset.sum_congr rfl
  intro i _
  exact (cartesian_partial_congr_near (eq.mono (fun _ h => congrArg (fun v : E n => v i) h)) i).eq_of_nhds

theorem SpatialCoefficientExtension.poloidal_equation {d : PhysicalData} (S : SpatialCoefficientExtension d)
    (hp : d.PoloidalEquation) : S.data.PoloidalEquation := by
  intro t ht x hx
  have hy := subset_closure hx
  change deriv (fun s => d.wInterior s x) t = S.eta.value t x*laplacian (d.wInterior t) x -
    dot (S.data.liftedVelocity t x) (gradient (d.wInterior t) x) - 2*S.a.value t x*d.wInterior t x
  rw [(S.velocity_near ht.le hy).eq_of_nhds,(S.eta.agrees t ht.le x hy).eq_of_nhds,(S.a.agrees t ht.le x hy).eq_of_nhds]
  exact hp t ht x hx

theorem SpatialCoefficientExtension.toroidal_equation {d : PhysicalData} (S : SpatialCoefficientExtension d)
    (hq : d.ToroidalEquation) : S.data.ToroidalEquation := by
  intro t ht x hx
  have hy := subset_closure hx
  have V := S.velocity_near ht.le hy
  have η := S.eta.agrees t ht.le x hy
  have e : (fun y => S.eta.value t y • gradient (d.qInterior t) y) =ᶠ[𝓝 x] (fun y => d.eta t y • gradient (d.qInterior t) y) :=
    η.mono (fun y h => congrArg (fun a : ℝ => a • gradient (d.qInterior t) y) h)
  change deriv (fun s => d.qInterior s x) t - divergence (fun y => S.eta.value t y • gradient (d.qInterior t) y) x +
    dot (S.data.liftedVelocity t x) (gradient (d.qInterior t) x) +
    (divergence (S.data.liftedVelocity t) x-2*S.a.value t x-2*S.data.etaRadialQuotient t x)*d.qInterior t x = d.forcing5 t x
  rw [cartesian_divergence_congr_near e,cartesian_divergence_congr_near V,V.eq_of_nhds,
    (S.a.agrees t ht.le x hy).eq_of_nhds,S.quotient_eq ht.le hy]
  exact hq t ht x hx

theorem SpatialCoefficientExtension.current_regularity {d : PhysicalData} (S : SpatialCoefficientExtension d)
    {t : ℝ} (h : d.CurrentSliceRegularity t) : S.data.CurrentSliceRegularity t := by
  have ht := h.positive.le
  have vel := S.data.lifted_velocity_c2 t (S.a.regular t ht) (S.vz.regular t ht)
  exact ⟨h.positive,⟨h.wall.interior,h.wall.exterior,fun _ => ((S.eta.regular t ht).of_le (by decide)).contDiffAt,
    fun _ => ((S.a.regular t ht).of_le (by decide)).contDiffAt,fun _ => (vel.of_le (by decide)).contDiffAt⟩,
    h.spatial,h.joint,h.vacuum,h.far,h.timeFar⟩

/-- Every wall of an actual off-axis vacuum component lifts to the boundary
of the five-dimensional conductor. -/
theorem PhysicalData.actual_cavity_wall_lifts (d : PhysicalData) (geo : Geometry d.conductor)
    (V : ↥(toroidalCavities geo)) {p : E 2} (hp : p ∈ frontier (positiveVacuumSection V.val)) :
    meridionalPoint p ∈ frontier d.conductor5 := by
  let C (_ : ↥(toroidalCavities geo)) (_ : ℝ) := (0:ℝ)
  let j := (toroidalCavities geo).equivFin V
  have hp' : p ∈ frontier ((physicalCavityFamily geo C).crossSection j) := by
    change p ∈ frontier (positiveVacuumSection ((toroidalCavities geo).equivFin.symm ((toroidalCavities geo).equivFin V)).val)
    exact ((toroidalCavities geo).equivFin.symm_apply_apply V).symm ▸ hp
  exact ((physicalCavityFamily.sections geo C).lifted_wall_point (d := d) j hp').2

/-- The signed flux agrees on each individual cavity for both choices of
spatial representatives. The equality is taken on the physical wall. -/
theorem SpatialCoefficientExtension.component_faraday {d : PhysicalData} (S : SpatialCoefficientExtension d)
    (geo : Geometry d.conductor) {C : ↥(toroidalCavities geo) → ℝ → ℝ}
    (law : d.ComponentFaradayEquation geo C) : S.data.ComponentFaradayEquation geo C := by
  intro V t ht
  apply (law V t ht).trans
  apply congrArg (fun b : ℝ => b + (physicalCavityArea geo V).normalFlux (d.sourceFlux t))
  apply (physicalCavityArea geo V).normalFlux_congr
  intro p hp
  have hx := frontier_subset_closure (d.actual_cavity_wall_lifts geo V hp)
  dsimp only [PhysicalData.toroidalFlux,SpatialCoefficientExtension.data]
  rw [(S.eta.agrees t ht.le _ hx).eq_of_nhds,(S.a.agrees t ht.le _ hx).eq_of_nhds,(S.vz.agrees t ht.le _ hx).eq_of_nhds]
  rfl

end Cowling
