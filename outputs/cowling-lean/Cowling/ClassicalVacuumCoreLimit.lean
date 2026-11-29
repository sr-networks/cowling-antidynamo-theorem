module

public import Cowling.ClassicalVacuumExhaustion
public import Cowling.ClassicalVacuumFluxSign

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- The interiors of the prescribed Dirichlet regions approach the whole
conductor through an increasing sequence of compact subsets. -/
structure VacuumCoreExhaustion (G : Set (E 5)) where
  core : ℕ → Set (E 5)
  monotone : Monotone core
  compact : ∀ n, IsCompact (core n)
  inside : ∀ n, core n ⊆ G
  cover : ∀ x ∈ G, ∃ n, x ∈ core n

theorem vacuum_core_exhaustion_exists {G : Set (E 5)} (ho : IsOpen G) : Nonempty (VacuumCoreExhaustion G) := by
  obtain ⟨K,h,prop,cover⟩ := conductor_inner_exhaustion ho
  exact ⟨⟨K,h,fun n => (prop n).1,fun n => (prop n).2,cover⟩⟩

variable {G : Set (E 5)} (X : VacuumCoreExhaustion G)

/-- At each stage the complementary open region contains the whole physical
vacuum and a neighborhood of the physical interfaces. -/
def VacuumCoreExhaustion.vacuum (n : ℕ) : TopologicalSpace.Opens (E 5) := ⟨(X.core n)ᶜ,(X.compact n).isClosed.isOpen_compl⟩

/-- These are the strong limits of the variational potential and its
gradient along one geometric exhaustion. -/
structure VacuumCoreExhaustion.Extension (f : VacuumEnergyTest ⊤) (v : VacuumPotential) (L : VacuumGradient) : Prop where
  convergence : ∃ u J, (∀ n, VacuumEnergyExtension (X.vacuum n) f (u n) (J n)) ∧ Tendsto u atTop (𝓝 v) ∧ Tendsto J atTop (𝓝 L)

theorem VacuumCoreExhaustion.extension_exists (f : VacuumEnergyTest ⊤) : ∃ v L, X.Extension f v L := by
  choose u J h using fun n => vacuum_energy_extension_exists (X.vacuum n) f
  obtain ⟨v,L,hu,hJ⟩ := vacuum_nested_extensions_converge (D := X.vacuum) (fun _ _ hn => compl_subset_compl.mpr (X.monotone hn)) h
  exact ⟨v,L,⟨u,J,h,hu,hJ⟩⟩

variable {X}

theorem VacuumCoreExhaustion.Extension.unique {f v L w M} (h : X.Extension f v L) (k : X.Extension f w M) : v = w ∧ L = M := by
  obtain ⟨u,J,hj,hu,hJ⟩ := h.convergence
  obtain ⟨z,V,kv,hz,hV⟩ := k.convergence
  have eq (n) := (hj n).unique (kv n)
  exact ⟨tendsto_nhds_unique (hu.congr (fun n => (eq n).1)) hz,tendsto_nhds_unique (hJ.congr (fun n => (eq n).2)) hV⟩

theorem VacuumCoreExhaustion.Extension.add {f v L g w M} (h : X.Extension f v L) (k : X.Extension g w M) :
    X.Extension (f+g) (v+w) (L+M) := by
  obtain ⟨u,J,hj,hu,hJ⟩ := h.convergence
  obtain ⟨z,V,kv,hz,hV⟩ := k.convergence
  exact ⟨(fun n => u n+z n),(fun n => J n+V n),(fun n => (hj n).add (kv n)),hu.add hz,hJ.add hV⟩

theorem VacuumCoreExhaustion.Extension.smul {f v L} (h : X.Extension f v L) (c : ℝ) : X.Extension (c • f) (c • v) (c • L) := by
  obtain ⟨u,J,hj,hu,hJ⟩ := h.convergence
  exact ⟨(fun n => c • u n),(fun n => c • J n),(fun n => (hj n).smul c),hu.const_smul c,hJ.const_smul c⟩

theorem VacuumCoreExhaustion.Extension.matches {f v L} (h : X.Extension f v L) (ho : IsOpen G) :
    v =ᵐ[volume.restrict G] (f : E 5 → ℝ) ∧ L =ᵐ[volume.restrict G] gradient f := by
  obtain ⟨u,J,hj,hu,hJ⟩ := h.convergence
  exact vacuum_exhaustion_matches ho X.monotone X.compact X.cover hj hu hJ

/-- Orthogonality for each core passes to the whole-space scalar product.
Subtracting the fixed, explicitly known conductor contribution therefore
defines a symmetric exterior energy form on the prescribed data. -/
theorem VacuumCoreExhaustion.Extension.pair_gradient {f v L g w M} (h : X.Extension f v L) (k : X.Extension g w M) :
    inner ℝ L (vacuumTestGradient g) = inner ℝ L M := by
  obtain ⟨u,J,hj,_,hJ⟩ := h.convergence
  obtain ⟨z,V,kv,_,hV⟩ := k.convergence
  have each (n) : inner ℝ (J n) (vacuumTestGradient g) = inner ℝ (J n) (V n) := by
    have ort := (hj n).variations.2 _ (kv n).variations.1
    rwa [inner_sub_right,sub_eq_zero] at ort
  exact tendsto_nhds_unique ((hJ.inner (𝕜 := ℝ) tendsto_const_nhds).congr each) (hJ.inner (𝕜 := ℝ) hV)

end Cowling
