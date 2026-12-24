module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Compact_Imports

/-!
# Compactness for a cofiltered system of spectral spaces

Use the constructible topology to select compatible limits of an ultrafilter.
A cover by inverse images of opens at various stages has a finite subcover.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits

open Filter Topology

section

variable {X : Type} [TopologicalSpace X] [SpectralSpace X]

private theorem patch (u : Ultrafilter X) :
    ∃ x : X, ∀ O : Set X, IsOpen O → IsCompact O → (x ∈ O ↔ O ∈ u) := by
  let f := WithTopology.toTopology (constructibleTopology X)
  let v := u.map f
  refine ⟨v.lim.ofTopology, fun O ho hc => ?_⟩
  have h : IsClopen ((WithTopology.ofTopology : WithConstructibleTopology X → X) ⁻¹' O) :=
    ⟨WithConstructibleTopology.isClosed_iff.mpr (hc.isClosed_constructibleTopology_of_isOpen ho),
     WithConstructibleTopology.isOpen_iff.mpr (hc.isOpen_constructibleTopology_of_isOpen ho)⟩
  constructor
  · intro hx
    exact Ultrafilter.mem_map.mp (show _ ∈ v from v.le_nhds_lim (h.2.mem_nhds hx))
  · intro hO
    by_contra hn
    have hm : Oᶜ ∈ u :=
      Ultrafilter.mem_map.mp (show _ ∈ v from v.le_nhds_lim (h.1.isOpen_compl.mem_nhds hn))
    exact Ultrafilter.compl_notMem_iff.mpr hO hm

private theorem patch_unique (x y : X)
    (h : ∀ O : Set X, IsOpen O → IsCompact O → (x ∈ O ↔ y ∈ O)) : x = y := by
  apply nhds_injective
  ext O
  rw [PrespectralSpace.isTopologicalBasis.mem_nhds_iff,
    PrespectralSpace.isTopologicalBasis.mem_nhds_iff]
  exact exists_congr fun U => and_congr_right fun hu => and_congr (h U hu.1 hu.2) Iff.rfl

private theorem finite_of_ultrafilter {Z ι : Type} (P : ι → Set Z)
    (h : ∀ u : Ultrafilter Z, ∃ i, P i ∈ u) :
    ∃ s : Finset ι, ∀ z : Z, ∃ i ∈ s, z ∈ P i := by
  classical
  by_contra! hn
  choose z hz using hn
  let v : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  obtain ⟨i, hi⟩ := h (v.map z)
  have hm : {s : Finset ι | i ∈ s} ∈ v :=
    Ultrafilter.of_le _ (mem_atTop_sets.mpr ⟨{i}, fun _ hs => hs (Finset.mem_singleton_self _)⟩)
  obtain ⟨s, hs, hsi⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ultrafilter.mem_map.mp hi) hm)
  exact hz s i hsi hs

end

section

variable {I : Type} [SmallCategory I] {X : I ⥤ TopCat.{0}}
    {c : Cone (X ⋙ forget TopCat)}

private theorem compatible (hs : ∀ i, SpectralSpace (X.obj i))
    (hm : ∀ {i j} (a : i ⟶ j), IsSpectralMap (X.map a)) (u : Ultrafilter c.pt) :
    ∃ x : ∀ i, X.obj i, (∀ {i j} (a : i ⟶ j), X.map a (x i) = x j) ∧
      ∀ i (O : Set (X.obj i)), IsOpen O → x i ∈ O → c.π.app i ⁻¹' O ∈ u := by
  choose x hx using fun i => patch (X := X.obj i) (u.map (c.π.app i))
  refine ⟨x, ?_, ?_⟩
  · intro i j f
    apply patch_unique
    intro O ho hc
    rw [hx j O ho hc, ← Set.mem_preimage, hx i _ (ho.preimage (hm f).continuous)
      ((hm f).isCompact_preimage_of_isOpen ho hc), Ultrafilter.mem_map, Ultrafilter.mem_map]
    have he : (c.π.app i ⁻¹' (X.map f ⁻¹' O)) = c.π.app j ⁻¹' O :=
      congrArg (fun g => g ⁻¹' O) (show (X.map f) ∘ (c.π.app i) = c.π.app j from
        funext fun y => ConcreteCategory.congr_hom (c.w f) y)
    rw [he]
  · intro i O ho hi
    obtain ⟨W, hw, hxw, hw'⟩ := PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hi ho
    exact Filter.mem_of_superset (Ultrafilter.mem_map.mp ((hx i W hw.1 hw.2).mp hxw))
      (Set.preimage_mono hw')

/-- Finite extraction for covers by opens defined at individual stages of
an inverse limit of spectral spaces with spectral transition maps. -/
theorem finite_subcover (hc : IsLimit c) (hs : ∀ i, SpectralSpace (X.obj i))
    (hm : ∀ {i j} (a : i ⟶ j), IsSpectralMap (X.map a))
    (P : c.pt → Set c.pt) (hp : ∀ z, z ∈ P z)
    (ho : ∀ z, ∃ (i : I) (O : Set (X.obj i)), IsOpen O ∧ P z = c.π.app i ⁻¹' O) :
    ∃ s : Finset c.pt, ∀ z : c.pt, ∃ i ∈ s, z ∈ P i := by
  apply finite_of_ultrafilter
  intro u
  obtain ⟨x, hx, he⟩ := compatible (c := c) hs hm u
  obtain ⟨z, hz, _⟩ := (Types.isLimit_iff _).mp ⟨hc⟩ x hx
  obtain ⟨i, O, hO, hi⟩ := ho z
  refine ⟨z, hi.symm ▸ he i O hO ?_⟩
  rw [← hz]
  exact show z ∈ c.π.app i ⁻¹' O from hi ▸ hp z

end

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
