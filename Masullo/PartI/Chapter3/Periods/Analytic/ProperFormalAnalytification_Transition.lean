module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Charts

/-!
# Transition maps as rational open immersions

For an integral tuple, comparison with the rational localization uses
the characterization of the plus ring by all valuations, including points
of higher rank. Both directions of the comparison are adic morphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

namespace Test

variable {B C : Test}

/-- Identify the points of the affinoid with continuous valuations. -/
def valuations (C : Test) : C.space.obj ≃ₜ spa C.pair.plus :=
  AdicSpace.ofPairHomeomorph C.pair C.sheaf

theorem valuations_apply (f : B.space ⟶ C.space) (x : B.space.obj) :
    C.valuations (f.hom.base x) = (pull f).spaComap (B.valuations x) := by
  have he : AdicSpace.comapOfPair C.sheaf B.sheaf (pull f) = f :=
    AdicSpace.comapOfPair_ofPairHomEquiv C.sheaf B.sheaf f
  conv => lhs; rw [← he]
  exact AdicSpace.ofPairHomeomorph_comapOfPair_apply C.sheaf B.sheaf (pull f) x

/-- A rational subdomain and its actual sheaf open immersion. -/
theorem rational (C : Test) (F : Finset C.R) (s : C.R)
    (h : IsOpen (Ideal.span (F : Set C.R) : Set C.R)) :
    ∃ (L : Test) (j : L.space ⟶ C.space), PreAdicSpace.IsOpenImmersion j.hom ∧
      Set.range j.hom.base = C.valuations ⁻¹' (spaBasicOpen C.pair.plus F s : Set _) := by
  obtain ⟨P, hp, _⟩ := C.sheaf.exists_compatible_isSheaf
  let D := Localization.Away s
  have hd := P.hasDenominatorPower_of_isOpen_span F s D h
  let _ := P.locUniformSpace F s D hd
  have _ := P.isUniformAddGroup_locUniformSpace F s D hd
  have _ := P.isTopologicalRing_locUniformSpace F s D hd
  have _ := P.isHuberRing_completion_locTopology F s D hd
  have hs := isSheafyForEveryPresentation_rationalLocalizationPair P C.pair hp F s D hd h C.sheaf
  let L : Test := { R := UniformSpace.Completion D
                    pair := P.rationalLocalizationPair C.pair hp F s D hd
                    sheaf := hs }
  exact ⟨L, AdicSpace.comapOfPair C.sheaf hs (P.toCompletionLocHom C.pair hp F s D hd),
    AdicSpace.isOpenImmersion_comapOfPair_toCompletionLocHom P C.pair hp F s D hd h C.sheaf hs,
    AdicSpace.range_comapOfPair_toCompletionLocHom P C.pair hp F s D hd C.sheaf hs⟩

variable {d : ℕ}

open scoped Classical in
/-- The numerator list of the rational integral locus. -/
def numerators (y : Fin d → C.R) : Finset C.R := insert 1 (Finset.univ.image y)

/-- The locus where every function in a tuple has value at most one. -/
def locus (y : Fin d → C.R) : Set C.space.obj :=
  C.valuations ⁻¹' (spaBasicOpen C.pair.plus (numerators (C := C) y) 1 : Set _)

theorem mem_locus (y : Fin d → C.R) (x : C.space.obj) :
    x ∈ locus (C := C) y ↔ ∀ i, (C.valuations x).val.toValuativeRel.vle (y i) 1 := by
  classical
  rw [locus, Set.mem_preimage, SetLike.mem_coe, mem_spaBasicOpen, mem_rationalSubset_iff]
  refine ⟨fun h i => h.2.1 (y i) ?_, fun h => ⟨(C.valuations x).property, ?_, ?_⟩⟩
  · simp only [numerators, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, rfl⟩
  · intro t ht
    simp only [numerators, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨i, _, rfl⟩
    · exact ((mem_spa_iff _ _).mp (C.valuations x).property).2 1 (one_mem _)
    · exact h i
  · exact @TauCeti.ValuativeRel.not_vle_zero_of_isUnit _ _
      (C.valuations x).val.toValuativeRel _ isUnit_one

theorem range_subset_locus (y : Fin d → C.R) (f : B.space ⟶ C.space) :
    Set.range f.hom.base ⊆ locus (C := C) y ↔
      ∀ i, (pull f).toRingHom (y i) ∈ B.pair.plus := by
  rw [Set.range_subset_iff]
  have aux (x : B.space.obj) : f.hom.base x ∈ locus (C := C) y ↔
      ∀ i, (B.valuations x).val.toValuativeRel.vle ((pull f).toRingHom (y i)) 1 := by
    rw [mem_locus, valuations_apply, Pair.Hom.spaComap_val]
    exact forall_congr' fun i => by rw [comap_vle, map_one]
  simp only [aux]
  refine ⟨fun h i => B.pair.isRingOfIntegralElements.mem_of_forall_vle_one ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx⟩ := B.valuations.surjective ⟨v, hv⟩
    have hh := h x i
    rw [hx] at hh
    exact hh
  · exact fun h x i => ((mem_spa_iff _ _).mp (B.valuations x).property).2 _ (h i)

theorem locus_affinoid (y : Fin d → C.R) :
    ∃ (L : Test) (j : L.space ⟶ C.space), PreAdicSpace.IsOpenImmersion j.hom ∧
      Set.range j.hom.base = locus (C := C) y := by
  classical
  apply C.rational (numerators (C := C) y) 1
  have h : Ideal.span (↑(numerators (C := C) y) : Set C.R) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp [numerators]))
  rw [h, Submodule.top_coe]
  exact isOpen_univ

end Test

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

namespace Presentation

variable (P : Presentation K A) {n m k : ℕ}

/-- Enlargement of the radius, characterized by its effect on algebraic functions. -/
def transition (h : n ≤ m) : (P.chart n).space ⟶ (P.chart m).space :=
  (P.represents m _ (P.point_over n)
    (P.bounded_mono h (P.point_over n) (P.point_bounded n))).choose

theorem eval_transition (h : n ≤ m) : P.eval m (P.transition h) = P.point n :=
  (P.represents m _ (P.point_over n)
    (P.bounded_mono h (P.point_over n) (P.point_bounded n))).choose_spec.1

theorem eval_comp_transition {B : Test} (f : B.space ⟶ (P.chart n).space) (h : n ≤ m) :
    P.eval m (f ≫ P.transition h) = P.eval n f := by
  rw [eval_comp, eval_transition]
  rfl

theorem transition_id : P.transition (le_refl n) = 𝟙 _ := by
  apply P.eval_injective n
  rw [eval_transition, eval_id]

theorem transition_comp (h : n ≤ m) (h' : m ≤ k) :
    P.transition h ≫ P.transition h' = P.transition (h.trans h') := by
  apply P.eval_injective k
  rw [eval_comp_transition, eval_transition, eval_transition]

/-- The rational image inside the larger polydisc quotient. -/
def domain (n m : ℕ) : Set (P.chart m).space.obj :=
  Test.locus (C := P.chart m) (fun i => P.point m (P.coord n i))

theorem subset_domain {B : Test} (f : B.space ⟶ (P.chart m).space) :
    Set.range f.hom.base ⊆ P.domain n m ↔ P.Bounded n B (P.eval m f) :=
  Test.range_subset_locus (fun i => P.point m (P.coord n i)) f

/-- Restriction to smaller coordinate bounds is a rational open immersion,
including the isomorphism on the restricted structure sheaf. -/
theorem rational_transition (h : n ≤ m) :
    PreAdicSpace.IsOpenImmersion (P.transition h).hom ∧
      Set.range (P.transition h).hom.base = P.domain n m := by
  obtain ⟨L, j, hj, e⟩ := Test.locus_affinoid (C := P.chart m)
    (fun i => P.point m (P.coord n i))
  have hs : Set.range (P.transition h).hom.base ⊆ Set.range j.hom.base := by
    rw [e]
    apply (P.subset_domain (n := n) _).mpr
    rw [eval_transition]
    exact P.point_bounded n
  obtain ⟨u, hu⟩ := (AdicSpace.exists_comp_eq_iff_of_isOpenImmersion j (P.transition h)).mpr hs
  obtain ⟨v, hv, _⟩ := P.represents n _ (P.eval_over m j)
    ((P.subset_domain j).mp e.le)
  have hv' : v ≫ P.transition h = j := by
    apply P.eval_injective m
    rw [eval_comp_transition, hv]
  have hu' : u ≫ v = 𝟙 _ := by
    apply P.eval_injective n
    rw [eval_comp, hv, ← eval_comp, hu, eval_transition, eval_id]
  have hvu : v ≫ u = 𝟙 _ := by rw [← cancel_mono j, Category.assoc, hu, hv', Category.id_comp]
  have : IsIso u := ⟨v, hu', hvu⟩
  refine ⟨by rw [← hu]; infer_instance, Set.Subset.antisymm (hs.trans e.le) ?_⟩
  rw [← show Set.range j.hom.base = P.domain n m from e, ← hv']
  rintro _ ⟨x, rfl⟩
  exact ⟨v.hom.base x, rfl⟩

instance transition_open (h : n ≤ m) : PreAdicSpace.IsOpenImmersion (P.transition h).hom :=
  (P.rational_transition h).1

end Presentation

end Masullo.Foundations.PrismaticSite.Analytification
