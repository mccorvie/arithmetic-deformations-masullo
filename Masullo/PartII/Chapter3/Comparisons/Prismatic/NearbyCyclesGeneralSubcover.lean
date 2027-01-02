module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPatches
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Covers
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Covering

/-!
# Finite subcovers of the universal family of complete valuation rings
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)

open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent

theorem finite_patches {ι : Type u} (F : Set ι → Prop)
    (h : ∀ U : Ultrafilter ι, ∃ s ∈ U, F s) :
    ∃ (J : Type) (_ : Finite J) (t : J → Set ι), (∀ j, F (t j)) ∧ ∀ i, ∃ j, i ∈ t j := by
  let H (s : Set ι) := ∃ (J : Type) (_ : Finite J) (t : J → Set ι),
    (∀ j, F (t j)) ∧ ∀ i ∈ s, ∃ j, i ∈ t j
  have hh : H Set.univ := by
    apply ValuativeBoolean.univ_of_ultrafilter H
    · exact ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, fun _ hi => hi.elim⟩
    · rintro s t hst ⟨J, inst, f, hf, he⟩
      exact ⟨J, inst, f, hf, fun i hi => he i (hst hi)⟩
    · rintro s t _ ⟨J, _, f, hf, he⟩ ⟨K, _, g, hg, hd⟩
      refine ⟨J ⊕ K, inferInstance, Sum.elim f g, ?_, ?_⟩
      · rintro (j | l)
        · exact hf j
        · exact hg l
      · rintro i (hi | hi)
        · obtain ⟨j, hj⟩ := he i hi
          exact ⟨.inl j, hj⟩
        · obtain ⟨j, hj⟩ := hd i hi
          exact ⟨.inr j, hj⟩
    · intro U
      obtain ⟨s, hs, he⟩ := h U
      exact ⟨s, hs, Unit, inferInstance, fun _ => s, fun _ => he, fun _ hi => ⟨(), hi⟩⟩
  obtain ⟨J, inst, f, hf, he⟩ := hh
  exact ⟨J, inst, f, hf, fun i => he i trivial⟩

theorem split_projections {ι : Type u} (T : ι → CommAlgCat.{u} k)
    {A : CommAlgCat.{u} k} (g : A ⟶ family T) (hg : IsArcAt p g.hom.toRingHom)
    {J : Type} [Finite J] (t : J → Set ι) (ht : ∀ i, ∃ j, i ∈ t j) :
    JointlyLifts (fun j => g ≫ proj T (t j)) := by
  rw [jointlyLifts_iff, jointArc_iff_pi]
  choose j hj using ht
  let r : (∀ l, part T (t l)) →+* family T := RingHom.pi fun i =>
    (Pi.evalRingHom (fun a : t (j i) => T a.val) ⟨i, hj i⟩).comp
      (Pi.evalRingHom (fun l => part T (t l)) (j i))
  intro V _ _ _ _ hn hu x
  obtain ⟨W, c, d, v, r1, a, b, ha, hl, e⟩ := hg V hn hu x
  exact ⟨W, c, d, v, r1, a, b.comp r, ha, hl, e⟩

open TauCeti PadicTest

theorem cell_cover (A : CommAlgCat.{u} k) :
    ∃ (ι : Type u) (T : ι → CommAlgCat.{u} k) (_ : ∀ i, IsCell p (T i))
      (g : A ⟶ family T), IsArcAt p g.hom.toRingHom := by
  let R (I : CoveringCellIndex p A) := MvPolynomial (TestRing.SolutionName A) A ⧸ I.val
  let f (I : CoveringCellIndex p A) := (Pi.evalRingHom R I).comp (coveringRingHom p A)
  let cellAlgebra (I : CoveringCellIndex p A) : Algebra k (R I) :=
    ((f I).comp (algebraMap k A)).toAlgebra
  let T (I : CoveringCellIndex p A) := CommAlgCat.of k (R I)
  refine ⟨_, T, fun I => I.property, ?_, ?_⟩
  · exact CommAlgCat.ofHom { coveringRingHom p A with commutes' := fun _ => rfl }
  · exact covering_arc p A

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
