module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Underlying

/-!
# Descent of a lift of the singleton diagram

Paper: HinichRect §4.2, p. 26, (48)–(49).
This file proves the localization and functorial consequences of a coherent
lift. Existence of the lift, i.e. the construction in (48), is a separate
problem. The comparison is required only at the singleton.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory SSet SSet.HomotopyCategory TauCeti MonoidalClosed
open Masullo.ADII.Affine.DerivedPilot (marking)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}}

/-- The remaining lifting problem for the underlying diagram. No
localization, products, limits or comparison with the derived category
are included in this datum. -/
structure Lift (R : CommRingCat.{0}) where
  operators : PreservesOperators R
  localizes : LocalizesTuples R
  functor : nerve (BEAlgebra R) ⟶ (derivedCAlg R operators localizes).obj
  comparison : Edge ((ihomObj₀Equiv _ _).symm (functor ≫ forget R operators localizes))
    ((ihomObj₀Equiv _ _).symm (beUnderlying R))
  equiv : comparison.IsEquivalence

namespace Lift

variable (L : Lift R)

/-- Derived comparison natural in strict algebra maps. -/
def underlyingIso :
    diagram L.functor ⋙ forgetDerived R L.operators L.localizes ≅ BEAlgebra.forget R ⋙ DerivedCategory.Q :=
  eqToIso (by rw [diagram_post]; rfl :
    diagram L.functor ⋙ forgetDerived R L.operators L.localizes =
      diagram (L.functor ≫ forget R L.operators L.localizes) ⋙ (singletonEquivalence R L.localizes).functor) ≪≫
    Functor.isoWhiskerRight (diagramIso L.comparison L.equiv) _ ≪≫ beUnderlyingIso R L.localizes

variable {A B : BEAlgebra R}

/-- A map of the lifted algebras in the coordinates of their original complexes. -/
def onComplexes (f : A ⟶ B) :
    DerivedCategory.Q.obj A.X ⟶ DerivedCategory.Q.obj B.X :=
  L.underlyingIso.inv.app A ≫ (forgetDerived R L.operators L.localizes).map ((diagram L.functor).map f) ≫
    L.underlyingIso.hom.app B

theorem onComplexes_eq (f : A ⟶ B) :
    L.onComplexes f = DerivedCategory.Q.map f.map := by
  have e := L.underlyingIso.hom.naturality f
  erw [onComplexes, ← Functor.comp_map, e, Iso.inv_hom_id_app_assoc]
  rfl

theorem isIso_iff (f : A ⟶ B) : IsIso ((diagram L.functor).map f) ↔ BEQuasiIso R f := by
  have i : IsIso ((forgetDerived R L.operators L.localizes).map ((diagram L.functor).map f)) ↔ BEQuasiIso R f :=
    (NatIso.isIso_map_iff L.underlyingIso f).trans (DerivedCategory.isIso_Q_map_iff_quasiIso _ _)
  exact ⟨fun hf ↦ i.mp ((forgetDerived R L.operators L.localizes).map_isIso _), fun hf ↦ by
    have := i.mpr hf
    exact isIso_of_reflects_iso _ (forgetDerived R L.operators L.localizes)⟩

/-- Paper: HinichRect §4.2, p. 26. Quasi-isomorphisms are exactly
the strict maps sent to equivalences of algebras. -/
theorem equivalence_iff (f : A ⟶ B) :
    ((nerve.edgeMk f).map L.functor).IsEquivalence ↔ BEQuasiIso R f := by
  have := (derivedCAlg R L.operators L.localizes).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact L.isIso_iff f

theorem descends {X : SSet.{1}} [Quasicategory X] (q : nerve (BEAlgebra R) ⟶ X)
    (hq : SSet.IsLocalization q (marking (BEQuasiIso R))) :
    ∃ F : X ⟶ (derivedCAlg R L.operators L.localizes).obj,
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (q ≫ F))
        ((ihomObj₀Equiv _ _).symm L.functor), e.IsEquivalence := by
  have := (derivedCAlg R L.operators L.localizes).property
  apply hq.exists_factorization_up_to_equivalence
  rintro _ ⟨A, B, f, hf, rfl⟩
  exact (Edge.isEquivalence_iff_of_edge_eq
    (e := (Edge.mk' (nerve.edgeMk f).edge).map L.functor)
    (e' := (nerve.edgeMk f).map L.functor) rfl).mpr ((L.equivalence_iff f).mpr hf)

/-- Finite zigzags give equivalences without any exchange of roofs. -/
theorem zigzag (z : BEZigzag A B) :
    Nonempty ((diagram L.functor).obj A ≅ (diagram L.functor).obj B) := by
  induction z with
  | rel A B e =>
    obtain ⟨f,hf⟩ := e
    have := (L.isIso_iff f).mpr hf
    exact ⟨asIso ((diagram L.functor).map f)⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.some ≪≫ j.some⟩

variable {C : Type 1} [Category.{0} C] {F G : C ⥤ BEAlgebra R}

/-- A natural comparison gives a single edge in the quasicategory of diagrams. -/
theorem equivalence_of_components (α : F ⟶ G) (hα : ∀ c, BEQuasiIso R (α.app c)) :
    (mapTransformation L.functor α).IsEquivalence := by
  have := (derivedCAlg R L.operators L.localizes).property
  exact mapTransformation_equivalence _ _ fun c ↦ (L.equivalence_iff _).mpr (hα c)

end Lift

end Masullo.Complete.EInfinity.CAlgEndpoint
