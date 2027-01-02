module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Evaluation
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Diagrams

/-!
# Reading an entire comparison of algebra diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. An edge over the parameter nerve gives a natural transformation of the marked homotopy diagrams. Its components are precisely the evaluated edges, after the canonical identifications of vertices.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

variable {C : Type 1} [SmallCategory C] {R : CommRingCat.{0}} {A B : C ⥤ ChainAlgebra R}

open Masullo.ADII.Affine.DerivedPilot (intoNerve)

theorem read_pre {D : Type 1} [SmallCategory D] {X : SSet.{1}}
    (F : C ⥤ D) (p : nerve D ⟶ X) :
    read (nerveMap F ≫ p) = F ⋙ read p := by
  refine CategoryTheory.Functor.ext
    (fun A => congrArg (fun x => SSet.HomotopyCategory.mk (p.app _ x))
      (nerveMap_app_nerveEquiv_symm F A)) fun A B f => ?_
  have h : Arrow.mk ((read (nerveMap F ≫ p)).map f) = Arrow.mk ((F ⋙ read p).map f) :=
    SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((nerve.edgeMk f).map (nerveMap F ≫ p)).toTruncated
      ((nerve.edgeMk (F.map f)).map p).toTruncated (by
        change (nerveMap F ≫ p).app _ (nerve.edgeMk f).edge = p.app _ (nerve.edgeMk _).edge
        rw [NatTrans.comp_app_apply, nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.edgeMk_edge])
  obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact h'

local notation "Op" => OperatorRealization.algebras R

/-- The ordinary homotopy diagram transformation of an edge of algebra diagrams. -/
@[expose] def readEdge (e : Edge (point A) (point B)) : A ⋙ realize R ⟶ B ⋙ realize R :=
  eqToHom (read_pre A (Op)).symm ≫
    Functor.whiskerLeft (intoNerve C) (CAlgEndpoint.transform (p := nerveMap A ≫ (Op)) (q := nerveMap B ≫ (Op)) e) ≫
    eqToHom (read_pre B (Op))

theorem readEdge_isIso (e : Edge (point A) (point B)) (he : e.IsEquivalence) :
    IsIso (readEdge e) := by
  have := CAlgEndpoint.isIso_transform (p := nerveMap A ≫ (Op)) (q := nerveMap B ≫ (Op)) e he
  have ht : IsIso (Functor.whiskerLeft (intoNerve C) (CAlgEndpoint.transform
      (p := nerveMap A ≫ (Op)) (q := nerveMap B ≫ (Op)) e)) :=
    (Functor.isoWhiskerLeft (intoNerve C) (asIso _)).isIso_hom
  exact IsIso.comp_isIso' (eqToIso (read_pre A (Op)).symm).isIso_hom
    (IsIso.comp_isIso' ht (eqToIso (read_pre B (Op))).isIso_hom)

theorem readEdge_arrow (e : Edge (point A) (point B)) (c : C) :
    Arrow.mk ((readEdge e).app c) =
    Arrow.mk (homMk (e.map (evalAt (K := nerve C) (nerveEquiv.symm c)
      (TotalLoc.derivedAlgebras R).obj))) := by
  erw [readEdge, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
    Functor.whiskerLeft_app, CAlgEndpoint.transform_app]
  exact SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (CAlgEndpoint.component (p := nerveMap A ≫ (Op)) (q := nerveMap B ≫ (Op)) e
      (nerveEquiv.symm c)).toTruncated
    (e.map (evalAt (K := nerve C) (nerveEquiv.symm c)
      (TotalLoc.derivedAlgebras R).obj)).toTruncated
    (CAlgEndpoint.component_edge e _)

theorem readEdge_app (e : Edge (point A) (point B)) (c : C)
    (f : (realize R).obj (A.obj c) ⟶ (realize R).obj (B.obj c))
    (h : homMk (e.map (evalAt (K := nerve C) (nerveEquiv.symm c)
      (TotalLoc.derivedAlgebras R).obj)) =
      eqToHom (at_point A c) ≫ f ≫ eqToHom (at_point B c).symm) :
    (readEdge e).app c = f := by
  have a : Arrow.mk ((readEdge e).app c) = Arrow.mk f := by
    erw [readEdge_arrow, h, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  obtain ⟨_, _, ht⟩ := (Arrow.mk_eq_mk_iff _ _).mp a
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using ht

end Masullo.Complete.EInfinity.AlgebraRoof.Family
