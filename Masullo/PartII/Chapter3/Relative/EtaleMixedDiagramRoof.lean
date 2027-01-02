module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Limit
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Edge

/-!
# Derived limits of semilinear diagrams of nonnegative complexes

Complete II.3.5.2.2, pp. 189–190. The semilinear arrows are formed before
localization, by transporting and then restricting scalars. Thus a square
of chain maps controls the specified arrow of derived limits.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory HomologicalComplex DerivedCategory VerticalTotal
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ

section Extension

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian B] [Abelian C] [Abelian D] (P : B ⥤ D) (Q : C ⥤ D) [P.Additive] [Q.Additive]
    {X Y : CochainComplex B ℕ} {U V : CochainComplex C ℕ}

/-- Extend a square with two additive functors along the inclusion of degrees. -/
theorem extend_square (i : X ⟶ Y) (j : U ⟶ V)
    (t : (P.mapHomologicalComplex upN).obj X ⟶ (Q.mapHomologicalComplex upN).obj U)
    (s : (P.mapHomologicalComplex upN).obj Y ⟶ (Q.mapHomologicalComplex upN).obj V)
    (h : (P.mapHomologicalComplex upN).map i ≫ s = t ≫ (Q.mapHomologicalComplex upN).map j) :
    (P.mapHomologicalComplex (.up ℤ)).map (extendMap i emb) ≫
        ((mapHomologicalComplexExtendIso P Y emb).inv ≫ extendMap s emb ≫
          (mapHomologicalComplexExtendIso Q V emb).hom) =
      ((mapHomologicalComplexExtendIso P X emb).inv ≫ extendMap t emb ≫
          (mapHomologicalComplexExtendIso Q U emb).hom) ≫
        (Q.mapHomologicalComplex (.up ℤ)).map (extendMap j emb) := by
  rw [← cancel_mono (mapHomologicalComplexExtendIso Q V emb).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    mapHomologicalComplexExtendIso_inv_naturality Q U j, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality, Category.assoc,
    ← extendMap_comp, h, extendMap_comp]

end Extension

variable {K L : Type v} [Category.{u} K] [Category.{u} L]
  {R S : Type u} [CommRing R] [CommRing S]
  {X Y : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  {U V : L ⥤ CochainComplex (ModuleCat.{u} S) ℕ}

local notation "Cpx" => CochainComplex.Plus

/-- The diagram transposed and extended by zero to negative degrees. -/
@[expose] def plus (X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    Cpx (K ⥤ ModuleCat.{u} R) :=
  ⟨(degreewise.obj X).extend emb, 0, inferInstance⟩

/-- Degreewise extension of a map of diagrams. -/
@[expose] def plusMap (i : X ⟶ Y) : plus X ⟶ plus Y :=
  ObjectProperty.homMk (extendMap (degreewise.map i) emb)

/-- The underlying map is a quasi-isomorphism before taking derived limits. -/
theorem plusMap_quasiIso (i : X ⟶ Y) (hi : ∀ k, QuasiIso (i.app k)) :
    QuasiIso (plusMap i).hom :=
  (quasiIso_extendMap_iff (degreewise.map i) emb).mpr
    ((quasiIso_iff_evaluation (degreewise.map i)).mpr hi)

variable (w : L ⥤ K) (σ : R →+* S)

/-- The chain map between the two transported diagrams, still in natural degrees. -/
@[expose] def transpose (s : w ⋙ X ⟶ U ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN) :
    ((pullDiagram w R).mapHomologicalComplex upN).obj (degreewise.obj X) ⟶
      ((restrictDiagram σ L).mapHomologicalComplex upN).obj (degreewise.obj U) :=
  degreewise.map s

/-- Transport and restriction on the extended diagrams. -/
@[expose] def change (s : w ⋙ X ⟶ U ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN) :
    (pullDiagram w R).mapCochainComplexPlus.obj (plus X) ⟶
      (restrictDiagram σ L).mapCochainComplexPlus.obj (plus U) :=
  ObjectProperty.homMk
    ((mapHomologicalComplexExtendIso (pullDiagram w R) (degreewise.obj X) emb).inv ≫
      extendMap (transpose w σ s) emb ≫
      (mapHomologicalComplexExtendIso (restrictDiagram σ L) (degreewise.obj U) emb).hom)

/-- The extended maps satisfy the same semilinear square. -/
theorem change_square (i : X ⟶ Y) (j : U ⟶ V)
    (s : w ⋙ X ⟶ U ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN)
    (t : w ⋙ Y ⟶ V ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN)
    (h : Functor.whiskerLeft w i ≫ t =
      s ≫ Functor.whiskerRight j ((ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN)) :
    (pullDiagram w R).mapCochainComplexPlus.map (plusMap i) ≫ change w σ t =
      change w σ s ≫ (restrictDiagram σ L).mapCochainComplexPlus.map (plusMap j) :=
  ObjectProperty.hom_ext _ (extend_square (pullDiagram w R) (restrictDiagram σ L)
    (degreewise.map i) (degreewise.map j) (transpose w σ s) (transpose w σ t)
    (HomologicalComplex.hom_ext _ _ fun k ↦ NatTrans.ext (funext fun l ↦
      HomologicalComplex.congr_hom (NatTrans.congr_app h l) k)))

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} L]

/-- Derived sections of a bounded below complex of small module diagrams. -/
@[expose] def sections (P : Cpx (K ⥤ ModuleCat.{u} R)) : Plus (ModuleCat.{u} R) :=
  (derivedLimit R K).obj (Plus.Q.obj P)

/-- A quasi-isomorphism induces an isomorphism of derived sections. -/
@[expose] def compare {P Q : Cpx (K ⥤ ModuleCat.{u} R)} (i : P ⟶ Q) (hi : QuasiIso i.hom) :
    sections P ≅ sections Q :=
  haveI : IsIso (Plus.Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hi
  (derivedLimit R K).mapIso (asIso (Plus.Q.map i))

/-- The objectwise quasi-isomorphism of nonnegative diagrams induces a derived isomorphism. -/
@[expose] def iso (i : X ⟶ Y) (hi : ∀ k, QuasiIso (i.app k)) :
    sections (plus X) ≅ sections (plus Y) :=
  compare (plusMap i) (plusMap_quasiIso i hi)

/-- The specified semilinear chain arrow induces this change of derived sections. -/
@[expose] def arrow (s : w ⋙ X ⟶ U ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN) :
    sections (plus X) ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj
      (sections (plus U)) :=
  derivedChange (change w σ s)

/-- Naturality of the isomorphisms for the given diagrams and scalar arrow. -/
theorem iso_square (i : X ⟶ Y) (j : U ⟶ V)
    (hi : ∀ k, QuasiIso (i.app k)) (hj : ∀ l, QuasiIso (j.app l))
    (s : w ⋙ X ⟶ U ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN)
    (t : w ⋙ Y ⟶ V ⋙ (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN)
    (h : Functor.whiskerLeft w i ≫ t =
      s ≫ Functor.whiskerRight j ((ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex upN)) :
    (iso i hi).hom ≫ arrow w σ t =
      arrow w σ s ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (iso j hj).hom :=
  derivedChange_square (change w σ s) (change w σ t) (plusMap i) (plusMap j)
    (change_square w σ i j s t h)

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
