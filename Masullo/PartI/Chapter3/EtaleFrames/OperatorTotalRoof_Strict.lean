module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Mark

/-!
# Reading an edge induced by a strict transformation

Paper: Complete I.3.5.3.1, pp. 102–103. Evaluate the coherent cylinder on a natural transformation between two functors of parameters. The identifications on the two endpoints come from the functors alone.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R


open AlgebraTotalization DiscreteResolution

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open OperatorDescent OperatorDescent.Strings AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {W : Type} [Category.{0} W]

variable {K : Type 1} [SmallCategory K] {Q : SSet.{1}} {A B : S ⥤ K}

theorem read_strict (p : nerve K ⟶ Q) (a : A ⟶ B) :
    eqToHom (read_pre A p).symm ≫ readMap (mapTransformation p a) ≫ eqToHom (read_pre B p) =
      CategoryTheory.Functor.whiskerRight a (read p) := by
  ext s
  have h : Arrow.mk ((eqToHom (read_pre A p).symm ≫ readMap (mapTransformation p a) ≫
      eqToHom (read_pre B p)).app s) =
      Arrow.mk ((CategoryTheory.Functor.whiskerRight a (read p)).app s) := by
    erw [readMap, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app,
      eqToHom_app, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
      CategoryTheory.Functor.whiskerLeft_app, CAlgEndpoint.transform_app,
      CategoryTheory.Functor.whiskerRight_app]
    exact SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      (CAlgEndpoint.component (mapTransformation p a) (nerveEquiv.symm s)).toTruncated
      ((nerve.edgeMk (a.app s)).map p).toTruncated
        ((CAlgEndpoint.component_edge _ _).trans (AlgebraRoof.Family.mapTransformation_at p a s))
  obtain ⟨_, _, ht⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using ht

theorem read_triangle [Quasicategory Q] {F G H : nerve S ⟶ Q}
    (e : Edge pt(F) pt(G)) (f : Edge pt(G) pt(H)) (g : Edge pt(F) pt(H))
    (h : homMk e ≫ homMk f = homMk g) :
    readMap e ≫ readMap f = readMap g := by
  have he : CAlgEndpoint.transform e ≫ CAlgEndpoint.transform f = CAlgEndpoint.transform g := by
    have hc := e.compStruct f
    have ht := (homMk_eq_homMk_iff _ _).mp ((homMk_comp_homMk hc).symm.trans h)
    exact (transform_comp hc).trans
      ((transform_comp (Edge.CompStruct.idComp (e.comp f))).symm.trans (transform_comp ht.some))
  exact congrArg (CategoryTheory.Functor.whiskerLeft
    (Masullo.ADII.Affine.DerivedPilot.intoNerve S)) he

end Rows

end Masullo.Complete.EInfinity.CechLimit
