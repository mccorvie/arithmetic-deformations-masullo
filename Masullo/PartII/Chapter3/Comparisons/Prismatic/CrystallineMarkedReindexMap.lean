module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindexResolution
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Rows

/-!
# Reindexing the derived chart limit and the lifted cofaces

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. We retain the change
from homotopy localization to complex localization at the target and
the extension exchange on the raised cofaces.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Reindex

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
attribute [local instance] HasDerivedCategory.standard openLimits chartEnough chartAdd chartConst

universe u
variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R] (e : J ≌ I)

local notation "rl" => diagramRlim R J ⋙ Plus.ι

/-- Pull a bounded-below complex of large modules back along the chart equivalence. -/
@[expose] def reindexComplex (R : Type u) [CommRing R] :
    CochainComplex.Plus (I ⥤ ModuleCat.{u+1} R) ⥤ CochainComplex.Plus (J ⥤ ModuleCat.{u+1} R) :=
  (e.congrLeft (E := ModuleCat.{u+1} R)).inverse.mapCochainComplexPlus

/-- The change of indexing category, with the same computation on injectives
and the same last localization isomorphism as in the source comparison. -/
@[expose] def reindexLimit (X : CochainComplex.Plus (I ⥤ ModuleCat.{u+1} R)) :
    chartLimit X ≅ Plus.ι.obj ((diagramRlim R J).obj
      (Plus.Q.obj ((reindexComplex e R).obj X))) := by
  have : (e.congrLeft (E := ModuleCat.{u+1} R)).inverse.Additive := ⟨by intros; rfl⟩
  let T := lim (J := I) (C := ModuleCat.{u+1} R)
  let L := lim (J := J) (C := ModuleCat.{u+1} R)
  let V := (e.congrLeft (E := ModuleCat.{u+1} R)).inverse
  let t : T ⋙ 𝟭 _ ≅ V ⋙ L :=
    (Functor.Initial.limIso (E := ModuleCat.{u+1} R) e.functor).symm
  let W := V.mapCochainComplexPlus.obj X
  exact (Functor.mapDerivedCategoryIdIso _).symm.app (chartLimit X) ≪≫
    compareDerived T V L t X ≪≫
    (rl).mapIso (Plus.ι.preimageIso
      ((quotientCompQhIso _).app W.obj ≪≫ ((Plus.QCompιIso _).app W).symm))

variable (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
  (A : Plus (J ⥤ ModuleCat.{u+1} R))
  (a : Plus.ι.obj A ≅ largeObject R (cofaceModels (e.functor ⋙ Z)))

local notation "K" => diagramComplex (Z ⋙ affineCochains R)

/-- Change from the transposed large model to the raised chart complex,
then lift the resulting isomorphism along the full inclusion of `D⁺`. -/
@[expose] def sourceDiagramIso :
    A ≅ Plus.Q.obj ((reindexComplex e R).obj (largeDiagram (K))) :=
  Plus.ι.preimageIso
    (a ≪≫ Q.mapIso (mapHomologicalComplexExtendIso (raiseDiagram R e) (K)
      ComplexShape.embeddingUpNat) ≪≫
      ((Plus.QCompιIso _).app ((reindexComplex e R).obj (largeDiagram (K)))).symm)

/-- The source comparison through the explicit reindexing isomorphism. -/
@[expose] def sourceComparison :
    Plus.ι.obj ((diagramRlim R J).obj A) ≅ chartLimit (largeDiagram (K)) :=
  (rl).mapIso (sourceDiagramIso e Z A a) ≪≫ (reindexLimit e (largeDiagram (K))).symm

section Cofaces

open _root_.Masullo.ADIV.PrimeComparison.CechCochains AlgebraicTopology

local notation "pairs" => Functor.uncurry.obj Z ⋙ forgetMod R

/-- The inverse currying unit on chart cochains, before assembly. -/
@[expose] def cofaceChange :
    Functor.curry.obj (pairs) ⋙ alternatingCofaceMapComplex _ ≅ Z ⋙ affineCochains R :=
  Functor.isoWhiskerRight
    (Functor.currying.unitIso.app
      (Z ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (forgetMod R))).symm _

/-- The isomorphism from raised alternating cofaces on pairs to raised chart
cochains, induced by the inverse currying unit. -/
@[expose] def kappa :
    largeDiagram (simplexComplex.obj (pairs)) ≅ largeDiagram (K) := by
  let a := (cofaceChange Z).hom
  have (n : ℕ) (c : I) : IsIso (((assembleMap a).f n).app c) := by
    rw [assembleMap_app]
    exact inferInstanceAs (IsIso (((cofaceChange Z).hom.app c).f n))
  have (n : ℕ) : IsIso ((assembleMap a).f n) := NatIso.isIso_of_isIso_app _
  have ha : IsIso (assembleMap a) := HomologicalComplex.Hom.isIso_of_components _
  let b := @asIso _ _ _ _ (assembleMap a) ha
  let U := (Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  exact ObjectProperty.isoMk _ ((U.mapHomologicalComplex _).mapIso
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso b))

/-- The forward map of the currying comparison is the actual assembled map. -/
theorem kappa_hom :
    (kappa Z).hom = largeMap (assembleMap (cofaceChange Z).hom) := by rfl

end Cofaces

end Masullo.ADIV.PrimeComparison.MarkedDescent.Reindex
