module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Absolute
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Cohomology

/-!
# The absolute comparison on higher direct images

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. For a structure morphism to
Spec ℂ the target site has just one point. Full faithfulness of evaluation
defines the comparison uniquely from the exact inverse-image map on Ext.
The isomorphism assertion for proper schemes and torsion coefficients is
kept as a proposition.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open Masullo.ADI.Scholze Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Ab₂" => (AddCommGrpCat : Type 3)
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "C(" s ")" => complexPointSpace s
local notation "Γₐ" => Functor.obj (sheafSections J(C(𝟙 pt)) Ab₁) (op ⊤)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

/-- Evaluate at the classical base point in the Ext universe. -/
@[expose] public def evaluate : Sheaf J(C(𝟙 pt)) Ab₁ ⥤ Ab₂ :=
  Γₐ ⋙ AddCommGrpCat.uliftFunctor.{2,1}

public instance evaluateFull : evaluate.Full :=
  inferInstanceAs ((Γₐ ⋙ AddCommGrpCat.uliftFunctor.{2,1}).Full)

public instance evaluateFaithful : evaluate.Faithful :=
  inferInstanceAs ((Γₐ ⋙ AddCommGrpCat.uliftFunctor.{2,1}).Faithful)

variable {X : Scheme.{0}} (s : X ⟶ pt) (n : ℕ)

/-- Étale cohomology as a functor, with the comparison to the inverse image. -/
@[expose] public def imageTransformation :
    Sheaf.functorH.{2,1} X.smallEtaleTopology n ⟶
      inverseImage s ⋙ Sheaf.functorH.{2,1} J(C(s)) n where
  app F := AddCommGrpCat.ofHom (imageClass s F n)
  naturality _ _ u := AddCommGrpCat.ext (fun x ↦ imageClass_map s u n x)

/-- The source of the absolute higher direct image comparison. -/
@[expose] public def higherSource :
    Sheaf X.smallEtaleTopology Ab₁ ⥤ Sheaf J(C(𝟙 pt)) Ab₁ :=
  (smallEtalePushforwardAb s).rightDerived n ⋙ inverseImage (𝟙 pt)

/-- The target of the absolute higher direct image comparison. -/
@[expose] public def higherTarget :
    Sheaf X.smallEtaleTopology Ab₁ ⥤ Sheaf J(C(𝟙 pt)) Ab₁ :=
  inverseImage s ⋙ (TopCat.Sheaf.pushforward Ab₁ (structureMap s)).rightDerived n

/-- The source evaluated at the base point. -/
public def higherSourceIso :
    higherSource s n ⋙ evaluate ≅ Sheaf.functorH.{2,1} X.smallEtaleTopology n :=
  Functor.isoWhiskerLeft ((smallEtalePushforwardAb s).rightDerived n)
    (Functor.isoWhiskerRight inversePointSections AddCommGrpCat.uliftFunctor.{2,1}) ≪≫
    etaleHigherSections s n

/-- The target evaluated at the base point. -/
public def higherTargetIso :
    higherTarget s n ⋙ evaluate ≅ inverseImage s ⋙ Sheaf.functorH.{2,1} J(C(s)) n :=
  Functor.isoWhiskerLeft (inverseImage s) (classicalHigherSections s n)

private def evaluatedComparison : higherSource s n ⋙ evaluate ⟶ higherTarget s n ⋙ evaluate :=
  (higherSourceIso s n).hom ≫ imageTransformation s n ≫ (higherTargetIso s n).inv

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The absolute comparison
`ε* Rⁿs_* F ⟶ Rⁿs_an,* ε* F` on the one-point classical base. -/
public def higherComparison : higherSource s n ⟶ higherTarget s n where
  app F := evaluate.preimage ((evaluatedComparison s n).app F)
  naturality F G u := by
    apply evaluate.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    exact (evaluatedComparison s n).naturality u

/-- The comparison on sections is the inverse-image map on extensions. -/
public theorem higherComparison_evaluate (F : Sheaf X.smallEtaleTopology Ab₁) :
    (higherSourceIso s n).inv.app F ≫ evaluate.map ((higherComparison s n).app F) ≫
      (higherTargetIso s n).hom.app F = (imageTransformation s n).app F := by
  have h : evaluate.map ((higherComparison s n).app F) = (evaluatedComparison s n).app F :=
    evaluate.map_preimage _
  rw [h, evaluatedComparison, NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Iso.inv_hom_id_app_assoc]

/-- The absolute proper, torsion-coefficient case of SGA 4 XVI, Theorem 4.1,
as used in Complete Theorem I.3.5.3.2, p. 103. -/
@[expose] public def AbsoluteComparisonIso : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ pt) [IsProper s] (F : Sheaf X.smallEtaleTopology Ab₁),
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F →
      ∀ n : ℕ, IsIso ((higherComparison s n).app F)

/-- Transporting the higher comparison along the evaluation isomorphisms. -/
public theorem imageTransformation_isIso (h : AbsoluteComparisonIso) [IsProper s]
    (F : Sheaf X.smallEtaleTopology Ab₁)
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) :
    IsIso ((imageTransformation s n).app F) := by
  have := h s F hF n
  rw [← higherComparison_evaluate]
  infer_instance

/-- Evaluation at a constant sheaf followed by the canonical identification
of its inverse image gives the finite-coefficient comparison. -/
public theorem comparisonMap_bijective (h : AbsoluteComparisonIso) [IsProper s]
    (A : Ab₁) (hA : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      ((constantSheaf X.smallEtaleTopology Ab₁).obj A)) :
    Function.Bijective (comparisonMap s A n) := by
  let F := (constantSheaf X.smallEtaleTopology Ab₁).obj A
  have := imageTransformation_isIso s n h F hA
  let g := (Sheaf.functorH.{2,1} J(C(s)) n).mapIso ((constantIso s).app A)
  exact ConcreteCategory.bijective_of_isIso ((imageTransformation s n).app F ≫ g.hom)

end Masullo.Complete.EtaleToClassicalSite
