module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Point
public import Mathlib.Topology.Sheaves.Functors
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Absolute_Imports

/-!
# Evaluating higher direct images over the base point

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Evaluation at the terminal
object of the base is exact. Commute it past the right derived functor and
identify the resulting derived sections with cohomology in the Ext universe
used for the finite comparison.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open Masullo.ADI.Scholze Stacks.EtaleCohomology Stacks.Cohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "C(" s ")" => complexPointSpace s
local notation "Γₑ" => Functor.obj (sheafSections (Scheme.smallEtaleTopology pt) Ab₁)
  (op (Scheme.Etale.mk (𝟙 pt)))
local notation "Γₐ" => Functor.obj (sheafSections J(C(𝟙 pt)) Ab₁) (op ⊤)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section General

universe u v

private def changeExt {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
    [HasSheafify J Ab₁] [HasExt.{1} (Sheaf J Ab₁)] [HasExt.{2} (Sheaf J Ab₁)]
    (n : ℕ) : Sheaf.functorH.{1,1} J n ⋙ AddCommGrpCat.uliftFunctor.{2,1} ≅ Sheaf.functorH.{2,1} J n :=
  NatIso.ofComponents (fun F ↦
    (AddEquiv.ulift.trans (SimplicialComponent.extChgUnivAddEquiv.{1,2} :
      Sheaf.H.{1} F n ≃+ Sheaf.H.{2} F n)).toAddCommGrpIso) (by
      intro F G f
      apply AddCommGrpCat.ext
      intro x
      exact BiggerSite.extChgUnivAddEquiv_sheafH_map.{1,2} f n x.down)

private def atTerminal {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasInjectiveResolutions A] (F : A ⥤ B) [F.Additive]
    (E : B ⥤ Ab₁) [E.IsEquivalence] [E.Additive]
    (G : A ⥤ Ab₁) [G.Additive] (e : F ⋙ E ≅ G) (n : ℕ) :
    F.rightDerived n ⋙ E ≅ G.rightDerived n :=
  have : E.PreservesHomology := Functor.preservesHomologyOfExact _
  (Functor.rightDerivedCompIso F E n).symm ≪≫ Functor.rightDerivedIsoOfNatIso e n

end General

variable {X : Scheme.{0}} (s : X ⟶ pt)

private instance largeGrothendieck (T : TopCat.{0}) :
    IsGrothendieckAbelian.{1} (Sheaf J(T) Ab₁) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

public instance classicalEnoughInjectives (T : TopCat.{0}) :
    EnoughInjectives (Sheaf J(T) Ab₁) :=
  (largeGrothendieck T).enoughInjectives

public instance classicalPushAdd (T W : TopCat.{0}) (f : T ⟶ W) :
    (TopCat.Sheaf.pushforward Ab₁ f).Additive where
  map_add := by intros; rfl

/-- The map on complex points of the structure morphism. -/
@[expose] public def structureMap : C(s) ⟶ C(𝟙 pt) := pointMap s (Category.comp_id s)

attribute [local instance] GlobalSections.additive_Γ

/-- Evaluating the étale higher direct image at Spec ℂ gives the usual
étale cohomology functor, naturally in the abelian sheaf. -/
public def etaleHigherSections (n : ℕ) :
    (smallEtalePushforwardAb s).rightDerived n ⋙ Γₑ ⋙ AddCommGrpCat.uliftFunctor.{2,1} ≅
      Sheaf.functorH.{2,1} X.smallEtaleTopology n := by
  have : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology Ab₁) :=
    isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
  have : (Γₑ).Additive := Functor.additive_of_preserves_binary_products _
  let e := smallEtalePushforwardAbΓIso s ≪≫
    (Sheaf.ΓNatIsoSheafSections _ Ab₁ (etaleTerminal X)).symm
  exact Functor.isoWhiskerRight (atTerminal _ _ _ e n ≪≫
    GlobalSections.rightDerivedΓIsoFunctorH.{1} X.smallEtaleTopology n) AddCommGrpCat.uliftFunctor.{2,1} ≪≫
    changeExt _ n

/-- Evaluation of the classical higher direct image at the one-point base. -/
public def classicalHigherSections (n : ℕ) :
    (TopCat.Sheaf.pushforward Ab₁ (structureMap s)).rightDerived n ⋙ Γₐ ⋙ AddCommGrpCat.uliftFunctor.{2,1} ≅
      Sheaf.functorH.{2,1} J(C(s)) n := by
  have : (Γₐ).Additive := Functor.additive_of_preserves_binary_products _
  let e : TopCat.Sheaf.pushforward Ab₁ (structureMap s) ⋙ Γₐ ≅ Sheaf.Γ J(C(s)) Ab₁ :=
    (Sheaf.ΓNatIsoSheafSections J(C(s)) Ab₁ isTerminalTop).symm
  exact Functor.isoWhiskerRight (atTerminal _ _ _ e n ≪≫
    GlobalSections.rightDerivedΓIsoFunctorH.{1,0,0} J(C(s)) n) AddCommGrpCat.uliftFunctor.{2,1} ≪≫
    changeExt J(C(s)) n

end Masullo.Complete.EtaleToClassicalSite
