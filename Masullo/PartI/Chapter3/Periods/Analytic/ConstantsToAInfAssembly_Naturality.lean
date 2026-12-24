module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Change

/-!
# Functoriality of the morphism before completion
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers levelLex levelRex

section

variable
  {C : Type 2} {D : Type 2}
  [Category.{1} C] [Category.{1} D]
  [Abelian C] [Abelian D]

@[expose] def levelTrans {F G : C ⥤ D} (e : F ⟶ G) : levelwise F ⟶ levelwise G :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).map e

end

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [u.IsContinuous J K] (A : Type 1) [CommRing A]

local instance towerGroth :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

theorem lexImage [RepresentablyFlat u] :
    (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).PreservesInjectiveObjects := by
  have := AOmega.inverseImageLex J K A u
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).whiskerRight ℕᵒᵖ)

theorem towerImage [Stacks.Sites.PreservesCoveringPullbacks J u] [Module.Flat ℤ A] (X : C) :
    AcyclicImage (levelwise (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K))
      (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X))) := by
  have : PreservesFiniteLimits ((sheafSections J (ModuleCat.{1} A)).obj (op X)) :=
    preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J (ModuleCat.{1} A)).symm
  exact towerAcyclic _ _ (changeAcyclic J K u A X)

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasFiniteLimits C] [HasFiniteLimits D] (S : Data C) (T : Data D)
    (u : C ⥤ D) [u.IsContinuous (EtaleSite S) (EtaleSite T)]
    (v : (objects S).FullSubcategory ⥤ (objects T).FullSubcategory)
    [v.IsContinuous (ProEtaleSite S) (ProEtaleSite T)]
    (β : ν S ⋙ v ≅ u ⋙ ν T)

local notation "U" r:max => u.sheafPushforwardContinuous (ModuleCat r) (EtaleSite S) (EtaleSite T)
local notation "V" r:max => v.sheafPushforwardContinuous (ModuleCat r) (ProEtaleSite S) (ProEtaleSite T)
local notation "G" r:max => levelwise (global S r)
local notation "G'" r:max => levelwise (global T r)
local notation "H" r:max => levelwise (directImage S r ⋙ global S r)
local notation "H'" r:max => levelwise (directImage T r ⋙ global T r)

section

variable {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)
    (t : (⊤_ D) ⟶ u.obj (⊤_ C))

/-- The two maps on sections, with the terminal object on the pro-étale
site chosen by the inclusion of constant pro-objects. -/
@[expose] def etaleSectionsChange (R : Type 1) [CommRing R] :
    levelwise (U R) ⋙ G R ⟶ G' R :=
  levelTrans (sectionsChangeOf (EtaleSite S) (EtaleSite T) u R t)

@[expose] def proSectionsChange (A : Type 1) [CommRing A] :
    levelwise (V A) ⋙ H A ⟶ H' A :=
  levelTrans (sectionsChangeOf (ProEtaleSite S) (ProEtaleSite T) v A
    ((ν T).map t ≫ β.inv.app (⊤_ C)))

@[expose] def towerExchange :
    levelwise (push T f) ⋙ levelwise (U R) ⟶ levelwise (V A) ⋙ levelwise (push S f) :=
  levelTrans (exchange S T u v β f)

theorem sectionCompatibility (Y : ℕᵒᵖ ⥤ Sheaf (ProEtaleSite T) (ModuleCat.{1} A)) :
    (etaleSectionsChange S T u t R).app ((levelwise (push T f)).obj Y) =
      (G R).map ((towerExchange S T u v β f).app Y) ≫
        (levelwise (ModuleCat.restrictScalars f)).map ((proSectionsChange S T u v β t A).app Y) := by
  apply NatTrans.ext
  funext i
  let W := ModuleCat.restrictScalars.{1} f
  let M := (Y.obj i).obj ⋙ W
  change M.map ((ν T).map t).op =
    M.map (β.hom.app (⊤_ C)).op ≫ M.map ((ν T).map t ≫ β.inv.app (⊤_ C)).op
  erw [← M.map_comp, ← op_comp, Category.assoc, β.inv_hom_id_app, Category.comp_id]

end

section

variable (p : ℕ) [Fact p.Prime] {A : Type 1} [CommRing A]
  (F : Sheaf (ProEtaleSite S) CommRingCat.{1}) (F' : Sheaf (ProEtaleSite T) CommRingCat.{1})
  (a : ∀ X, ZMod p →+* F.obj.obj X) (a' : ∀ X, ZMod p →+* F'.obj.obj X)
  (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)
  (b' : (Functor.const (objects T).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F').obj)
  (α : F.obj ⟶ v.op ⋙ F'.obj)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "W" => periodTower S p F a b
local notation "W'" => periodTower T p F' a' b'

variable (t : (⊤_ D) ⟶ u.obj (⊤_ C))

/-- Pullback on the étale diagram of derived sections. -/
@[expose] def etalePull [RepresentablyFlat u] :
    (derivedSections (G R)).obj (constantTower S p) ⟶
      (derivedSections (G' R)).obj (constantTower T p) := by
  have := lexImage (EtaleSite S) (EtaleSite T) u R
  exact siteArrow (levelwise (U R)) (G R) (G' R)
    (etaleSectionsChange S T u t R) (acyclicImage_inj _ _) (constantsChange S T u p)

variable [Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite S) v] [Module.Flat ℤ A]

/-- Pullback on derived sections of the Witt diagrams. -/
@[expose] def wittPull (h : Compatible S T v p F F' b b' α) :
    (derivedSections (H A)).obj W ⟶ (derivedSections (H' A)).obj W' :=
  siteArrow (levelwise (V A)) (H A) (H' A) (proSectionsChange S T u v β t A)
    (towerImage (ProEtaleSite S) (ProEtaleSite T) v A ((ν S).obj (⊤_ C)))
    (changeTower S T v p F F' a a' b b' α h)

variable [RepresentablyFlat u] (f : ULift.{1} ℤ_[p] →+* A)

/-- Transfer the square of finite scalar maps to the derived categories
of towers, retaining the scalar restriction on the right. -/
theorem sectionsNaturality (hf : f.Flat) (h : Compatible S T v p F F' b b' α) :
    etalePull S T u p t ≫ sectionsArrow T p F' a' b' f hf =
    sectionsArrow S p F a b f hf ≫
      (levelwise (ModuleCat.restrictScalars f)).mapDerivedCategoryPlus.map
        (wittPull S T u v β p F F' a a' b b' α t h) := by
  have := lexImage (EtaleSite S) (EtaleSite T) u R
  have := pushInj S f hf
  have := pushInj T f hf
  refine sectionsSquare (levelwise (push S f)) (levelwise (push T f)) (levelwise (U R))
    (levelwise (V A)) (G R) (G' R) (H A) (H' A) (levelwise (ModuleCat.restrictScalars f))
    (𝟙 _) (𝟙 _) (etaleSectionsChange S T u t R) (proSectionsChange S T u v β t A)
    (towerExchange S T u v β f)
    (restrictedTower S p F a b f) (restrictedTower T p F' a' b' f) (constantsChange S T u p)
    (changeTower S T v p F F' a a' b b' α h) (acyclicImage_inj _ _) (acyclicImage_inj _ _)
    (acyclicImage_inj _ _) (towerImage (ProEtaleSite S) (ProEtaleSite T) v A ((ν S).obj (⊤_ C)))
    (acyclicImage_inj _ _) ?_ ?_
  · intro Y
    erw [NatTrans.id_app, NatTrans.id_app, Category.comp_id, Category.id_comp]
    exact sectionCompatibility S T u v β f t Y
  · apply NatTrans.ext
    funext k
    exact finiteSquare S T u v β p F F' a a' b b' α f h k.unop

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
