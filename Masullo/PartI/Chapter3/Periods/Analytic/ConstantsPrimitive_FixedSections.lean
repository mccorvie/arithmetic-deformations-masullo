module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DiagramTransfer

/-!
# Ordinary sections and the two constant towers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The isomorphism on sections incorporates the degree zero insertion.
The tower map therefore uses exactly the same chosen representative
as the arrow constructed from the finite coefficient sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


attribute [local instance] levelLex levelRex

variable {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]
    {R S : Type 1} [CommRing R] [CommRing S]
    (f : R →+* S) (P : D ⥤ C) [P.Additive] (G : C ⥤ ModuleCat.{1} R) [G.Additive]
    (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat S : Type 2) ⥤ (ModuleCat R : Type 2))

local notation "RG" => (Q ⋙ G.rightDerivedFunctorPlus)
local notation "RH" => (Q ⋙ H.rightDerivedFunctorPlus)
local notation "TG" => (Q ⋙ Functor.rightDerivedFunctorPlus (levelwise G) ⋙ RlimModules R)
local notation "TH" => (Q ⋙ Functor.rightDerivedFunctorPlus (levelwise H) ⋙ RlimModules S)

/-- Compute the derived sections of a constant tower at a sheaf. -/
@[expose] def fixedSections (X : C) :
    (derivedSections G).obj X ≅
    (RlimModules R).obj ((derivedSections (levelwise G)).obj ((Δ(C)).obj X)) :=
  (constantSections G).app ((inDegreeZero C).obj X) ≪≫
    (TG).mapIso (singleInsert Δ(C) X).symm

theorem fixedSections_hom (X : C) :
    (fixedSections G X).hom = (constantSections G).hom.app ((inDegreeZero C).obj X) ≫
      (TG).map (singleInsert Δ(C) X).inv := rfl

/-- Transfer for the towers followed by the fixed restriction isomorphism. -/
@[expose] def towerTransfer (e : levelwise P ⋙ levelwise G ≅ levelwise H ⋙ levelwise W)
    (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G)) :
    (levelwise P).mapCochainComplexPlus ⋙ TG ⟶ TH ⋙ (W).mapDerivedCategoryPlus :=
  Functor.whiskerRight
    (scalarTransfer (levelwise P) (levelwise G) (levelwise H) (levelwise W) e.hom h)
      (RlimModules R) ≫
    Functor.whiskerLeft (Q ⋙ (levelwise H).rightDerivedFunctorPlus) (restrictLimit f hf).hom

/-- The comparison of transfers on the constantly extended finite map. -/
theorem constantTransfer_diagram (e : levelwise P ⋙ levelwise G ≅ levelwise H ⋙ levelwise W)
    (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    G.rightDerivedFunctorPlus.map (Q.map (singleMap P a)) ≫
      (constantTransfer f P G H e hf h).app ((inDegreeZero D).obj Y) ≫
        (W).mapDerivedCategoryPlus.map (fixedSections H Y).hom =
      (fixedSections G X).hom ≫
        (RlimModules R).map (scalarArrow (levelwise P) (levelwise G) (levelwise H)
          (levelwise W) e.hom h (fixedArrow P a)) ≫ (restrictLimit f hf).hom.app _ := by
  have hw := transfer_diagram P.mapCochainComplexPlus (levelwise P).mapCochainComplexPlus
    (Δ(C)).mapCochainComplexPlus (Δ(D)).mapCochainComplexPlus
    RG TG RH TH (W).mapDerivedCategoryPlus (constantSections G) (constantSections H)
    (swapComplex P) (towerTransfer f P G H e hf h)
    (singleMap P a) (singleMap (levelwise P) (fixedArrow P a))
    (singleInsert Δ(C) X) (singleInsert Δ(D) Y) (single_swap P a)
  erw [scalarArrow, (RlimModules R).map_comp, fixedSections_hom, fixedSections_hom]
  simp only [constantTransfer, transferSource, transferTarget, towerTransfer,
    NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Iso.trans_hom,
    Category.assoc] at hw ⊢
  erw [Category.assoc]
  exact hw

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
