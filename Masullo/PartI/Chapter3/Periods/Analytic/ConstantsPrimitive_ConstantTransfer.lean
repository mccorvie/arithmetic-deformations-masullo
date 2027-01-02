module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_InjectiveTransfer

/-!
# Transfer through the derived limit of a constant tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Normalize both ends by the natural isomorphism for constant towers.
The remaining comparison on a complex of injectives is invertible.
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
local notation "V" => (Q ⋙ H.rightDerivedFunctorPlus)
local notation "U" => (P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus)
local notation "Z" => (Functor.mapCochainComplexPlus (Functor.const ℕᵒᵖ : D ⥤ ℕᵒᵖ ⥤ D) ⋙ Q ⋙ Functor.rightDerivedFunctorPlus (levelwise H))
local notation "L" => (Functor.mapCochainComplexPlus (Functor.const ℕᵒᵖ : D ⥤ ℕᵒᵖ ⥤ D) ⋙ Functor.mapCochainComplexPlus (levelwise P) ⋙
   Q ⋙ Functor.rightDerivedFunctorPlus (levelwise G))

/-- Comparison on the source of the transfer, including the change of diagrams. -/
@[expose] def transferSource :
    U ≅ L ⋙ RlimModules R :=
  Functor.isoWhiskerLeft P.mapCochainComplexPlus (constantSections G) ≪≫
    Functor.isoWhiskerRight (swapComplex P)
      (Q ⋙ (levelwise G).rightDerivedFunctorPlus ⋙ RlimModules R)

/-- Comparison on the restricted target of the transfer. -/
@[expose] def transferTarget (hf : f.Flat) :
    (Z ⋙ (levelwise W).mapDerivedCategoryPlus ⋙ RlimModules R) ≅
      V ⋙ (W).mapDerivedCategoryPlus :=
  Functor.isoWhiskerLeft Z (restrictLimit f hf) ≪≫
    Functor.isoWhiskerRight (constantSections H).symm (W).mapDerivedCategoryPlus

/-- The transfer computed using constant diagrams. -/
@[expose] def constantTransfer (e : levelwise P ⋙ levelwise G ≅ levelwise H ⋙ levelwise W)
    (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G)) :
    U ⟶ V ⋙ (W).mapDerivedCategoryPlus :=
  (transferSource P G).hom ≫
    Functor.whiskerLeft (Δ(D)).mapCochainComplexPlus (Functor.whiskerRight
      (scalarTransfer (levelwise P) (levelwise G) (levelwise H) (levelwise W) e.hom h)
        (RlimModules R)) ≫
    (transferTarget f H hf).hom

/-- On termwise injective complexes, both changes of diagram and the
transfer itself are invertible. -/
theorem constantTransfer_iso (e : levelwise P ⋙ levelwise G ≅ levelwise H ⋙ levelwise W)
    (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    (K : CochainComplex.Plus D)
    (hK : ∀ n : ℤ, Injective (K.obj.X n)) :
    IsIso ((constantTransfer f P G H e hf h).app K) := by
  have : (Δ(D)).PreservesInjectiveObjects := const_preserves_injectives D
  have ht := transfer_iso_on_injectives (levelwise P) (levelwise G) (levelwise H)
    (levelwise W) e h ((Δ(D)).mapCochainComplexPlus.obj K) (fun n => by
      change Injective ((Δ(D)).obj (K.obj.X n))
      have := hK n
      infer_instance)
  dsimp only [constantTransfer, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
