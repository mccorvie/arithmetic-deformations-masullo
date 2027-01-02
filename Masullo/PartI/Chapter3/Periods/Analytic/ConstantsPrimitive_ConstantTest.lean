module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ChangeTarget
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedSections

/-!
# Eliminating the constant tower in the annihilator test

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The naturality of scalar transfer, the constant-diagram calculation
and the induced linear automorphism on cohomology preserve the
defect of the named map after scalar extension.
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

/-- The ordinary comparison, without first passing to towers. -/
@[expose] def ordinaryComparison (d : P ⋙ G ≅ H ⋙ W) (hd : AcyclicImage P G)
    {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    ι.obj ((derivedSections G).obj X) ⟶
      (W).mapDerivedCategory.obj (ι.obj ((derivedSections H).obj Y)) :=
  ι.map (scalarArrow P G H W d.hom hd a)

/-- It suffices to prove the ordinary scalar comparison on cohomology
of the two sheaves, before passing to constant diagrams. -/
theorem defect_fixedArrow [Linear S D] [H.Linear S]
    (d : P ⋙ G ≅ H ⋙ W) (hd : AcyclicImage P G)
    (e : levelwise P ⋙ levelwise G ≅ levelwise H ⋙ levelwise W)
    (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    {X : C} {Y : D} (a : X ⟶ P.obj Y) (i : ℤ) (x : S)
    (ha : killsDefect x (plainTranspose f i (ordinaryComparison f P G H d hd a))) :
    killsDefect x (plainTranspose f i
      (restrictedComparison f P G H e.hom hf h (fixedArrow P a))) := by
  obtain ⟨z,hz,hs⟩ := transfer_comparison f P G H d hd e hf h ((inDegreeZero D).obj Y)
  refine defect_of_change f i x (ordinaryComparison f P G H d hd a)
    (restrictedComparison f P G H e.hom hf h (fixedArrow P a))
    (ι.mapIso (fixedSections G X)) (ι.mapIso (fixedSections H Y)) (ι.mapIso z) ?_ ?_ ha
  · intro r
    have h₁ := congrArg ι.map (hs r)
    rw [ι.map_comp, ι.map_comp] at h₁
    exact h₁
  · have hw := constantTransfer_diagram f P G H e hf h a
    rw [← hz, Category.assoc] at hw
    have hw' : scalarArrow P G H W d.hom hd a ≫ z.hom ≫
        (W).mapDerivedCategoryPlus.map (fixedSections H Y).hom =
        (fixedSections G X).hom ≫ (RlimModules R).map
          (scalarArrow (levelwise P) (levelwise G) (levelwise H) (levelwise W)
            e.hom h (fixedArrow P a)) ≫ (restrictLimit f hf).hom.app _ := by
      erw [scalarArrow, Category.assoc]
      exact hw
    have h₁ := congrArg ι.map hw'
    erw [ι.map_comp, ι.map_comp, ι.map_comp (fixedSections G X).hom] at h₁
    exact h₁

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
