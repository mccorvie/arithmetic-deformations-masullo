module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Evaluate
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Discrete

/-!
# Detection on constant algebras

Paper: Complete I.3.5.5.1, pp. 107–108. Compare morphisms by the ordinal resolution of each input.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
variable {R : Type} [CommRing R] [Y.Quasicategory]
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "U" => (ULift.downFunctor : (ULift SimplexCategory : Type 1) ⥤ SimplexCategory)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)

/-- Test coherent maps into a functor satisfying ordinal descent. Only the
source must invert the level maps. Equality on constants must hold as a
single equality of coherent transformations. -/
theorem detect_on_constants (Z : SimplexCategory ⥤ CommAlgCat.{0} R)
    {p q : nerve (S) ⟶ Y}
    (hp : ∀ m, ((nerve.edgeMk ((levels Z).app m)).map p).IsEquivalence)
    (hq : IsLimitCone (RowLimit.strict (blocks Z) (source Z) ≫ q))
    (a b : hm (ℒ p) ⟶ hm (ℒ q))
    (h : (preH (nerveMap (C₀))).map a = (preH (nerveMap (C₀))).map b) :
    (atH (nerveEquiv.symm Z)).map a = (atH (nerveEquiv.symm Z)).map b := by
  have ht : Limits.IsTerminal (ULift.up.{1} (⦋0⦌ : SimplexCategory)) :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ SimplexCategory.isTerminalZero.from X.down)
      fun X m ↦ SimplexCategory.isTerminalZero.hom_ext _ _
  refine strict_test (blocks Z) (source Z) ht hq a b ?_
  let τ := Functor.whiskerLeft (U) (levels Z)
  refine move_equality _ (pre_equivalence p τ fun m => hp m.down) a b ?_
  have hpre : (pre (nerveMap (U ⋙ Z ⋙ C₀))).app Y =
      (pre (nerveMap (C₀))).app Y ≫ (pre (nerveMap (U ⋙ Z))).app Y := by
    rw [show nerveMap (U ⋙ Z ⋙ C₀) = nerveMap (U ⋙ Z) ≫ nerveMap (C₀) from rfl, pre_map]
    rfl
  rw [hpre]
  obtain ⟨a, rfl⟩ := homMk_surjective a
  obtain ⟨b, rfl⟩ := homMk_surjective b
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h ⊢
  exact congrArg (preH (nerveMap (U ⋙ Z))).map h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
