module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedTower

/-!
# Shifting the towers of constants and Witt sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compare the composite derived functor used for the actual arrow
with the derived functor of the composite, then reindex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open ConstantsArrow TiltedCech Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]
    (q : ℕ) (i : ℤ)

local notation "T" => (ℕᵒᵖ ⥤ C)
local notation "I" => Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "H" => homologyFunctor (ModuleCat R : Type 2) i


private def predecessor : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj n := op (n.unop - 1)
  map f := (homOfLE (Nat.sub_le_sub_right (leOfHom f.unop) 1)).op

private def succAdj : successor ⊣ predecessor where
  unit := { app := fun n => (homOfLE (Nat.le_of_eq (Nat.add_sub_cancel n.unop 1))).op }
  counit := { app := fun n => (homOfLE (show n.unop ≤ n.unop - 1 + 1 by omega)).op }

private theorem restriction_iso {D : Type 2} [Category.{1} D] [HasLimitsOfShape ℕᵒᵖ D]
    (V : ℕᵒᵖ ⥤ D) :
    IsIso (limMap (transition V)) := by
  refine ⟨limit.pre V successor, ?_, ?_⟩
  · apply limit.hom_ext
    intro n
    rw [Category.assoc, limit.pre_π, limMap_π, Category.id_comp]
    exact limit.w (successor ⋙ V) (homOfLE (Nat.le_succ n.unop)).op
  · apply limit.hom_ext
    intro n
    rw [Category.assoc, limMap_π, limit.pre_π_assoc, Category.id_comp]
    exact limit.w V (homOfLE (Nat.le_succ n.unop)).op


local notation "P" => Functor.obj (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C) successor
local notation "L" => (lim : (ℕᵒᵖ ⥤ (ModuleCat R : Type 2)) ⥤ ModuleCat R)

variable [(levelwise G).PreservesInjectiveObjects]

/-- The transition to the original tower from the shifted tower becomes
an isomorphism on the derived limit of derived sections. -/
theorem towerLimit_transition (X : T) :
    IsIso ((towerLimit G).map ((I).map (transition X))) := by
  let : (L).Additive := Functor.additive_of_preserves_binary_products _
  have : (P).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (succAdj.whiskerLeft C)
  have : PreservesFiniteLimits P := ⟨by intros; infer_instance⟩
  have : PreservesFiniteColimits P := ⟨by intros; infer_instance⟩
  let τ : P ⟶ 𝟭 _ :=
    { app := transition
      naturality := fun X Y f => NatTrans.ext <| funext fun n =>
        (f.naturality (homOfLE (Nat.le_succ n.unop)).op).symm }
  let e : (levelwise G ⋙ L).rightDerivedFunctorPlus ⋙ Plus.ι ≅ towerLimit G :=
    Functor.isoWhiskerRight (Functor.rightDerivedFunctorPlusCompIso (levelwise G) L) Plus.ι
  have ht : IsIso (((levelwise G ⋙ L).rightDerivedFunctorPlus ⋙ Plus.ι).map
      ((I).map (transition X))) :=
    derived_reindex (levelwise G ⋙ L) P (𝟭 _) τ (fun Y => restriction_iso (Y ⋙ G)) X
  suffices IsIso (e.hom.app _ ≫ (towerLimit G).map ((I).map (transition X))) from
    IsIso.of_isIso_comp_left (e.hom.app _) _
  rw [← e.hom.naturality]
  infer_instance

theorem reducedSections_transition (X : T) :
    IsIso ((I ⋙ reducedSections G q i).map (transition X)) := by
  have := towerLimit_transition G X
  exact (derivedReduction q ⋙ H).map_isIso ((towerLimit G).map ((I).map (transition X)))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
