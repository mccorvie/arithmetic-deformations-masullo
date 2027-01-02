module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Contraction

/-!
# The criterion on a strict resolution

Paper: Complete I.3.5.5.1, pp. 107–108. A limit in the target suffices when the source
is obtained by applying any functor to an ordinary diagram with terminal index.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

variable {J : Type} [Category.{0} J]
  {A B : Type 1} [Category.{0} A] [Category.{0} B] (T : J ⥤ A) (c : Cone T)

local notation "N" => nerve (ULift J : Type 1)

open CAlgEndpoint
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "cone₀" => RowLimit.strict T c
local notation "tip₀" => joinApex (N)
local notation "base₀" => join.inr Δ[0] (N)

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

variable [Y.Quasicategory]

theorem strict_test {j : ULift.{1} J} (hj : Limits.IsTerminal j)
    {p q : nerve A ⟶ Y} (hq : IsLimitCone ((cone₀) ≫ q))
    (a b : hm (ℒ p) ⟶ hm (ℒ q))
    (h : (preH (nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ T))).map a =
      (preH (nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ T))).map b) :
    (atH (nerveEquiv.symm c.pt)).map a = (atH (nerveEquiv.symm c.pt)).map b := by
  obtain ⟨e, he⟩ := from_constant T c p
  obtain ⟨a,rfl⟩ := homMk_surjective a
  obtain ⟨b,rfl⟩ := homMk_surjective b
  let i := (pre (cone₀)).app Y
  let a' := (a.map i).ofEq (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)
  let b' := (b.map i).ofEq (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)
  have h₀ : (preH (base₀)).map (homMk a') = (preH (base₀)).map (homMk b') := by
    have hp : i ≫ (pre (base₀)).app Y =
        (pre (nerveMap ((ULift.downFunctor : ULift.{1} J ⥤ J) ⋙ T))).app Y := by
      rw [← RowLimit.strict_right T c, pre_map]
      rfl
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h ⊢
    rw [← hp] at h
    refine Arrow.mk_injective _ _ (Eq.trans ?_ (Eq.trans (congrArg Arrow.mk h) ?_)) <;>
      exact arrow_of_edge _ _ rfl
  have hy := detect_to_limit (isLimitCone_const_of_isTerminal.{1,0} hj _) hq e he
    (homMk a') (homMk b') h₀
  have hp : i ≫ evalAt (tip₀) Y = evalAt (nerveEquiv.symm c.pt) Y := by
    rw [show i = (pre (cone₀)).app Y from rfl, pre_eval, vertex_eq]
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hy ⊢
  rw [← hp]
  refine Arrow.mk_injective _ _ (Eq.trans ?_ (Eq.trans (congrArg Arrow.mk hy) ?_)) <;>
    exact arrow_of_edge _ _ rfl

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
