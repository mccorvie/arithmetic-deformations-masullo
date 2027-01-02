module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Under

/-!
# A comparison from the constant diagram

Paper: Complete I.3.5.5.1, pp. 107–108. Every strict cone admits a map from the constant
cone on its vertex, including after a change of the target.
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

theorem vertex_eq :
    (cone₀).app _ (tip₀) = nerveEquiv.symm c.pt := by
  rw [joinApex, ← SSet.yonedaEquiv_comp, RowLimit.strict_left]
  exact SSet.yonedaEquiv_const _

theorem from_constant (q : nerve A ⟶ Y) :
    ∃ e : Edge (ℒ (SSet.const (q.app _ (nerveEquiv.symm c.pt)) :
        join Δ[0] (N) ⟶ Y)) (ℒ ((cone₀) ≫ q)),
      (e.map (evalAt (tip₀) Y)).IsEquivalence := by
  let S := RowLimit.strict (pointed T c) (pointedCone T c)
  let v := mapTransformation q (radial c.pt)
  have h₀ : S ≫ nerveMap ((Functor.const (Under c.pt)).obj c.pt) ≫ q =
      SSet.const (q.app (op ⦋0⦌) (nerveEquiv.symm c.pt)) := by
    have he : nerveMap ((Functor.const (Under c.pt)).obj c.pt) =
        SSet.const (nerveEquiv.symm c.pt) := by
      ext n x
      refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [he]
    exact (congrArg (S ≫ ·) (SSet.const_comp (nerveEquiv.symm c.pt) q)).trans (SSet.comp_const _ _)
  have h₁ : S ≫ nerveMap (Under.forget c.pt) ≫ q = (cone₀) ≫ q :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (pointed_strict T c))
  refine ⟨(v.map ((pre S).app Y)).ofEq
    ((pre_app_app_ihomObj₀Equiv_symm _ _).trans (congrArg (ihomObj₀Equiv _ _).symm h₀))
    ((pre_app_app_ihomObj₀Equiv_symm _ _).trans (congrArg (ihomObj₀Equiv _ _).symm h₁)), ?_⟩
  let k := (pointedCone T c).pt
  have h : ((nerve.edgeMk ((radial c.pt).app k)).map q).IsEquivalence := by
    change ((nerve.edgeMk (𝟙 c.pt)).map q).IsEquivalence
    rw [nerve.edgeMk_id]
    exact (Edge.isEquivalence_id _).map q
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr h
  change (v.map (((pre S).app Y) ≫ evalAt (tip₀) Y)).edge = _
  rw [pre_eval, show S.app _ (tip₀) = nerveEquiv.symm k from
    vertex_eq (pointed T c) (pointedCone T c)]
  exact mapTransformation_at _ _ _

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
