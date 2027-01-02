module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Ordinary

/-!
# Comparison at the actual algebra

Paper: Complete I.3.5.5.1, pp. 107–108. The evaluated operation is the universal algebra edge at the vertex of the coherent family, with no change of algebra.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


local notation "H" w:max => hm (ℒ w)

open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)

theorem read_pre [Y.Quasicategory] (F : nerve C ⟶ X) {p q : X ⟶ Y} (a : Edge (ℒ p) (ℒ q)) (Z : C) :
    readPoint (preArrow F (homMk a)) Z = homMk (component a (F.app _ (nerveEquiv.symm Z))) := by
  let b := (a.map ((pre F).app Y)).ofEq (pre_app_app_ihomObj₀Equiv_symm F p)
    (pre_app_app_ihomObj₀Equiv_symm F q)
  rw [preArrow_edge F a b rfl, read_edge]
  apply congrArg homMk
  apply Edge.ext
  erw [component_edge b, component_edge a]
  change (evalAt (nerveEquiv.symm Z) Y).app _
    (((pre F).app Y).app _ a.edge) = _
  rw [← NatTrans.comp_app_apply]
  exact congrArg (fun t : (ihom X).obj Y ⟶ Y => t.app _ a.edge)
    (SectionLimit.pre_eval F (nerveEquiv.symm Z))

theorem read_pre_app [Y.Quasicategory] (F : nerve C ⟶ X) {p q : X ⟶ Y}
    (a : Edge (ℒ p) (ℒ q)) (Z : C) :
    (readMap (preArrow F (homMk a))).app Z =
      homMk (component a (F.app _ (nerveEquiv.symm Z))) :=
  read_pre F a Z

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
