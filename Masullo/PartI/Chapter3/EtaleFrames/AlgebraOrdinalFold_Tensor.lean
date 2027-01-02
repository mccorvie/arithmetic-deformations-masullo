module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Factor

/-!
# Comparison with ordered tensor transport

Paper: Complete I.3.5.5.1, pp. 107–108. Specify the comparison by its equation with the localized pushforward in the total category of operators.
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


open TauCeti CAlgEndpoint
local notation "H" w:max => hm (ℒ w)
variable (R : Type) [CommRing R]
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => derivedArity R
local notation "I" i:max => Subcomplex.ι (fiber (P) (FinPointed.vertex i))
variable {m n : FinPointed.{1}} (u : m ⟶ n)
local notation "Src" => onTuples R m
local notation "Tgt" => nerveMap (tensorTransport R u) ≫ onTuples R n
local notation "L" => tensorCylinder R u ≫ localizeOp R

@[expose] def tensorEdge (hh : PreservesOperators R) :
    Edge (ℒ ((Src) ≫ I m)) (ℒ ((Tgt) ≫ I n)) :=
  (ihomEdgeEquiv _ _).symm <| SSet.Homotopy.mk' (L)
    (tensorCylinder_spec R hh.tensor u).1 (tensorCylinder_spec R hh.tensor u).2.1

theorem tensorEdge_eq (hh : PreservesOperators R) :
    (tensorEdge R u hh).edge = SSet.yonedaEquiv (curry (L)) := by
  rw [tensorEdge, ihomEdgeEquiv_symm_apply_edge, SSet.Homotopy.mk'_h]

theorem tensor_factor (hh : PreservesOperators R) (T : CoCartesianTransport (P) (nerve.edgeMk u)) :
    ∃ χ : H ((Src) ≫ T.functor) ≅ H (Tgt),
      homMk (liftedEdge (P) T (Src)) ≫ postArrow (I n) χ.hom = homMk (tensorEdge R u hh) := by
  obtain ⟨h₀,h₁,hL,hc⟩ := tensorCylinder_spec R hh.tensor u
  exact transport_factor (P) T (tensorEdge R u hh) (L) h₀ h₁ hL hc (tensorEdge_eq R u hh)


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
