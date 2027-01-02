module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Ordered
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Formula

/-!
# Computing all operations of a strict algebra in the derived fibre

Paper: Complete I.3.5.5.1, pp. 107–108. With the comparison fixed by the coCartesian family, the operation in the derived operator fibre is exactly localization of the ordered fibrewise product.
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

open CategoryOfOperators DiscreteResolution
attribute [local instance high] resolutionFlatBraided
local notation "Tup" k:max => strictTuple R k
local notation "incl" k:max => CategoryOfOperators.ι Flat k
local notation "sOp" => strictOperator Flat

local notation "sourceTuple" => nerveMap (Tup m) ≫ onTuples R m
local notation "targetTuple" => nerveMap (Tup n) ≫ onTuples R n
local notation "pushedTuple" => nerveMap ((Tup m) ⋙ tensorTransport R u) ≫ onTuples R n
local notation "prodEdge" => mapTransformation (onTuples R n) (fibreMultiplication R u)
local notation "U" => nerve (CommMon Flat)

local notation "Str" => strictToCAlg R (And.left (TotalLoc.endpoint R)) (And.right (TotalLoc.endpoint R))
local notation "At" i:max => atArity (P) i

@[expose] def strictOperation (T : CoCartesianTransport (P) (nerve.edgeMk u)) :
    H ((sourceTuple) ≫ T.functor) ⟶ H (targetTuple) :=
  eqToHom (show H ((sourceTuple) ≫ T.functor) = H ((Str ≫ At m) ≫ T.functor)
    from by rw [arity_strict]) ≫ preArrow (Str) (homMk (operation (P) u T)) ≫
    eqToHom (show H (Str ≫ At n) = H (targetTuple) from by rw [arity_strict])

theorem strictOperation_eq (T : CoCartesianTransport (P) (nerve.edgeMk u))
    (χ : H ((Src) ≫ T.functor) ≅ H (Tgt))
    (hχ : homMk (liftedEdge (P) T (Src)) ≫ postArrow (I n) χ.hom =
      homMk (tensorEdge R u (TotalLoc.endpoint R).1)) :
    strictOperation R u T = preArrow (nerveMap (Tup m)) χ.hom ≫ homMk (prodEdge) := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  obtain ⟨d,hd,h⟩ := prescribed_factor (P) u T (Str) (sourceTuple) (targetTuple)
    (arity_strict R m) (arity_strict R n)
  have : ((ihom (U)).obj (fiber (P) (nerveEquiv.symm n) : SSet)).Quasicategory :=
    inferInstanceAs (((ihom (U)).obj (fiber (P) n.vertex : SSet)).Quasicategory)
  apply cancel_lifted (P) T (sourceTuple) (targetTuple)
  exact h.trans ((strict_tuple_lift R u (TotalLoc.endpoint R).1 T χ hχ).trans
    (strict_total_triangle R u (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 d hd)).symm


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
