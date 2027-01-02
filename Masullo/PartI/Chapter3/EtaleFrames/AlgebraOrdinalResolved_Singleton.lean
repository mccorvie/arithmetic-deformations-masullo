module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolved_Transport

/-!
# The output identification of the algebra resolution

Paper: Complete I.3.5.5.1, pp. 107–108. The singleton identification of the tensor calculation is the prescribed discrete marking on the output, computed with the same K-flat counit.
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


open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
attribute [local instance high] resolutionFlatBraided
variable (R : Type) [CommRing R]
local notation "H" w:max => hm (ℒ w)
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "ι" => ObjectProperty.ι (flatCochains R)
local notation "one" => FinPointed.mk 1
local notation "π" => CategoryTheory.Pi.eval (fun _ : Fin 1 ↦ Flat) 0
local notation "T₁" => onTuples R one
local notation "S₁" => onSingleton R
local notation "Q" => toSingleton R
variable {B C : Type 1} [Category.{0} B] [Category.{0} C]

variable {m : FinPointed.{1}} (u : m ⟶ one)
local notation "P" => derivedArity R
local notation "Tuples" => (Fin m.len → Flat)
local notation "Tₘ" => onTuples R m
local notation "Πu" => tensorTransport R u
local notation "Tgt" => nerveMap (Πu) ≫ T₁
local notation "Tr" => CoCartesianTransport (P) (nerve.edgeMk u)
local notation "Comparison" t:max => H ((Tₘ) ≫ CoCartesianTransport.functor t) ≅ H (Tgt)
local notation "Out" F:max => (((F ⋙ Πu) ⋙ π) ⋙ ι)
local notation "mapOut" f:max => Functor.whiskerRight
  (Functor.whiskerRight (Functor.whiskerRight f Πu) π) ι

local notation "Tup" k:max => strictTuple R k
local notation "I₁" => Subcomplex.ι (fiber (P) (FinPointed.vertex one))
local notation "Rstr" => (Tup one) ⋙ π ⋙ ι

local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "At" i:max => atArity (derivedArity R) i
local notation "r" => resolution (RS)
local notation "r₀" => nerveMap (resolution (RS))
local notation "d₀" => toCAlg (RS)
local notation "R₀" => resolution (RS) ⋙ flatUnderlying (RS)
local notation "D₀" => (DiscreteResolution.underlying (RS) ⋙ degreeZero (RS))
local notation "Str" => strictToCAlg R (And.left (TotalLoc.endpoint R)) (And.right (TotalLoc.endpoint R))
local notation "Z" k:max => resolution (RS) ⋙ strictTuple R k
local notation "Rq" k:max => nerveMap (Z k) ≫ onTuples R k

theorem resolution_arity (n : FinPointed.{1}) :
    d₀ ≫ At n = Rq n := arity_discrete R n

/-- The change from the arity of the discrete algebra to the strict resolved tuple. -/
@[expose] def resolvedArity (n : FinPointed.{1}) :
    H (d₀ ≫ At n) ≅ H (Rq n) :=
  eqToIso (congrArg (fun f => H f) (resolution_arity R n))

private theorem through_eq {D : Type*} [Category* D] {a b c d : D} (f : a ⟶ b)
    (h : b = c) (k : d = c) :
    (f ≫ (eqToIso h).hom) ≫ (eqToIso k).inv = f ≫ eqToHom (h.trans k.symm) := by
  rw [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]

theorem output_slot :
    (slotIso R (Z one)).hom ≫ (resolvedArity R one).inv = homMk (toUnderlying R) := by
  let F := (Z one)
  let a := mapTransformation (S₁) (flatResolve R (F ⋙ π))
  have h : nerveMap (F ⋙ π) ≫ S₁ = d₀ ≫ At one :=
    (toCAlg_underlying (RS)).symm
  have e := change_target (congrArg (ihomObj₀Equiv _ _).symm h) a (toUnderlying R) rfl
  unfold slotIso stageEq resolvedArity
  refine (through_eq (homMk a)
    (congrArg (fun f => H (nerveMap F ≫ f)) (tuple_one R).symm)
    (congrArg (fun f => H f) (resolution_arity R one))).trans e

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
