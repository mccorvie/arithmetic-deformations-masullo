module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolved_Inputs

/-!
# The operation on resolved inputs

Paper: Complete I.3.5.5.1, pp. 107–108. The diagram operation computed on individual K-flat replacements is identified with the operation on the actual discrete algebra functor.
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

local notation "op₀" t:max => homMk (operation (P) u t)
local notation "Lifts" t:max χ:max => homMk (liftedEdge (P) t (Tₘ)) ≫ postArrow (I₁) (Iso.hom χ) =
  homMk (tensorEdge R u (And.left (TotalLoc.endpoint R)))

private theorem tensorLift {D : Type*} [Category* D] {a b c d e : D}
    {s : a ⟶ b} {v : a ⟶ c} {u : b ⟶ d} {g : c ⟶ d}
    {w : d ⟶ e} {l : c ⟶ e} (h : s ≫ u = v ≫ g) (k : g ≫ w = l) :
    s ≫ u ≫ w = v ≫ l := by
  rw [← Category.assoc, h, Category.assoc, k]

theorem tensorApply_input (T : Tr) (χ : Comparison T) :
    postArrow T.functor (M Tₘ (inputCounit R m)) ≫
        tensorApply R u T χ (F := Z m) (resolutionProduct R u) =
      tensorApply R u T χ (F := repeatInputs R m (R₀)) (flatProduct R u) :=
  tensorLift (toTensor_natural R u T χ (inputCounit R m))
    (stage_comp (Q) (mapOut (inputCounit R m)) (resolutionProduct R u))

private theorem pass_counit {D : Type*} [Category* D] {a b c d e : D}
    {s : a ⟶ b} {k : b ⟶ c} {v : c ⟶ e} {i : b ⟶ d}
    {j : d ⟶ e} {l : a ⟶ d} {w : a ⟶ c}
    (h : s ≫ i = l) (k' : i ≫ j = k ≫ v) (u' : s ≫ k = w) :
    w ≫ v = l ≫ j := by
  rw [← u', ← h, Category.assoc, Category.assoc, k']

theorem flat_operation (T : Tr) (χ : Comparison T) (hχ : Lifts T χ) :
    postArrow T.functor (homMk (arityCounit R m)) ≫ preArrow (d₀) (op₀ T) =
      tensorApply R u T χ (F := repeatInputs R m (R₀)) (flatProduct R u) ≫
        homMk (toUnderlying R) := by
  have e := congrArg (postArrow T.functor) (inputCounit_eq R m)
  erw [postArrow_comp] at e
  exact pass_counit (tensorApply_input R u T χ) (resolution_operation R u T χ hχ) e

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
