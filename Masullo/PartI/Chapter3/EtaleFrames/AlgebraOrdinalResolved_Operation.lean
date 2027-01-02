module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolved_Restriction

/-!
# Multiplication on the chosen commutative resolution

Paper: Complete I.3.5.5.1, pp. 107–108. Restriction of the tensor calculation along the resolution gives the actual operation on discrete algebras, with its specified marking on the output.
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

/-- Strict multiplication on the chosen flat resolution. -/
@[expose] def resolutionProduct : Out (Z m) ⟶ R₀ :=
  CategoryTheory.Functor.whiskerLeft (r) (strictProduct R u)

theorem resolution_restrict (T : Tr) (χ : Comparison T) (hχ : Lifts T χ) :
    tensorApply R u T χ (F := Z m) (resolutionProduct R u) ≫
      (slotIso R (Z one)).hom = preArrow (r₀) (strictOperation R u T) := by
  refine Eq.trans ?_ (congrArg (preArrow (r₀)) (tensorApply_strict R u T χ hχ))
  refine Eq.trans ?_ (preArrow_comp (r₀) (tensorApply R u T χ (F := Tup m) (strictProduct R u))
    (slotIso R (Tup one)).hom).symm
  exact congrArg₂ CategoryStruct.comp (pre_tensorApply R u T χ (F := Tup m) (strictProduct R u) (r)).symm
    (pre_slotIso R (Tup one) (r)).symm

private theorem end_slot {D : Type*} [Category* D] {a b c d e : D}
    {f : a ⟶ b} {g : b ⟶ c} {u : a ⟶ d} {v : d ⟶ e} {i : e ≅ c} {w : b ⟶ e}
    (h : f ≫ g = u ≫ v ≫ i.hom) (h' : g ≫ i.inv = w) : f ≫ w = u ≫ v := by
  rw [← h', ← Category.assoc, h, Category.assoc, Category.assoc, i.hom_inv_id, Category.comp_id]

theorem resolution_operation (T : Tr) (χ : Comparison T) (hχ : Lifts T χ) :
    tensorApply R u T χ (F := Z m) (resolutionProduct R u) ≫ homMk (toUnderlying R) =
      postArrow T.functor (resolvedArity R m).inv ≫ preArrow (d₀) (op₀ T) :=
  end_slot (i := resolvedArity R one)
    ((resolution_restrict R u T χ hχ).trans (resolved_operation R u T)) (output_slot R)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
