module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Application
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalFold_Computation

/-!
# The comparison for the strict operation

Paper: Complete I.3.5.5.1, pp. 107–108. The operation obtained by applying the strict multiplication to the transported tensor recovers exactly the universal operation on the localized strict algebra, with the prescribed output comparison.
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

/-- The product of a strict algebra, viewed on the underlying complexes. -/
@[expose] def strictProduct : Out (Tup m) ⟶ Rstr :=
  Functor.whiskerRight (Functor.whiskerRight (fibreMultiplication R u) π) ι

private theorem finish {D : Type*} [Category* D] {a b c d e : D}
    {f : a ⟶ b} {j : c ≅ b} {k : d ≅ e} {g : b ⟶ e} {l : c ⟶ d}
    (h : j.hom ≫ g = l ≫ k.hom) :
    ((f ≫ j.inv) ≫ l) ≫ k.hom = f ≫ g := by
  rw [Category.assoc, ← h, Category.assoc, j.inv_hom_id_assoc]

theorem tensorApply_strict (T : Tr) (χ : Comparison T)
    (hχ : homMk (liftedEdge (P) T (Tₘ)) ≫ postArrow (I₁) χ.hom =
      homMk (tensorEdge R u (TotalLoc.endpoint R).1)) :
    tensorApply R u T χ (F := Tup m) (strictProduct R u) ≫
      (slotIso R (Tup one)).hom = strictOperation R u T := by
  refine Eq.trans ?_ (strictOperation_eq R u T χ hχ).symm
  exact finish (f := preArrow (nerveMap (Tup m)) χ.hom)
    (j := slotIso R ((Tup m) ⋙ Πu)) (k := slotIso R (Tup one))
    (slotIso_natural R (fibreMultiplication R u))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
