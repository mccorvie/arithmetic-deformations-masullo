module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Segal

/-!
# The tuple of alternating cochains

Paper: Complete I.3.5.5.1, pp. 107–108. The full tuple of flat replacements is equivalent to the algebra's evaluation at any arity, by all singleton projections.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

open CAlgEndpoint AlgebraTotalization RelativeTower
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "G₀" => AlgebraTotalization.levels (R := CommRingCat.of R) (inputs R)
local notation "p₀" => nerveMap (C₀)
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

open Masullo.ADIV.PrimeComparison TauCeti Masullo.ADII.Higher Masullo.ADII.Hab.PrimePower.CosimplicialCup
open HomologicalComplex Masullo.Foundations.ChartSite DiscreteResolution
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex (FinPointed.mk 1)) : SSet)
local notation "T" => RelativeTower.universal R
local notation "U" => TotalLoc.underlying RS
local notation "A₀" => TotalFamily.functor (T) ≫ (U)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))
local notation "M₀" => nerveMap (AC) ≫ toSingleton R
local notation "res" => mapHomotopyCategory (NatTrans.app (pre (p₀)) (One))

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "P" => derivedArity R
local notation "At" i:max => atArity (derivedArity R) i
local notation "Tot" => TotalFamily.functor (T)
local notation "Fn" i:max => (fiber (derivedArity R) (FinPointed.vertex i) : SSet)
variable (R) (n : FinPointed.{1})

@[expose] def repeatFlat : Flat ⥤ (Fin n.len → Flat) where
  obj X _ := X
  map f _ := f

@[expose] def flatInputs : S ⥤ (Fin n.len → Flat) :=
  (AC) ⋙ flatReplacement R ⋙ repeatFlat R n

@[expose] def tupleModel : nerve (S) ⟶ Fn n :=
  nerveMap (flatInputs R n) ≫ onTuples R n

theorem tuple_diag (i : Fin n.len) :
    (nerveMap (flatInputs R n) ≫ tupleProduct R n) ≫
      Limits.Pi.π (fun _ : Fin n.len ↦ (One)) i = (M₀) := by
  rw [Category.assoc, tupleProduct, Limits.Pi.lift_comp_π]
  rfl

theorem tuple_alike : Alike ((Tot) ≫ At n) (tupleModel R n) := by
  have := derivedArity_symmetricMonoidal R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2
  obtain ⟨D, d, hd⟩ := inertComparison_of_preserves R (TotalLoc.endpoint R).1 n
  have hD := (SSet.SymmetricMonoidal.isSegal (p := derivedArity R)).isCategoricalEquivalence_piFunctor D
  have : Quasicategory (fiber (derivedArity R) (nerveEquiv.symm n) : SSet) :=
    inferInstanceAs (Quasicategory (Fn n))
  have : Quasicategory (fiber (derivedArity R) (nerveEquiv.symm (FinPointed.mk 1)) : SSet) :=
    inferInstanceAs (Quasicategory (One))
  apply reflect_alike (X := Fn n) (Y := ∏ᶜ fun _ : Fin n.len ↦ (One))
    (CoCartesianTransport.piFunctor D) hD
  have ht := (alike_iff_exists.mpr ⟨d, hd⟩).pre (nerveMap (flatInputs R n))
  refine Alike.trans ?_ ht.symm
  apply alike_product
  intro i
  erw [tuple_diag, Category.assoc, CoCartesianTransport.piFunctor_π]
  have e := operation_inert (derivedArity R) (FinPointed.ρ i) (D i)
    ((FinPointed.inert_iff _).mpr (FinPointed.isInert_ρ i))
  exact ((alike_iff_exists.mpr ⟨_, e⟩).pre (Tot)).trans (alternating_alike R)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
