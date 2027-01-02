module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Operators
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Composition

/-!
# Three comparisons on resolutions

The tautological resolution computes the comparison of localization
on K-flat tuples with localization on all tuples. Applying derived
base change to a resolved source uses the specified comparison of
the descent datum.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open OperatorDescent Series OperatorRestriction OperatorTuples
open scoped Simplicial

attribute [local instance] CochainComplex.symmetricCategory

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "good" T:max => OperatorTuples.flat T
local notation "res" T:max => goodSource (good T) (weak T)
local notation "pr" T:max => Series.projection (good T) (weak T)

section

variable (R : Type) [CommRing R]

/-- The identity resolution of every tuple of K-flat complexes. -/
@[expose] def trivialResolution :
    (good R).FullSubcategory ⥤ Choice (good R) (weak R) where
  obj x := ⟨x.obj, x.obj, 𝟙 _, x.property, weak_id R _⟩
  map f := ⟨f.hom, f.hom, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id _ := Choice.Hom.ext rfl rfl
  map_comp _ _ := Choice.Hom.ext rfl rfl

/-- Simultaneous comparison over every resolution in the source. -/
@[expose] def resolutionEdge :
    OverIdentity (derivedArity R) (nerveMap (res R) ≫ localizeFlat R)
      (nerveMap (pr R) ≫ localizeAll R) := by
  refine ⟨comparison R, ?_⟩
  rw [comparison_vertical, Rigid.post_vertex,
    Series.over (project R) (good R) (weak R) (derivedArity R) (localizeFlat R)
      (weak_laws R) (localizeFlat_over R)]

theorem resolutionEdge_equiv : (resolutionEdge R).val.IsEquivalence :=
  comparison_equiv R

/-- The compatibility of the two localizations on K-flat tuples. -/
@[expose] def flatEdge :
    OverIdentity (derivedArity R) (localizeFlat R)
      (nerveMap (good R).ι ≫ localizeAll R) :=
  ((resolutionEdge R).pull (nerveMap (trivialResolution R))).cast rfl rfl

end

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The specified comparison from the derived scalar extension datum. -/
@[expose] def descentEdge :
    OverIdentity (derivedArity S) (localizeOp R ≫ (descent φ).map) (input φ) := by
  refine ⟨(descent φ).comparison, ?_⟩
  rw [(descent φ).vertical, Rigid.post_vertex, input_over, Category.assoc,
    (descent φ).over]

/-- The extension on a resolved source computes ordinary scalar extension
on that K-flat tuple. -/
@[expose] def resolvedEdge :
    OverIdentity (derivedArity S) (localizeFlat R ≫ (descent φ).map)
      (nerveMap (goodOperators φ) ≫ localizeFlat S) := by
  refine ((descentEdge φ).pull (nerveMap (toFlatOp R))).cast rfl ?_
  have he := congrArg nerveMap (goodOperators_pack φ)
  exact congrArg (· ≫ localizeOp S) he.symm

end Masullo.Complete.EInfinity.AlgebraScalar
