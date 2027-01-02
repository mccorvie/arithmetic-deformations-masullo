module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Orient
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitMark_Family
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Transfer

/-!
# Termwise replacements of the totalization

Paper: Complete I.3.5.3.1, pp. 102–103. A strict map which is a quasi-isomorphism on every term induces an isomorphism on the family of totalizations, with the inducing map retained.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

open DerivedCategory CoherentChange Holim
variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Curry" => (Functor.curry : ((I × J) ⥤ N) ⥤ (I ⥤ J ⥤ N))
local notation "Rows" => (collectQ (J := J) (V := N) ⋙ DerivedCategory.Q)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ


local notation "Small" => (totalFunctor R J ⋙ DerivedCategory.Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U))
local notation "Large" => (collectQ ⋙ DerivedCategory.Q ⋙ coverDerivedLimit J R)

/-- Invert the given termwise quasi-isomorphism on complexes of strings. -/
@[expose] def stable {X Y : I × J ⥤ CochainComplex M ℤ} (u : X ⟶ Y)
    (h : ∀ x, QuasiIso (u.app x)) :
    (Functor.curry.obj X ⋙ Small) ≅ (Functor.curry.obj Y ⋙ Small) := by
  let D := (totalFunctor R J) ⋙ Q
  let a := Functor.curry.map u
  have q (i : I) : IsIso (D.map (a.app i)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr
      (CechLimit.pointwise (R := CommRingCat.of R) (a.app i) (fun j => h (i,j)))
  have h' (i : I) : IsIso ((Functor.whiskerRight a D).app i) := q i
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight a D)
  exact Functor.isoWhiskerRight (asIso (Functor.whiskerRight a D)) (U).mapDerivedCategory

end Labelled

end Masullo.Complete.EInfinity.CechLimit
