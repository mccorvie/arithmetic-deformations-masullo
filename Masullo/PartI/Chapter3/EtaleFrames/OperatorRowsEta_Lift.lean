module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Derived

/-!
# The two scalar changes and décalage

Paper: Complete I.3.5.3.1, pp. 102–103. The coefficient ring of pro-étale cochains is the raised period ring. Keep its action throughout the comparison of diagrams, restricting scalars just once at the end.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

open BEDecalage OperatorEmpty.Boundary

variable {R : Type} [CommRing R] (μ : R) {I : Type} [SmallCategory I]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "L" => (ModuleCat (LargeRing R) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "ν" => largeUp R μ
local notation "Lower" => (ModuleCat.restrictScalars (largeUp R) : L ⥤ N)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "downRows" C:max => Functor.obj (Functor.whiskeringRight C L N) (Lower)

theorem pair_zero {K : CochainComplex M ℤ} (h : IsZero K) :
    IsZero ((etaComplex μ).obj K) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← (etaComplex μ).map_id K, h.eq_of_src (𝟙 K) 0]
  rfl

/-- Commute adjoining an empty intersection with taking pairs. -/
@[expose] def padPairs {C : Type*} [Category* C] (T : C ⥤ CochainComplex M ℤ) :
    padded (T ⋙ etaComplex μ) ≅ padded T ⋙ etaComplex μ := by
  let h := pair_zero μ (padded_zero T)
  let e : WithTerminal.incl ⋙ padded (T ⋙ etaComplex μ) ≅
      WithTerminal.incl ⋙ padded T ⋙ etaComplex μ := Iso.refl _
  have hz : IsZero ((padded T ⋙ etaComplex μ).obj .star) := h
  have hi := fill_isIso hz (padded_zero (T ⋙ etaComplex μ)) e.hom
  exact asIso (fill hz e.hom)

theorem padPairs_of {C : Type*} [Category* C] (T : C ⥤ CochainComplex M ℤ) (i : C) :
    (padPairs μ T).hom.app (.of i) = 𝟙 ((etaComplex μ).obj (T.obj i)) := rfl

/-- Strict comparison on all factors after changing universes. -/
@[expose] def liftStrict (T : I ⥤ CochainComplex M ℤ) :
    ((T ⋙ etaComplex μ) ⋙ H (U)) ≅ ((T ⋙ enlarge R) ⋙ etaComplex ν) ⋙ H (Lower) :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft T (enlargeEtaIso μ)) (H (Lower))

/-- On a complex of diagrams, apply décalage over the large ring then restrict scalars. -/
@[expose] def lifted (T : I ⥤ CochainComplex M ℤ) :
    Q.obj (collectQ.obj ((T ⋙ etaComplex μ) ⋙ H (U))) ≅
      (D (downRows I)).obj
        ((derived ν I).obj (Q.obj (collectQ.obj (T ⋙ enlarge R)))) :=
  Q.mapIso (collectQ.mapIso (liftStrict μ T)) ≪≫
    ((φ (downRows I)).app (collectQ.obj ((T ⋙ enlarge R) ⋙ etaComplex ν))).symm ≪≫
    (D (downRows I)).mapIso (onStrict ν (T ⋙ enlarge R)).symm

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
