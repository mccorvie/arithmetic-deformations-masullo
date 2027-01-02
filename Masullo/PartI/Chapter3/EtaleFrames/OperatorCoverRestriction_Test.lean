module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Components

/-!
# Testing the q-crystalline augmentation

Paper: Complete I.3.5.3.1, pp. 102–103. Derive the isomorphism on the total complex by simultaneous contraction of the two index categories.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction


open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite.AOmega
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sp(" E ")" => smoothSpec.obj (Opposite.op E)
local notation "Qb" => QBase.period c
local notation "W" => Ainf c

open Opposite

variable (A : smoothZ.FullSubcategory) (C : Type) [SmallCategory C]

local notation "Top(" A ")" => Functor.obj (Functor.const C) (spectrumTop A)
local notation "Ring(" A ")" => rings Sp(A) (spectrumCover A)

open Labelled

variable (U : FiniteAffines (smoothSpec.obj (op A)).obj)
  (P : Cᵒᵖ ⥤ Type) (v : P.Elementsᵒᵖ ⥤ U.intersections)
  {Y : C ⥤ CochainComplex (ModuleCat.{1} (Ainf c)) ℤ}

local notation "r₀" => toOne A U
local notation "F₀" => qLowerComplex (QBase.period c)
local notation "Base" => Functor.obj (Functor.const C) (Functor.obj (qLowerComplex (QBase.period c)) A)

theorem individual_invert (e : CoverTaylorQData c) {z : C} (hz : IsTerminal z)
    (d : Retraction v) (a : Presentation P (v ⋙ rings Sp(A) U ⋙ F₀) Y)
    (f : Base ⟶ Y) (h : ∀ i x, f.app i ≫ a.π i x =
      (F₀).map (periodRestriction A U (v.obj (node P i x)))) :
    IsIso (pull W (projection P) (collectQ.obj (oneSide c A C)) ≫
      (total W P.Elementsᵒᵖ).map (a.individual ((oneIso c A C).hom ≫ f))) := by
  have h₁ := pull_constant W (spectrumTopInitial A) hz
    (siteTerms c Sp(A) (spectrumCover A))
  have h₂ := pull_inv W d (siteTerms c Sp(A) U)
  have h₃ := site_inv c Sp(A) r₀ e
  rw [individual_across c A C U P v a f h]
  exact across_inv W (Top(A)) (projection P) v (r₀).reindex
    (spanIndex A C U (projection P) v)
    (K := siteTerms c Sp(A) (spectrumCover A)) (D := siteTerms c Sp(A) U)
    (siteMap c Sp(A) r₀) h₁ h₂ h₃

theorem test_family (e : CoverTaylorQData c) {z : C} (hz : IsTerminal z)
    (hp : ∀ i, Finite (P.obj (op i))) (d : Retraction v)
    (a : Presentation P (v ⋙ rings Sp(A) U ⋙ F₀) Y) (f : Base ⟶ Y)
    (h : ∀ i x, f.app i ≫ a.π i x = (F₀).map (periodRestriction A U (v.obj (node P i x)))) :
    IsIso ((coverDerivedLimit C W).map (Q.map (collectQ.map f))) := by
  let G : (C ⥤ CochainComplex (ModuleCat.{1} W) ℤ) ⥤ DerivedCategory (ModuleCat.{1} W) :=
    collectQ ⋙ Q ⋙ coverDerivedLimit C W
  have h₁ : IsIso (G.map ((oneIso c A C).hom ≫ f)) :=
    (a.individual_iff hp _).mpr (individual_invert c A C U P v e hz d a f h)
  have hi : IsIso (G.map (oneIso c A C).hom) := Iso.isIso_hom (G.mapIso (oneIso c A C))
  exact (isIso_comp_left_iff (G.map (oneIso c A C).hom) (G.map f)).mp
    ((congrArg IsIso (G.map_comp (oneIso c A C).hom f)).mp h₁)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
