module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalPairs

/-!
# The algebra comparison on smooth integral algebras

Paper: Complete I.3.5.3.1, pp. 102–103. The two markings
determine a unique arrow of ordinary derived functors. The totalization
of the multiplicative span realizes this very arrow.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Masullo.Complete.EInfinity
open Masullo.ADII.Higher SSet AlgebraRoof.Family CechLimit OperatorDescent
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Sm" => ULiftHom smoothZ.FullSubcategory
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "Q₀" => qSections (QBase.period c)
local notation "F₀" => IntegralLift.formalFunctor c
local notation "readM" => Marked.readModules c
local notation "mark" h:max => AtlasOpens.targetMarking c h

/-- The period isomorphism from the envelope and Kummer maps. -/
@[expose] def globalIso (h : ∀ X, Marked.CoverCriterion c X) : Q₀ ≅ F₀ :=
  (total_iso c h (qMarking c) (mark h)).choose

/-- Its pullback to the category of covers is the given fraction, with the two
specified comparison isomorphisms. -/
theorem globalIso_marked (h : ∀ X, Marked.CoverCriterion c X) :
    Functor.whiskerLeft Atlas.underlying (globalIso c h).hom =
      (qMarking c).hom ≫ strictComparison c ≫ (mark h).hom :=
  (total_iso c h (qMarking c) (mark h)).choose_spec

theorem globalIso_unique (h : ∀ X, Marked.CoverCriterion c X) (a : Q₀ ⟶ F₀)
    (ha : Functor.whiskerLeft Atlas.underlying a =
      (qMarking c).hom ≫ strictComparison c ≫ (mark h).hom) :
    a = (globalIso c h).hom :=
  total_unique c (ha.trans (globalIso_marked c h).symm)

/-- Paper: Complete I.3.5.3.1, p. 102. The actual envelope-to-Witt span
descends to an equivalence of functors of derived algebras on smooth
integral algebras. Its underlying map agrees with the period isomorphism
on the entire category of smooth algebras. -/
theorem global_algebra_lift (h : ∀ X, Marked.CoverCriterion c X) :
    ∃ (t : Ex)
      (s : ULiftHom.down ⋙ Q₀ ≅ OperatorSingleton.read t.descent.source ⋙ (readM))
      (u : OperatorSingleton.read t.descent.target ⋙ (readM) ≅ ULiftHom.down ⋙ F₀),
      Functor.whiskerLeft Atlas.underlying (globalIso c h).hom =
        (qMarking c).hom ≫ strictComparison c ≫ (mark h).hom ∧
      s.hom ≫ smoothComparison c t ≫ u.hom =
        Functor.whiskerLeft ULiftHom.down (globalIso c h).hom ∧
      t.descent.arrow.IsEquivalence := by
  obtain ⟨t, e, s, u, he, hu, ht⟩ := lift_from_source c h (mark h)
  exact ⟨t, s, u, globalIso_marked c h,
    hu.trans (congrArg (Functor.whiskerLeft ULiftHom.down) (globalIso_unique c h e.hom he)), ht⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
