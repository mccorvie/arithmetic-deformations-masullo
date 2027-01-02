module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_AlgebraUnits

/-!
# The completed algebra diagram on the labelled intersections

The underlying unit-compatible isomorphisms are natural. In particular
they give a single marked comparison over all Čech and atlas maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

open DerivedCompletion OperatorSingleton AlgebraRoof.Family OperatorDescent.Strings
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section

variable {n : ℕ} {R : Type} [CommRing R] (b : Fin n → R)
local notation "D" => DerivedCategory (ModuleCat R : Type 1)
local notation "η" => derivedCompletionUnit R b
local notation "C₀" => derivedCompletionFunctor R b

theorem natural_completion {A B : S ⥤ D} (v : A ⟶ B) (h : ∀ i, Presents b (v.app i)) :
    ∃ e : A ⋙ C₀ ≅ B, CategoryTheory.Functor.whiskerLeft A (η) ≫ e.hom = v := by
  choose u hu using h
  have hn {i j} (f : i ⟶ j) : (C₀).map (A.map f) ≫ (u j).hom =
      (u i).hom ≫ B.map f := by
    obtain ⟨hc, he⟩ := derivedCompletion_isReflection R b
    refine (cancel_mono (u j).inv).mp ((he (A.obj i) _ (hc (A.obj j))).injective ?_)
    rw [← Category.assoc, ← Category.assoc, ← NatTrans.naturality, Functor.id_map,
      Category.assoc (A.map f), hu, v.naturality, ← Category.assoc, ← Category.assoc, hu]
  exact ⟨NatIso.ofComponents u (fun f => hn f), NatTrans.ext (funext hu)⟩

end

variable {n : ℕ} {b : Fin n → R}
local notation "U" => AlgebraRoof.forget R

theorem Completes.mark {X Y : nerve S ⟶ (D₀).obj} {e : Edge pt(X) pt(Y)}
    (h : Completes b e) :
    ∃ m : (read X ⋙ U) ⋙ derivedCompletionFunctor R b ≅ (read Y ⋙ U),
      CategoryTheory.Functor.whiskerLeft (read X ⋙ U) (derivedCompletionUnit R b) ≫
        m.hom = Rows.readOver e :=
  natural_completion b _ h

section

open Masullo.ADII.Scholze Masullo.Foundations.ChartSite Principal Principal.Tuple
open ToricNerve.BlockEvaluation
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic blockEvalNonunit blockEvalComplete
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "b₀" => ![(p.val : Ainf c), xi p.val c.C c.ε c.roots]
local notation "A" => terms (samples c Factor.allFrames)
local notation "B" => envelopes c
local notation "Op" => OperatorRealization.algebras RW

/-- The coherent specialization itself presents completion on every
Čech degree, simultaneously for all smooth bases and covers. -/
theorem completes_terms :
    Completes (R := RW) (X := nerveMap (A) ≫ Op) (Y := nerveMap (B) ≫ Op)
      b₀ (AlgebraRoof.Family.leg (specializeRows c ≫ toRows c)) :=
  leg_completes _ _ (rows_completion c)

theorem completes_frames {I : Type 1} [SmallCategory I] (P : Frames I) :
    Completes (R := RW) (X := nerveMap (samples c P) ≫ Op)
      (Y := nerveMap (P.algebra c) ≫ Op) b₀ (AlgebraRoof.Family.leg (coefficientMap c P)) :=
  leg_completes _ _ (coefficient_completion c P)

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
