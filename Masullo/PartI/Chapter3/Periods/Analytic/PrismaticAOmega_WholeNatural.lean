module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Family
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeFrame

/-!
# The normalized comparison on diagrams of very small algebras

Paper: Complete I.3.5.3.1, pp. 102–103. For any diagram admitting
frames at its vertices we obtain a natural isomorphism of functors
to the derived category. Its affine normalization holds for every
choice of frame and enlargement at the vertex in question.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.WholeFrame

open CategoryTheory TauCeti EnlargedKummer IntegralQPeriod GlobalComparison InvertMu
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

section Models
variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [h : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

include h in
/-- The assumed nonunit of the period tower already rules out the zero model. -/
theorem modelNontrivial : Nontrivial ((qTarget (.period c)).obj E) := by
  let U := periodUnits c F s
  let b := coeff c F
  have : Nontrivial (Completed c b U) :=
    ⟨p.val, 1, fun e ↦ h.out (e.symm ▸ isUnit_one)⟩
  have := ((toCompleted c b U 0).comp (EnlargedKummer.base c b U 0)).domain_nontrivial
  exact (EnlargedKummer.formalEquiv c F).injective.nontrivial

open Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve

/-- The map computed on any small envelopes, before localization. -/
theorem integralToFormal
    [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)] :
    IsIso (IntegralLift.toFormal c F s) := by
  have := modelNontrivial c F s
  exact (IntegralLift.chartMap_envelopes c F s) ▸ chartMap c F

end Models

variable {J : Type*} [Category* J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ i, VerySmallFrame (V.obj i).obj)

/-- The integral comparison includes empty vertices. -/
theorem familyIso : IsIso (IntegralLift.family c V H) := by
  have (i : J) : IsIso ((IntegralLift.family c V H).app i) := chartMap c (H i)
  exact NatIso.isIso_of_isIso_app _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Natural isomorphism on the
given diagram with the geometric pullbacks on formal sections. -/
@[expose] def naturalComparison :
    V ⋙ qSections (.period c) ≅ V ⋙ IntegralLift.formalFunctor c := by
  have := familyIso c V H
  exact asIso (IntegralLift.family c V H)

/-- The value is the specified integral map for any frame at the vertex. -/
theorem naturalComparison_app (i : J) (K : VerySmallFrame (V.obj i).obj) :
    (naturalComparison c V H).hom.app i = IntegralLift.chartMap c K :=
  IntegralLift.family_app c V H i K

/-- Paper: BS Theorem 17.2, pp. 117–120. The localized forward map
agrees with direct continuous restriction, for any such frame and list. -/
theorem naturalComparison_normalized (i : J) (K : VerySmallFrame (V.obj i).obj)
    (s : Set.Ici (K.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c K) (periodUnits c K s))] :
    (invertMu (periodMu c)).map ((naturalComparison c V H).hom.app i) ≫
        (formalToProEtaleLocalized c (V.obj i)).hom =
      (invertMu (periodMu c)).map (directContinuous c K s ≫ periodCechToModel c K s) := by
  have := modelNontrivial c K s
  erw [naturalComparison_app c V H i K]
  exact IntegralLift.chartMap_normalized c K K s

/-- The same comparison after arbitrary reindexing, with independent frames. -/
theorem reindex {I : Type*} [Category* I] (U : I ⥤ J)
    (K : ∀ i, VerySmallFrame ((U ⋙ V).obj i).obj) :
    Functor.whiskerLeft U (naturalComparison c V H).hom =
      (naturalComparison c (U ⋙ V) K).hom :=
  IntegralLift.family_reindex c V U H K

/-- Paper: Complete I.3.5.3.1, p. 102. The second comparison for the
Taylor complex on every diagram of very small rings. -/
@[expose] def taylorComparison :
    V ⋙ taylorOverPeriod c ≅ V ⋙ IntegralLift.formalFunctor c :=
  Functor.isoWhiskerLeft V (taylorQ c) ≪≫ naturalComparison c V H

/-- Paper: Complete I.3.5.3.1, p. 102. Both arrows starting from
completed Habiro cohomology on the same diagram. -/
@[expose] def habiroComparison :
    V ⋙ habiroOverPeriod c ≅ V ⋙ IntegralLift.formalFunctor c :=
  Functor.isoWhiskerLeft V (firstComparison c) ≪≫ taylorComparison c V H

end Masullo.Foundations.PrismaticSite.AOmega.WholeFrame
