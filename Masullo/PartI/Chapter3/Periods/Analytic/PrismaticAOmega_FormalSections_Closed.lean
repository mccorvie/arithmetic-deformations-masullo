module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Criterion

/-!
# The second leg after inverting the parameter

Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103.
The defining equations of the maps are discharged, so the statements on the second leg hold
without a hypothesis on how the maps are written.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly GlobalComparison Analytification ProEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

private theorem resolveEta_eq {R : Type 1} [CommRing R] (x : R) :
    moduleLEtaResolve x = resolveEta x :=
  Iso.ext (NatTrans.ext (funext fun K => moduleLEtaResolve_hom_app x K))

private theorem evaluation_eq {C : Type 1} [Category.{0} C] {A : Type 1} [CommRing A] (x : A)
    (t : Cᵒᵖ) : presheafEtaEvaluation x t = presheafEtaEvaluationModel x t := by
  rw [presheafEtaEvaluation_eq, resolveEta_eq]
  rfl

private theorem etaSections_model {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] (x : A) {t : C} (ht : IsTerminal t) :
    ∃ a, GlobalComparison.etaSections J A x ht = etaSectionsModel J A x t a ≫
      (Functor.isoWhiskerRight (LηIso A x J) (RΓ J A)).inv := by
  obtain ⟨a, ha⟩ := etaSections_eq J A x ht
  refine ⟨a, ha.trans ?_⟩
  rw [evaluation_eq]
  dsimp only [etaSectionsModel]
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

/-- The defining equation of `proEtaleToFormalSections` holds for every separated model. -/
theorem arrowUnfolded {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p] : ArrowUnfolded c D := by
  have ht : @IsTerminal (FormalOpens (formalSpace p)) _ ⟨⊤⟩ :=
    IsTerminal.ofUniqueHom (fun U => homOfLE (show U.down ≤ ⊤ from le_top))
      (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨a, ha⟩ := etaSections_model (formalZariski p) (LargeRing (Ainf c)) (periodMu c) ht
  refine ⟨a, (proEtaleToFormalSections_eq c D ht).trans ?_⟩
  rw [ha]
  rfl

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

/-- The defining equations of the three maps entering `legTwoDefect` hold. -/
theorem legTwoUnfolded : LegTwoUnfolded c E where
  arrow := arrowUnfolded c _
  removal := removeEta_eq _
  localized := by
    intros
    rw [formalToProEtaleLocalized_eq]
    rfl

/-- Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103. The second leg of the
fixed-frame comparison is the removal of the décalage after inverting μ. -/
theorem legTwoDefect_eq_one : legTwoDefect c E = 𝟙 _ :=
  legTwoDefect_eq_id c E (legTwoUnfolded c E)

/-- Paper: BMS Proposition 9.14, pp. 77–78. The second leg is an isomorphism as soon as the
décalage of derived sections satisfies Mayer–Vietoris on principal formal opens. -/
theorem legTwo_isIso_of_mayerVietoris (h : PrincipalMayerVietoris c (smoothModel c E)) :
    IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  legTwo_isIso c E (arrowUnfolded c _) h

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
