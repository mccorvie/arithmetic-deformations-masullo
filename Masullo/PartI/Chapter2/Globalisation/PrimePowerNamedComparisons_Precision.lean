module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Taylor
public import Masullo.PartI.Chapter3.HodgeTate.EnlargedThickeningsExact

/-! # The two enlargements at finite precision and at Taylor completion -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation
open PrimePower
open CategoryTheory Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine
open Masullo.Complete.CrystallineSite (qOmega)
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "E[" ν "]" => derivedTotalFunctor (enlargedData ν)
local notation "C[" ν "]" => E[ν] ⋙ cyclotomicCompletionFunctor
variable (ν : Enlargement)

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. Every positive power of
either scalar at arbitrary order greater than one. The two paths from
the original models into the enlarged completion agree. The unit on
the enlarged nerve is invertible at this precision. -/
theorem enlarged_precision_change {m : ℕ} (hm : 1 < m)
    {c : S} (hc : IsCyclOrQInt m c) {s : ℕ} (hs : 1 ≤ s) (A : smoothRings.FullSubcategory) :
    let R := derivedReduction (algebraMap S Habiro (c ^ s))
    let v := R.map (cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A))
    let i := Q.map ((Original.extended ν).app A)
    let j := Q.map ((enlargedArrowF ν).app A)
    IsIso v ∧
    R.map (derivedTotalChange.app A) ≫ R.map j ≫ v = R.map i ≫ v ∧
    R.map (cohomologyUnitF.app A) ≫ R.map (cyclotomicCompletionFunctor.map j) = R.map j ≫ v := by
  intro R v i j
  have hi := enlarged_cyclotomic_quotient_unit ν hm hc hs
  have w : derivedTotalChange.app A ≫ j = i :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map (change_enlargement ν A))
  have h : j ≫ cyclotomicCompletionUnit.app (derivedTotal (enlargedData ν) A) =
      cohomologyUnitF.app A ≫ cyclotomicCompletionFunctor.map j :=
    cyclotomicCompletionUnit.naturality j
  refine ⟨NatIso.isIso_app_of_isIso (Functor.whiskerRight
    (Functor.whiskerLeft E[ν] cyclotomicCompletionUnit) R) A, ?_, ?_⟩
  · erw [← Category.assoc, ← R.map_comp, w]
    rfl
  · exact (R.map_comp _ _).symm.trans ((congrArg R.map h.symm).trans (R.map_comp _ _))

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. Characterize the Taylor
comparison out of the common enlargement by its restriction along F
and the normalized comparison on the F nerve. -/
theorem enlarged_taylor_change :
    ∃! e : (C[ν]) ⋙ taylorCompletionFunctor ≅ qOmega,
      Functor.whiskerRight (enlargedArrowF ν) Q ≫
        Functor.whiskerLeft E[ν] cyclotomicCompletionUnit ≫
        Functor.whiskerLeft (C[ν]) taylorCompletionUnit ≫
        e.hom ≫ TaylorNatural.completedComparison.hom = normalizedTaylorF := by
  obtain ⟨e, he, hu⟩ := enlarged_taylor_comparison_natural ν
  have := isIso_totalChange
  have : IsIso derivedTotalChange := inferInstanceAs (IsIso (Functor.whiskerRight totalChange _))
  have w : derivedTotalChange ≫ Functor.whiskerRight (enlargedArrowF ν) Q =
      Functor.whiskerRight (Original.extended ν) Q := by
    refine NatTrans.ext (funext fun A => ?_)
    exact (Q.map_comp _ _).symm.trans (congrArg Q.map (change_enlargement ν A))
  have v : derivedTotalChange ≫ normalizedTaylorF = TaylorNatural.comparison :=
    NatTrans.ext (funext normalizedTaylorF_change)
  refine ⟨e, ?_, ?_⟩
  · apply (cancel_epi derivedTotalChange).mp
    erw [← Category.assoc, w, he, v]
  · intro d hd
    apply hu
    erw [← w, Category.assoc, hd, v]

section FractionInclusion

open Masullo.ADII.Scholze.RelativeNerve
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Paper: Complete Theorem I.2.3.5.1, p. 69. Adjoining the indicated
mixed-order generators to the image of F gives the same subalgebra of
the common localization for both choices of generators. -/
theorem enlargedF_eq :
    Algebra.adjoin S (Set.range (fun z : FV U => adamsToCommon e (inclF U z)) ∪ U.generators ν) =
      U.enlarged ν := by
  have w : Set.range (fun z : FV U => adamsToCommon e (inclF U z)) = Set.range U.toCommon := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
      exact ⟨b, (adamsToCommon_multiplication U b).symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨toF U b, adamsToCommon_multiplication U b⟩
  rw [w]
  rfl

/-- Inclusion in the common localization, restricted to the enlarged ring. -/
@[expose] def toEnlargedF : FV U →+* U.enlarged ν :=
  ((adamsToCommon e).comp (inclF U)).toRingHom.codRestrict (U.enlarged ν) fun z => by
    rw [← enlargedF_eq]
    exact Algebra.subset_adjoin (Or.inl ⟨z, rfl⟩)

theorem toEnlargedF_change (x : U.toAmbient.Bf U.J) :
    toEnlargedF ν U (toF U x) = U.toEnlarged ν x :=
  Subtype.ext (adamsToCommon_multiplication U x)

end FractionInclusion

section FractionStages
open HomologicalComplex Limits Masullo.ADII.Hab.PrimePower
open scoped Simplicial
local notation "upN" => ComplexShape.embeddingUpNat
variable (A : smoothRings.FullSubcategory) (V : generatingSets A.obj) (m : ℕ)

/-- The given cochain inclusion on every completed B coefficient. -/
theorem enlargedArrowB_stage (x : ((stage A V).blocks m).habiroEnvelope) :
    ((Original.extended ν).app A).f m (habiroStageClass A V m x) =
      stageClass ν A V m (TaylorNerve.includeEnvelope ((stage A V).blocks m) ν x) := by
  let u : totalComplex habiroData A ⟶ totalComplex (enlargedData ν) A :=
    (Original.comparison ν).app A
  let j := (totalComplex habiroData A).extendXIso upN (i := m) (i' := (m : ℤ)) rfl
  let k := (totalComplex (enlargedData ν) A).extendXIso upN (i := m) (i' := (m : ℤ)) rfl
  have h : j.inv ≫ (extendMap u upN).f m = u.f m ≫ k.inv := by
    rw [extendMap_f u upN (i := m) (i' := (m : ℤ)) rfl, Iso.inv_hom_id_assoc]
  let z : (totalComplex habiroData A).X m :=
    ((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom x
  refine (ConcreteCategory.congr_hom h z).trans (congrArg k.inv ?_)
  dsimp only [u]
  rw [Original.comparison_app]
  have w := NatTrans.congr_app (ι_colimMap (Original.stagesArrow ν A) V) ⦋m⦌
  rw [NatTrans.comp_app, NatTrans.comp_app, Original.stagesArrow_app_app] at w
  exact ConcreteCategory.congr_hom w x

/-- Paper: Complete Proposition I.3.1.5.1, pp. 81–82. On every
F fraction, in every simplicial degree and at every generating set,
the cochain arrow is induced by the actual localization inclusion. -/
theorem enlargedArrowF_fraction (z : FV ((stage A V).blocks m)) :
    ((enlargedArrowF ν).app A).f m (stageClassF A V m (toEnvelopeF ((stage A V).blocks m) z)) =
      stageClass ν A V m ((((stage A V).blocks m).GνSystem ν).of (toEnlargedF ν ((stage A V).blocks m) z)) := by
  obtain ⟨b, rfl⟩ := (toF_bijective ((stage A V).blocks m)).surjective z
  rw [← envelopeComparison_apply, ← change_stageClass, toEnlargedF_change,
    ← TaylorNerve.includeEnvelope_of, ← enlargedArrowB_stage]
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f (m : ℤ)) (change_enlargement ν A)) _

end FractionStages

end Masullo.Complete.Globalisation
