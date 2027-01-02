module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicDescent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_DirectImage
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial

/-!
# Testing generic descent on smooth affine formal models

Complete, Theorem II.3.8.4.1, pp. 211–212. Express the value of the
comparison on finite constants as a map from small étale cochains of the
punctured completion to derived sections on the adic generic fibre. For
a smooth target, it suffices to invert this map on the smooth algebras
giving formal étale charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory AlgebraicGeometry
open ArcTopology NearbyCriterion
open Masullo.ADIV.PrimeComparison
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

section Values

variable (m : ℕ) [NeZero m] (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
  (x : (models P).obj (op R) ⟶ X)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The value of the canonical
map from arc sections to generic sections, expressed on an affine model in
terms of the two étale cochain complexes with finite constant coefficients. -/
@[expose] def genericComparisonValue :
    let W := AdicCompletion (Ideal.span {(p : R)}) R
    let V : AsSmall.{u+1} (Over X) := ULift.up (Over.mk x)
    EtaleCoefficients.value (Spec (CommRingCat.of (Localization.Away (p : W)))) m ⟶
      (fibreSections X V).rightDerivedFunctor.obj
        ((singleFunctor _ 0).obj ((constantSheaf (JAdic (eta X)) AddCommGrpCat.{u+1}).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))) :=
  let U : AffineTests X := op ((testPoints X).elementsMk R x)
  let V := (testModel X).obj U
  let E := (evaluation _ AddCommGrpCat.{u+1}).obj (op V)
  let M := (modelConstant P X).obj (AddCommGrpCat.of (ZMod m))
  (arcSectionsValue X m U).inv ≫ E.mapDerivedCategory.map (genericComparison X m) ≫
    (fibreSectionsIso X V).inv.app _ ≫
      (fibreSections X V).rightDerivedFunctor.map
        (((analyticPull X).mapDerivedCategorySingleFunctor 0).app M).hom

section Transport

private theorem transport_iff {C : Type*} [Category* C] {A B D E F : C}
    (i : B ≅ A) (f : B ⟶ D) (j : E ≅ D) (k : E ≅ F) :
    IsIso (i.inv ≫ f ≫ j.inv ≫ k.hom) ↔ IsIso f :=
  (isIso_comp_left_iff _ _).trans (isIso_comp_right_iff _ _)

end Transport

/-- Invertibility of the cochain map is exactly invertibility at this model. -/
theorem genericComparisonValue_iff :
    IsIso (genericComparisonValue X m R x) ↔
    IsIso (((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj
      (op (ULift.up (Over.mk x)))).mapDerivedCategory.map (genericComparison X m)) := by
  let U : AffineTests X := op ((testPoints X).elementsMk R x)
  let V := (testModel X).obj U
  let E := (evaluation _ AddCommGrpCat.{u+1}).obj (op V)
  let M := (modelConstant P X).obj (AddCommGrpCat.of (ZMod m))
  exact transport_iff (arcSectionsValue X m U)
    (E.mapDerivedCategory.map (genericComparison X m)) ((fibreSectionsIso X V).app _)
    ((fibreSections X V).rightDerivedFunctor.mapIso
      (((analyticPull X).mapDerivedCategorySingleFunctor 0).app M))

end Values

section Density

private theorem formal_of_dense_values {S : FormalEt X → Prop} (hd : IsDense (JEt X) S)
    {A B : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})} (f : A ⟶ B)
    (h : ∀ V, S V → IsIso (((evaluation _ AddCommGrpCat.{u+1}).obj
      (op ((formalModel X).obj V))).mapDerivedCategory.map f)) :
    IsIso ((formalSheaf X).mapDerivedCategory.map f) := by
  let F := restrictPresheaf.{u+1} (formalModel X)
  let G := presheafToSheaf (JEt X) AddCommGrpCat.{u+1}
  apply (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso F G) f).mp
  apply derived_sheafify_isIso_of_values hd (F.mapDerivedCategory.map f)
  intro V hV
  let E := (evaluation (FormalEt X)ᵒᵖ AddCommGrpCat.{u+1}).obj (op V)
  exact (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso F E) f).mpr (h V hV)

end Density

/-- A sufficient affine test for descent of a presheaf morphism on a smooth
formal target. It applies both to the arc unit and to the generic comparison. -/
theorem formalSheaf_isIso_of_affine (o : P.obj.prism.Orientation) (hs : SmoothPadic P X)
    {A B : DerivedCategory ((AsSmall.{u+1} (Over X))ᵒᵖ ⥤ AddCommGrpCat.{u+1})} (f : A ⟶ B)
    (h : ∀ (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (x : (models P).obj (op R) ⟶ X), Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R →
      (∀ n, Etale (x.app n)) →
      IsIso (((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj
        (op (ULift.up (Over.mk x)))).mapDerivedCategory.map f)) :
    IsIso ((formalSheaf X).mapDerivedCategory.map f) := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  apply formal_of_dense_values X (NearbyAffine.etaleCharts_isDense (p := q) X o hs) f
  rintro _ ⟨V, rfl⟩
  exact h V.chart.ring V.chart.toTarget V.smooth V.etale

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. It suffices for the generic
part of the comparison to check the finite coefficient map on affine charts
étale over the formal target at every precision. -/
theorem bsNearbyMap_isIso_of_affine_generic (hp : TauCeti.DeltaRing.IsPerfect p P.obj.carrier)
    (hR : TauCeti.Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal))
    (o : P.obj.prism.Orientation) (hs : SmoothPadic P X) (r : ℕ+)
    (hf : IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)))
    (ha : IsIso ((formalSheaf X).mapDerivedCategory.map
      ((arcUnit X).app (Q.obj (fixedPresheaf P X r)))))
    (hg : ∀ (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
      (x : (models P).obj (op R) ⟶ X), Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R →
      (∀ n, Etale (x.app n)) → IsIso (genericComparisonValue X (p ^ r.val) R x)) :
    ∃ _ : IsIso (fixedDescent P X hs r o), IsIso (bsNearbyMap P hp hR o X hs r) :=
  bsNearbyMap_isIso_of_genericComparison X hp hR o hs r hf ha
    (formalSheaf_isIso_of_affine X o hs _ fun R x hS he ↦
      (genericComparisonValue_iff X (p ^ r.val) R x).mp (hg R x hS he))

end Masullo.Foundations.PrismaticSite.AdicConstants
