module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Twist
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusCompIsoh
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite

/-!
# Derived sections on formal étale charts after an equivalence of the coefficients

Complete, Proposition II.3.8.3.2, p. 210. Tensoring a complex of sheaves with an invertible module
over the residue ring commutes with derived sections over every formal étale chart, also for
unbounded complexes. The isomorphism is the comparison of two right adjoints of the same functor.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms

attribute [local instance] HasDerivedCategory.standard

universe u

section Adjoint

private theorem inverse_additive {B : Type*} [Category* B] [Preadditive B] (F : B ⥤ B)
    [F.IsEquivalence] [F.Additive] : F.asEquivalence.inverse.Additive :=
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  F.asEquivalence.inverse_additive

private theorem symm_additive {B : Type*} [Category* B] [Preadditive B] (F : B ⥤ B)
    [F.IsEquivalence] [F.Additive] : F.asEquivalence.symm.functor.Additive := inverse_additive F

private theorem symm_inverse_additive {B : Type*} [Category* B] [Preadditive B] (F : B ⥤ B)
    [F.IsEquivalence] [F.Additive] : F.asEquivalence.symm.inverse.Additive := ‹F.Additive›

attribute [local instance] inverse_additive symm_additive symm_inverse_additive

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  [TauCeti.HasKInjectiveResolutions D]
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] (a : L ⊣ U)
  (F : B ⥤ B) (H : D ⥤ D) [F.IsEquivalence] [H.IsEquivalence] [F.Additive] [H.Additive]
  (e : U ⋙ F ≅ H ⋙ U)

/-- The inverse equivalences commute with the left adjoint. -/
def inverseExchange : F.asEquivalence.inverse ⋙ L ≅ L ⋙ H.asEquivalence.inverse :=
  (conjugateIsoEquiv (a.comp H.asEquivalence.symm.toAdjunction)
    (F.asEquivalence.symm.toAdjunction.comp a)).symm e.symm

private def inverseDerived {B : Type*} [Category* B] [Abelian B] (F : B ⥤ B)
    [F.IsEquivalence] [F.Additive] :
    F.asEquivalence.inverse.mapDerivedCategory ⊣ F.mapDerivedCategory :=
  let b : F.asEquivalence.inverse ⊣ F := F.asEquivalence.symm.toAdjunction
  b.mapDerivedCategory

/-- The derived functors of the inverse equivalences commute with the derived left adjoint. -/
private def derivedExchange : F.asEquivalence.inverse.mapDerivedCategory ⋙ L.mapDerivedCategory ≅
    L.mapDerivedCategory ⋙ H.asEquivalence.inverse.mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIsoh (inverseExchange a F H e) ≪≫
    (Functor.mapDerivedCategoryCompIsoh (Iso.refl (L ⋙ H.asEquivalence.inverse))).symm

/-- A derived right adjoint commutes with equivalences which commute with the right adjoint. -/
def derivedRightExchange : U.rightDerivedFunctor ⋙ F.mapDerivedCategory ≅
    H.mapDerivedCategory ⋙ U.rightDerivedFunctor :=
  let b₁ : L.mapDerivedCategory ⋙ H.asEquivalence.inverse.mapDerivedCategory ⊣
      H.mapDerivedCategory ⋙ U.rightDerivedFunctor :=
    (derivedReflection a).comp (inverseDerived H)
  let b₂ : F.asEquivalence.inverse.mapDerivedCategory ⋙ L.mapDerivedCategory ⊣
      U.rightDerivedFunctor ⋙ F.mapDerivedCategory :=
    (inverseDerived F).comp (derivedReflection a)
  (conjugateIsoEquiv b₁ b₂ (derivedExchange a F H e)).symm

end Adjoint

section Charts

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P) {S : Type u} [CommRing S]
  (T : ModuleCat.{u + 1} S ⥤ ModuleCat.{u + 1} S) [T.IsEquivalence] [T.Additive]

/-- The values of a sheaf on the formal étale site under an equivalence form a sheaf. -/
instance (priority := 20000) formalCoefficient_hasSheafCompose : (JEt X).HasSheafCompose T :=
  ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf (JEt X) P T hP⟩

/-- An equivalence of the coefficients, on sheaves on the formal étale site. -/
@[expose] def sheafCoefficient : Sheaf (JEt X) (ModuleCat.{u + 1} S) ⥤
    Sheaf (JEt X) (ModuleCat.{u + 1} S) := sheafCompose (JEt X) T

instance sheafCoefficient_isEquivalence : (sheafCoefficient X T).IsEquivalence :=
  (Stacks.EtaleCohomology.sheafComposeEquivalence (JEt X) T.asEquivalence).isEquivalence_functor

instance sheafCoefficient_additive : (sheafCoefficient X T).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits _)

/-- An equivalence of the coefficients, on presheaves on the formal étale site. -/
private def presheafCoefficient : ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S) ⥤
    ((FormalEt X)ᵒᵖ ⥤ ModuleCat.{u + 1} S) :=
  (Functor.whiskeringRight (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S) (ModuleCat.{u + 1} S)).obj T

private theorem presheafCoefficient_isEquivalence : (presheafCoefficient X T).IsEquivalence :=
  (T.asEquivalence.congrRight).isEquivalence_functor

private theorem presheafCoefficient_additive : (presheafCoefficient X T).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun V => T.map_add (f := f.app V) (g := g.app V))

attribute [local instance] presheafCoefficient_isEquivalence presheafCoefficient_additive

private def evaluationCoefficient (V : FormalEt X) :
    evalDerived (R := S) (op V) ⋙ T.mapDerivedCategory ≅
      (presheafCoefficient X T).mapDerivedCategory ⋙ evalDerived (op V) :=
  let E := (evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
  let r : presheafCoefficient X T ⋙ E ≅ E ⋙ T := Iso.refl _
  Functor.mapDerivedCategoryCompIsoh (Iso.refl (E ⋙ T)) ≪≫
    (Functor.mapDerivedCategoryCompIsoh r).symm

private def presheafExchange :
    (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor ⋙
        (presheafCoefficient X T).mapDerivedCategory ≅
      (sheafCoefficient X T).mapDerivedCategory ⋙
        (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor :=
  derivedRightExchange (sheafificationAdjunction (JEt X) (ModuleCat.{u + 1} S))
    (presheafCoefficient X T) (sheafCoefficient X T) (Iso.refl _)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. Derived sections over a chart commute with an
equivalence of the coefficients. -/
def chartSectionsCoefficient (V : FormalEt X) : chartSections X S V ⋙ T.mapDerivedCategory ≅
    (sheafCoefficient X T).mapDerivedCategory ⋙ chartSections X S V :=
  let R := (sheafToPresheaf (JEt X) (ModuleCat.{u + 1} S)).rightDerivedFunctor
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R (evaluationCoefficient X T V) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (presheafExchange X T) (evalDerived (op V)) ≪≫ Functor.associator _ _ _

end Charts

end Masullo.ADIV.TateTwist
