module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_FrobeniusDiagram

/-!
# Frobenius as a natural semilinear morphism of commutative derived algebras

Paper: Complete I.3.5.2.2, p. 101. The unit has the universal
property of the derived p-completion on underlying complexes. The
Frobenius on this model recovers the specified semilinear endomorphism.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RS" => CommRingCat.of Sh
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q)
local notation "DSh" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
local notation "C" => Affine.commonFunctor
local notation "U" => AbsoluteTaylor.universal
local notation "res" g:max => homMk (arrow g)
local notation "wh" => Functor.whiskeringRight SimplexCategory (CommAlgCat Sh) (CommAlgCat Sh)

local notation "v" D:max => HomotopyCategory.mk (algebra D)

theorem unit_normalization (A : SmoothZ) :
    affineUnderlying.hom.app A ≫ qOmegaShIsoCochains.hom.app A =
      normalizationIso.hom.app ((C).obj A) := by
  erw [affineUnderlying_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id]
  exact (normalizationIso_hom _).symm

theorem unit_identification (p : Nat.Primes) (A : SmoothZ) :
    (forgetA).map (res (toCompletedCommon p A)) ≫
        normalizationIso.hom.app (completedCommon p A) =
      affineUnderlying.hom.app A ≫ qOmegaShToPrimeCompletion p A := by
  erw [normalizationIso_natural, qOmegaShToPrimeCompletion_def, ← Category.assoc,
    unit_normalization]
  rfl

variable {p : Nat.Primes} (F : Frobenius p) (A : SmoothZ)
local notation "ρ" => qPow (p : ℕ)
local notation "D" => completedCommon p A
local notation "T" => (ModuleCat.restrictScalars ρ)

/-- The underlying object of the target is the same complex with
its scalars restricted along q ↦ qᵖ. -/
def twistedUnderlying :
    (forgetA).obj (v (D ⋙ restrictAlg ρ)) ≅
      (T).mapDerivedCategory.obj ((Qℕ).obj (normalize D)) :=
  normalizationIso.app _ ≪≫ twistDerived ρ D

theorem frobenius_identification :
    (forgetA).map (res (F.toCosimplicialHom A)) ≫ (twistedUnderlying (p := p) A).hom =
      normalizationIso.hom.app D ≫ qOmegaShFrobenius F A := by
  erw [twistedUnderlying, Iso.trans_hom, Iso.app_hom, ← Category.assoc,
    normalizationIso_natural, Category.assoc, frobenius_derived]
  rfl

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. For the original
completed common Frobenius, the single coherent natural transformation
has the prescribed components as maps of commutative algebras, and on
complexes it is the specified semilinear map. The accompanying unit
identifies the source using the derived completion universal property. -/
theorem algebra_frobenius :
    (∀ Y : SmoothZ,
      let Yp := (Qℕ).obj (normalize (completedCommon p Y))
      let I := Ideal.span {((p : ℕ) : Sh)}
      IsDerivedComplete I Yp ∧
      (∀ Z : DerivedCategory (ModuleCat.{0} Sh), IsDerivedComplete I Z →
        Function.Bijective (fun g : Yp ⟶ Z => qOmegaShToPrimeCompletion p Y ≫ g)) ∧
      ((mapTransformation (U).functor (toPrime p)).map
        (evalAt (nerveEquiv.symm Y) (DSh).obj)).edge = (arrow (toCompletedCommon p Y)).edge ∧
      (forgetA).map (res (toCompletedCommon p Y)) ≫
          normalizationIso.hom.app (completedCommon p Y) =
        affineUnderlying.hom.app Y ≫ qOmegaShToPrimeCompletion p Y ∧
      ((coherentFrobenius F).map (evalAt (nerveEquiv.symm Y) (DSh).obj)).edge =
        (arrow (F.toCosimplicialHom Y)).edge ∧
      (forgetA).map (res (F.toCosimplicialHom Y)) ≫ (twistedUnderlying (p := p) Y).hom =
        normalizationIso.hom.app (completedCommon p Y) ≫ qOmegaShFrobenius F Y) := by
  intro Y
  obtain ⟨hY, hu⟩ := qOmegaShToPrimeCompletion_derivedCompletion p Y
  exact ⟨hY, hu, coherentUnit_at p Y, unit_identification p Y, coherentFrobenius_at F Y,
    frobenius_identification F Y⟩

/-- The statement applies to an actual Frobenius over every prime. -/
theorem exists_algebra_frobenius (p : Nat.Primes) :
    ∃ F : Frobenius p,
      (∀ Y : SmoothZ,
        let Yp := (Qℕ).obj (normalize (completedCommon p Y))
        let I := Ideal.span {((p : ℕ) : Sh)}
        IsDerivedComplete I Yp ∧
        (∀ Z : DerivedCategory (ModuleCat.{0} Sh), IsDerivedComplete I Z →
          Function.Bijective (fun g : Yp ⟶ Z => qOmegaShToPrimeCompletion p Y ≫ g)) ∧
        ((mapTransformation (U).functor (toPrime p)).map
          (evalAt (nerveEquiv.symm Y) (DSh).obj)).edge = (arrow (toCompletedCommon p Y)).edge ∧
        (forgetA).map (res (toCompletedCommon p Y)) ≫
            normalizationIso.hom.app (completedCommon p Y) =
          affineUnderlying.hom.app Y ≫ qOmegaShToPrimeCompletion p Y ∧
        ((coherentFrobenius F).map (evalAt (nerveEquiv.symm Y) (DSh).obj)).edge =
          (arrow (F.toCosimplicialHom Y)).edge ∧
        (forgetA).map (res (F.toCosimplicialHom Y)) ≫ (twistedUnderlying (p := p) Y).hom =
          normalizationIso.hom.app (completedCommon p Y) ≫ qOmegaShFrobenius F Y) := by
  obtain ⟨F, _⟩ := qOmegaSh_frobenius_framed p
  exact ⟨F, algebra_frobenius F⟩

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
