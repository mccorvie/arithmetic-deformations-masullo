module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_TwistDerived
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Tower

/-!
# The coherent Frobenius on the completed family

Paper: Complete I.3.5.2.2, p. 101. Apply the actual functor to the
entire diagram of completed Frobenius maps, with the scalar restriction
on each cosimplicial algebra.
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

/-- The underlying normalized complex of any such algebra over Ŝ. -/
def normalizationIso :
    diagram (U).functor ⋙ forgetA ≅ Affine.normalization ⋙ Qℕ :=
  (U).comparison AbsoluteTaylor.normalization ≪≫
    Functor.isoWhiskerRight AbsoluteTaylor.normalizedIso Qℕ

theorem normalizationIso_hom (D : Nerve) :
    normalizationIso.hom.app D = ((U).comparison AbsoluteTaylor.normalization).hom.app D ≫
      (Qℕ).map (AbsoluteTaylor.normalizedIso.hom.app D) := by rfl

theorem normalizationIso_natural {D E : Nerve} (g : D ⟶ E) :
    (forgetA).map (res g) ≫ normalizationIso.hom.app E =
      normalizationIso.hom.app D ≫ (Qℕ).map (normalizeMap g) :=
  normalizationIso.hom.naturality g

variable (p : Nat.Primes)

/-- Derived p-completion represented on the common cosimplicial algebras. -/
@[expose] def prime : SmoothZ ⥤ Nerve :=
  C ⋙ (wh).obj (primeCompletionFunctor p)

/-- Natural map from the original algebras to their completed models. -/
@[expose] def toPrime : C ⟶ prime p where
  app := toCompletedCommon p
  naturality Y Z g := by
    apply NatTrans.ext
    funext a
    exact (completionUnit p).naturality ((commonMap g).app a)

/-- The target of the semilinear action uses q ↦ qᵖ. -/
@[expose] def twistedPrime : SmoothZ ⥤ Nerve :=
  prime p ⋙ (wh).obj (restrictAlg (qPow (p : ℕ)))

variable {p} (F : Frobenius p)

/-- One transformation of cosimplicial diagrams on all smooth affine rings. -/
@[expose] def frobeniusFamily : prime p ⟶ twistedPrime p where
  app := F.toCosimplicialHom
  naturality Y Z g := by
    apply NatTrans.ext
    funext a
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    exact F.laws.natural g a

/-- The entire semilinear action in the functor quasicategory. -/
def coherentFrobenius := mapTransformation (U).functor (frobeniusFamily F)

theorem coherentFrobenius_at (A : SmoothZ) :
    ((coherentFrobenius F).map (evalAt (nerveEquiv.symm A) (DSh).obj)).edge =
      (arrow (F.toCosimplicialHom A)).edge :=
  mapTransformation_at (U).functor (frobeniusFamily F) A

theorem coherentUnit_at (p : Nat.Primes) (A : SmoothZ) :
    ((mapTransformation (U).functor (toPrime p)).map
      (evalAt (nerveEquiv.symm A) (DSh).obj)).edge =
      (arrow (toCompletedCommon p A)).edge :=
  mapTransformation_at (U).functor (toPrime p) A

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
