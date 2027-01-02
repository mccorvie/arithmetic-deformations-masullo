module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorReduction

/-!
# The second completion unit over the Habiro ring

Paper: Complete I.3.5.5.1, p. 107. Identify the actual map of algebras with the second
derived unit by a comparison of functors.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
open RelativeTower

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "k" => CommRingCat.of Sh
local notation "hs" => algebraMap S Sh h
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "Qℕ" => (EC ⋙ Q)
local notation "AC" => (affineCochains Sh ⋙ EC)
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => RelativeTower.universal Sh
local notation "X(" E ")" => (Functor.obj (relativeNerve F) E)
local notation "qΩ" => RelativeBridge.qOmegaRel F

local notation "B" => Masullo.System.limit (baseSystem d)
local notation "U₀" => restrictAlgebras (baseTaylor F)
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (U₀)
local notation "H₀" => algebraMap S Habiro h
local notation "H₁" => habiroBase d H₀
local notation "Z(" E ")" => (Functor.obj (overBase F) E)
local notation "Y(" E ")" => (Functor.obj (expandedNerve F) E)
local notation "J(" E ")" => (Functor.obj (completedNerve F) E)

local notation "T" => restrictedNerve F
local notation "P" => powerPrecision H₁
local notation "C" => RelativeTower.complete P
local notation "u" => RelativeTower.structureUnit F
local notation "e" => strictExpansion F
local notation "V" => algebraModules B
local notation "Vt" => RelativeTower.family P
local notation "w" => Functor.whiskerLeft (T) (RelativeTower.completionUnit P)

open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open PrimePower TaylorNatural
local notation "EB" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "AB" => (affineCochains B ⋙ EB)
local notation "Rc" => ModuleCat.restrictScalars (habiroBase d)
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℤ)
local notation "G" => (AB ⋙ RC)
local notation "L" => (AB ⋙ RC ⋙ Q)
local notation "K" => (completedNerve F ⋙ L)
local notation "M" => (completedTaylor F ⋙ L)
local notation "v" => Functor.whiskerRight (toTaylor F) L

local notation "τ" => taylorCompletionFunctor

section Diagram

variable {I : Type 1} [Category.{0} I] {X Y Z : I ⥤ DerivedCategory (ModuleCat.{0} Habiro)}
  (a : X ⟶ Y) (b : X ≅ Z)

private def unitIso (h : IsIso (Functor.whiskerRight a τ))
    (h' : IsIso (Functor.whiskerLeft Y taylorCompletionUnit)) :
    Y ≅ Z ⋙ τ :=
  (asIso (Functor.whiskerLeft Y taylorCompletionUnit)) ≪≫
    (asIso (Functor.whiskerRight a τ)).symm ≪≫ Functor.isoWhiskerRight b τ

private theorem unitIso_mark (h : IsIso (Functor.whiskerRight a τ))
    (h' : IsIso (Functor.whiskerLeft Y taylorCompletionUnit)) :
    a ≫ (unitIso a b h h').hom = b.hom ≫ Functor.whiskerLeft Z taylorCompletionUnit := by
  have nat {A B' : I ⥤ DerivedCategory (ModuleCat.{0} Habiro)} (z : A ⟶ B') :
      z ≫ Functor.whiskerLeft B' taylorCompletionUnit =
        Functor.whiskerLeft A taylorCompletionUnit ≫ Functor.whiskerRight z τ :=
    NatTrans.ext (funext fun i => taylorCompletionUnit.naturality (z.app i))
  rw [unitIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    ← Category.assoc, nat a, Category.assoc, IsIso.hom_inv_id_assoc, nat b.hom]
  rfl

end Diagram

private theorem taylorMap_iso : IsIso (Functor.whiskerRight v τ) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  exact isIso_taylorCompletionFunctor_map (taylor_test F E).2

private theorem targetUnit_iso : IsIso (Functor.whiskerLeft (M) taylorCompletionUnit) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  exact isIso_taylorCompletionUnit_app (taylor_test F E).1

/-- The derived Taylor realization of the second limit of algebra diagrams. -/
def secondIso : M ≅ taylor F :=
  unitIso v (completedIso F) (taylorMap_iso F) (targetUnit_iso F)

theorem secondIso_unit :
    v ≫ (secondIso F).hom = (completedIso F).hom ≫ taylorUnit F :=
  unitIso_mark v (completedIso F) (taylorMap_iso F) (targetUnit_iso F)

end Masullo.Complete.EInfinity.RelativeTaylor
