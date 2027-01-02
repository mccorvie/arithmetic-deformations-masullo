module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_ExpansionMark

/-!
# The canonical unit on normalized chains

Paper: Complete I.3.5.5.1, p. 107. Identify the expansion out of the factorial limit by its
restriction to the uncompleted total. Completeness gives uniqueness.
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

local notation "RN" => (CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℕ))
local notation "EH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (algebraModules Habiro)
local notation "B₁" => (T ⋙ RelativeAlgebra.modules B)
local notation "H₂" => (expandedNerve F ⋙ W₁)
local notation "Z₁(" E ")" => (Functor.obj B₁ E)
local notation "Z₂(" E ")" => (Functor.obj H₂ E)
local notation "N₁" => (T ⋙ RelativeAlgebra.cochains B)
local notation "N₀" => (overBase F ⋙ RelativeAlgebra.cochains B)

open DerivedCompleteRecurrence

private theorem cancelFirst {g g' : crystalline F ⟶ model F}
    (he : cyclotomicUnit F ≫ g = cyclotomicUnit F ≫ g') : g = g' := by
  apply NatTrans.ext
  funext E
  exact (bijective_precomp_of_taylor_reduction (cyclotomicUnit_mod_h F E)
    (model_complete F E)).injective (NatTrans.congr_app he E)

private theorem cancelOnModel {g g' : K ⟶ model F}
    (he : Functor.whiskerRight u L ≫ g = Functor.whiskerRight u L ≫ g') :
    g = g' := by
  apply (cancel_epi (completedIso F).inv).mp
  apply cancelFirst F
  apply (cancel_epi (beforeIso F).hom).mp
  rw [← Category.assoc, ← completedIso_unit, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← completedIso_unit, Category.assoc, Iso.hom_inv_id_assoc]
  exact he

/-- The strict comparison out of the completed limit gives precisely the
second derived completion unit with the canonical comparison to the strict model. -/
theorem expansionSecondUnit :
    Functor.whiskerRight (completedExpansion F) L ≫ (expandedIso F).hom =
      (completedIso F).hom ≫ taylorUnit F ≫ (relativeIso F).hom ≫ (underlyingIso F).hom := by
  apply cancelOnModel F
  have hm : Functor.whiskerRight u L ≫ Functor.whiskerRight (completedExpansion F) L =
      Functor.whiskerRight e L :=
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg (fun a => Functor.whiskerRight a L) (completedExpansion_mark F))
  rw [← Category.assoc, hm, expansionUnit_mark, ← Category.assoc, completedIso_unit,
    Category.assoc, ← Category.assoc (cyclotomicUnit F), ← Category.assoc (cyclotomicUnit F ≫ _),
    relativeIso_fac, relativeUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Masullo.Complete.EInfinity.RelativeTaylor
