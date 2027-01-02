module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Restriction

/-!
# The marked family of relative algebras

Paper: Complete I.3.5.4.1, p. 106. Identify its underlying cohomology functor by
the uniqueness of cyclotomic completion applied to the actual quotient projections.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTower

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
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "k" => CommRingCat.of B
local notation "S" => Polynomial ℤ
local notation "H(" n ")" => algebraMap S Habiro (Hab.a n)
local notation "t₀(" n ")" => habiroBase d H(n)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "EH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "AC" => (affineCochains B ⋙ EC)
local notation "Rc" => ModuleCat.restrictScalars (habiroBase d)
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℤ)
local notation "L" => (AC ⋙ RC ⋙ Q)
local notation "X" E:max => Functor.obj (overBase F) E
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => universal B

local notation "Res" => CategoryTheory.Functor.mapDerivedCategory Rc
local notation "realize" => diagram (TotalFamily.functor U) ⋙ forgetA
local notation "t" => factorial d
local notation "Y" E:max => Functor.obj (completedNerve F) E
local notation "v" E:max => completionMap t (X E)

/-- The unit before passage to cochains. -/
@[expose] def structureUnit : overBase F ⟶ completedNerve F :=
  Functor.whiskerLeft (overBase F) (completionUnit t)

/-- The unit on the normalized relative total. -/
def markedUnit : total F ⟶ completedNerve F ⋙ L :=
  (beforeIso F).inv ≫ Functor.whiskerRight (structureUnit F) (L)

private theorem completionWitness :
    ∃ e : crystalline F ≅ completedNerve F ⋙ L,
      cyclotomicUnit F ≫ e.hom = markedUnit F := by
  refine (existsUnique_cyclotomicCompletionIso (F := total F) (markedUnit F)
    (fun E => (relative_complete F E).1) ?_).exists
  intro E n
  rw [markedUnit, NatTrans.comp_app, Functor.map_comp]
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) ((relative_complete F E).2 n)

/-- The marked isomorphism to the actual relative complex over the Habiro base. -/
def completedIso : completedNerve F ⋙ L ≅ crystalline F :=
  (completionWitness F).choose.symm

theorem completedIso_unit :
    Functor.whiskerRight (structureUnit F) (L) ≫ (completedIso F).hom =
      (beforeIso F).hom ≫ cyclotomicUnit F := by
  apply (cancel_mono (completedIso F).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
  have e : cyclotomicUnit F ≫ (completedIso F).inv = markedUnit F :=
    (completionWitness F).choose_spec
  rw [e, markedUnit, Iso.hom_inv_id_assoc]

/-- The desired coherent algebra diagram on all smooth R-algebras. -/
@[expose] def relativeFunctor : nerve Sm ⟶ (D).obj := nerveMap (completedNerve F) ≫ (U).functor

/-- The underlying family after restricting the structural map along ℋ → B. -/
def relativeUnderlying :
    completedNerve F ⋙ (realize) ⋙ Res ≅ crystalline F :=
  Functor.isoWhiskerLeft (completedNerve F) (restrictedComplex d) ≪≫ completedIso F

theorem relativeUnderlying_unit (E : Sm) :
    (L).map (v E) ≫ (restrictedComplex d).inv.app (Y E) ≫ (relativeUnderlying F).hom.app E =
      (beforeIso F).hom.app E ≫ (cyclotomicUnit F).app E := by
  have e := NatTrans.congr_app (completedIso_unit F) E
  erw [relativeUnderlying, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.inv_hom_id_app_assoc]
  exact e

theorem relativeFunctor_underlying :
    Nonempty (diagram (relativeFunctor F) ⋙ forgetA ⋙ Res ≅ crystalline F) := by
  rw [relativeFunctor, diagram_pre]
  exact ⟨relativeUnderlying F⟩

end Masullo.Complete.EInfinity.RelativeTower
