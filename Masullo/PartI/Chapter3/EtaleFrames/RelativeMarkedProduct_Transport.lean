module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeMarkedProduct_Normalization

/-!
# Naturality of the marked reduction

Paper: Complete I.3.5.5.1, pp. 107–108. Use one marking on both ends of the strict specialization map over the Taylor base. The new ordinary coordinates preserve its exact transpose.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor.Ordered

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

open CochainComplex.DerivedExtensionScalars
open Masullo.Complete.Relative.BERealization
open SpecialComparison
local notation "Sp" => specialNerve F
local notation "res₀" => restrictAlgebras (constAug R)
local notation "res₁" => (ModuleCat.restrictScalars (constAug R))
local notation "RN" => CategoryTheory.Functor.mapHomologicalComplex res₁ (ComplexShape.up ℕ)
local notation "RZ" => CategoryTheory.Functor.mapHomologicalComplex res₁ (ComplexShape.up ℤ)
local notation "DR" => CategoryTheory.Functor.mapDerivedCategory res₁
local notation "G" => totalDerivedExtensionScalars (constAug R)
local notation "L" => ModuleCat.extendScalars (constAug R)
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "KR" => (CommRingCat.of R)
local notation "forR" => algebraToDerived KR
local notation "Ns" => (specialModules F ⋙ RelativeTotal.normalization R)
local notation "NsD" => Ns ⋙ ι ⋙ Q
local notation "Nₜ" => RelativeAlgebra.cochains Sh
local notation "Nᵣ" => RelativeAlgebra.cochains R
local notation "red" => RelativeTotal.specialization F

local notation "σ" => constAug R
local notation "fN" => Functor.whiskerLeft Sp (Iso.hom (restrictNormalization σ))
local notation "Xᵣ(" E ")" => (Functor.obj Sp E)
local notation "X₀(" E ")" => (Functor.obj (restrictedSpecial F) E)
local notation "Xₛ(" E ")" => (Functor.obj (relativeComplex F) E)
local notation "Yₛ(" E ")" => (Functor.obj Ns E)
local notation "eₛ" => ModuleCat.extendRestrictScalarsAdj σ
local notation "a" => RelativeTotal.relativeNormalizationIso F
local notation "β" => relativeReduction F

local notation "v(" E ")" => (homMk (arrow (NatTrans.app red E)))
local notation "Xₐ(" E ")" => (Functor.obj qΩ E)
local notation "Yₐ(" E ")" => (Functor.obj (NsD) E)

open Holim.OrdinalResolution
local notation "M" => (diagram (realize Sh) ⋙ forgetA)
local notation "Aᵣ" => (diagram (realize R) ⋙ forR)
local notation "Yᵣ(" E ")" => (Functor.obj (Aᵣ) Xᵣ(E))


private theorem change_natural {C D₁ : Type*} [Category* C] [Category* D₁] {A : C ⥤ D₁}
    {X Y : C} {x y : D₁} (u : A ≅ A) (f : X ⟶ Y) (g : x ⟶ A.obj X) (t : A.obj Y ⟶ y) :
    (g ≫ u.inv.app X) ≫ A.map f ≫ u.hom.app Y ≫ t = g ≫ A.map f ≫ t := by
  rw [Category.assoc, ← NatTrans.naturality_assoc, Iso.inv_hom_id_app_assoc]

/-- The marked realization on the original Taylor nerve. -/
@[expose] def markedTaylor :
    relativeNerve F ⋙ (M) ≅ qΩ :=
  Functor.isoWhiskerLeft (relativeNerve F) (reframe Sh) ≪≫ taylorUnderlying F

/-- The corresponding target over the base of Taylor algebras. -/
@[expose] def markedTarget (E : Sm) :
    (M).obj X₀(E) ≅ (DR).obj Yₐ(E) :=
  (reframe Sh).app X₀(E) ≪≫ specialTarget F E

theorem markedTaylor_normalization (E : Sm) :
    (markedTaylor F).hom.app E = (normalizedMark Sh).hom.app X(E) ≫
      (Qℕ).map ((a).hom.app E) := by
  change (reframe Sh).hom.app X(E) ≫ (taylorUnderlying F).hom.app E =
    ((reframe Sh).hom.app X(E) ≫ (realizedNormalization Sh).hom.app X(E)) ≫
      (Qℕ).map ((a).hom.app E)
  rw [taylorUnderlying_normalized]
  exact (Category.assoc _ _ _).symm

theorem marked_target_natural (E : Sm) :
    (markedTaylor F).inv.app E ≫ (forgetA).map v(E) ≫ (markedTarget F E).hom =
      (taylorUnderlying F).inv.app E ≫ (forgetA).map v(E) ≫ (specialTarget F E).hom :=
  change_natural (reframe Sh) ((red).app E) ((taylorUnderlying F).inv.app E)
    (specialTarget F E).hom

theorem marked_adjunct (E : Sm) :
    ((G).adjunction.homEquiv Xₐ(E) Yₐ(E)).symm
      ((markedTaylor F).inv.app E ≫ (forgetA).map v(E) ≫ (markedTarget F E).hom) =
        (relativeDerivedReduction F).hom.app E := by
  rw [marked_target_natural, specialization_adjunct]

end Masullo.Complete.EInfinity.RelativeTaylor.Ordered
