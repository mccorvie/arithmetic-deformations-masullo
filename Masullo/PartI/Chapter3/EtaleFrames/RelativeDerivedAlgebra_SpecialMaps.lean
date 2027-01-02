module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_SpecialReduction

/-!
# Marking the specialization of the realized algebra

Paper: Complete I.3.5.5.1, p. 107. The actual map between the two realized nerves is the
adjoint of the comparison on the derived special fibre.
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

local notation "rX" E:max => Iso.app (restrictNormalization σ) Xᵣ(E)
local notation "M" => (diagram (realize Sh) ⋙ forgetA)
local notation "v(" E ")" => (homMk (arrow (NatTrans.app red E)))

theorem specialMap_square (E : Sm) :
    (Nₜ).map ((red).app E) ≫ (rX E).hom =
      (a).hom.app E ≫ (specialMap F).app E := by
  rw [specialMap, NatTrans.comp_app, Iso.hom_inv_id_app_assoc]
  rfl

/-- The identification of the reduced target with the actual complex
of special coefficients after restriction of scalars. -/
def specialTarget (E : Sm) :
    (M).obj X₀(E) ≅ (DR).obj ((ι ⋙ Q).obj Yₛ(E)) :=
  (realizedNormalization Sh).app X₀(E) ≪≫ (Qℕ).mapIso (rX E) ≪≫
    Q.mapIso (mapHomologicalComplexExtendIso res₁ Yₛ(E) upN) ≪≫
      ((res₁).mapDerivedCategoryFactors.app (Yₛ(E).extend upN)).symm

theorem specialTarget_hom (E : Sm) :
    (specialTarget F E).hom = (realizedNormalization Sh).hom.app X₀(E) ≫
      (Qℕ).map (rX E).hom ≫ Q.map (mapHomologicalComplexExtendIso res₁ Yₛ(E) upN).hom ≫
        (res₁).mapDerivedCategoryFactors.inv.app (Yₛ(E).extend upN) := by exact Eq.refl _

theorem specializationNormalized (E : Sm) :
    (M).map ((red).app E) ≫ (realizedNormalization Sh).hom.app X₀(E) ≫ (Qℕ).map (rX E).hom =
      (taylorUnderlying F).hom.app E ≫ (Qℕ).map ((specialMap F).app E) := by
  have he := (realizedNormalization Sh).hom.naturality ((red).app E)
  erw [← Category.assoc, he, Category.assoc, taylorUnderlying_normalized F E, Category.assoc]
  exact congrArg ((realizedNormalization Sh).hom.app X(E) ≫ ·)
    (((Qℕ).map_comp _ _).symm.trans
      ((congrArg (Qℕ).map (specialMap_square F E)).trans ((Qℕ).map_comp _ _)))

private theorem marked_associativity {C₀ : Type*} [Category* C₀]
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : C₀} {m : A₁ ⟶ A₂} {p : A₂ ⟶ A₃} {q : A₃ ⟶ A₄}
    {t : A₁ ⟶ A₅} {b : A₅ ⟶ A₄} (he : m ≫ p ≫ q = t ≫ b)
    (g : A₄ ⟶ A₆) (h : A₆ ⟶ A₇) :
    m ≫ p ≫ q ≫ g ≫ h = t ≫ (b ≫ g) ≫ h := by
  simp only [← Category.assoc] at he ⊢
  rw [he]

/-- The adjunct is the prescribed derived reduction. -/
theorem realized_specialization (E : Sm) :
    (forgetA).map v(E) ≫ (specialTarget F E).hom =
      (taylorUnderlying F).hom.app E ≫ (G).adjunction.unit.app (Q.obj (Xₛ(E).extend upN)) ≫
        (DR).map ((relativeDerivedReduction F).hom.app E) := by
  erw [specialTarget_hom, specialMap_adjoint F E, Q.map_comp]
  have he := specializationNormalized F E
  exact marked_associativity he (Q.map (mapHomologicalComplexExtendIso res₁ Yₛ(E) upN).hom)
    ((res₁).mapDerivedCategoryFactors.inv.app (Yₛ(E).extend upN))

end Masullo.Complete.EInfinity.RelativeTaylor
