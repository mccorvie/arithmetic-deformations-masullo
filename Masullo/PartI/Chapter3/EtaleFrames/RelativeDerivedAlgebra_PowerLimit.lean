module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_PowerEquivalence

/-!
# The marked Taylor comparison over the completed base

Paper: Complete I.3.5.5.1, p. 107. The limit comparison carries the unit on the factorial
completion to expansion on the original nerve.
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

theorem restrictedComplete_iso : IsIso w := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  have := restrictedComplete F E
  exact NatIso.isIso_of_isIso_app _

/-- The completed cosimplicial algebra over the common polynomial base. -/
@[expose] def completedTaylor := completedNerve F ⋙ C

/-- Completion on the cyclotomically complete source. -/
@[expose] def toTaylor : completedNerve F ⟶ completedTaylor F :=
  Functor.whiskerLeft (completedNerve F) (RelativeTower.completionUnit P)

/-- Comparison of the Taylor limit with the expanded algebra, over the original base. -/
def limitExpansion : completedTaylor F ≅ T :=
  Functor.isoWhiskerRight (powerComparison F) lim ≪≫
    (@asIso _ _ _ _ _ (restrictedComplete_iso F)).symm

theorem limitExpansion_eq :
    Functor.whiskerRight u C ≫ (limitExpansion F).hom ≫ w =
      Functor.whiskerRight e C := by
  have hi := restrictedComplete_iso F
  erw [limitExpansion, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  exact (Functor.whiskerRight_comp (Functor.whiskerRight u Vt) (powerComparison F).hom lim).symm.trans
    (congrArg (fun a => Functor.whiskerRight a lim) (powerComparison_mark F))

/-- The marked expansion from the completed source. -/
def completedExpansion : completedNerve F ⟶ T :=
  toTaylor F ≫ (limitExpansion F).hom

private theorem markedFactor {D₁ : Type*} [Category* D₁] {A₁ B₁ C₁ L₁ R₁ S₁ : D₁}
    (i : A₁ ⟶ B₁) (j : A₁ ⟶ C₁) (b : B₁ ⟶ L₁) (c : C₁ ⟶ R₁) (a : A₁ ⟶ S₁)
    (l : S₁ ⟶ L₁) (r : S₁ ⟶ R₁) (g : L₁ ⟶ C₁)
    (hi : i ≫ b = a ≫ l) (hj : j ≫ c = a ≫ r) (hg : l ≫ g ≫ c = r) [IsIso c] :
    i ≫ b ≫ g = j := by
  apply (cancel_mono c).mp
  rw [← Category.assoc, hi, Category.assoc, Category.assoc, hg, hj]

theorem completedExpansion_mark :
    u ≫ completedExpansion F = e := by
  have hi := restrictedComplete_iso F
  exact markedFactor u e (toTaylor F) w
    (Functor.whiskerLeft (overBase F) (RelativeTower.completionUnit P))
    (Functor.whiskerRight u C) (Functor.whiskerRight e C) (limitExpansion F).hom
    (NatTrans.ext (funext fun E => completionMap_natural P ((u).app E)))
    (NatTrans.ext (funext fun E => completionMap_natural P ((e).app E)))
    (limitExpansion_eq F)

theorem limitExpansion_coherent :
    (mapTransformation (realize B) (limitExpansion F).hom).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of B)).property
  apply mapTransformation_equivalence
  intro E
  exact ((CategoryTheory.nerve.isEquivalence_edgeMk_iff _).mpr
    (inferInstanceAs (IsIso ((limitExpansion F).hom.app E)))).map _

end Masullo.Complete.EInfinity.RelativeTaylor
