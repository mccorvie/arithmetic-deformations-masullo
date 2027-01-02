module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorFunctorMark

/-!
# Relative Taylor completion in commutative algebras

Paper: Complete I.3.5.5.1, p. 107. The algebraic projections and the comparison of the
h-power tower with the Taylor algebra are induced by the very same expansion.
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

local notation "Res" => CategoryTheory.Functor.mapDerivedCategory Rc
local notation "Res₁" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.restrictScalars (ground R))
local notation "D₀" => TotalLoc.derivedAlgebras (CommRingCat.of B)
local notation "forgetB" => algebraToDerived (CommRingCat.of B)
local notation "Λ" => (diagram (realize B) ⋙ forgetB ⋙ Res)
local notation "Q𝒜" => (relativeNerve F ⋙ diagram (realize Sh) ⋙ forgetA)
local notation "res" g:max => homMk (arrow g)

theorem comparison_on_quotients :
    Functor.whiskerRight (completedExpansion F) Vt = (powerComparison F).hom := by
  have hi := unitPowers_iso F
  apply (cancel_epi (Functor.whiskerRight u Vt)).mp
  rw [← Functor.whiskerRight_comp, completedExpansion_mark, powerComparison_mark]

theorem comparison_projection (E : Sm) (n : ℕᵒᵖ) :
    projectAt P J(E) n.unop ≫ ((powerComparison F).hom.app E).app n =
      (completedExpansion F).app E ≫ projectAt P ((T).obj E) n.unop := by
  rw [← comparison_on_quotients]
  exact project_natural P ((completedExpansion F).app E) n

/-- Paper: Complete I.3.5.5.1, p. 107. The factorial algebra, completed at
the powers of h, is coherently equivalent to the restriction of the relative
Taylor algebra. The map on the underlying complexes is the named second unit. -/
theorem relative_taylor_completion :
    (mapTransformation (realize B) (limitExpansion F).hom).IsEquivalence ∧
    Nonempty (T ⋙ Λ ≅ Q𝒜 ⋙ Res₁) ∧
    Nonempty (diagram (taylorFunctor F) ⋙ forgetA ≅ qΩ) ∧
    ∀ E : Sm,
      tip (precisionCone P J(E)) = algebra ((completedTaylor F).obj E) ∧
      IsLimitCone (precisionCone P J(E)) ∧
      (Res).map ((forgetB).map (res ((completedExpansion F).app E))) ≫
        (restrictedComplex d).hom.app ((T).obj E) ≫ (expandedIso F).hom.app E =
      (restrictedComplex d).hom.app J(E) ≫ (completedIso F).hom.app E ≫
        (taylorUnit F).app E ≫ (relativeIso F).hom.app E ≫ (underlyingIso F).hom.app E ∧
      ∀ n : ℕᵒᵖ,
        projectAt P J(E) n.unop ≫ ((powerComparison F).hom.app E).app n =
          (completedExpansion F).app E ≫ projectAt P ((T).obj E) n.unop :=
  ⟨limitExpansion_coherent F, ⟨changeBaseComparison F⟩, taylorFunctor_underlying F, fun E =>
    ⟨precisionCone_tip P J(E), precisionCone_limit P J(E),
      realizedUnit F E, comparison_projection F E⟩⟩

end Masullo.Complete.EInfinity.RelativeTaylor
