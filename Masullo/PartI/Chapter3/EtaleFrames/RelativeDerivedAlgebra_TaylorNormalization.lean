module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorUnit

/-!
# Normalization over the Taylor base

Paper: Complete I.3.5.5.1, p. 107. Restrict the scalars of the expanded algebra to ℋ. The
resulting comparison uses exactly the same normalization kernels as the strict model.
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

private theorem expand_mem (E : Sm) (n : ℕ) (x : Y(E).obj ⦋n⦌) :
    (show Z₁(E).obj ⦋n⦌ from x) ∈ term Z₁(E) n ↔ (show Z₂(E).obj ⦋n⦌ from x) ∈ term Z₂(E) n := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n => rw [mem_term, mem_term]; rfl

private def expand_kernel (E : Sm) (n : ℕ) :
    (Rc).obj ((RelativeTotal.normalized Z₁(E)).X n) ≃ₗ[Habiro] term Z₂(E) n where
  toFun x := ⟨x.val, (expand_mem F E n _).mp x.property⟩
  invFun x := ⟨x.val, (expand_mem F E n _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    apply Subtype.ext
    exact target_scalar F E ⦋n⦌ c x.val

private def expand_restrict (E : Sm) :
    ((Rc).mapHomologicalComplex (ComplexShape.up ℕ)).obj (RelativeTotal.normalized Z₁(E)) ≅ RelativeTotal.normalized Z₂(E) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (expand_kernel F E n).toModuleIso) (by
    intro n m hnm
    obtain rfl : n + 1 = m := hnm
    rw [Functor.mapHomologicalComplex_obj_d, RelativeTotal.normalized_d, RelativeTotal.normalized_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (RelativeTotal.step Z₂(E) n (expand_kernel F E n x)).val = (RelativeTotal.step Z₁(E) n x).val
    exact (RelativeTotal.step_val Z₂(E) n (expand_kernel F E n x)).trans (RelativeTotal.step_val Z₁(E) n x).symm)

/-- Forgetting the completed polynomial scalars leaves the same joint kernels. -/
def expandedRestriction :
    (restrictedNerve F ⋙ RelativeAlgebra.cochains B) ⋙ (Rc).mapHomologicalComplex (ComplexShape.up ℕ) ≅ strict F :=
  NatIso.ofComponents (expand_restrict F) (by
    intro E E' f
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (normalization_map_val ((RelativeAlgebra.modules B).map ((restrictedNerve F).map f)) n x).trans
      (normalization_map_val ((H₂).map f) n (expand_kernel F E n x)).symm)


theorem normalization_square (E : Sm) :
    (RN).map ((RelativeAlgebra.cochains B).map ((e).app E)) ≫
      (expandedRestriction F).hom.app E =
      (normalizedRestriction F).hom.app E ≫ (strictUnit F).app E := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (normalization_map_val ((RelativeAlgebra.modules B).map ((e).app E)) n x).trans ?_
  refine (strictExpansion_apply F E ⦋n⦌ x.val).trans ?_
  refine (congrArg (RelativeTotal.expand.app ((RelativeNerve.nerve F E).obj ⦋n⦌))
    (normalizedRestriction_apply F E n x).symm).trans ?_
  exact (normalization_map_val ((expandNerve F).app E) n
    (((normalizedRestriction F).hom.app E).f n x)).symm

end Masullo.Complete.EInfinity.RelativeTaylor
