module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Canonical
public import Masullo.PartI.Chapter3.Absolute.QOmegaBridge

/-!
# Coherent algebras of normalized cochains over the completed base

Paper: Complete I.3.5.1.1, p. 98. Use the actual Taylor
cosimplicial family on smooth rings and its normalization over Ŝ.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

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

section

variable (D : Nerve)

private def kernels (n : ℕ) : normalized D n ≃ₗ[Sh] Affine.normalizedTerm D n :=
  LinearEquiv.ofEq _ _ (by cases n <;> rfl)

private theorem kernels_d (n : ℕ) (x : normalized D n) :
    Affine.differential D n (kernels D n x) =
      kernels D (n+1) (EInfinity.differential D n x) := by
  apply Subtype.ext
  change (Affine.differential D n (kernels D n x)).val =
    (EInfinity.differential D n x).val
  rw [differential_val, diagonalDifferential_apply]
  simp only [Affine.differential, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  rfl

private theorem affine_d (n : ℕ) :
    (Affine.normalize D).d n (n + 1) =
      ModuleCat.ofHom (X := (Affine.normalize D).X n) (Y := (Affine.normalize D).X (n+1))
        (Affine.differential D n) :=
  CochainComplex.of_d (fun j => ModuleCat.of Sh (Affine.normalizedTerm D j))
    (fun j => ModuleCat.ofHom (Affine.differential D j)) n

private def coordinates : normComplex D ⟶ Affine.normalize D :=
  CochainComplex.ofHom (fun n => (kernels D n).toModuleIso.hom) (fun n => by
    rw [normComplex_d, affine_d]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x => (kernels_d D n x).symm)))

private theorem coordinates_iso : IsIso (coordinates D) := by
  have (n : ℕ) : IsIso ((coordinates D).f n) :=
    inferInstanceAs (IsIso (kernels D n).toModuleIso.hom)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem coordinates_natural {D E : Nerve} (f : D ⟶ E) :
    (EInfinity.normalization Sh).map f ≫ coordinates E =
      coordinates D ≫ (Affine.normalization).map f := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun x => Subtype.ext ?_)
  exact (normMap_val f n x).trans (Affine.normalizeMap_apply_val f n (kernels D n x)).symm

end

/-- The comparison is the identity on normalized elements in every degree. -/
def normalizedIso : EInfinity.normalization Sh ≅ Affine.normalization :=
  NatIso.ofComponents (fun D => @asIso _ _ _ _ (coordinates D) (coordinates_iso D))
    fun f => coordinates_natural f

/-- The affine normalization uses the same element in every cochain degree. -/
theorem normalizedIso_val (D : Nerve) (n : ℕ) (x : normalized D n) :
    (show Affine.normalizedTerm D n from (normalizedIso.hom.app D).f n x).val = x.val := by
  change (kernels D n x).val = x.val
  cases n <;> rfl

/-- All cosimplicial algebras over the completed base and all their maps. -/
@[expose] def all : Nerve ⥤ Nerve := 𝟭 _

/-- The normalized cochains are limits of the individual levels. -/
@[expose] def normalization : NormalizationFamily (R := RS) all :=
  (normalizationFamily_of_cosimplicial RS all).some

/-- The algebra limit construction over Ŝ, simultaneously in all the parameters. -/
@[expose] def universal : TotalFamily (R := RS) all :=
  (exists_totalFamily (R := RS) all fun X => ⟨normalization.pointwise X⟩).some

/-- The coherent diagram on the affine Taylor family. -/
@[expose] def affine : TotalFamily (R := RS) Affine.commonFunctor :=
  universal.restrict Affine.commonFunctor

/-- The underlying functor is identified with the actual completed complex over Ŝ. -/
def affineUnderlying :
    Affine.commonFunctor ⋙ diagram universal.functor ⋙ forgetA ≅ qOmegaSh :=
  Functor.isoWhiskerLeft Affine.commonFunctor (universal.comparison normalization) ≪≫
    Functor.isoWhiskerLeft Affine.commonFunctor
      (Functor.isoWhiskerRight normalizedIso Qℕ) ≪≫ qOmegaShIsoCochains.symm

theorem affineUnderlying_hom (Y : SmoothZ) :
    affineUnderlying.hom.app Y =
      (universal.comparison AbsoluteTaylor.normalization).hom.app (Affine.commonFunctor.obj Y) ≫
        (Qℕ).map (normalizedIso.hom.app (Affine.commonFunctor.obj Y)) ≫
          qOmegaShIsoCochains.inv.app Y := (rfl)

end Masullo.Complete.EInfinity.AbsoluteTaylor
