module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Tower
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Canonical
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Limit

/-!
# Coherent realization over a varying base

Paper: Complete I.3.5.4.1, p. 106. Use a common construction on all cosimplicial
algebras over the given base, before inserting the relative complexes.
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

variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1) ⋙ Q)
local notation "DR" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Holim SectionLimit.Reindex Masullo.Roos
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))



/-- The universal family of cosimplicial commutative algebras. -/
@[expose] def inputs (R : Type) [CommRing R] : Nerve ⥤ Nerve := 𝟭 _

/-- Chosen normalized model of the algebra totalization. -/
@[expose] def normalizedFamily (R : Type) [CommRing R] :
    NormalizationFamily (R := RS) (inputs R) :=
  (normalizationFamily_of_cosimplicial RS (inputs R)).some

/-- The algebra limit construction over the given base. -/
@[expose] def universal (R : Type) [CommRing R] : TotalFamily (R := RS) (inputs R) :=
  (exists_totalFamily (R := RS) (inputs R) fun X => ⟨(normalizedFamily R).pointwise X⟩).some




@[expose] def algebra (X : Nerve) : (DR).obj _⦋0⦌ :=
  (universal R).functor.app (.op ⦋0⦌) (nerveEquiv.symm X)

@[expose] def arrow {X Y : Nerve} (f : X ⟶ Y) : Edge (algebra X) (algebra Y) :=
  (nerve.edgeMk f).map (universal R).functor




/-- The projection from alternating cochains to the normalized complex. -/
@[expose] def normalizeArrow (X : Nerve) :
    (affineCochains R).obj X ⟶ (EInfinity.normalization R).obj X :=
  (RelativeTotal.projection R).app ((RelativeAlgebra.modules R).obj X) ≫
    (normalizedCoordinates R).hom.app X

theorem normalizeArrow_quasiIso (X : Nerve) : QuasiIso (normalizeArrow X) := by
  exact quasiIso_comp _ _ (hφ := RelativeTotal.projection_quasiIso
    ((RelativeAlgebra.modules R).obj X)) (hφ' := inferInstanceAs
      (QuasiIso ((normalizedCoordinates R).hom.app X)))

theorem normalizeArrow_natural {X Y : Nerve} (f : X ⟶ Y) :
    (affineCochains R).map f ≫ normalizeArrow Y =
      normalizeArrow X ≫ (EInfinity.normalization R).map f := by
  have h := (RelativeTotal.projection R).naturality ((RelativeAlgebra.modules R).map f)
  have h' := (normalizedCoordinates R).hom.naturality f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

/-- A natural quasi-isomorphism from alternating cochains to totalization. -/
@[expose] def alternatingProjection : AC ⟶ inputs R ⋙ totalization RS :=
  Functor.whiskerRight
    (show affineCochains R ⟶ EInfinity.normalization R from
      { app := normalizeArrow, naturality := fun _ _ f => normalizeArrow_natural f })
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1))

theorem alternatingProjection_quasiIso (X : Nerve) :
    QuasiIso (alternatingProjection.app X) :=
  (quasiIso_extendMap_iff (normalizeArrow X) upN).mpr (normalizeArrow_quasiIso X)


section

local notation "AlgH" => (CommAlgCat R : Type 1)
local notation "ModH" => (ModuleCat R : Type 1)
local notation "U₀" => (forget₂ AlgH (AlgCat R) ⋙ forget₂ (AlgCat R) ModH)
local notation "Δ" => SimplexCategory

private theorem preserveModules : PreservesLimits U₀ := by
  have : PreservesLimits (forget AlgH) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : PreservesLimits (U₀ ⋙ forget ModH) := inferInstanceAs (PreservesLimits (forget AlgH))
  exact preservesLimits_of_reflects_of_preserves U₀ (forget ModH)

/-- Alternating cochains extended by zero preserve small limits, in
particular the inverse limit along the factorial tower. -/
theorem preserveAC {J : Type} [SmallCategory J] : PreservesLimitsOfShape J AC := by
  have := preserveModules (R := R)
  have : PreservesLimitsOfShape J (affineCochains R) := by
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    exact inferInstanceAs (PreservesLimitsOfShape J ((evaluation Δ AlgH).obj ⦋n⦌ ⋙ U₀))
  have : PreservesLimitsOfShape J (ComplexShape.embeddingUpNat.extendFunctor ModH) := by
    let e := ComplexShape.embeddingUpNat
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    by_cases hn : ∃ i, e.f i = n
    · obtain ⟨i, hi⟩ := hn
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso ModH hi).symm
    · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
      rw [Functor.isZero_iff]
      exact fun K => K.isZero_extend_X e n (fun i hi => hn ⟨i, hi⟩)
  infer_instance


end


end Masullo.Complete.EInfinity.RelativeTower
