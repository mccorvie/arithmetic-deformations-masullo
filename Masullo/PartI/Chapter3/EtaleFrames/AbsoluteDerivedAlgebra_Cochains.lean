module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Normalization
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Limit

/-!
# Alternating cochains and the completed base

Paper: Complete I.3.5.1.1, p. 98. Over Ŝ the alternating cochains
preserve the limits along scalar powers. Their projection to the
chosen normalized cochains is natural and a quasi-isomorphism.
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

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "hs" => algebraMap S Sh h
local notation "U" => universal


/-- The projection from alternating cochains to the normalized complex. -/
@[expose] def normalizeArrow (X : Nerve) :
    (affineCochains Sh).obj X ⟶ (EInfinity.normalization Sh).obj X :=
  (RelativeTotal.projection Sh).app ((RelativeAlgebra.modules Sh).obj X) ≫
    (normalizedCoordinates Sh).hom.app X

theorem normalizeArrow_quasiIso (X : Nerve) : QuasiIso (normalizeArrow X) := by
  exact quasiIso_comp _ _ (hφ := RelativeTotal.projection_quasiIso
    ((RelativeAlgebra.modules Sh).obj X)) (hφ' := inferInstanceAs
      (QuasiIso ((normalizedCoordinates Sh).hom.app X)))

theorem normalizeArrow_natural {X Y : Nerve} (f : X ⟶ Y) :
    (affineCochains Sh).map f ≫ normalizeArrow Y =
      normalizeArrow X ≫ (EInfinity.normalization Sh).map f := by
  have h := (RelativeTotal.projection Sh).naturality ((RelativeAlgebra.modules Sh).map f)
  have h' := (normalizedCoordinates Sh).hom.naturality f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

/-- A natural quasi-isomorphism from alternating cochains to totalization. -/
@[expose] def alternatingProjection : AC ⟶ all ⋙ totalization RS :=
  Functor.whiskerRight
    (show affineCochains Sh ⟶ EInfinity.normalization Sh from
      { app := normalizeArrow, naturality := fun _ _ f => normalizeArrow_natural f })
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))

theorem alternatingProjection_quasiIso (X : Nerve) :
    QuasiIso (alternatingProjection.app X) :=
  (quasiIso_extendMap_iff (normalizeArrow X) upN).mpr (normalizeArrow_quasiIso X)


section

local notation "AlgH" => (CommAlgCat Sh : Type 1)
local notation "ModH" => (ModuleCat Sh : Type 1)
local notation "U₀" => (forget₂ AlgH (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) ModH)
local notation "Δ" => SimplexCategory

private theorem preserveModules : PreservesLimits U₀ := by
  have : PreservesLimits (forget AlgH) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : PreservesLimits (U₀ ⋙ forget ModH) := inferInstanceAs (PreservesLimits (forget AlgH))
  exact preservesLimits_of_reflects_of_preserves U₀ (forget ModH)

/-- Alternating cochains extended by zero preserve small limits, in
particular the inverse limit along the powers of a scalar. -/
theorem preserveAC {J : Type} [SmallCategory J] : PreservesLimitsOfShape J AC := by
  have := preserveModules
  have : PreservesLimitsOfShape J (affineCochains Sh) := by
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

end Masullo.Complete.EInfinity.AbsoluteTaylor
