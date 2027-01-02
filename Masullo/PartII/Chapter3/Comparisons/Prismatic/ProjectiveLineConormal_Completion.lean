module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Base
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalarsEquivalence.DerivedAdjunction

/-!
# Extension of scalars of the completed cohomology and `K_p`

Complete, §II.3.7.1, p. 200, and Proposition II.3.8.3.2, p. 210. Let `Â` be the completed base, let `B`
be its completion at `p` and let `C = B / J`. For a smooth scheme `X` the completion map
`C_A(X) → K_p(X)` has a `B`-linear transpose `B ⊗ᴸ C_A(X) → K_p(X)` (`baseMap`). It is the completion at
`p`, and it is an isomorphism if its source is complete (`baseMap_isIso`). For the projective line over a
crystalline base the source is complete by the triangle of the unit, and we obtain

`C ⊗ᴸ_Â C_A(ℙ¹) ≅ C ⊗ᴸ_B K_p(ℙ¹)`

(`lineReduction`). No splitting of `C_A(ℙ¹)` is chosen.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open DerivedCompletionReflection Masullo.ADIV.CompletedEtaleComparison
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.StringCobar Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.ProjectiveLineTate (cofiber_generator exists_iso_shift)
open CochainComplex.DerivedExtensionScalars
open TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Transpose

/-- The transpose of a map under an adjunction, and its composition with the unit. -/
private theorem unit_transpose {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (a : L ⊣ R) {X : C} {Y : D} (g : X ⟶ R.obj Y) :
    a.unit.app X ≫ R.map ((a.homEquiv X Y).symm g) = g :=
  (a.homEquiv_unit X Y _).symm.trans ((a.homEquiv X Y).apply_symm_apply g)

end Transpose

section Complete

variable {A : Type u} [CommRing A] (G : GlobalPrism A) (p : Nat.Primes)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). If a complex is an extension of `A[-2]` by
`A`, its extension of scalars to the completed base at `p` is complete at `p`. -/
theorem extension_complete (N : Normalization G) {K W : DerivedCategory (ModuleCat.{u} A)}
    {a : (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A) ⟶ K} {j : K ⟶ W}
    {δ : W ⟶ ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a j δ ∈ distTriang (DerivedCategory (ModuleCat.{u} A)))
    (e : (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A) ≅ W⟦(2 : ℤ)⟧) :
    IsDerivedCompleteAt ((restrictBase G p).obj ((totalDerivedExtensionScalars.{u, u, u + 1}
      (toCompletedBase G p)).functor.obj ((raise A).obj K))) (p.val : A) := by
  let D := totalDerivedExtensionScalars.{u, u, u + 1} (toCompletedBase G p)
  let := D.commShift
  have := D.isTriangulated
  let F := (ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategory ⋙ D.functor ⋙
    (ModuleCat.restrictScalars.{u + 1} (toCompletedBase G p)).mapDerivedCategory
  have h₁ : IsDerivedCompleteAt (F.obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A)))
    (p.val : A) := base_unit_complete G p N
  let i : ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A))⟦(-2 : ℤ)⟧ ≅ W :=
    (shiftFunctor _ (-2 : ℤ)).mapIso e ≪≫ shiftShiftNeg W (2 : ℤ)
  have h₃ : IsDerivedCompleteAt (F.obj W) (p.val : A) :=
    complete_iso ((F.commShiftIso (-2 : ℤ)).symm.app _ ≪≫ F.mapIso i) (complete_shift h₁ (-2))
  exact complete_middle (F.map_distinguished _ hT) h₁ h₃

end Complete

section Scheme

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "Â" => AdicCompletion G.I A
local notation "φ" => toCompletedBase (JointCompletion.prism J) p
local notation "M" => DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)

/-- Paper: Complete, §II.3.7.1, p. 200. The map from `C_A(X)` to the `B`-linear realization of its
completion `K_p(X)`, in the next universe. -/
@[expose] def completionToKpB : (raise Â).obj M ⟶ (restrictBase J.prism p).obj (KpB f N k p J) :=
  (raise Â).map ((completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).app _) ≫
    (KpUnderlying f N k p J).hom

/-- Paper: Complete, §II.3.7.1, p. 200. The map from `C_A(X)` to the `B`-linear realization of
`K_p(X)` is the completion at `p`. -/
theorem completionToKpB_spec : ScalarEquiv (p.val : Â) (completionToKpB f N k p J) ∧
    IsDerivedCompleteAt ((restrictBase J.prism p).obj (KpB f N k p J)) (p.val : Â) := by
  have h := (completionUnit_scalarEquiv (p.val : Â) M).map
      (ModuleCat.uliftFunctor.{u + 1, u} Â).mapDerivedCategory (raise_smul (p.val : Â))
  have h' := (raised_completion_reflection (I := Ideal.span {(p.val : Â)})
    (hI := Submodule.fg_span_singleton _) rfl _ (Iso.refl _) (Category.comp_id
      ((completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).app M))).1
  exact ⟨h.comp_iso (KpUnderlying f N k p J), complete_iso (KpUnderlying f N k p J) h'⟩

/-- Paper: Complete, §II.3.7.1, p. 200. The `B`-linear map `B ⊗ᴸ C_A(X) → K_p(X)` given by the completion
map. -/
def baseMap : (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj ((raise Â).obj M) ⟶
    KpB f N k p J :=
  ((totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.homEquiv _ _).symm
    (completionToKpB f N k p J)

/-- The map `baseMap` restricts to the completion map on `C_A(X)`. -/
theorem baseMap_unit :
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise Â).obj M) ≫
      (restrictBase J.prism p).map (baseMap f N k p J) = completionToKpB f N k p J :=
  unit_transpose (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction _

/-- Paper: Complete, §II.3.7.1, p. 200. If the extension of scalars `B ⊗ᴸ C_A(X)` is complete at `p`, it is
`K_p(X)`. -/
theorem baseMap_isIso (h : IsDerivedCompleteAt ((restrictBase J.prism p).obj
    ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj ((raise Â).obj M))) (p.val : Â)) :
    IsIso (baseMap f N k p J) := by
  have hr : (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.ReflectsIsomorphisms :=
    CompleteRestrictScalarsEquivalence.reflectsIsomorphisms_mapDerivedCategory _
  have hi : IsIso ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map (baseMap f N k p J)) :=
    isIso_of_completions (base_unit_scalarEquiv J.prism p J.normalization M)
      (completionToKpB_spec f N k p J).1 h (completionToKpB_spec f N k p J).2 _ (baseMap_unit f N k p J)
  exact isIso_of_reflects_iso (baseMap f N k p J)
    (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory

variable [Fact p.val.Prime]

local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The quotient map `B → C = B/J`. -/
@[expose] def residueQuotient : CompletedBase J.prism p →+* C :=
  Ideal.Quotient.mk (Prism.ideal (PrismCat.prism Q))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The ring map `Â → B → C = B/J`. -/
@[expose] def residueMap : Â →+* C := (residueQuotient N p J).comp φ

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The map `C ⊗ᴸ_Â C_A(X) → C ⊗ᴸ_B K_p(X)` given by the
completion map. -/
def reductionHom : (totalDerivedExtensionScalars.{u, u, u + 1} (residueMap N p J)).functor.obj
      ((raise Â).obj M) ⟶
    (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.obj (KpB f N k p J) :=
  (TotalDerivedExtensionScalars.compIso (totalDerivedExtensionScalars.{u, u, u + 1} φ)
    (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J))
      (totalDerivedExtensionScalars.{u, u, u + 1} (residueMap N p J))).inv.app _ ≫
    (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.map (baseMap f N k p J)

/-- The map `reductionHom` is the only `C`-linear map which on `C_A(X)` is the completion map
`C_A(X) → K_p(X)` followed by the reduction `K_p(X) → C ⊗ᴸ_B K_p(X)`. -/
theorem reductionHom_unique
    (g : (totalDerivedExtensionScalars.{u, u, u + 1} (residueMap N p J)).functor.obj ((raise Â).obj M) ⟶
      (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.obj
        (KpB f N k p J)) :
    (totalDerivedExtensionScalars.{u, u, u + 1} (residueMap N p J)).adjunction.unit.app _ ≫
        (ModuleCat.restrictScalars.{u + 1} (residueMap N p J)).mapDerivedCategory.map g =
      completionToKpB f N k p J ≫ (restrictBase J.prism p).map
        ((totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).adjunction.unit.app
          (KpB f N k p J)) ≫
        (derivedRestrictScalarsCompIso.{u, u + 1} φ (residueQuotient N p J)).hom.app _ ↔
      g = reductionHom f N k p J := by
  let D₁ := totalDerivedExtensionScalars.{u, u, u + 1} φ
  let D₂ := totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)
  let D₂₁ := totalDerivedExtensionScalars.{u, u, u + 1} (residueMap N p J)
  have h := TotalDerivedExtensionScalars.compIso_homEquiv_symm D₁ D₂ D₂₁ (completionToKpB f N k p J)
    (D₂.adjunction.unit.app (KpB f N k p J))
  have h₁ : (D₂.adjunction.homEquiv (KpB f N k p J) (D₂.functor.obj (KpB f N k p J))).symm
      (D₂.adjunction.unit.app (KpB f N k p J)) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).mpr (D₂.adjunction.homEquiv_id _).symm
  have h₂ : (D₂₁.adjunction.homEquiv _ _).symm (completionToKpB f N k p J ≫
      (restrictBase J.prism p).map (D₂.adjunction.unit.app (KpB f N k p J)) ≫
        (derivedRestrictScalarsCompIso.{u, u + 1} φ (residueQuotient N p J)).hom.app _) =
      reductionHom f N k p J :=
    h.trans (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)))
  rw [← h₂, Equiv.eq_symm_apply, D₂₁.adjunction.homEquiv_unit]
  exact Iff.rfl

end Scheme

section Line

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "φ" => toCompletedBase (JointCompletion.prism J) p
local notation "M" => DerivedCategory.Plus.ι.obj
  (completedSiteCohomology (projectiveLineMap (A ⧸ AllOrders.Prism.I G)) N k)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. For the projective line, the extension of scalars
of `C_A(ℙ¹)` to the completed base at `p` is complete at `p`. -/
theorem line_complete (hc : G.IsICrystalline) : IsDerivedCompleteAt ((restrictBase J.prism p).obj
    ((totalDerivedExtensionScalars.{u, u, u + 1} φ).functor.obj ((raise Â).obj M))) (p.val : Â) := by
  have hT := ProjectiveLineTate.unitCofiber_distinguished N k
  obtain ⟨h₀, s, -, ⟨x, hx⟩, h⟩ := cofiber_generator N k hc hT
  obtain ⟨e, -⟩ := exists_iso_shift h₀ x (h x hx)
  exact extension_complete J.prism p J.normalization hT e

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. For the projective line, `B ⊗ᴸ C_A(ℙ¹)` is
`K_p(ℙ¹)`. -/
theorem line_baseMap_isIso (hc : G.IsICrystalline) :
    haveI := projectiveLine_smooth (A ⧸ G.I)
    IsIso (baseMap (projectiveLineMap (A ⧸ G.I)) N k p J) :=
  haveI := projectiveLine_smooth (A ⧸ G.I)
  baseMap_isIso _ N k p J (line_complete N k p J hc)

variable [Fact p.val.Prime]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The identification
`C ⊗ᴸ_Â C_A(ℙ¹) ≅ C ⊗ᴸ_B K_p(ℙ¹)`. -/
theorem line_reductionHom_isIso (hc : G.IsICrystalline) :
    haveI := projectiveLine_smooth (A ⧸ G.I)
    IsIso (reductionHom (projectiveLineMap (A ⧸ G.I)) N k p J) := by
  have := projectiveLine_smooth (A ⧸ G.I)
  have := line_baseMap_isIso N k p J hc
  unfold reductionHom
  infer_instance

end Line

end Masullo.ADIV.LineConormal
