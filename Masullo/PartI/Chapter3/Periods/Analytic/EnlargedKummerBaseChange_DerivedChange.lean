module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ResolvedFactor

/-!
# Change of site for the resolved comparison

Paper: Complete I.3.5.3.1, p. 102. To prove the full square it suffices to
identify the sections arrow on ordinary complexes of injectives.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso
open Stacks.DerivedFunctor FixedCech

attribute [local instance] HasDerivedCategory.standard

variable {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
  [Abelian A] [Abelian B] [Abelian C]

local notation "cc" => ComplexShape.up ℤ

variable [IsGrothendieckAbelian.{1} A] [IsGrothendieckAbelian.{1} C] [HasCoproducts.{0} B]
  (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
  (G : C ⥤ CochainComplex B ℤ) [G.PreservesZeroMorphisms]
  (U : C ⥤ A) [U.PreservesZeroMorphisms]
  (Γ : A ⥤ B) (Λ : C ⥤ B) [Γ.Additive] [Λ.Additive]

local notation "tot" => HomologicalComplex₂.totalFunctor B cc cc cc
local notation "cmp" H:max => CategoryTheory.Functor.mapHomologicalComplex H cc
local notation "sg" H:max => singleMapHomologicalComplex H cc 0
local notation "s" D:max => single D cc 0

variable (ε : Γ ⋙ (s B) ⟶ F) (η : Λ ⋙ (s B) ⟶ G) (θ : U ⋙ Γ ⟶ Λ)
  (τ : U ⋙ F ⟶ G)
local notation "nt" t:max => NatTrans.mapHomologicalComplex t cc

open DerivedCategory (Q)
local notation "row" Ξ:max K:max => totalSingleRowZeroUnit (Functor.obj (cmp Ξ) K)

/-- The map on sections is represented on nonnegative injective resolutions by
the change of the complex of sections. This is an equality for each lift. -/
@[expose] def ComputesSections {X : A} {Y : C} (ρ : X ⟶ U.obj Y)
    (v : (totalRightDerived Γ).obj ((DerivedCategory.singleFunctor A 0).obj X) ⟶
      (totalRightDerived Λ).obj ((DerivedCategory.singleFunctor C 0).obj Y)) : Prop :=
  ∀ {I : CochainComplex A ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    {J : CochainComplex C ℤ} [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)]
    (i : (s A).obj X ⟶ I) [QuasiIso i] (j : (s C).obj Y ⟶ J) [QuasiIso j]
    (a : I ⟶ (cmp U).obj J),
    i ≫ a = (s A).map ρ ≫ (sg U).inv.app Y ≫ (cmp U).map j →
    Q.map (rowChange U Γ Λ θ a) ≫ (fromResolution Λ J j).hom =
      (fromResolution Γ I i).hom ≫ v

theorem totalComparison_change
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hG : ∀ Y n, n < 0 → IsZero ((G.obj Y).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (hη : ∀ Y, Injective Y → QuasiIso (η.app Y))
    {X : A} {Y : C}
    {I : CochainComplex A ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    {J : CochainComplex C ℤ} [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)]
    (i : (s A).obj X ⟶ I) [QuasiIso i] (j : (s C).obj Y ⟶ J) [QuasiIso j]
    (hU : ∀ T, Injective T → Injective (U.obj T)) (ρ : X ⟶ U.obj Y)
    (hθ : ∀ Y, ε.app (U.obj Y) ≫ τ.app Y = (s B).map (θ.app Y) ≫ η.app Y)
    (v : (totalRightDerived Γ).obj ((DerivedCategory.singleFunctor A 0).obj X) ⟶
      (totalRightDerived Λ).obj ((DerivedCategory.singleFunctor C 0).obj Y))
    (hv : ComputesSections U Γ Λ θ ρ v) :
    Q.map (F.map ρ ≫ τ.app Y) ≫ totalComparison G hG Λ η hη Y J j =
      totalComparison F hF Γ ε hε X I i ≫ v := by
  have hI (n : ℤ) : Injective (((cmp U).obj J).X n) := hU _ (inferInstanceAs (Injective (J.X n)))
  have hJ : CochainComplex.IsStrictlyGE ((cmp U).obj J) 0 := by
    constructor
    intro n hn
    have hn' : n < 0 := by
      by_contra! h
      apply hn n.toNat
      change _ = _
      simp [ComplexShape.embeddingUpIntGE, Int.toNat_of_nonneg h]
    exact U.map_isZero (J.isZero_of_isStrictlyGE 0 n hn')
  obtain ⟨a, ha⟩ := resolution_lift i ((s A).map ρ ≫ (sg U).inv.app Y ≫ (cmp U).map j)
  rw [totalComparison_factor, totalComparison_factor, ← Category.assoc,
    resolvedEntry_change F G U Γ Λ ε η θ τ hF hG hε hη i j ρ a ha hθ,
    Category.assoc, hv i j a ha, Category.assoc]

theorem derivedComparison_change
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hG : ∀ Y n, n < 0 → IsZero ((G.obj Y).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (hη : ∀ Y, Injective Y → QuasiIso (η.app Y))
    {X : A} {Y : C}
    (hU : ∀ T, Injective T → Injective (U.obj T)) (ρ : X ⟶ U.obj Y)
    (hθ : ∀ Y, ε.app (U.obj Y) ≫ τ.app Y = (s B).map (θ.app Y) ≫ η.app Y)
    (v : (totalRightDerived Γ).obj ((DerivedCategory.singleFunctor A 0).obj X) ⟶
      (totalRightDerived Λ).obj ((DerivedCategory.singleFunctor C 0).obj Y))
    (hv : ComputesSections U Γ Λ θ ρ v) :
    Q.map (F.map ρ ≫ τ.app Y) ≫ derivedComparison G hG Λ η hη Y =
      derivedComparison F hF Γ ε hε X ≫ v := by
  let p := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((CochainComplex.singleFunctor A 0).obj X) 0
  let q := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((CochainComplex.singleFunctor C 0).obj Y) 0
  have := p.choose_spec.choose_spec.1
  have := p.choose_spec.choose_spec.2.1
  have := p.choose_spec.choose_spec.2.2
  have := q.choose_spec.choose_spec.1
  have := q.choose_spec.choose_spec.2.1
  have := q.choose_spec.choose_spec.2.2
  exact totalComparison_change F G U Γ Λ ε η θ τ hF hG hε hη p.choose_spec.choose
    q.choose_spec.choose hU ρ hθ v hv

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
