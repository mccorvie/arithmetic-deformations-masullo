module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeParent

/-!
# Exact restriction to a tuple fibre and computation of the right Kan extension

Paper: Complete I.3.5.3.2, pp. 103–104. Restriction to any one fibre
preserves K-injectives. The limit on that fibre computes the corresponding
vertex of the right Kan extension along the outer projection.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite
open Masullo.Complete.EInfinity CechLimit.Restriction
open AtlasOpens hiding pull
attribute [local instance] HasDerivedCategory.standard

section

variable {I J : Type} [SmallCategory I] [SmallCategory J] (u : I ⥤ J)

variable (A : Type 2) [Category.{1} A] [HasColimitsOfSize.{0,0} A]

private def lanEvaluation (W : J) :
    (u.lan : (I ⥤ A) ⥤ (J ⥤ A)) ⋙
      (CategoryTheory.evaluation J (A)).obj W ≅
      (Functor.whiskeringLeft _ _ (A)).obj (CostructuredArrow.proj u W) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit u G W)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit u G₁ W).hom_ext
      intro T
      have h₁ := fun (G : I ⥤ A) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit u G W) (colimit.isColimit _) T
      have h₂ := congr_app (u.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      simp only [Category.assoc]
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)

private theorem exactLan [HasLimitsOfSize.{0,0} A]
    [∀ z, HasExactColimitsOfShape (CostructuredArrow u z) A] :
    PreservesFiniteLimits (u.lan : (I ⥤ A) ⥤ (J ⥤ A)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro K _ _
  apply preservesLimitsOfShape_of_evaluation _ K
  intro z
  exact preservesLimitsOfShape_of_natIso (lanEvaluation u A z).symm

end

variable {I : Type} [PartialOrder I] (s : I ⥤ Atlas) (i : I) (R : Type) [CommRing R]
local notation "Idx" => (Functor.Elements (labels s))ᵒᵖ
local notation "F" => (Functor.Elements
  (TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))))ᵒᵖ
local notation "N" => (ModuleCat R : Type 2)

private theorem exactAt (z : Idx) :
    HasExactColimitsOfShape (CostructuredArrow (fibre s i) z) N := by
  apply Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer
  · intro x y w g h
    obtain ⟨t⟩ := parent_terminal s i z ((outer s).map x.hom)
    exact ⟨_, t.from y, t.from w, t.hom_ext _ _⟩
  · intro x y g h
    obtain ⟨t⟩ := parent_terminal s i z ((outer s).map x.hom)
    exact ⟨_, t.from y, t.hom_ext _ _⟩

theorem fibre_exact :
    PreservesFiniteLimits ((fibre s i).lan : (F ⥤ ModuleCat.{1} R) ⥤ (Idx ⥤ ModuleCat.{1} R)) := by
  have := exactAt s i R
  exact exactLan (fibre s i) (ModuleCat.{1} R)

theorem fibre_injective (Y : CochainComplex (Idx ⥤ N) ℤ) [Y.IsKInjective] :
    ((along R (fibre s i)).obj Y).IsKInjective := by
  have := fibre_exact s i R
  have a := (fibre s i).lanAdjunction N
  have := a.left_adjoint_additive
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a Y

/-- The specified limit isomorphism, by initiality in the comma category. -/
@[expose] def ranFibre (Y : Idx ⥤ N) :
    ((outer s).ran.obj Y).obj i ≅ limit (fibre s i ⋙ Y) := by
  have := inComma_initial s i
  exact (outer s).ranObjObjIsoLimit Y i ≪≫
    (Functor.Initial.limitIso (inComma s i) (StructuredArrow.proj i (outer s) ⋙ Y)).symm

theorem ranFibre_π (Y : Idx ⥤ N) (x : F) :
    (ranFibre s i R Y).hom ≫ limit.π (fibre s i ⋙ Y) x =
      ((outer s).ranCounit.app Y).app ((fibre s i).obj x) := by
  change (((outer s).ranObjObjIsoLimit Y i).hom ≫
    limit.pre (StructuredArrow.proj i (outer s) ⋙ Y) (inComma s i)) ≫ _ = _
  erw [Category.assoc, limit.pre_π, Functor.ranObjObjIsoLimit_hom_π]
  exact (congrArg (· ≫ _) (((outer s).ran.obj Y).map_id i)).trans (Category.id_comp _)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
