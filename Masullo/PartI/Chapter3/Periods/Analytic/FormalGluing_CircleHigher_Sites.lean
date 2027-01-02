module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Compare
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology

/-!
# Pullback of cohomology along two functors related on sections

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Two functors from a site to a third site give the
same pullback on cohomology with constant coefficients as soon as there is a natural map between
the sections of sheaves along them, compatible with restriction on a terminal object. Such a map
exists if the functors are related by morphisms which are only defined locally. This is needed
since the functions on an étale space over an affinoid do not map to every étale scheme.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.ExtComparison
open Masullo.Complete.BettiLattices.ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Constants
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (F : C ⥤ D)
  [F.IsContinuous J K] [PreservesFiniteLimits F] [HasFiniteLimits C]
  {T : C} {U : D} (t : IsTerminal T) (u : IsTerminal U)

/-- The identification of the inverse image of a constant sheaf is characterized by the canonical
section over the image of a terminal object. -/
theorem constantIso_section (A : Ab₁) :
    constantSheafSection J _ A T ≫
      (((F.sheafAdjunctionContinuous Ab₁ J K).homEquiv _ _)
        ((constantIso J K F t u).hom.app A)).hom.app (op T) =
      constantSheafSection K _ A (F.obj T) := by
  let a := constantSheafAdj J Ab₁ t
  let b := F.sheafAdjunctionContinuous Ab₁ J K
  let d := constantSheafAdj K Ab₁ u
  have h := unit_conjugateEquiv d (a.comp b) (constantIso J K F t u).hom A
  have e : conjugateEquiv d (a.comp b) (constantIso J K F t u).hom = (sectionsIso J K F t u).inv :=
    Equiv.apply_symm_apply _ _
  rw [e] at h
  have hl : d.unit.app A ≫ (sectionsIso J K F t u).inv.app ((constantSheaf K Ab₁).obj A) =
      constantSheafSection K _ A (F.obj T) := by
    refine (congrArg (· ≫ _) (constantSheafAdj_unit_app_eq K _ u A)).trans ?_
    exact constantSheafSection_restrict K _ A _
  rw [hl] at h
  refine Eq.trans ?_ h.symm
  rw [Adjunction.homEquiv_unit]
  refine Eq.trans ?_ (congrArg (· ≫ _) (Adjunction.comp_unit_app a b A).symm)
  refine Eq.trans ?_ (congrArg (fun k ↦ (k ≫ _) ≫ _) (constantSheafAdj_unit_app_eq J _ t A).symm)
  exact (Category.assoc _ _ _).symm

end Constants

section Compare
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  (F : C ⥤ D) (R : D ⥤ E) (G : C ⥤ E)
  [F.IsContinuous J K] [R.IsContinuous K L] [R.IsCocontinuous K L] [G.IsContinuous J L]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [HasFiniteLimits C]
  {T : C} {U : D} {V : E} (t : IsTerminal T) (u : IsTerminal U) (v : IsTerminal V)

/-- Natural maps from the sections of abelian sheaves along one functor to those along another. -/
@[expose] def SectionMap :=
  G.sheafPushforwardContinuous Ab₁ J L ⟶
    siteRestrict K L R ⋙ F.sheafPushforwardContinuous Ab₁ J K

/-- On a terminal object the map is restriction. -/
@[expose] def SectionMap.Restricts (θ : SectionMap J K L F R G) (w : IsTerminal (G.obj T)) :
    Prop :=
  ∀ M : Sheaf L Ab₁, (θ.app M).hom.app (op T) = M.obj.map (w.from (R.obj (F.obj T))).op

variable {J K L F R G} (θ : SectionMap J K L F R G)

local notation "P₁" => F.sheafPullback Ab₁ J K
local notation "P₂" => G.sheafPullback Ab₁ J L
local notation "adj₁" => F.sheafAdjunctionContinuous Ab₁ J K
local notation "adj₂" => G.sheafAdjunctionContinuous Ab₁ J L

/-- The map between inverse images. -/
private def transpose : P₁ ⟶ P₂ ⋙ siteRestrict K L R where
  app M := ((adj₁).homEquiv _ _).symm ((adj₂).unit.app M ≫ θ.app ((P₂).obj M))
  naturality M N f := by
    apply ((adj₁).homEquiv _ _).injective
    refine ((adj₁).homEquiv_naturality_left _ _).trans ?_
    refine Eq.trans ?_ ((adj₁).homEquiv_naturality_right _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((adj₂).unit.naturality f)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (θ.naturality ((P₂).map f))

private theorem transpose_constant (w : IsTerminal (G.obj T)) (hθ : θ.Restricts J K L F R G w)
    (A : Ab₁) :
    (transpose θ).app ((constantSheaf J Ab₁).obj A) ≫
        (siteRestrict K L R).map ((constantIso J L G t v).hom.app A) ≫
          (constantRestrict K L R).inv.app A =
      (constantIso J K F t u).hom.app A := by
  apply ((adj₁).homEquiv _ _).injective
  apply ((constantSheafAdj J Ab₁ t).homEquiv _ _).injective
  rw [constantSheafAdj_homEquiv_apply_eq, constantSheafAdj_homEquiv_apply_eq,
    constantIso_section J K F t u A]
  let q := constantIso J L G t v
  have h₁ : ((adj₁).homEquiv _ _) ((transpose θ).app ((constantSheaf J Ab₁).obj A) ≫
        (siteRestrict K L R).map (q.hom.app A) ≫ (constantRestrict K L R).inv.app A) =
      (((adj₂).homEquiv _ _) (q.hom.app A) ≫ θ.app _) ≫
        (F.sheafPushforwardContinuous Ab₁ J K).map ((constantRestrict K L R).inv.app A) := by
    refine ((adj₁).homEquiv_naturality_right _ _).trans ?_
    refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
    rw [Functor.map_comp, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [(adj₂).homEquiv_unit, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (θ.naturality (q.hom.app A)).symm
  rw [h₁]
  have h₂ : constantSheafSection J _ A T ≫
      (((adj₂).homEquiv _ _) (q.hom.app A) ≫ θ.app _).hom.app (op T) =
        constantSheafSection L _ A (R.obj (F.obj T)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (constantIso_section J L G t v A)).trans ?_
    rw [hθ]
    exact constantSheafSection_restrict L _ A _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (congrArg (· ≫ _) (constantRestrict_section K L R A (F.obj T)).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have h₃ := congrArg (fun k ↦ k.hom.app (op (F.obj T))) ((constantRestrict K L R).hom_inv_id_app A)
  exact (congrArg (_ ≫ ·) h₃).trans (Category.comp_id _)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Pullback to the third site followed by
restriction to the second is pullback to the second, if there is a natural map between the sections
along the two functors which is restriction on a terminal object. -/
theorem restrictH_siteMap (w : IsTerminal (G.obj T)) (hθ : θ.Restricts J K L F R G w) (n : ℕ)
    (A : Ab₁) (x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) n) :
    restrictH.{2} K L R n A ((siteMap J L G t v n).app A x) = (siteMap J K F t u n).app A x := by
  let α := transpose θ
  let S := siteRestrict K L R
  let e := constantIso J L G t v
  let c := constantRestrict K L R
  have hA := transpose_constant t u v θ w hθ A
  have hZ : (constantIso J K F t u).inv.app ℤ₁ ≫ α.app ((constantSheaf J Ab₁).obj ℤ₁) =
      c.hom.app ℤ₁ ≫ S.map (e.inv.app ℤ₁) := by
    have h := transpose_constant t u v θ w hθ ℤ₁
    rw [← cancel_mono (S.map (e.hom.app ℤ₁)), Category.assoc, Category.assoc, ← S.map_comp,
      Iso.inv_hom_id_app, ← cancel_mono (c.inv.app ℤ₁), Category.assoc, Category.assoc, h,
      Iso.inv_hom_id_app]
    refine Eq.symm ((congrArg (· ≫ _) (congrArg (_ ≫ ·) (S.map_id _))).trans ?_)
    exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Iso.hom_inv_id_app _ _)
  have hn := Ext.mapExactFunctor_comp_mk₀_natTransApp.{2, 2} x α
  have hc : Ext.mapExactFunctor.{2, 2} (P₂ ⋙ S) x =
      Ext.mapExactFunctor.{2, 2} S (Ext.mapExactFunctor.{2, 2} P₂ x) :=
    Ext.comp_mapExactFunctor.{2, 2, 2} x P₂ S
  change (extMapAlong.{2, 2} S (c.hom.app ℤ₁) _ n ((siteMap J L G t v n).app A x)).comp
    (Ext.mk₀ (c.inv.app A)) (add_zero n) = _
  erw [siteMap_apply, siteMap_apply]
  rw [extMapAlong_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [← hc, ← hA]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]
  refine (congrArg (fun k ↦ (Ext.mk₀.{2} k).comp _ (zero_add n)) hZ.symm).trans ?_
  rw [← Ext.mk₀_comp_mk₀_assoc]
  refine congrArg (fun k ↦ (Ext.mk₀.{2} _).comp k (zero_add n)) ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm.trans ?_
  refine (congrArg (fun k ↦ Ext.comp k _ (add_zero n)) hn.symm).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  exact congrArg (fun k ↦ Ext.comp _ k (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)

end Compare
end Masullo.Complete.BettiLattices.FormalGluing
