module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology

/-!
# Compatibility with composition of continuous functors

Paper: Complete Theorem I.3.5.3.2, p. 104. For a triangle commuting up to
isomorphism, the two pullbacks on cohomology agree. As on the algebraic
site, compatibility of the isomorphisms on constants follows by adjunction
from uniqueness of a map to a terminal object.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive

local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : F ⋙ G ≅ H)
  [F.IsContinuous J K] [G.IsContinuous K L] [H.IsContinuous J L]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits H]
  [HasFiniteLimits C] [HasFiniteLimits D]
  {T : C} {U : D} {V : E} (t : IsTerminal T) (u : IsTerminal U) (v : IsTerminal V)

local notation "P₁" => F.sheafPullback Ab₁ J K
local notation "P₂" => G.sheafPullback Ab₁ K L
local notation "P₃" => H.sheafPullback Ab₁ J L
local notation "e₁" => constantIso J K F t u
local notation "e₂" => constantIso K L G u v
local notation "e₃" => constantIso J L H t v
local notation "w" => Functor.sheafPushforwardContinuousComp' e Ab₁ J K L

private theorem sections_comp :
    Functor.isoWhiskerLeft (G.sheafPushforwardContinuous Ab₁ K L) (sectionsIso J K F t u) ≪≫
        sectionsIso K L G u v =
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight w ((sheafSections J Ab₁).obj (op T)) ≪≫ sectionsIso J L H t v := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  have hT := (t.isTerminalObj F _).isTerminalObj G _
  change M.obj.map (G.map ((t.isTerminalObj F _).from U)).op ≫
    M.obj.map ((u.isTerminalObj G _).from V).op =
    𝟙 _ ≫ M.obj.map (e.inv.app T).op ≫ M.obj.map ((t.isTerminalObj H _).from V).op
  rw [Category.id_comp, ← M.obj.map_comp, ← M.obj.map_comp]
  congr 1
  exact Quiver.Hom.unop_inj (hT.hom_ext _ _)

private def pullIso : P₁ ⋙ P₂ ≅ P₃ :=
  Adjunction.leftAdjointCompIso (F.sheafAdjunctionContinuous Ab₁ J K)
    (G.sheafAdjunctionContinuous Ab₁ K L) (H.sheafAdjunctionContinuous Ab₁ J L) w

private theorem constant_comp :
    Functor.isoWhiskerLeft _ (pullIso J K L e) ≪≫ e₃ =
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ P₂ ≪≫ e₂ := by
  exact Adjunction.leftAdjointCompIso_assoc (constantSheafAdj _ _ t)
    (F.sheafAdjunctionContinuous Ab₁ J K) (G.sheafAdjunctionContinuous Ab₁ K L)
    (constantSheafAdj _ _ u) (H.sheafAdjunctionContinuous Ab₁ J L) (constantSheafAdj _ _ v)
    (sectionsIso J K F t u) w (sectionsIso J L H t v) (sectionsIso K L G u v)
    (sections_comp J K L e t u v)

private theorem constant_comp_inv (A : AddCommGrpCat.{1}) :
    (e₃).inv.app A = (e₂).inv.app A ≫ (P₂).map ((e₁).inv.app A) ≫
      (pullIso J K L e).hom.app _ := by
  have h := congrArg (fun a => a.inv.app A) (constant_comp J K L e t u v)
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.associator_hom_app, Category.comp_id] at h
  rw [← Category.assoc, ← h]
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

include e in
/-- Pullback along a composite, allowing a specified isomorphism of site functors. -/
theorem siteMap_comp (i : ℕ) :
    siteMap J L H t v i = siteMap J K F t u i ≫ siteMap K L G u v i := by
  refine NatTrans.ext (funext fun A => AddCommGrpCat.ext fun x => ?_)
  let I := pullIso J K L e
  let Z₀ : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  have hcomp : Ext.mapExactFunctor.{2, 2} (P₁ ⋙ P₂) x =
      Ext.mapExactFunctor.{2, 2} P₂
        (Ext.mapExactFunctor.{2, 2} P₁ x) :=
    Ext.comp_mapExactFunctor.{2, 2, 2} x P₁ P₂
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp.{2, 2} x I.hom
  have hx : Ext.mapExactFunctor.{2, 2} P₂
        (Ext.mapExactFunctor.{2, 2} P₁ x) =
      (Ext.mk₀.{2} (I.hom.app ((constantSheaf J _).obj Z₀))).comp
        ((Ext.mapExactFunctor.{2, 2} P₃ x).comp
          (Ext.mk₀.{2} (I.inv.app ((constantSheaf J _).obj A))) (add_zero i))
        (zero_add i) := by
    rw [← hcomp, ← Ext.comp_assoc_of_third_deg_zero, ← hnat, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id]
  have hinv := constant_comp_inv J K L e t u v Z₀
  have hhom : (e₃).hom.app A =
      I.inv.app ((constantSheaf J _).obj A) ≫
        (P₂).map ((e₁).hom.app A) ≫
        (e₂).hom.app A := by
    have h := congrArg (fun e => e.hom.app A) (constant_comp J K L e t u v)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp] at h
    exact (Iso.eq_inv_comp (I.app _)).mpr h
  rw [NatTrans.comp_app, AddCommGrpCat.comp_apply]
  erw [siteMap_apply, siteMap_apply, siteMap_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [hx, hinv, hhom]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, Category.assoc]
  rfl

end Masullo.Complete.BettiLattices.ProperBeta
