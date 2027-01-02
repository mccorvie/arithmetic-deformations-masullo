module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Change

/-!
# Composition of the comparisons of derived completions

Paper: Complete, Theorem I.3.5.3.1, p. 102. The comparison of derived completions under an exact
functor is compatible with a transformation from a composite of exact functors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ProperPullback
open ConstantsArrow ConstantsAssembly
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] levelLex levelRex

variable {M₁ M₂ M₃ : Type 2} [Category.{1} M₁] [Category.{1} M₂] [Category.{1} M₃]
    [Abelian M₁] [Abelian M₂] [Abelian M₃]
    [HasLimitsOfShape ℕᵒᵖ M₁] [HasLimitsOfShape ℕᵒᵖ M₂] [HasLimitsOfShape ℕᵒᵖ M₃]
    [EnoughInjectives (ℕᵒᵖ ⥤ M₁)] [EnoughInjectives (ℕᵒᵖ ⥤ M₂)] [EnoughInjectives (ℕᵒᵖ ⥤ M₃)]
    (F : M₁ ⥤ M₂) (G : M₂ ⥤ M₃) (H : M₁ ⥤ M₃) [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (t : F ⋙ G ⟶ H)

local instance composeLimitAdditive {M : Type 2} [Category.{1} M] [Abelian M]
    [HasLimitsOfShape ℕᵒᵖ M] : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem change_eq (p : ℕ) {X : M₁} {Y : M₂} (a : F.obj X ⟶ Y) :
    koszulCompletionChange F p a = ι.map
      ((boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)).app
          (Q.obj (pKoszulTower p X)) ≫
        lim.rightDerivedFunctorPlus.map (plusFactor (levelwise F) (pKoszulTower p X) ≫
          Q.map (mapPKoszulTower F p a))) := by
  rw [koszulCompletionChange_eq]
  rfl

private theorem post_comp (T : ℕᵒᵖ ⥤ M₁) :
    t.app (limit T) ≫ (towerComparisonModel H).app T =
      G.map ((towerComparisonModel F).app T) ≫ (towerComparisonModel G).app ((levelwise F).obj T) ≫
        lim.map ((levelCompose F G H t).app T) := by
  change t.app (limit T) ≫ limit.post T H = G.map (limit.post T F) ≫ limit.post (T ⋙ F) G ≫ _
  apply limit.hom_ext
  intro i
  have n := t.naturality (limit.π T i)
  have e₁ : lim.map ((levelCompose F G H t).app T) ≫ limit.π (T ⋙ H) i =
      limit.π ((T ⋙ F) ⋙ G) i ≫ t.app (T.obj i) :=
    limMap_π ((levelCompose F G H t).app T) i
  have e₂ : limit.post (T ⋙ F) G ≫ limit.π ((T ⋙ F) ⋙ G) i = G.map (limit.π (T ⋙ F) i) :=
    limit.post_π (T ⋙ F) G i
  have e₃ : G.map (limit.post T F) ≫ G.map (limit.π (T ⋙ F) i) = G.map (F.map (limit.π T i)) := by
    rw [← G.map_comp, limit.post_π]
  calc _ = t.app (limit T) ≫ H.map (limit.π T i) :=
        (Category.assoc _ _ _).trans (congrArg (t.app (limit T) ≫ ·) (limit.post_π T H i))
    _ = (G.map (limit.post T F) ≫ G.map (limit.π (T ⋙ F) i)) ≫ t.app (T.obj i) := by
        rw [e₃]
        exact n.symm
    _ = G.map (limit.post T F) ≫ limit.post (T ⋙ F) G ≫
          limit.π ((T ⋙ F) ⋙ G) i ≫ t.app (T.obj i) := by rw [Category.assoc, reassoc_of% e₂]
    _ = G.map (limit.post T F) ≫ limit.post (T ⋙ F) G ≫
          lim.map ((levelCompose F G H t).app T) ≫ limit.π (T ⋙ H) i := by rw [e₁]
    _ = _ := (congrArg (G.map (limit.post T F) ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm

/-- The comparisons of derived completions compose. -/
theorem koszulCompletionChange_comp (p : ℕ) {X : M₁} {Y : M₂} {Z : M₃}
    (a : F.obj X ⟶ Y) (b : G.obj Y ⟶ Z) (c : H.obj X ⟶ Z) (h : t.app X ≫ c = G.map a ≫ b) :
    (exactCompose F G H t).app (koszulCompletion p X) ≫ koszulCompletionChange H p c =
      G.mapDerivedCategory.map (koszulCompletionChange F p a) ≫ koszulCompletionChange G p b := by
  let T := pKoszulTower p X
  let R₃ := (lim : (ℕᵒᵖ ⥤ M₃) ⥤ M₃).rightDerivedFunctorPlus
  let R₂ := (lim : (ℕᵒᵖ ⥤ M₂) ⥤ M₂).rightDerivedFunctorPlus
  let R₁ := (lim : (ℕᵒᵖ ⥤ M₁) ⥤ M₁).rightDerivedFunctorPlus
  let bF := boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)
  let bG := boundedSquareModel lim lim (levelwise G) G (towerComparisonModel G)
  let bH := boundedSquareModel lim lim (levelwise H) H (towerComparisonModel H)
  have paste : G.mapDerivedCategoryPlus.map (bF.app (Q.obj T)) ≫
      bG.app ((levelwise F).mapDerivedCategoryPlus.obj (Q.obj T)) ≫
        R₃.map ((exactComposePlus (levelwise F) (levelwise G) (levelwise H)
          (levelCompose F G H t)).app (Q.obj T)) =
      (exactComposePlus F G H t).app (R₁.obj (Q.obj T)) ≫ bH.app (Q.obj T) :=
    boundedSquareModel_paste lim lim lim (levelwise F) (levelwise G) (levelwise H) F G H _ _ _ t
      (levelCompose F G H t) (post_comp F G H t) (Q.obj T)
  have onQ : (exactComposePlus (levelwise F) (levelwise G) (levelwise H)
          (levelCompose F G H t)).app (Q.obj T) ≫
      plusFactor (levelwise H) T = (levelwise G).mapDerivedCategoryPlus.map
        (plusFactor (levelwise F) T) ≫ plusFactor (levelwise G)
          ((levelwise F).mapCochainComplexPlus.obj T) ≫
          Q.map (composeComplex (levelwise F) (levelwise G) (levelwise H)
      (levelCompose F G H t) T) :=
    exactComposePlus_app_Q (levelwise F) (levelwise G) (levelwise H) (levelCompose F G H t) T
  have tower : composeComplex (levelwise F) (levelwise G) (levelwise H)
      (levelCompose F G H t) T ≫ mapPKoszulTower H p c =
      (levelwise G).mapCochainComplexPlus.map (mapPKoszulTower F p a) ≫ mapPKoszulTower G p b :=
    mapPKoszulTower_comp F G H t p a b c h
  have towerQ : Q.map (composeComplex (levelwise F) (levelwise G) (levelwise H)
      (levelCompose F G H t) T) ≫ Q.map (mapPKoszulTower H p c) =
      Q.map ((levelwise G).mapCochainComplexPlus.map (mapPKoszulTower F p a)) ≫
        Q.map (mapPKoszulTower G p b) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map tower).trans (Q.map_comp _ _))
  have nfac : (levelwise G).mapDerivedCategoryPlus.map (Q.map (mapPKoszulTower F p a)) ≫
      plusFactor (levelwise G) (pKoszulTower p Y) =
      plusFactor (levelwise G) ((levelwise F).mapCochainComplexPlus.obj T) ≫
        Q.map ((levelwise G).mapCochainComplexPlus.map (mapPKoszulTower F p a)) := by
    apply ObjectProperty.hom_ext
    exact (levelwise G).mapDerivedCategoryFactors.hom.naturality (mapPKoszulTower F p a).hom
  have mid : (exactComposePlus (levelwise F) (levelwise G) (levelwise H)
      (levelCompose F G H t)).app (Q.obj T) ≫ plusFactor (levelwise H) T ≫
        Q.map (mapPKoszulTower H p c) =
      (levelwise G).mapDerivedCategoryPlus.map (plusFactor (levelwise F) T ≫
        Q.map (mapPKoszulTower F p a)) ≫ plusFactor (levelwise G) (pKoszulTower p Y) ≫
          Q.map (mapPKoszulTower G p b) := by
    rw [reassoc_of% onQ, towerQ, Functor.map_comp, Category.assoc]
    congr 1
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.map (mapPKoszulTower G p b))
      nfac.symm)).trans (Category.assoc _ _ _)
  have nb (V : DerivedCategory.Plus (ℕᵒᵖ ⥤ M₂)) (f : (levelwise F).mapDerivedCategoryPlus.obj
      (Q.obj T) ⟶ V) : G.mapDerivedCategoryPlus.map (R₂.map f) ≫ bG.app V =
      bG.app _ ≫ R₃.map ((levelwise G).mapDerivedCategoryPlus.map f) := bG.naturality f
  rw [change_eq, change_eq, change_eq]
  change ι.map ((exactComposePlus F G H t).app (R₁.obj (Q.obj T))) ≫
      ι.map (bH.app (Q.obj T) ≫
        R₃.map (plusFactor (levelwise H) T ≫ Q.map (mapPKoszulTower H p c))) =
    ι.map (G.mapDerivedCategoryPlus.map (bF.app (Q.obj T) ≫ R₂.map (plusFactor (levelwise F) T ≫
        Q.map (mapPKoszulTower F p a)))) ≫
      ι.map (bG.app (Q.obj (pKoszulTower p Y)) ≫
        R₃.map (plusFactor (levelwise G) (pKoszulTower p Y) ≫
        Q.map (mapPKoszulTower G p b)))
  rw [← ι.map_comp, ← ι.map_comp]
  congr 1
  rw [← Category.assoc, ← paste, Category.assoc, Category.assoc, ← R₃.map_comp, mid,
    G.mapDerivedCategoryPlus.map_comp, Category.assoc, reassoc_of% nb, ← R₃.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
