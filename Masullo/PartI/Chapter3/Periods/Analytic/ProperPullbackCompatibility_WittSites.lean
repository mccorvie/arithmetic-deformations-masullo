module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittSites_Imports

/-!
# Naturality of reduction to the integral Witt tower

Paper: Complete, Theorem I.3.5.3.2, p. 104. We use the cone maps for the
reductions, then pass to derived inverse limits via the adjunctions
for the diagonal and the inverse image of sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus Stacks.DerivedFunctor ProEtale Analytification AnalyticSite AnalyticEtale
open ConstantsArrow ConstantsAssembly PullbackClosure PullbackFinal
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 10000] directSheafify

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Transpose

/-- Apply a section of the direct image to each level of a constant tower. -/
@[expose] def constantOver {M N : Type 2} [Category.{1} M] [Category.{1} N]
    (V : N ⥤ M) {X : M} {Y : N} (a : X ⟶ V.obj Y) :
    (Functor.const ℕᵒᵖ).obj X ⟶ (levelwise V).obj ((Functor.const ℕᵒᵖ).obj Y) where
  app _ := a
  naturality _ _ _ := by
    change 𝟙 X ≫ a = a ≫ V.map (𝟙 Y)
    rw [V.map_id, Category.id_comp, Category.comp_id]

private theorem quotientTranspose {M N : Type 2} [Category.{1} M] [Category.{1} N]
    [Abelian M] [Abelian N] (L : M ⥤ N) (V : N ⥤ M) (adj : L ⊣ V)
    {X : M} {Y : N} {W : ℕᵒᵖ ⥤ M} {T : ℕᵒᵖ ⥤ N}
    (a : X ⟶ V.obj Y) (b : W ⟶ (levelwise V).obj T)
    (s : (Functor.const ℕᵒᵖ).obj X ⟶ W) (t : (Functor.const ℕᵒᵖ).obj Y ⟶ T)
    (h : constantOver V a ≫ (levelwise V).map t = s ≫ b) :
    (levelwise L).map s ≫ ((adj.whiskerRight ℕᵒᵖ).homEquiv W T).symm b =
      degreeZeroMapModel L ((adj.homEquiv _ _).symm a) ≫ t := by
  let e : levelwise L ⊣ levelwise V := adj.whiskerRight ℕᵒᵖ
  apply (e.homEquiv _ _).injective
  erw [e.homEquiv_naturality_left, Equiv.apply_symm_apply, e.homEquiv_naturality_right]
  have he : (e.homEquiv _ _) (degreeZeroMapModel L ((adj.homEquiv _ _).symm a)) =
      constantOver V a := by
    apply NatTrans.ext
    funext k
    change (𝟙 X ≫ adj.unit.app X ≫ 𝟙 _) ≫ V.map ((adj.homEquiv X Y).symm a) = a
    rw [Category.id_comp, Category.comp_id]
    exact (adj.homEquiv X Y).apply_symm_apply a
  rw [he]
  exact h.symm

private theorem reductionOnSite {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
    (S : Data C) (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)
    (e : Q.obj (pKoszulTower p (scalarModule b)) ≅
      Q.obj ((inDegreeZero _).obj (periodTower S p F a b)))
    (h : WittReductionFormula S p F a b e) :
    KoszulReductionHom p (scalarModule b) (periodTower S p F a b) (truncateTower S p F a b) e :=
  h

end Transpose

section Analytic

attribute [local instance] ConstantsArrow.enoughTowers ConstantsArrow.enoughModuleTowers

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasFiniteLimits C] [HasFiniteLimits D] (S : Data C) (T : Data D)
    (u : C ⥤ D) [u.IsContinuous (EtaleSite S) (EtaleSite T)]
    (v : (objects S).FullSubcategory ⥤ (objects T).FullSubcategory)
    [v.IsContinuous (ProEtaleSite S) (ProEtaleSite T)] [RepresentablyFlat v]
    (β : ν S ⋙ v ≅ u ⋙ ν T)
    (p : ℕ) [Fact p.Prime] {A : Type 1} [CommRing A]
    (F : Sheaf (ProEtaleSite S) CommRingCat.{1}) (G : Sheaf (ProEtaleSite T) CommRingCat.{1})
    (a : ∀ X, ZMod p →+* F.obj.obj X) (a' : ∀ X, ZMod p →+* G.obj.obj X)
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)
    (b' : (Functor.const (objects T).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p G).obj)
    (α : F.obj ⟶ v.op ⋙ G.obj) (t : (⊤_ D) ⟶ u.obj (⊤_ C))
    [Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite S) v] [Module.Flat ℤ A]

local notation "J" => ProEtaleSite S
local notation "K" => ProEtaleSite T
local notation "V" => Functor.sheafPushforwardContinuous v (ModuleCat A : Type 2) J K
local notation "WE" => periodTower S p F a b
local notation "WD" => periodTower T p G a' b'

/-- Identify the limit of the Witt sections with the sections of the completed module. -/
@[expose] def quotientTarget
    (e : Q.obj (pKoszulTower p (scalarModule b)) ≅ Q.obj ((inDegreeZero _).obj WE)) :
    ι.obj ((RlimModules A).obj ((derivedSections (levelwise (directImage S A ⋙ global S A))).obj WE)) ⟶
      (RΓ J A).obj (koszulCompletion p (scalarModule b)) := by
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact ((sectionsLimit J A (terminal_image S)).app WE).hom ≫
    (RΓ J A).map (ι.map (lim.rightDerivedFunctorPlus.map e.inv))

/-- Paper: Complete I.3.5.3.2, p. 104. The cone calculation on the two pro-étale
sites is compatible with the prescribed map of truncated Witt diagrams. -/
theorem quotientTarget_natural
    (h : Compatible S T v p F G b b' α)
    (g : scalarModule b ⟶ (V).obj (scalarModule b'))
    (e : Q.obj (pKoszulTower p (scalarModule b)) ≅ Q.obj ((inDegreeZero _).obj WE))
    (d : Q.obj (pKoszulTower p (scalarModule b')) ≅ Q.obj ((inDegreeZero _).obj WD))
    (he : WittReductionFormula S p F a b e) (hd : WittReductionFormula T p G a' b' d)
    (hs : constantOver V g ≫ (levelwise V).map (truncateTower T p G a' b') =
      truncateTower S p F a b ≫ changeTower S T v p F G a a' b b' α h) :
    have := inverseImageLex J K A v
    quotientTarget S p F a b e ≫ sectionsMap J K A v (koszulCompletionPush J K A v p g) =
      ι.map ((RlimModules A).map (wittPull S T u v β p F G a a' b b' α t h)) ≫
        quotientTarget T p G a' b' d := by
  intro hv
  let GJ := directImage S A ⋙ global S A
  let GK := directImage T A ⋙ global T A
  let s := (ν T).map t ≫ β.inv.app (⊤_ C)
  let z := changeTower S T v p F G a a' b b' α h
  exact reduction_sections_square J K A v (terminal_image S) (terminal_image T) s p
    GJ rfl GK rfl V rfl g z z HEq.rfl
    (truncateTower S p F a b) (truncateTower T p G a' b') e d
    (quotientTarget S p F a b e) (quotientTarget T p G a' b' d)
    (proSectionsChange S T u v β t A) (towerImage J K v A ((ν S).obj (⊤_ C)))
    (ι.map ((RlimModules A).map (wittPull S T u v β p F G a a' b b' α t h)))
    (reductionOnSite S p F a b e he) (reductionOnSite T p G a' b' d hd)
    (quotientTranspose _ _ (v.sheafAdjunctionContinuous (ModuleCat.{1} A) J K) g z _ _ hs)
    HEq.rfl HEq.rfl (fun _ _ => HEq.rfl) rfl

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
