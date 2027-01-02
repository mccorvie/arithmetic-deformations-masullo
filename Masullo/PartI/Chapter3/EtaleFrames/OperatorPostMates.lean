module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPostMates_Squares

/-!
# Mates over the identity of the ambient space

Paper: Complete, Theorem I.3.5.3.1, pp. 102–103. The identity comparison
turns the mates for inclusions of opens in one space into ordinary arrows.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory Opposite TauCeti TauCeti.AdicSpace
open AnalyticSite ProEtale

local notation "LN" => AdicSpace.IsLocallyNoetherianAnalytic
local notation "P" => proChange
local notation "L" => analyticProPost
local notation "D" => analyticProPostAdj

variable {R X Y Z : AdicSpace.{0}}

section Plain

variable (j : X ⟶ R) (b : Y ⟶ R)
  [PreAdicSpace.IsOpenImmersion j.hom] [PreAdicSpace.IsOpenImmersion b.hom]
  (a : R ⟶ R) (l : Y ⟶ X)

/-- The identity comparison with target written as the original object. -/
def proIdentityAt (hR : LN R) (ha : a = 𝟙 R) (A : AnalyticProEtale R hR) :
    (P a hR hR).obj A ≅ A :=
  (proChangeIdOf a hR ha).app A

theorem proIdentityAt_def (hR : LN R) (ha : a = 𝟙 R) (A : AnalyticProEtale R hR) :
    proIdentityAt a hR ha A = (proChangeIdOf a hR ha).app A := by rfl

theorem proIdentityAt_natural (hR : LN R) (ha : a = 𝟙 R)
    {A B : AnalyticProEtale R hR} (x : A ⟶ B) :
    (P a hR hR).map x ≫ (proIdentityAt a hR ha B).hom = (proIdentityAt a hR ha A).hom ≫ x :=
  (proChangeIdOf a hR ha).hom.naturality x

/-- For an identity on the ambient space, project out of the identity pullback. -/
def proPostMatePlain (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a) (q : V ⟶ (P l hX hY).obj U) :
    (L b hR hY).obj V ⟶ (L j hR hX).obj U :=
  proPostMate j b a l hR hR w q ≫ (proIdentityAt a hR ha _).hom

theorem proPostMatePlain_def (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a)
    (q : V ⟶ (P l hX hY).obj U) :
    proPostMatePlain j b a l hR ha w q =
      proPostMate j b a l hR hR w q ≫ (proIdentityAt a hR ha _).hom := by rfl

section

omit [PreAdicSpace.IsOpenImmersion b.hom] in
private theorem comparisonLeft (hR : LN R)
    (ha : a = 𝟙 R) (e : b ≫ a = b)
    (hY : LN Y) (A : AnalyticProEtale R hR) :
    (proComposition a b b hR hR hY e).hom.app A =
      (P b hR hY).map (proIdentityAt a hR ha A).hom := by
  rw [proComposition_left b a hR hY ha e]
  exact Category.comp_id _

omit [PreAdicSpace.IsOpenImmersion j.hom] in
private theorem comparisonRight (hR : LN R)
    (c : X ⟶ X) (hc : c = 𝟙 X) (e : c ≫ j = j)
    (hX : LN X) (A : AnalyticProEtale R hR) :
    (proComposition j c j hR hX hX e).hom.app A =
      (proIdentityAt c hX hc ((P j hR hX).obj A)).hom := by
  rw [proComposition_right j c hR hX hc e]
  exact Category.comp_id _

end

/-- The unit square for a plain arrow involves only the comparison on the open side. -/
theorem proPostMatePlain_unit (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a)
    (q : V ⟶ (P l hX hY).obj U) (e : l ≫ j = b) :
    (D b hR hY).unit.app V ≫ (P b hR hY).map (proPostMatePlain j b a l hR ha w q) =
      proOverComp j l b e ((D j hR hX).unit.app U) q := by
  have hb : b ≫ a = b := by rw [ha, Category.comp_id]
  have H := (proPostMate_iff j b a l hR hR w q _ b hb).mp rfl
  rw [proOverComp_def, comparisonLeft b a hR ha hb] at H
  rw [proPostMatePlain_def, Functor.map_comp]
  exact H

/-- With both horizontal maps identities, the plain mate is postcomposition
of the original arrow projected out of the identity pullback. -/
theorem proPostMatePlain_map (hR : LN R) {hX : LN X} {U U₁ : AnalyticProEtale X hX}
    (c : X ⟶ X) (ha : a = 𝟙 R) (hc : c = 𝟙 X)
    (w : c ≫ j = j ≫ a) (q : U₁ ⟶ (P c hX hX).obj U) :
    proPostMatePlain j j a c hR ha w q =
      (L j hR hX).map (q ≫ (proIdentityAt c hX hc U).hom) := by
  have e : c ≫ j = j := by rw [hc, Category.id_comp]
  apply ((D j hR hX).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, proPostMatePlain_unit j j a c hR ha w q e,
    proOverComp_def, comparisonRight j hR c hc e, Adjunction.unit_naturality, Category.assoc]
  exact congrArg (q ≫ ·) (proIdentityAt_natural c hX hc ((D j hR hX).unit.app U))

/-- The identity over the identity has identity plain mate. -/
theorem proPostMatePlain_id (hR : LN R) {hX : LN X}
    (c : X ⟶ X) (ha : a = 𝟙 R) (hc : c = 𝟙 X)
    (w : c ≫ j = j ≫ a) (U : AnalyticProEtale X hX) :
    proPostMatePlain j j a c hR ha w (proIdentityAt c hX hc U).inv = 𝟙 _ := by
  rw [proPostMatePlain_map j a hR c ha hc, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- In the pullback convention the identity mate is the inverse identity comparison. -/
theorem proPostMate_id (hR : LN R) {hX : LN X}
    (c : X ⟶ X) (ha : a = 𝟙 R) (hc : c = 𝟙 X)
    (w : c ≫ j = j ≫ a) (U : AnalyticProEtale X hX) :
    proPostMate j j a c hR hR w (proIdentityAt c hX hc U).inv =
      (proIdentityAt a hR ha ((L j hR hX).obj U)).inv := by
  rw [← cancel_mono (proIdentityAt a hR ha ((L j hR hX).obj U)).hom,
    Iso.inv_hom_id, ← proPostMatePlain_def, proPostMatePlain_id j a hR c ha hc]

/-- Naturality after removing the identity change of ambient space. -/
theorem proPostMatePlain_natural (hR : LN R) {hX : LN X} {hY : LN Y}
    {U U₁ : AnalyticProEtale X hX} {V V₁ : AnalyticProEtale Y hY}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a)
    (q : V ⟶ (P l hX hY).obj U) (r : V₁ ⟶ (P l hX hY).obj U₁)
    (x : U ⟶ U₁) (y : V ⟶ V₁) (e : y ≫ r = q ≫ (P l hX hY).map x) :
    (L b hR hY).map y ≫ proPostMatePlain j b a l hR ha w r =
      proPostMatePlain j b a l hR ha w q ≫ (L j hR hX).map x := by
  rw [proPostMatePlain_def, proPostMatePlain_def, ← Category.assoc,
    proPostMate_natural j b a l hR hR w q r x y e, Category.assoc, Category.assoc,
    proIdentityAt_natural a hR ha]

section

private theorem plainComp (g t : R ⟶ R) (hR : LN R)
    {A B C : AnalyticProEtale R hR} (ha : a = 𝟙 R) (hg : g = 𝟙 R)
    (ht : g ≫ a = t) (x : B ⟶ (P a hR hR).obj A) (y : C ⟶ (P g hR hR).obj B) :
    (y ≫ (proIdentityAt g hR hg B).hom) ≫ x ≫ (proIdentityAt a hR ha A).hom =
      proOverComp a g t ht x y ≫
        (proIdentityAt t hR (by rw [← ht, ha, hg, Category.comp_id]) A).hom := by
  obtain rfl : t = g := ht.symm.trans (by rw [ha, Category.comp_id])
  rw [proOverComp_def, comparisonLeft t a hR ha ht, Category.assoc, Category.assoc y,
    ← Functor.map_comp, proIdentityAt_natural t hR hg]

end

/-- For a chain of opens in one space, the mates compose as ordinary arrows. -/
theorem proPostMatePlain_comp (i : Z ⟶ R) [PreAdicSpace.IsOpenImmersion i.hom]
    (g t : R ⟶ R) (m : Z ⟶ Y) (u : Z ⟶ X) (hR : LN R)
    {hX : LN X} {hY : LN Y} {hZ : LN Z}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} {W : AnalyticProEtale Z hZ}
    (ha : a = 𝟙 R) (hg : g = 𝟙 R) (ht : g ≫ a = t) (hu : m ≫ l = u)
    (w : l ≫ j = b ≫ a) (v : m ≫ b = i ≫ g) (s : u ≫ j = i ≫ t)
    (q : V ⟶ (P l hX hY).obj U) (r : W ⟶ (P m hY hZ).obj V) :
    proPostMatePlain b i g m hR hg v r ≫ proPostMatePlain j b a l hR ha w q =
      proPostMatePlain j i t u hR (by rw [← ht, ha, hg, Category.comp_id]) s
        (proOverComp l m u hu q r) := by
  have e := proPostMate_comp j b a l i g m t u hR hR hR w v ht hu s q r
  exact (plainComp a g t hR ha hg ht (proPostMate j b a l hR hR w q)
    (proPostMate b i g m hR hR v r)).trans
      (congrArg (· ≫ (proIdentityAt t hR (by rw [← ht, ha, hg, Category.comp_id])
        ((L j hR hX).obj U)).hom) e)

/-- Levelwise ordinary arrows on simplicial objects in a fixed ambient space. -/
def proPostMatePlainSimplicial (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale X hX}
    {V : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale Y hY}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a) (q : V ⟶ U ⋙ P l hX hY) :
    V ⋙ L b hR hY ⟶ U ⋙ L j hR hX where
  app n := proPostMatePlain j b a l hR ha w (q.app n)
  naturality m n d :=
    proPostMatePlain_natural j b a l hR ha w (q.app m) (q.app n) (U.map d) (V.map d)
      (q.naturality d)

theorem proPostMatePlainSimplicial_apply (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale X hX}
    {V : SimplexCategoryᵒᵖ ⥤ AnalyticProEtale Y hY}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a) (q : V ⟶ U ⋙ P l hX hY) (n : SimplexCategoryᵒᵖ) :
    (proPostMatePlainSimplicial j b a l hR ha w q).app n =
      proPostMatePlain j b a l hR ha w (q.app n) := by rfl

/-- Ordinary arrows in the opposite-category convention of the Čech nerves. -/
def proPostMatePlainNerve (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : SimplexCategory ⥤ (AnalyticProEtale X hX)ᵒᵖ}
    {V : SimplexCategory ⥤ (AnalyticProEtale Y hY)ᵒᵖ}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a) (q : U ⋙ (P l hX hY).op ⟶ V) :
    U ⋙ (L j hR hX).op ⟶ V ⋙ (L b hR hY).op where
  app n := (proPostMatePlain j b a l hR ha w (q.app n).unop).op
  naturality m n d := by
    apply Quiver.Hom.unop_inj
    exact (proPostMatePlain_natural j b a l hR ha w (q.app n).unop (q.app m).unop
      (U.map d).unop (V.map d).unop (congrArg Quiver.Hom.unop (q.naturality d).symm)).symm

theorem proPostMatePlainNerve_apply (hR : LN R) {hX : LN X} {hY : LN Y}
    {U : SimplexCategory ⥤ (AnalyticProEtale X hX)ᵒᵖ}
    {V : SimplexCategory ⥤ (AnalyticProEtale Y hY)ᵒᵖ}
    (ha : a = 𝟙 R) (w : l ≫ j = b ≫ a) (q : U ⋙ (P l hX hY).op ⟶ V) (n : SimplexCategory) :
    ((proPostMatePlainNerve j b a l hR ha w q).app n).unop =
      proPostMatePlain j b a l hR ha w (q.app n).unop := by rfl

end Plain

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
