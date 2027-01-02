module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Tuples

/-!
# Reindexing and change of the integral model

Paper: Complete I.3.5.3.2, pp. 103–104. Prove compatibility of the analytic comparison and
the transfer to formal sections under reindexing and a compatible map of integral models.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "ind" z:max => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft _ _ V) z)
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "y" => Charts.opens B E
local notation "R" => rigid c (QIntegralModel.atlas D)
local notation "S" => rigid c (QIntegralModel.atlas E)
local notation "N" => ν_formal (QIntegralModel.atlas D)
local notation "M" => ν_formal (QIntegralModel.atlas E)

variable (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ s ⟶ t)
  (v : E.Z ⟶ D.Z)

section

private theorem paste {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) (L : C ⥤ C) (G : B ⥤ B) (r : L ⋙ F ⟶ F ⋙ G)
    {a b d : C} {l m n p q : B}
    (i : a ⟶ b) (j : l ⟶ m) (g : F.obj a ⟶ l)
    (s : F.obj b ⟶ n) (t : n ⟶ m)
    (u : L.obj b ⟶ d) (v : G.obj n ⟶ p) (w : G.obj m ⟶ q)
    (z : F.obj d ⟶ p) (e : p ⟶ q)
    (h : F.map i ≫ s ≫ t = g ≫ j)
    (hs : r.app b ≫ G.map s ≫ v = F.map u ≫ z)
    (ht : G.map t ≫ w = v ≫ e) :
    r.app a ≫ G.map g ≫ G.map j ≫ w = F.map (L.map i ≫ u) ≫ z ≫ e := by
  have h₁ : F.map (L.map i) ≫ r.app b = r.app a ≫ G.map (F.map i) := r.naturality i
  rw [← Category.assoc (G.map g), ← G.map_comp, ← h, G.map_comp, G.map_comp,
    Category.assoc (G.map (F.map i)), Category.assoc, ht,
    ← Category.assoc (r.app a), ← h₁, F.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (G.map s), ← Category.assoc (r.app b), hs, Category.assoc]

end

private theorem refine_id {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (r : C ⥤ B) (k : J ⥤ I) (a : I ⥤ Cᵒᵖ) :
    refineImage r k a (k ⋙ a) (𝟙 _) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  simp only [refineImage, NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The image map with the indexing and analytic spaces of the selected family. -/
@[expose] def rowImages (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    ((changeFamily A D B E f k u v h ha hπ).index ⋙ (x ⋙ (N).op)) ⋙
        (proChange (changeFamily A D B E f k u v h ha hπ).site.hom (R).analytic (S).analytic).op ⟶
          y ⋙ (M).op :=
  Ambient.images c E.atlas D.atlas v ha (k ⋙ x) y l

theorem toFormal_change (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    (PointwiseEta.reindex μ k).hom.app (family A D).raw ≫
        (derived μ J).map (Family.rawChange (changeFamily A D B E f k u v h ha hπ)) ≫
        toFormal B E =
      (ind k).map (toFormal A D) ≫ etaChange A D B E k v ha l := by
  have h₁ := Family.analytic_change («R» := R) («S» := S) (A := family A D) (B := family B E)
    (x ⋙ (N).op) (bases A D) (resolve c R)
    (changeFamily A D B E f k u v h ha hπ) (y ⋙ (M).op) (bases B E) (resolve c S)
    (rowImages A D B E f k u v h ha hπ l)
  have h₂ := Ambient.transfer_refine c D.atlas k x (k ⋙ x) (𝟙 _)
  rw [refine_id] at h₂
  have h₃ := Ambient.transfer_change c E.atlas D.atlas v ha (k ⋙ x) y l
  exact paste (ind k) (derived μ I) (derived μ J) (PointwiseEta.reindex μ k).hom
    (analytic A D) (analytic B E) _ _ _ (Ambient.transfer c D.atlas x) _ _ _ _ h₁ h₂ h₃

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
