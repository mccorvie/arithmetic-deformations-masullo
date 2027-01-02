module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Degrees

/-!
# Changing charts after restriction to a finite family
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory DerivedCategory HomologicalComplex VerticalTotal
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v w
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cx(" F ")" => Functor.mapCochainComplexPlus F

variable {K L : Type v} [Category.{u} K] [Category.{u} L]
  {J : Type w} [Category.{u} J] {R S : Type u} [CommRing R] [CommRing S]
  {X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ} {Y : L ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  {Z : J ⥤ K} {V : J ⥤ L} (w : L ⥤ K) (σ : R →+* S)

local notation "rN" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℕ)

/-- Change along a family of charts mapping to the transported target charts. -/
@[expose] def atFaces (α : Z ⟶ V ⋙ w) (t : w ⋙ X ⟶ Y ⋙ (rN)) :
    cx(pre Z R).obj (plus X) ⟶ cx(restrictDiagram σ J).obj (cx(pre V S).obj (plus Y)) :=
  along α (plus X) ≫ cx(pre V R).map (change w σ t)

/-- On nonnegative degrees the restricted map is the original composite
at the vertex, conjugated by the two degree isomorphisms. -/
theorem atFaces_degree (α : Z ⟶ V ⋙ w) (t : w ⋙ X ⟶ Y ⋙ (rN))
    {n : ℕ} {m : ℤ} (e : (emb).f n = m) (j : J) :
    ((degreewise.obj X).extendXIso emb e).hom.app (Z.obj j) ≫
        ((X.map (α.app j)).f n ≫ (t.app (V.obj j)).f n) =
      ((atFaces w σ α t).hom.f m).app j ≫ (ModuleCat.restrictScalars σ).map
        (((degreewise.obj Y).extendXIso emb e).hom.app (V.obj j)) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (t.app (V.obj j)).f n)
    (((degreewise.obj X).extendXIso emb e).hom.naturality (α.app j)).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (change_degree w σ t e (V.obj j))).trans
    (Category.assoc _ _ _).symm)

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} L] [EssentiallySmall.{u} J]

private theorem faces_paste {D : Type*} [Category* D] {a b c d e f g h : D}
    (i : a ⟶ b) (j : b ⟶ c) (l : c ⟶ d) (r : d ⟶ e)
    (p : a ⟶ f) (t : f ⟶ g) (u : g ⟶ h) (v : h ⟶ e)
    (x : f ⟶ c) (y : g ⟶ d)
    (hi : i ≫ j = p ≫ x) (ht : t ≫ y = x ≫ l) (hu : u ≫ v = y ≫ r) :
    i ≫ (j ≫ l) ≫ r = (p ≫ t ≫ u) ≫ v := by
  rw [Category.assoc j, ← Category.assoc, hi, Category.assoc, ← Category.assoc x, ← ht]
  simp only [Category.assoc, hu]

/-- Restrict the given derived arrow to the two families. -/
theorem atFaces_square (α : Z ⟶ V ⋙ w) (t : w ⋙ X ⟶ Y ⋙ (rN)) :
    pull Z (plus X) ≫ induced (atFaces w σ α t) ≫
        derivedRestrict σ (cx(pre V S).obj (plus Y)) =
      arrow w σ t ≫ (ModuleCat.restrictScalars σ).mapDerivedCategoryPlus.map (pull V (plus Y)) := by
  have e : induced (atFaces w σ α t) =
      induced (along α (plus X)) ≫ induced (cx(pre V R).map (change w σ t)) := by
    exact (congrArg (derivedLimit R J).map (Plus.Q.map_comp (along α (plus X))
      (cx(pre V R).map (change w σ t)))).trans ((derivedLimit R J).map_comp _ _)
  refine (congrArg (fun z ↦ pull Z (plus X) ≫ z ≫
    derivedRestrict σ (cx(pre V S).obj (plus Y))) e).trans ?_
  exact faces_paste _ _ _ _ (pull w (plus X)) (induced (change w σ t))
    (derivedRestrict σ (plus Y)) _ _ _
    ((pull_along α (plus X)).trans (pull_comp w V (plus X)).symm)
    (pull_natural V (change w σ t)) (restrict_pull σ V (plus Y))

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
