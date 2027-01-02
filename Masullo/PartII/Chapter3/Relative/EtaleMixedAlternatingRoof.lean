module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Finite
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialRoof_Diagrams
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof

/-!
# Identifying the normalized rows and the polynomial nerve

Complete II.3.5.2.2, pp. 189–190. The comparison of alternating complexes
can be tested at positive order `k + 1` in every cosimplicial degree.
This works also for a change of the indexing category and base ring.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof

open CategoryTheory Limits AlgebraicGeometry AffineCris
open Masullo.Foundations.ChartSite
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal PerfectTower NormalizedChange PolynomialChange
open AmbientForms (polynomial)
open scoped Simplicial

universe u
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] CrisNerve.finiteType ModuleCat.hasLimitsOfShape

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  {C C₁ : Chart g} {a a₁ : SimplexCategory} {n n₁ : ℕ+}

section Projections

variable (f) {W : Chart (fibreStructure f C)} {V : Chart (fibreStructure f C₁)}

local notation "P" => Functor.obj (fibreInclusion f C) W
local notation "Q" => Functor.obj (fibreInclusion f C₁) V

/-- Read the given finite row at GB tower index `k`. -/
@[expose] def readOrder (C : Chart g) (a : SimplexCategory) (n : ℕ+)
    (W : Chart (fibreStructure f C)) (q : ℕ) (k : ℕᵒᵖ) :=
  limit.π ((Functor.curry.obj (levelModules (algebraOver (rowCone f C a n)))).obj (W, ⦋q⦌))
    (positive.obj k)

/-- The chain comparison square at a chart reduces to the change on finite rings. -/
theorem test (e : P ⟶ Q) (θ : a ⟶ a₁) (h : n₁ ≤ n) (q : ℕ)
    (x : ((completedLevels (algebraOver (rowCone f C a n))).obj W).obj ⦋q⦌)
    (y : ((completedLevels (algebraOver (rowCone f C₁ a₁ n₁))).obj V).obj ⦋q⦌)
    (he : ∀ k, (finite f C₁ a₁ n₁ V (⦋q⦌, k)).hom (readOrder f C₁ a₁ n₁ V q k y) =
      (ringChange e θ h).app (⦋q⦌, k)
        ((finite f C a n W (⦋q⦌, k)).hom (readOrder f C a n W q k x))) :
    (vertex f C₁ a₁ n₁ V).hom.f q y =
      (PolynomialRoof.alternatingMap (block e θ h)).f q ((vertex f C a n W).hom.f q x) := by
  refine Concrete.limit_ext ((Functor.curry.obj (fibreNerve f C₁ a₁ n₁ V)).obj ⦋q⦌) _ _ fun k ↦ ?_
  refine (ConcreteCategory.congr_hom (vertex_proj f C₁ a₁ n₁ V q k) y).trans ((he k).trans ?_)
  refine (congrArg ((ringChange e θ h).app (⦋q⦌, k))
    (ConcreteCategory.congr_hom (vertex_proj f C a n W q k) x).symm).trans ?_
  exact (ConcreteCategory.congr_hom (TotalChange.cechMap_apply
    (X := nerve P a n) (Y := nerve Q a₁ n₁)
    (ModuleCat.restrictScalars.{u} (PolynomialChange.baseMap e θ h).σ) (ringChange e θ h) q k)
    ((vertex f C a n W).hom.f q x)).symm

end Projections

section Fibre

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+)
  {W V : Chart (fibreStructure f C)}

local notation "D" => algebraOver (rowCone f C a n)

/-- The comparison of alternating complexes commutes with restriction of charts. -/
theorem vertex_natural (t : W ⟶ V) :
    (alternating (completedLevels D)).asFunctor.map t ≫ (vertex f C a n V).hom =
      (vertex f C a n W).hom ≫ ((PolynomialRoof.cochains g f).diagram C a n).map t := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine test f (W := W) (V := V) ((fibreInclusion f C).map t) (𝟙 a) (le_refl n) q x
    (((completedLevels D).map t).app ⦋q⦌ x) fun k ↦ ?_
  let u := (Functor.curry.obj (levelModules D)).map
    ((t, 𝟙 ⦋q⦌) : (W, ⦋q⦌) ⟶ (V, ⦋q⦌))
  refine (congrArg ((finite f C a n V (⦋q⦌, k)).hom)
    (ConcreteCategory.congr_hom (limMap_π u (positive.obj k)) x)).trans ?_
  exact (finite_change f (W := W) (V := V) ((fibreInclusion f C).map t) (𝟙 a)
    (le_refl n) (⦋q⦌, k) (readOrder f C a n W q k x)).symm

/-- Paper: Complete II.3.5.2.2, p. 189. The alternating complexes of the given
row form the diagram of the small crystalline nerve. -/
@[expose] def diagramIso : (alternating (completedLevels D)).asFunctor ≅
    (PolynomialRoof.cochains g f).diagram C a n :=
  NatIso.ofComponents (vertex f C a n) (vertex_natural f C a n)

/-- The chart component is the comparison on all positive orders. -/
theorem diagramIso_apply (W : Chart (fibreStructure f C)) :
    (diagramIso f C a n).hom.app W = (vertex f C a n W).hom := rfl

end Fibre

section Change

open VerticalTotal DiagramRoof

variable (f)

/-- The nerve diagram written over the coefficient ring of the original row. -/
@[expose] def diagram (C : Chart g) (a : SimplexCategory) (n : ℕ+) :
    Chart (fibreStructure f C) ⥤ CochainComplex (ModuleCat.{u} (levelRing C a n)) ℕ :=
  (PolynomialRoof.cochains g f).diagram C a n

/-- Change the order over the given tower transition. -/
@[expose] def down (C : Chart g) (a : SimplexCategory) (h : n₁ ≤ n) :
    diagram f C a n ⟶ diagram f C a n₁ ⋙
      AmbientForms.restrict (levelMap C a h).hom.toRingHom :=
  (PolynomialRoof.cochains g f).transition C a h

/-- The comparison of complexes of diagrams in natural degrees. -/
@[expose] def compareNat (C : Chart g) (a : SimplexCategory) (n : ℕ+) :
    alternating (completedLevels (algebraOver (rowCone f C a n))) ⟶
      degreewise.obj (diagram f C a n) :=
  degreewise.map (diagramIso f C a n).hom

/-- The component of the comparison is the map of the chosen vertex. -/
theorem compareNat_apply (C : Chart g) (a : SimplexCategory) (n : ℕ+)
    (W : Chart (fibreStructure f C)) (q : ℕ) :
    ((compareNat f C a n).f q).app W = (vertex f C a n W).hom.f q :=
  HomologicalComplex.congr_hom (diagramIso_apply f C a n W) q

/-- In natural degrees the change of order in the alternating row is
the specified substitution on the chosen nerve. -/
theorem compareNat_down (C : Chart g) (a : SimplexCategory) (h : n₁ ≤ n) :
    ((pullDiagram (𝟭 _) (levelRing C a n)).mapHomologicalComplex upN).map (compareNat f C a n) ≫
        DiagramRoof.transpose (X := diagram f C a n) (U := diagram f C a n₁) (𝟭 _) (levelMap C a h).hom.toRingHom (down f C a h) =
      alternatingMap (rowDown f C a h).completed ≫
        ((restrictDiagram (rowDown f C a h).ringHom _).mapHomologicalComplex upN).map
          (compareNat f C a n₁) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let d := rowDown f C a h
  symm
  refine test f (W := W) (V := W) (𝟙 _) (𝟙 a) h q x
    ((d.completed.app W).app ⦋q⦌ x) fun k ↦ ?_
  exact (congrArg ((finite f C a n₁ W (⦋q⦌, k)).hom)
    (ConcreteCategory.congr_hom (d.completed_π W ⦋q⦌ (positive.obj k)) x)).trans
    (finite_down f C a h W (⦋q⦌, k) (readOrder f C a n W q k x)).symm

end Change

end Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof
