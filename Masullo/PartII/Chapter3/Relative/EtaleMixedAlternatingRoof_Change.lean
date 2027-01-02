module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof

/-!
# Change of chart in the alternating comparison

Complete II.3.5.2.2, p. 190. We compare the given map at each finite order.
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

section Scalars

variable {K L : Type (u+1)} [Category.{u} K] [Category.{u} L]
  {R S : Type u} [CommRing R] [CommRing S] {σ τ : R →+* S}
  {M : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  {N : K ⥤ CochainComplex (ModuleCat.{u} S) ℕ}

/-- Express a diagram map over an equal scalar map. -/
@[expose] def retype (h : σ = τ) (i : M ⟶ N ⋙ AmbientForms.restrict σ) :
    M ⟶ N ⋙ AmbientForms.restrict τ :=
  i ≫ Functor.whiskerLeft N ((ModuleCat.restrictScalarsCongr h).hom.mapHomologicalComplex upN)

open VerticalTotal

private theorem by_component {w : L ⥤ K}
    {U : L ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
    {D : K ⥤ CosimplicialObject (ModuleCat.{u} R)}
    {E : L ⥤ CosimplicialObject (ModuleCat.{u} S)}
    (i : alternating D ⟶ degreewise.obj M) (j : alternating E ⟶ degreewise.obj U)
    (s : w ⋙ M ⟶ U ⋙ AmbientForms.restrict σ)
    (b : ((pullDiagram w R).mapHomologicalComplex upN).obj (alternating D) ⟶
      ((restrictDiagram σ L).mapHomologicalComplex upN).obj (alternating E))
    (h : ∀ k q x, (s.app k).f q (((i.f q).app (w.obj k)) x) =
      (j.f q).app k (((b.f q).app k) x)) :
    ((pullDiagram w R).mapHomologicalComplex upN).map i ≫ DiagramRoof.transpose w σ s =
      b ≫ ((restrictDiagram σ L).mapHomologicalComplex upN).map j := by
  apply HomologicalComplex.hom_ext
  intro q
  apply NatTrans.ext
  funext k
  exact ModuleCat.hom_ext (LinearMap.ext (h k q))

end Scalars

section Change

variable (f)

/-- The section substitution, viewed over the actual coefficient rings. -/
@[expose] def onBase (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+) :
    (levelRing C a n) →+* (levelRing C₁ a₁ n) :=
  (baseTruncationMap t θ (le_refl n)).toRingHom

/-- The coefficient change is exactly the substitution on the base truncation. -/
theorem changeRing (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+) :
    onBase t θ n = (levelChange t θ n).hom.toRingHom :=
  rfl

/-- Change of chart over the substitution in the polynomial construction. -/
@[expose] def onNerve (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+) :
    transport f t ⋙ diagram f C a n ⟶ diagram f C₁ a₁ n ⋙
      AmbientForms.restrict (onBase t θ n) :=
  (PolynomialRoof.cochains g f).baseChange t θ (le_refl n)

/-- Change the chart over the given morphism of finite rings. -/
@[expose] def transportMap (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+) :
    transport f t ⋙ diagram f C a n ⟶ diagram f C₁ a₁ n ⋙
      AmbientForms.restrict (levelChange t θ n).hom.toRingHom :=
  retype (changeRing t θ n) (onNerve f t θ n)

/-- The chart component is unaffected by the choice of expression for the scalar map. -/
theorem transportMap_apply (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+)
    (W : Chart (fibreStructure f C₁)) (q : ℕ)
    (x : ((diagram f C a n).obj ((transport f t).obj W)).X q) :
    ((transportMap f t θ n).app W).f q x = ((onNerve f t θ n).app W).f q x :=
  rfl

private theorem vertex_change (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+)
    (W : Chart (fibreStructure f C₁)) (q : ℕ)
    (x : ((completedLevels (algebraOver (rowCone f C a n))).obj
      ((transport f t).obj W)).obj ⦋q⦌) :
    ((transportMap f t θ n).app W).f q ((vertex f C a n ((transport f t).obj W)).hom.f q x) =
      (vertex f C₁ a₁ n W).hom.f q (((rowChange f t θ n).completed.app W).app ⦋q⦌ x) := by
  refine (transportMap_apply f t θ n W q _).trans ?_
  let d := rowChange f t θ n
  let V := (transport f t).obj W
  let e := (transportLift f t).app W
  symm
  refine test f (W := V) (V := W) e θ (le_refl n) q x
    ((d.completed.app W).app ⦋q⦌ x) fun k ↦ ?_
  exact (congrArg ((finite f C₁ a₁ n W (⦋q⦌, k)).hom)
    (ConcreteCategory.congr_hom (d.completed_π W ⦋q⦌ (positive.obj k)) x)).trans
    (finite_change f (W := V) (V := W) e θ (le_refl n) (⦋q⦌, k)
      (readOrder f C a n V q k x)).symm

/-- The row change uses the mixed chart arrow over transport, with precisely
the prescribed simplex substitution. -/
theorem compareNat_change (t : C ⟶ C₁) (θ : a ⟶ a₁) (n : ℕ+) :
    ((pullDiagram (transport f t) (levelRing C a n)).mapHomologicalComplex upN).map
        (compareNat f C a n) ≫
        DiagramRoof.transpose (X := diagram f C a n) (U := diagram f C₁ a₁ n) (transport f t) (levelChange t θ n).hom.toRingHom (transportMap f t θ n) =
      alternatingMap (rowChange f t θ n).completed ≫
        ((restrictDiagram (rowChange f t θ n).ringHom _).mapHomologicalComplex upN).map
          (compareNat f C₁ a₁ n) :=
  by_component (w := transport f t) (σ := (levelChange t θ n).hom.toRingHom)
    (compareNat f C a n) (compareNat f C₁ a₁ n) (transportMap f t θ n)
    (alternatingMap (rowChange f t θ n).completed) (vertex_change f t θ n)

end Change

end Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof
