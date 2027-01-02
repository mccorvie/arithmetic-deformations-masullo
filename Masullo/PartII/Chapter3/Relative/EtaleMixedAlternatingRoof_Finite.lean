module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialRoof
public import Masullo.PartII.Chapter3.Relative.EtaleMixedNormalizedChange

/-!
# The alternating row on the chosen crystalline nerve

Complete II.3.5.2.2, p. 189 and GB 5.2.1, p. 28. At factor order
`m + 1` the comparison is the actual equivalence of the joint quotient
with the site ring. All complexes stay in the small module category.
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
attribute [local instance] CrisNerve.finiteType ModuleCat.hasLimitsOfShape

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

section Nerve

variable (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)

local notation "Dn" => truncation (baseEnvelope M.base a.len) n

/-- The finite rings of the polynomial nerve as small modules. -/
@[expose] def nerve : Idx ⥤ ModuleCat.{u} Dn :=
  thickenings (polynomial M a n) ⋙ VerticalForms.rings (CrisNerve.base M a n)

/-- Scalar linearity of the prescribed ring equivalence. -/
@[expose] def level (i : Idx) : (smallModules M a n).obj i ≅ (nerve M a n).obj i := by
  letI := (CrisNerve.scalars M a n i).toAlgebra
  let e : (CrisNerve.rings M a n).obj i ≃ₐ[Dn]
      ((CrisNerve.site M a n).obj i).unop.thickening.B :=
    AlgEquiv.ofCommutes (CrisNerve.levelEquiv M a n i) (CrisNerve.levelEquiv_base M a n i)
  exact e.toLinearEquiv.toModuleIso

/-- The equivalence is natural in both the simplex and the precision. -/
@[expose] def nerveIso : smallModules M a n ≅ nerve M a n :=
  NatIso.ofComponents (level M a n) fun t ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ (CrisNerve.levelEquiv_natural M a n t x).symm)

end Nerve

section

private theorem paste {B : Type*} [Category* B] [HasLimitsOfShape ℕᵒᵖ B]
    {L N : ℕᵒᵖ ⥤ B} {X Y : B} (v : X ⟶ limit L) (i : L ⟶ N)
    (π : X ⟶ Y) (k : ℕᵒᵖ) (j : Y ⟶ L.obj k) (h : v ≫ limit.π L k = π ≫ j) :
    (v ≫ limMap i) ≫ limit.π N k = π ≫ j ≫ i.app k := by
  rw [Category.assoc, limMap_π, ← Category.assoc, h, Category.assoc]

end

section Vertex

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+) (W : Chart (fibreStructure f C))

local notation "M" => Functor.obj (fibreInclusion f C) W
local notation "D" => algebraOver (rowCone f C a n)

/-- Put the finite diagrams over the precise coefficient object used in the row. -/
@[expose] def fibreNerve : Idx ⥤ ModuleCat.{u} (levelRing C a n) :=
  nerve M a n

/-- The small Čech–Alexander complex at a fibre chart. -/
@[expose] def complex : CochainComplex (ModuleCat.{u} (levelRing C a n)) ℕ :=
  PolynomialRoof.alternating (polynomial M a n)

/-- The finite comparison uses the identity on quotient classes, then the site equivalence. -/
@[expose] def finite (i : Idx) :
    (levelModules D).obj ((W, i.1), positive.obj i.2) ≅ (fibreNerve f C a n W).obj i :=
  finiteIso f C a n W i ≪≫ level M a n i

/-- Compare all alternating cochains with the polynomial nerve. -/
@[expose] def vertex : (alternating (completedLevels D)).asFunctor.obj W ≅ complex f C a n W :=
  cechIso f C a n W ≪≫ (cechAlexander _).mapIso (nerveIso M a n)

/-- The comparison is determined by these projections to the finite orders. -/
theorem vertex_proj (q : ℕ) (k : ℕᵒᵖ) :
    (vertex f C a n W).hom.f q ≫ limit.π ((Functor.curry.obj (fibreNerve f C a n W)).obj ⦋q⦌) k =
      limit.π ((Functor.curry.obj (levelModules D)).obj (W, ⦋q⦌)) (positive.obj k) ≫
        (finite f C a n W (⦋q⦌, k)).hom := by
  let j : fibreModules f C a n W ≅ fibreNerve f C a n W := nerveIso M a n
  exact paste _ ((Functor.curry.map j.hom).app ⦋q⦌) _ k _ (cechIso_proj f C a n W q k)

end Vertex

section Changes

variable (f) {C C₁ : Chart g} {a a₁ : SimplexCategory} {n n₁ : ℕ+}
  {W : Chart (fibreStructure f C)} {V : Chart (fibreStructure f C₁)}

local notation "P" => Functor.obj (fibreInclusion f C) W
local notation "Q" => Functor.obj (fibreInclusion f C₁) V

/-- A section-free test for the comparison square on each finite quotient. -/
theorem finite_change (e : P ⟶ Q) (θ : a ⟶ a₁) (h : n₁ ≤ n) (i : Idx)
    (x : (levelModules (algebraOver (rowCone f C a n))).obj ((W, i.1), positive.obj i.2)) :
    (ringChange e θ h).app i ((finite f C a n W i).hom x) =
      (finite f C₁ a₁ n₁ V i).hom
        ((chartChange e θ (𝟙 i.1)).twoOrderMap h (le_refl i.2.unop.succPNat) x) :=
  change_levelEquiv_apply e θ h i x

/-- The same order change on the source chart is the row quotient map. -/
theorem finite_down (C : Chart g) (a : SimplexCategory) (h : n₁ ≤ n)
    (W : Chart (fibreStructure f C)) (i : Idx)
    (x : (levelModules (algebraOver (rowCone f C a n))).obj ((W, i.1), positive.obj i.2)) :
    (ringChange (𝟙 ((fibreInclusion f C).obj W)) (𝟙 a) h).app i ((finite f C a n W i).hom x) =
      (finite f C a n₁ W i).hom ((rowDown f C a h).levels.app ((W, i.1), positive.obj i.2) x) := by
  refine (finite_change f (W := W) (V := W) (𝟙 _) (𝟙 a) h i x).trans ?_
  rw [chartChange_id, SpecialDiagonal.Change.twoOrderMap_refl]
  rfl

end Changes

end Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof
