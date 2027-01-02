module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Roos

/-!
# Coherent families of prismatic nerves

Paper: Complete Theorem II.3.8.2.1, p. 208. Keep track of the comparison of coefficients at the level of cosimplicial algebras.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos ChaoticNerve
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.SectionModels Masullo.Roos SiteSquare

universe u

open TauCeti HomologicalComplex HodgeTateChart Prismatic CechCochains
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}

local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)

/-- A choice of a presentation of every member of a diagram of formal targets, with
restriction over all arrows. We only require functoriality on the underlying algebras. -/
structure FrameFamily (V : J ⥤ (PadicFormalTarget P)ᵒᵖ)
    (D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)) where
  Y : J → PadicFormalTarget P
  u : ∀ {i j : J}, (i ⟶ j) → (Y j ⟶ Y i)
  cmp : ∀ i, Y i ≅ (V.obj i).unop
  natural : ∀ {i j : J} (a : i ⟶ j), u a ≫ (cmp i).hom =
    (cmp j).hom ≫ (V.map a).unop
  K : ∀ i, SimplexCategory ⥤ (Site P (Y i))ᵒᵖ
  nerve : ∀ i, IsNerve (K i)
  change : ∀ {i j : J} (a : i ⟶ j), K i ⟶ K j ⋙ (siteMap (u a)).op
  coeff : ∀ i, K i ⋙ deltaRings P (Y i) ≅ D.obj i
  square : ∀ {i j : J} (a : i ⟶ j) (t : SimplexCategory),
    (deltaRings P (Y i)).map ((change a).app t) ≫ (coeff j).hom.app t =
      (coeff i).hom.app t ≫ (D.map a).app t
  cochains : ∀ i, (mc (low P.obj.carrier)).obj (cochainsUp (Y i) (K i)) ≅ cech (D.obj i)
  equivariant : ∀ {i j : J} (a : i ⟶ j),
    nerveRestriction (u a) (change a) ≫ (cochains j).hom =
      (cochains i).hom ≫ HodgeTateChart.cechLin (D.map a)

namespace FrameFamily
variable (F : FrameFamily V D)
  {i j k : J}

local notation "e₀" i:arg => CategoryTheory.Functor.obj (FrameFamily.K F i) ⦋0⦌
local notation "r₀" a:arg => NatTrans.app (FrameFamily.change F a) ⦋0⦌
local notation "δ" i:arg => deltaRings P (FrameFamily.Y F i)

theorem target_id (i : J) : F.u (𝟙 i) = 𝟙 _ := by
  apply (cancel_mono (F.cmp i).hom).mp
  rw [F.natural, V.map_id, unop_id, Category.comp_id, Category.id_comp]

theorem target_comp (a : i ⟶ j) (b : j ⟶ k) :
    F.u (a ≫ b) = F.u b ≫ F.u a := by
  apply (cancel_mono (F.cmp i).hom).mp
  rw [F.natural, V.map_comp, unop_comp, Category.assoc, F.natural,
    ← Category.assoc (F.u b), F.natural, Category.assoc]

theorem ring_id (i : J) :
    (δ i).map (r₀ (𝟙 i)) = 𝟙 ((δ i).obj (e₀ i)) := by
  apply (cancel_mono (((F.coeff i).app ⦋0⦌).hom)).mp
  refine (F.square (𝟙 i) ⦋0⦌).trans ?_
  rw [D.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  rfl

private theorem join_coefficients {C : Type*} [Category* C] {A B C' X Y Z : C}
    {p : A ⟶ B} {q : B ⟶ C'} {r : X ⟶ Y} {s : Y ⟶ Z}
    {e : A ⟶ X} {g : B ⟶ Y} {h : C' ⟶ Z}
    (h₁ : p ≫ g = e ≫ r) (h₂ : q ≫ h = g ≫ s) :
    e ≫ r ≫ s = (p ≫ q) ≫ h := by
  rw [Category.assoc, h₂, ← Category.assoc p, h₁, Category.assoc]

theorem ring_comp (a : i ⟶ j) (b : j ⟶ k) :
    (δ i).map (r₀ (a ≫ b)) = (δ i).map (r₀ a) ≫ (δ j).map (r₀ b) := by
  apply (cancel_mono (((F.coeff k).app ⦋0⦌).hom)).mp
  refine (F.square (a ≫ b) ⦋0⦌).trans ?_
  rw [D.map_comp, NatTrans.comp_app]
  exact join_coefficients (F.square a ⦋0⦌) (F.square b ⦋0⦌)

/-- A diagram of strings of pointed tests with a marked root at each vertex. -/
@[expose] def rootedDiagram : J ⥤ CochainComplex (ModuleCat.{u + 1} P.obj.carrier) ℕ where
  obj i := rootedRows (e₀ i)
  map a := rootedPull (F.u a) (r₀ a)
  map_id i := rootedPull_id _ _ (rootRestriction_id _ (target_id F i) _ (ring_id F i))
  map_comp a b := rootedPull_comp _ _ _ _ _ _
    (rootRestriction_comp _ _ _ (target_comp F a b) _ _ _ (ring_comp F a b))

end FrameFamily

end Masullo.ADIV.PrimeComparison.MarkedDescent
