module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_FlasqueLimit

/-!
# A finite resolution of a poset diagram

The first step is the product over all successors including the vertex
itself. The inclusion splits at every vertex. Its quotient therefore
removes the maximal vertices from the support.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

/-- Coinduction from the individual modules at all vertices. -/
@[expose] def gather (M : J → ModuleCat.{u} R) : J ⥤ ModuleCat.{u} R where
  obj i := ∏ᶜ (fun j : Set.Ici i ↦ M j.val)
  map {i j} t := Pi.lift (fun k ↦ Pi.π (fun l : Set.Ici i ↦ M l.val)
    (⟨k.val, le_trans t.le k.property⟩ : Set.Ici i))
  map_id i := by
    refine Pi.hom_ext _ _ (fun j ↦ ?_)
    rw [Pi.lift_comp_π, Category.id_comp]
  map_comp t s := by
    refine Pi.hom_ext _ _ (fun j ↦ ?_)
    rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]

/-- Take a coordinate in the coinduced diagram. -/
@[expose] def proj (M : J → ModuleCat.{u} R) (i j : J) (h : i ≤ j) :
    (gather M).obj i ⟶ M j :=
  Pi.π (fun l : Set.Ici i ↦ M l.val) ⟨j, h⟩

theorem gather_ext (M : J → ModuleCat.{u} R) {i : J} {P : ModuleCat.{u} R}
    {p q : P ⟶ (gather M).obj i}
    (h : ∀ j, ∀ e : i ≤ j, p ≫ proj M i j e = q ≫ proj M i j e) : p = q :=
  Pi.hom_ext _ _ (fun j ↦ h j.val j.property)

theorem map_proj (M : J → ModuleCat.{u} R) {i j : J} (t : i ⟶ j) (k : J) (h : j ≤ k) :
    (gather M).map t ≫ proj M j k h = proj M i k (t.le.trans h) :=
  Pi.lift_comp_π (fun l : Set.Ici j ↦ proj M i l.val (t.le.trans l.property)) ⟨k, h⟩

/-- Assemble a family of coordinates. -/
@[expose] def assemble (M : J → ModuleCat.{u} R) (i : J) {P : ModuleCat.{u} R}
    (p : ∀ j, i ≤ j → (P ⟶ M j)) : P ⟶ (gather M).obj i :=
  Pi.lift (fun j : Set.Ici i ↦ p j.val j.property)

theorem assemble_proj (M : J → ModuleCat.{u} R) (i : J) {P : ModuleCat.{u} R}
    (p : ∀ j, i ≤ j → (P ⟶ M j)) (j : J) (h : i ≤ j) :
    assemble M i p ≫ proj M i j h = p j h :=
  Pi.lift_comp_π (fun j : Set.Ici i ↦ p j.val j.property) ⟨j, h⟩

/-- Apply a diagram map to each factor. -/
@[expose] def gatherMap {X Y : J ⥤ ModuleCat.{u} R} (f : X ⟶ Y) :
    gather X.obj ⟶ gather Y.obj where
  app i := assemble Y.obj i fun j h ↦ proj X.obj i j h ≫ f.app j
  naturality i j t := by
    apply gather_ext
    intro k h
    rw [Category.assoc, Category.assoc, map_proj, assemble_proj, assemble_proj,
      ← Category.assoc, map_proj]

theorem gatherMap_proj {X Y : J ⥤ ModuleCat.{u} R} (f : X ⟶ Y) (i j : J) (h : i ≤ j) :
    (gatherMap f).app i ≫ proj Y.obj i j h = proj X.obj i j h ≫ f.app j :=
  assemble_proj _ _ _ _ _

/-- The functorial product replacement. -/
@[expose] def cofree (J : Type u) [PartialOrder J] (R : Type u) [CommRing R] :
    (J ⥤ ModuleCat.{u} R) ⥤ (J ⥤ ModuleCat.{u} R) where
  obj X := gather X.obj
  map f := gatherMap f
  map_id X := by
    refine NatTrans.ext (funext fun i ↦ gather_ext X.obj fun j h ↦ ?_)
    rw [gatherMap_proj, NatTrans.id_app, NatTrans.id_app, Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    refine NatTrans.ext (funext fun i ↦ gather_ext Z.obj fun j h ↦ ?_)
    rw [NatTrans.comp_app, Category.assoc, gatherMap_proj, gatherMap_proj,
      ← Category.assoc, gatherMap_proj, Category.assoc, NatTrans.comp_app]

theorem cofree_proj {X Y : J ⥤ ModuleCat.{u} R} (f : X ⟶ Y) (i j : J) (h : i ≤ j) :
    ((cofree J R).map f).app i ≫ proj Y.obj i j h = proj X.obj i j h ≫ f.app j :=
  gatherMap_proj f i j h

instance cofree_additive : (cofree J R).Additive where
  map_add := by
    intro X Y f g
    refine NatTrans.ext (funext fun i ↦ gather_ext Y.obj fun j h ↦ ?_)
    erw [NatTrans.app_add, Preadditive.add_comp, cofree_proj, cofree_proj, cofree_proj,
      NatTrans.app_add, Preadditive.comp_add]
    rfl

/-- Send a section to all its restrictions. -/
@[expose] def includeAll (J : Type u) [PartialOrder J] (R : Type u) [CommRing R] :
    𝟭 _ ⟶ cofree J R where
  app X :=
    { app i := assemble X.obj i fun j h ↦ X.map (homOfLE h)
      naturality := by
        intro i j t
        apply gather_ext
        intro k h
        erw [Category.assoc, Category.assoc, map_proj]
        erw [assemble_proj, assemble_proj, ← X.map_comp]
        exact congrArg X.map (Subsingleton.elim _ _) }
  naturality X Y f := by
    refine NatTrans.ext (funext fun i ↦ gather_ext Y.obj fun j h ↦ ?_)
    erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, cofree_proj,
      ← Category.assoc _ (proj X.obj i j h)]
    erw [assemble_proj, assemble_proj]
    exact (f.naturality _).symm

theorem include_proj (X : J ⥤ ModuleCat.{u} R) (i j : J) (h : i ≤ j) :
    ((includeAll J R).app X).app i ≫ proj X.obj i j h = X.map (homOfLE h) :=
  assemble_proj X.obj i (fun _ h ↦ X.map (homOfLE h)) j h

theorem include_split (X : J ⥤ ModuleCat.{u} R) (i : J) :
    ((includeAll J R).app X).app i ≫ proj X.obj i i le_rfl = 𝟙 (X.obj i) :=
  (include_proj X i i le_rfl).trans (X.map_id i)

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
