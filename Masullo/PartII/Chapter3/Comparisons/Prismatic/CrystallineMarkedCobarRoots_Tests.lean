module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Pull

/-!
# A family of nerves in one ambient test category

Paper: Complete Theorem II.3.8.2.1, p. 208. Post the affine tests to the
global site. For each change of chart the two ways of posting agree as
functors, giving a specified transport for arbitrary coefficients.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open TauCeti

universe u

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J]
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ}
  {D : J ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier)}
  {F : FrameFamily V D} {X : PadicFormalTarget P}
  {c : (Functor.const J).obj (op X) ⟶ V}

/-- A choice of the map of each presentation to the ambient target of a cone. -/
structure Placement (F : FrameFamily V D) {X : PadicFormalTarget P}
    (c : (Functor.const J).obj (op X) ⟶ V) where
  incl : ∀ i, F.Y i ⟶ X
  fac : ∀ i, (F.cmp i).hom ≫ (c.app i).unop = incl i

/-- Maps of tests are determined by their algebra maps. -/
theorem test_ext {x y : (Site P X)ᵒᵖ} {a b : x ⟶ y}
    (h : (deltaRings P X).map a = (deltaRings P X).map b) : a = b := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  refine Functor.Elements.hom_ext (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
    (Prism.Hom.ext (RingHom.ext fun z => ?_))))
  exact ConcreteCategory.congr_hom h z

namespace Placement

/-- Post using the composite in the cone when no other map is specified. -/
@[expose] def ofCone (F : FrameFamily V D) {X : PadicFormalTarget P}
    (c : (Functor.const J).obj (op X) ⟶ V) : Placement F c where
  incl i := (F.cmp i).hom ≫ (c.app i).unop
  fac _ := rfl

variable (T : Placement F c) {i j k : J}
local notation "p₀" i:arg => Functor.op (siteMap (Placement.incl T i))
local notation "Φ" a:arg => Functor.op (siteMap (FrameFamily.u F a))
local notation "x₀" i:arg => Functor.obj (FrameFamily.K F i) ⦋0⦌
local notation "χ" a:arg => FrameFamily.change F a
local notation "E" => (Site P X)ᵒᵖ

theorem incl_natural (a : i ⟶ j) : F.u a ≫ T.incl i = T.incl j := by
  have h : (V.map a).unop ≫ (c.app i).unop = (c.app j).unop :=
    (congrArg Quiver.Hom.unop (c.naturality a)).symm.trans (Category.comp_id _)
  rw [← T.fac, ← T.fac, ← Category.assoc, F.natural, Category.assoc, h]

/-- The strict chart square on the local sites. -/
theorem post_eq (a : i ⟶ j) : (Φ a) ⋙ (p₀ i) = p₀ j :=
  congrArg Functor.op ((siteMap_comp (F.u a) (T.incl i)).symm.trans
    (congrArg siteMap (T.incl_natural a)))

/-- Endpoint transport in the ambient category. -/
@[expose] def transport (a : i ⟶ j) (Y : (Site P (F.Y j))ᵒᵖ) :
    (p₀ i).obj ((Φ a).obj Y) ⟶ (p₀ j).obj Y :=
  eqToHom (Functor.congr_obj (T.post_eq a) Y)

theorem transport_rings (a : i ⟶ j) (Y : (Site P (F.Y j))ᵒᵖ) :
    (deltaRings P X).map (T.transport a Y) = 𝟙 ((deltaRings P (F.Y j)).obj Y) :=
  eqToHom_map _ _

theorem transport_delta (a : i ⟶ j) (Y : (Site P (F.Y j))ᵒᵖ) :
    (deltaPre P X).map (T.transport a Y) = 𝟙 ((deltaPre P (F.Y j)).obj Y) :=
  eqToHom_map _ _

/-- The ambient functor on rooted tests. -/
@[expose] def forget (i : J) : Rooted (x₀ i) ⥤ E := unroot _ ⋙ (p₀ i)

variable (F) in
/-- Restriction of rooted tests along a chart arrow. -/
@[expose] def reindex (a : i ⟶ j) : Rooted (x₀ j) ⥤ Rooted (x₀ i) :=
  rootChange (Φ a) ((χ a).app ⦋0⦌)

theorem reindex_id (i : J) : reindex F (𝟙 i) = 𝟭 _ :=
  rootRestriction_id _ (F.target_id i) _ (F.ring_id i)

theorem reindex_comp (a : i ⟶ j) (b : j ⟶ k) :
    reindex F (a ≫ b) = reindex F b ⋙ reindex F a :=
  rootRestriction_comp _ _ _ (F.target_comp a b) _ _ _ (F.ring_comp a b)

/-- The strict square after forgetting the roots. -/
theorem forget_eq (a : i ⟶ j) : reindex F a ⋙ T.forget i = T.forget j :=
  congrArg (fun d => unroot (x₀ j) ⋙ d) (T.post_eq a)

/-- Substitution between the posted nerves. -/
@[expose] def substitute (a : i ⟶ j) : F.K i ⋙ (p₀ i) ⟶ F.K j ⋙ (p₀ j) :=
  Functor.whiskerRight (χ a) (p₀ i) ≫ Functor.whiskerLeft (F.K j) (eqToHom (T.post_eq a))

theorem substitute_app (a : i ⟶ j) (t : SimplexCategory) :
    (T.substitute a).app t = (p₀ i).map ((χ a).app t) ≫ T.transport a ((F.K j).obj t) :=
  congrArg ((p₀ i).map ((χ a).app t) ≫ ·) (eqToHom_app (T.post_eq a) _)

theorem substitute_square (a : i ⟶ j) (t : SimplexCategory) :
    (deltaRings P X).map ((T.substitute a).app t) ≫ (F.coeff j).hom.app t =
      (F.coeff i).hom.app t ≫ (D.map a).app t := by
  have h : (deltaRings P X).map ((T.substitute a).app t) =
      (deltaRings P (F.Y i)).map ((χ a).app t) := by
    rw [T.substitute_app, Functor.map_comp, T.transport_rings]
    exact Category.comp_id _
  exact (congrArg (· ≫ (F.coeff j).hom.app t) h).trans (F.square a t)

section
private theorem substitute_id (i : J) : T.substitute (𝟙 i) = 𝟙 _ := by
  refine NatTrans.ext (funext fun t => test_ext ?_)
  apply (cancel_mono ((F.coeff i).hom.app t)).mp
  refine (T.substitute_square (𝟙 i) t).trans ?_
  erw [D.map_id, NatTrans.id_app, Category.comp_id, NatTrans.id_app, (deltaRings P X).map_id,
    Category.id_comp]

/-- Compose two coefficient squares over a functor. -/
theorem comp_square {A : Type*} [Category* A] {B : Type*} [Category* B]
    (G : A ⥤ B) {x y z : A} (a : x ⟶ y) (b : y ⟶ z) {s t u : B}
    {i : G.obj x ⟶ s} {j : G.obj y ⟶ t} {k : G.obj z ⟶ u}
    {f : s ⟶ t} {g : t ⟶ u}
    (ha : G.map a ≫ j = i ≫ f) (hb : G.map b ≫ k = j ≫ g) :
    i ≫ f ≫ g = G.map (a ≫ b) ≫ k := by
  rw [G.map_comp, Category.assoc, hb, ← Category.assoc (G.map a), ha, Category.assoc]

private theorem substitute_comp (a : i ⟶ j) (b : j ⟶ k) :
    T.substitute (a ≫ b) = T.substitute a ≫ T.substitute b := by
  refine NatTrans.ext (funext fun t => test_ext ?_)
  apply (cancel_mono ((F.coeff k).hom.app t)).mp
  refine (T.substitute_square (a ≫ b) t).trans ?_
  rw [D.map_comp, NatTrans.comp_app, NatTrans.comp_app]
  exact comp_square (deltaRings P X) ((T.substitute a).app t) ((T.substitute b).app t)
    (j := (F.coeff j).hom.app t) (T.substitute_square a t) (T.substitute_square b t)

end

/-- The posted tests as one diagram of cosimplicial objects. -/
@[expose] def posted : J ⥤ SimplexCategory ⥤ E where
  obj i := F.K i ⋙ (p₀ i)
  map a := T.substitute a
  map_id i := by exact substitute_id T i
  map_comp a b := by exact substitute_comp T a b

end Placement

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
