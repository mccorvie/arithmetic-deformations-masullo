module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralModels
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models

/-!
# Comparison of pointed tests over the marked affine and its residues
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace Marked

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (x : target P R ⟶ X) {U Y : (Reflection.tests p R).FullSubcategory} (f : U ⟶ Y)


variable (P R) in
/-- Underlying prisms of the marked tests. -/
@[expose] def underlyingTests : Coherent.Test p R ⥤ Under P where
  obj Y := testOf P Y.point
  map {U Y} f := homOf P U.point (U := testOf P Y.point) f.val.hom.toRingHom f.val.hom.commutes f.property.1
  map_id U := test_hom_ext P U.point fun y =>
    (Prism.Hom.id_apply (testOf P U.point).right.obj.prism y).symm
  map_comp {U V W} f g := test_hom_ext P U.point fun y =>
    (Prism.Hom.comp_apply
      (homOf P V.point (U := testOf P W.point) g.val.hom.toRingHom g.val.hom.commutes g.property.1).right.hom
      (homOf P U.point (U := testOf P V.point) f.val.hom.toRingHom f.val.hom.commutes f.property.1).right.hom y).symm

theorem pointed_condition {U Y : Coherent.Test p R} (f : U ⟶ Y) :
    (points P (target P R)).map ((underlyingTests P R).map f) (pointOf P U.point) =
      pointOf P Y.point :=
  BoundedPoints.homOf_point P U.point (U := testOf P Y.point)
    f.val.hom.toRingHom f.val.hom.commutes f.property.1 (pointOf P Y.point)
    (fun r y h => BoundedPoints.markHom_pointOf P Y.point (f.property.2 r y h))

variable (P R) in
/-- Regard a marked prism as a pointed object of the actual site. -/
@[expose] def pointed : Coherent.Test p R ⥤ (Site P (target P R))ᵒᵖ :=
  let F : Coherent.Test p R ⥤ Pointed P R :=
    { obj := fun Y => markedPoint P Y.point
      map := fun f => ULift.up (Functor.Elements.homMk _ (pointed_condition f))
      map_id := fun U => ULift.ext (Functor.Elements.hom_ext ((underlyingTests P R).map_id U))
      map_comp := fun f g => ULift.ext (Functor.Elements.hom_ext ((underlyingTests P R).map_comp f g)) }
  F ⋙ (opOpEquivalence _).inverse

local notation "c" => fun Y : 𝒫 => op (op (markedPoint P (residueMark Y)))
local notation "j" => modelTests P X (affineModel x)

/-- The map on ambient tests induced by a model arrow and a lift in its slice. -/
@[expose] def link {V W : AsSmall.{u+1} (Over X)} (k : W ⟶ V)
    {i : (Site P (ULift.down V).left)ᵒᵖ} {l : (Site P (ULift.down W).left)ᵒᵖ}
    (t : i ⟶ (siteMap k.down.left).op.obj l) :
    (modelTests P X V).obj i ⟶ (modelTests P X W).obj l :=
  (modelTests P X V).map t ≫ (eqToHom (modelTriangle X k)).app l

theorem link_under {V W : AsSmall.{u+1} (Over X)} (k : W ⟶ V)
    {i : (Site P (ULift.down V).left)ᵒᵖ} {l : (Site P (ULift.down W).left)ᵒᵖ}
    (t : i ⟶ (siteMap k.down.left).op.obj l) :
    (toUnder P X).map (link k t) = (toUnder P (ULift.down V).left).map t := by
  have h : (toUnder P X).map ((eqToHom (modelTriangle X k)).app l) =
      𝟙 ((toUnder P (ULift.down W).left).obj l) := by
    rw [eqToHom_app, eqToHom_map]
    rfl
  exact ((toUnder P X).map_comp _ _).trans ((congrArg (_ ≫ ·) h).trans (comp_id _))

/-- The identity of the underlying prism as a map above its marking. -/
@[expose] def liftIdentity (Y : (Reflection.tests p R).FullSubcategory) :
    (pointed P R).obj Y.obj ⟶ (siteMap (arrow x Y).down.left).op.obj ((c) Y) :=
  (nerveMap x (𝟙 Y)).app ⦋0⦌

theorem lift_condition :
    (points P (target P (residueAlg U))).map
      (homOf P (residueMark U) f.hom.val.hom.toRingHom f.hom.val.hom.commutes f.hom.property.1)
      (pointOf P (residueMark U)) =
    (pointMap (modelRefinement x f).down.left).app (testOf P (residueMark Y))
      (pointOf P (residueMark Y)) := by
  have h := pullMark_algebra (residueArrow f) ((models P).map (residueArrow f).op)
    (models_map_fst _) (residueMark Y)
  refine BoundedPoints.homOf_point P _ _ _ _ _ ?_
  intro r y hy
  refine (RingHom.congr_fun h r).trans ?_
  change r = Ideal.Quotient.mk _ y at hy
  subst r
  rfl

/-- Change of ambient test along the refinement of residues. -/
@[expose] def liftRefinement :
    (c) U ⟶ (siteMap (modelRefinement x f).down.left).op.obj ((c) Y) :=
  Quiver.Hom.op (Quiver.Hom.op (ULift.up (Functor.Elements.homMk _ (lift_condition x f))))

theorem lift_iso (Y : (Reflection.tests p R).FullSubcategory) :
    IsIso (liftIdentity x Y) := by
  let a := (ULift.down (markedPoint P Y.obj.point))
  let b₀ := ULift.down (((siteMap (arrow x Y).down.left).op.obj ((c) Y)).unop.unop)
  have h : (points P (target P R)).map (𝟙 (testOf P Y.obj.point)) a.val = b₀.val := by
    exact (congrArg (fun k => (points P (target P R)).map k a.val)
      ((underlyingTests P R).map_id Y.obj).symm).trans (point_compatible x (𝟙 Y))
  let e : a ≅ b₀ := Functor.Elements.isoMk (Iso.refl _) h
  have hh : liftIdentity x Y = ((opOpEquivalence (Pointed P R)).inverse.map
      (AsSmall.up.map e.hom)) := by
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact ULift.ext (Functor.Elements.hom_ext ((underlyingTests P R).map_id Y.obj))
  rw [hh]
  exact (((opOpEquivalence (Pointed P R)).inverse).mapIso
    (AsSmall.up.{u,u+1,u+1}.mapIso e)).isIso_hom

theorem link_iso {V W : AsSmall.{u+1} (Over X)} (k : W ⟶ V)
    {i : (Site P (ULift.down V).left)ᵒᵖ} {l : (Site P (ULift.down W).left)ᵒᵖ}
    (t : i ⟶ (siteMap k.down.left).op.obj l) (h : IsIso t) :
    IsIso (link k t) := by
  exact IsIso.comp_isIso' ((modelTests P X V).map_isIso t)
    ((eqToIso (modelTriangle X k)).app l).isIso_hom

/-- The identity on the test ring gives an isomorphism of pointed objects over X. -/
@[expose] def overIso (Y : (Reflection.tests p R).FullSubcategory) :
    test x Y.obj.point ≅ test (pull x Y) (residueMark Y) :=
  @asIso _ _ _ _ (link (arrow x Y) (liftIdentity x Y))
    (link_iso (arrow x Y) _ (lift_iso x Y))

theorem overIso_under (Y : (Reflection.tests p R).FullSubcategory) :
    (toUnder P X).map (overIso x Y).hom = 𝟙 (testOf P Y.obj.point) :=
  (link_under (arrow x Y) (liftIdentity x Y)).trans ((underlyingTests P R).map_id Y.obj)

private theorem ext_under {a d : (Site P X)ᵒᵖ} {f g : a ⟶ d}
    (h : (toUnder P X).map f = (toUnder P X).map g) : f = g :=
  Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (ULift.ext (Functor.Elements.hom_ext h)))

theorem refinement_under :
    (toUnder P X).map (link (modelRefinement x f) (liftRefinement x f)) =
      (underlyingTests P R).map f.hom :=
  link_under (modelRefinement x f) (liftRefinement x f)

theorem test_under :
    (toUnder P X).map ((j).map ((pointed P R).map f.hom)) =
      (underlyingTests P R).map f.hom := rfl

private theorem square_under {a b d e : (Site P X)ᵒᵖ}
    {v : a ⟶ b} {w : b ⟶ d} {y : a ⟶ e} {z : e ⟶ d}
    {v₀ : (toUnder P X).obj a ⟶ (toUnder P X).obj b}
    {w₀ : (toUnder P X).obj b ⟶ (toUnder P X).obj d}
    {y₀ : (toUnder P X).obj a ⟶ (toUnder P X).obj e}
    {z₀ : (toUnder P X).obj e ⟶ (toUnder P X).obj d}
    (hv : (toUnder P X).map v = v₀) (hw : (toUnder P X).map w = w₀)
    (hy : (toUnder P X).map y = y₀) (hz : (toUnder P X).map z = z₀)
    (k : v₀ ≫ w₀ = y₀ ≫ z₀) : v ≫ w = y ≫ z := by
  apply ext_under
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hv, hw, hy, hz, k]

theorem overIso_natural :
    (overIso x U).hom ≫ link (modelRefinement x f) (liftRefinement x f) =
      (j).map ((pointed P R).map f.hom) ≫ (overIso x Y).hom :=
  square_under (overIso_under x U) (refinement_under x f) (test_under x f) (overIso_under x Y)
    ((id_comp ((underlyingTests P R).map f.hom)).trans (comp_id _).symm)

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
