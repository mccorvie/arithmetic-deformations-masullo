module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralValue
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Sites
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models

/-!
# Site arrows associated with perfect marked refinements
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

section Residue

/-- The actual residue algebra with the base structure of the marking. -/
@[expose] def residueAlg (Y : (Reflection.tests p R).FullSubcategory) : CommAlgCat.{u} (A ⧸ J) :=
  let S := Y.obj.ring ⧸ Ideal.map (algebraMap A Y.obj.ring) J
  letI : Algebra (A ⧸ J) S := (Y.obj.point.mark.comp (algebraMap (A ⧸ J) R)).toAlgebra
  CommAlgCat.of (A ⧸ J) S

/-- The algebra homomorphism determined by the marking. -/
@[expose] def marking (Y : (Reflection.tests p R).FullSubcategory) : R ⟶ residueAlg Y :=
  @CommAlgCat.ofHom (A ⧸ J) _ R (residueAlg Y) _ _ _ _
    ({ Y.obj.point.mark with commutes' := fun _ => rfl } : R →ₐ[A ⧸ J] residueAlg Y)

/-- Rebase the marking to the residue itself. -/
@[expose] def residueMark (Y : (Reflection.tests p R).FullSubcategory) : RelativeMark p (residueAlg Y) Y.obj.ring :=
  { Y.obj.point with mark := RingHom.id _, over_base := Y.obj.point.over_base }

/-- The composite affine formal target map of the residue. -/
@[expose] def pull (Y : (Reflection.tests p R).FullSubcategory) : target P (residueAlg Y) ⟶ X := (models P).map (marking Y).op ≫ x

/-- The associated arrow over the formal target. -/
@[expose] def arrow (Y : (Reflection.tests p R).FullSubcategory) : affineModel (pull x Y) ⟶ affineModel x :=
  ArcTopology.overArrow X (U := affineModel x) (Y := target P (residueAlg Y))
    ((models P).map (marking Y).op)

end Residue

local notation "W" => affineModel (pull x Y)
local notation "V" => affineModel x
local notation "N" => nerve x U.obj.point
local notation "M" => nerve (pull x Y) (residueMark Y)

theorem point_compatible :
    (points P (target P R)).map
      (homOf P U.obj.point f.hom.val.hom.toRingHom f.hom.val.hom.commutes f.hom.property.1)
      (pointOf P U.obj.point) =
    (pointMap (arrow x Y).down.left).app (testOf P (residueMark Y)) (pointOf P (residueMark Y)) := by
  refine BoundedPoints.homOf_point P _ _ _ _ _ fun r y hy => ?_
  have h := pullMark_algebra (marking Y) ((models P).map (marking Y).op) (models_map_fst _)
    (residueMark Y)
  exact (RingHom.congr_fun h r).trans (f.hom.property.2 r y hy)

/-- A map of perfect tests induces the specified map of the two constant nerves. -/
@[expose] def nerveMap : (N) ⟶ (M) ⋙ (siteMap (arrow x Y).down.left).op where
  app _ := Quiver.Hom.op (Quiver.Hom.op (ULift.up (Functor.Elements.homMk _ (point_compatible x f))))
  naturality _ _ _ := by
    refine (Category.id_comp _).trans ?_
    exact (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (((siteMap (arrow x Y).down.left).op).map_id _).symm)

section Tests

private theorem eqToHom_under {V₁ V₂ : AsSmall.{u+1} (Over X)} (k : V₂ ⟶ V₁)
    (c : (Site P (ULift.down V₂).left)ᵒᵖ) :
    (toUnder P X).map ((eqToHom (modelTriangle X k)).app c) =
      𝟙 ((toUnder P (ULift.down V₂).left).obj c) := by
  rw [eqToHom_app, eqToHom_map]
  rfl

private theorem testMap_under {V₁ V₂ : AsSmall.{u+1} (Over X)} (k : V₂ ⟶ V₁)
    {N₁ : SimplexCategory ⥤ (Site P (ULift.down V₁).left)ᵒᵖ}
    {N₂ : SimplexCategory ⥤ (Site P (ULift.down V₂).left)ᵒᵖ} (α : N₁ ⟶ N₂ ⋙ (siteMap k.down.left).op)
    (a : SimplexCategory) : (toUnder P X).map ((NearbyRoof.testMap (modelTests P X V₁)
        (modelTests P X V₂) (siteMap k.down.left).op α (modelTriangle X k)).app a) =
      (toUnder P (ULift.down V₁).left).map (α.app a) := by
  have h := (toUnder P X).map_comp ((modelTests P X V₁).map (α.app a))
    ((eqToHom (modelTriangle X k)).app (N₂.obj a))
  exact h.trans ((congrArg (_ ≫ ·) (eqToHom_under k (N₂.obj a))).trans (Category.comp_id _))

private theorem deltaPre_up {c d : (Site P X)ᵒᵖ} (t : c ⟶ d)
    (z : ((toUnder P X).obj c).right.obj.carrier) :
    (deltaPre P X).map t (ULift.up z) = ULift.up (((toUnder P X).map t).right.hom.toRingHom z) := rfl

private theorem testMap_hom {V₁ V₂ : AsSmall.{u+1} (Over X)} (k : V₂ ⟶ V₁)
    {N₁ : SimplexCategory ⥤ (Site P (ULift.down V₁).left)ᵒᵖ}
    {N₂ : SimplexCategory ⥤ (Site P (ULift.down V₂).left)ᵒᵖ} (α : N₁ ⟶ N₂ ⋙ (siteMap k.down.left).op)
    (a : SimplexCategory) : ((toUnder P X).map ((NearbyRoof.testMap (modelTests P X V₁)
        (modelTests P X V₂) (siteMap k.down.left).op α (modelTriangle X k)).app a)).right.hom =
      ((toUnder P (ULift.down V₁).left).map (α.app a)).right.hom :=
  congrArg (fun g : (toUnder P (ULift.down V₁).left).obj (N₁.obj a) ⟶
    (toUnder P (ULift.down V₂).left).obj (N₂.obj a) => g.right.hom) (testMap_under k α a)

private theorem testMap_up {V₁ V₂ : AsSmall.{u+1} (Over X)} (k : V₂ ⟶ V₁)
    {N₁ : SimplexCategory ⥤ (Site P (ULift.down V₁).left)ᵒᵖ}
    {N₂ : SimplexCategory ⥤ (Site P (ULift.down V₂).left)ᵒᵖ} (α : N₁ ⟶ N₂ ⋙ (siteMap k.down.left).op)
    (a : SimplexCategory) (z : ((toUnder P (ULift.down V₁).left).obj (N₁.obj a)).right.obj.carrier) :
    (deltaPre P X).map ((NearbyRoof.testMap (modelTests P X V₁)
        (modelTests P X V₂) (siteMap k.down.left).op α (modelTriangle X k)).app a) (ULift.up z) =
      (ULift.up (((toUnder P (ULift.down V₁).left).map (α.app a)).right.hom.toRingHom z) :
        ULift.{u+1} ((toUnder P (ULift.down V₂).left).obj (N₂.obj a)).right.obj.carrier) := by
  have h := congrArg (fun g => g.toRingHom z) (testMap_hom k α a)
  refine (deltaPre_up (X := X) ((NearbyRoof.testMap (modelTests P X V₁)
        (modelTests P X V₂) (siteMap k.down.left).op α (modelTriangle X k)).app a) z).trans ?_
  exact congrArg (ULift.up.{u+1}) h

private theorem testMap_evaluation {S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    {B C : CommAlgCat.{u} P.obj.carrier} (Z : RelativeMark p R B)
    (y : target P S ⟶ X) (Z₂ : RelativeMark p S C)
    (k : affineModel y ⟶ affineModel x)
    (α : nerve x Z ⟶ nerve y Z₂ ⋙ (siteMap k.down.left).op)
    (i : SimplexCategory) (z : B) (w : C)
    (β : nerve x Z ⋙ modelTests P X (affineModel x) ⟶ nerve y Z₂ ⋙ modelTests P X (affineModel y))
    (hβ : β = NearbyRoof.testMap (modelTests P X (affineModel x))
      (modelTests P X (affineModel y)) (siteMap k.down.left).op α (modelTriangle X k))
    (hw : ((toUnder P (ULift.down (affineModel x)).left).map
      (α.app i)).right.hom.toRingHom z = w) :
    (deltaPre P X).map (β.app i) (structureEquiv x Z z) = structureEquiv y Z₂ w := by
  subst β w
  exact testMap_up k α i z

end Tests

/-- The map of pointed tests in the ambient site. -/
@[expose] def ambient :
    (N) ⋙ modelTests P X V ⟶ (M) ⋙ modelTests P X W :=
  NearbyRoof.testMap (modelTests P X V) (modelTests P X W) (siteMap (arrow x Y).down.left).op
    (nerveMap x f) (modelTriangle X (arrow x Y))

private theorem underlying (i : SimplexCategory) (z : U.obj.ring) :
    ((toUnder P (ULift.down (affineModel x)).left).map ((nerveMap x f).app i)).right.hom.toRingHom z =
      f.hom.val.hom z := rfl

theorem ambient_apply (i : SimplexCategory) (z : U.obj.ring) :
    (deltaPre P X).map ((ambient x f).app i) (structureEquiv x U.obj.point z) =
      structureEquiv (pull x Y) (residueMark Y) (f.hom.val.hom z) :=
  testMap_evaluation x U.obj.point (pull x Y) (residueMark Y) (arrow x Y) (nerveMap x f)
    i z (f.hom.val.hom z) (ambient x f) rfl (underlying x f i z)

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
