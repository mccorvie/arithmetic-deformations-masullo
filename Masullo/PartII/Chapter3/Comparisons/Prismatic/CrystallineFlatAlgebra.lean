module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFlatAlgebra_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_FlatSiteProduct

/-!
# The multiplicative map for crystalline projection

Paper: Complete Theorem II.3.8.2.1, p. 208, first arrow of (II.3.8.2.3).
On flat-site cochains we restrict tests along the crystalline projection and
pull back by the inverse Adams twist. The tensor adjoint of this map on totals
agrees with the first arrow after the source comparison of II.3.7.1.2.
We use the existing model on the source. The target algebra stays in the
universe of the flat site.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.SmallModel
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12

universe u

section Projection

variable (p : Nat.Primes) [Fact p.val.Prime] {A : Type u} [CommRing A]
  {G : GlobalPrism A} (N : Normalization G) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "π" => crystallineProjection p N
local notation "P" => completedBP p N
local notation "Q" => crystallineBP p N
local notation "Y" => adamsOver p N f

/-- The Frobenius twist as a formal target over the actual projection codomain.
This fixes the base prism for the category of pointed tests. -/
@[expose] def twistTarget : PadicFormalTarget Q :=
  twistedOver (Q).obj.prism (crystallineBP_isCrystalline p N)
    (pullback.snd f (Spec.map (CommRingCat.ofHom (ordinaryResidue p G))))

local notation "Z" => twistTarget p N f
local notation "D" => replacement (deltaRings Q Z)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The homomorphism on the flat
prismatic cochains of the Adams pullback with values in the cochains of the
Frobenius twist, viewed as algebras over the completed base. -/
def projection :
    replacement (deltaRings P Y) ⟶ D ⋙ restrictAlgebras (π).hom.toRingHom :=
  changePull π Y (adamsTwistIso p N f).inv

/-- Evaluation uses the same test rings, with the twist on points and the
composite structural map from the completed base. -/
theorem projection_apply (b : SimplexCategory) (x : (replacement (deltaRings P Y)).obj b)
    (s : Fin (b.len + 1) ⥤ (Site Q Z)ᵒᵖ) :
    ((projection p N f).app b).hom x s =
      x ((s ⋙ (onPoints (pointMap (adamsTwistIso p N f).inv)).op) ⋙ changeTestsSite π Y) :=
  changePull_apply π Y (adamsTwistIso p N f).inv b x s

/-- The exact adjunction formula before transporting the source to the marked charts. -/
theorem projection_adj :
    (total (CompletedBase G p)).map (projection p N f) ≫
        (restrictTotal (π).hom.toRingHom D).hom ≫
        (ModuleCat.restrictScalars.{u+1} (π).hom.toRingHom).mapDerivedCategory.map
          (toDelta Q Z).hom =
      (extAdj π).homEquiv _ _ ((ext π).map (AdamsPullback.toDelta f N p).hom ≫
        rawBC π Y ≫ deltaPullback Q (adamsTwistIso p N f).inv) := by
  rw [← toDelta_completed]
  exact changePull_adj π Y (adamsTwistIso p N f).inv

end Projection

section Primewise

variable (p : Nat.Primes) [Fact p.val.Prime] {A : Type u} [CommRing A]
  {G : AllOrders.Prism A} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "π" => crystallineProjection p J.normalization
local notation "Q" => crystallineBP p J.normalization
local notation "f̂" => J.structureMap f
local notation "Z" => twistTarget p J.normalization f̂
local notation "D" => replacement (deltaRings Q Z)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For any smooth scheme the
homomorphism on cochains represents the adjoint of the first arrow of
(II.3.8.2.3) after identifying the total of the source with the primewise complex. -/
theorem globalPrimewiseProjection_adj [Smooth f] :
    (total B).map (projection p J.normalization f̂) ≫
        (restrictTotal (π).hom.toRingHom D).hom ≫
        (ModuleCat.restrictScalars.{u+1} (π).hom.toRingHom).mapDerivedCategory.map
          (toDelta Q Z).hom =
      (extAdj π).homEquiv _ _
        ((ext π).map ((flatSiteTotal f N p J).hom ≫ (adamsAlphaB f N k p J).hom) ≫
          (globalPrimewiseProjection p f N k J).hom) := by
  erw [(ext π).map_comp, Category.assoc ((ext π).map _), globalPrimewiseProjection_factor, flatSiteTotal_eq]
  exact projection_adj p J.normalization f̂

end Primewise

section Algebra

open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
attribute [local instance] uliftCategory

variable (p : Nat.Primes) [Fact p.val.Prime] {A : Type} [CommRing A]
  {G : AllOrders.Prism A} {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "π" => crystallineProjection p J.normalization
local notation "Q" => crystallineBP p J.normalization
local notation "f̂" => J.structureMap f
local notation "Z" => twistTarget p J.normalization f̂
local notation "D" => replacement (deltaRings Q Z)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, first arrow of (II.3.8.2.3).
After precomposition with the algebra equivalence of II.3.7.1.2, the adjoint of
the first arrow is the total of the homomorphism on flat-site algebras, with
the source model included and the target identified with prismatic sections. -/
theorem flatSiteAlphaDerived_adj [Smooth f] :
    (modelUnderlying (flatSiteModel f N p J)).hom ≫
        (total B).map (projection p J.normalization f̂) ≫
        (restrictTotal (π).hom.toRingHom D).hom ≫
        (ModuleCat.restrictScalars.{1} (π).hom.toRingHom).mapDerivedCategory.map
          (toDelta Q Z).hom =
      (extAdj π).homEquiv _ _
        ((ext π).map ((raise B).map ((algebraToDerived (CommRingCat.of B)).map
            (flatSiteAlphaDerived f N k p J)) ≫ (KpAlgebraUnderlying f N k p J).hom) ≫
          (globalPrimewiseProjection p f N k J).hom) := by
  erw [globalPrimewiseProjection_adj p f N k J, ← Adjunction.homEquiv_naturality_left,
    ← Category.assoc ((ext π).map _), ← (ext π).map_comp, flatSiteAlphaDerived_underlying,
    flatSiteAlgebraUnderlying_roos, Category.assoc, flatSiteTotal_eq]
  rfl

end Algebra

end Masullo.ADIV.PrimeComparison.Prismatic.CrystallineFlatAlgebra
