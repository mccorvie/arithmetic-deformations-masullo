module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTests

/-!
# Laurent coefficients on all marked prisms and their maps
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
variable (x : target P R ⟶ X) {U Y : Coherent.Test p R} (f : U ⟶ Y)


/-- Arrow of ambient pointed tests induced by a marked prism map. -/
@[expose] def pointArrow : test x U.point ⟶ test x Y.point :=
  (modelTests P X (affineModel x)).map ((pointed P R).map f)

theorem pointArrow_apply (z : U.ring) :
    (deltaPre P X).map (pointArrow x f) (structureEquiv x U.point z) =
      structureEquiv x Y.point (f.val.hom z) := rfl

variable (o : P.obj.prism.Orientation)
local notation "D" => Coherent.coefficients p R o.gen
local notation "φ" => Coherent.operation p R o.gen
local notation "E" => additiveLocalization (denominators P)
local notation "g" => CategoryTheory.Functor.map (D) f

private def changeHom :
    Localization (Completed.orbit p o.gen U.ring) →+*
      Localization (Completed.orbit p o.gen Y.ring) :=
  (g).hom

private theorem change_loc (z : U.ring) :
    changeHom f o ((Choices.canonical U.point o.gen).loc z) =
      (Choices.canonical Y.point o.gen).loc (f.val.hom z) :=
  Choices.changeRing_loc U.point Y.point o.gen f.val z

private theorem fraction_change (y : Localization (Completed.orbit p o.gen U.ring)) :
    toPre x Y.point o (changeHom f o y) =
      (E).map ((deltaPre P X).map (pointArrow x f)) (toPre x U.point o y) := by
  obtain ⟨z, s, h⟩ := (isFraction U.point o).surj y
  have hb : f.val.hom (base U.ring s) = base Y.ring s := f.val.hom.commutes _
  have h₁ : (Choices.canonical Y.point o.gen).loc (base Y.ring s) * changeHom f o y =
      (Choices.canonical Y.point o.gen).loc (f.val.hom z) := by
    rw [← hb, ← change_loc f o, ← change_loc f o, ← map_mul, h]
  rw [toPre_eq x U.point o s h, toPre_eq x Y.point o s h₁]
  refine Eq.trans ?_ (additiveLocalization_mk (denominators P)
    ((deltaPre P X).map (pointArrow x f)) _ _).symm
  exact congrArg (fun t => LocalizedModule.mk t (⟨s, orbit_le o s.2⟩ : denominators P))
    (pointArrow_apply x f z).symm

theorem arrow_change :
    ClosedFibre.additive.map (g) ≫ toSheaf x Y.point o =
      toSheaf x U.point o ≫ (E).map ((deltaO P X).obj.map (pointArrow x f)) := by
  let a := pointArrow x f
  have he : (E).map ((deltaPre P X).map a) ≫ sheafUnit x Y.point =
      sheafUnit x U.point ≫ (E).map ((deltaO P X).obj.map a) :=
    ((E).map_comp _ _).symm.trans ((congrArg (E).map
      ((toSheafify (flatTopology P X) (deltaPre P X)).naturality a)).trans ((E).map_comp _ _))
  refine AddCommGrpCat.ext fun y => ?_
  exact (congrArg (sheafUnit x Y.point) (fraction_change x f o y.down)).trans
    (ConcreteCategory.congr_hom he (toPre x U.point o y.down))


local notation "j" => modelTests P X (affineModel x)

/-- The orbit fractions as a natural transformation on all marked tests. -/
@[expose] def onTests :
    (D) ⋙ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}) ⋙
      AddCommGrpCat.uliftFunctor.{u+1,u} ⟶ pointed P R ⋙ (j) ⋙ (deltaO P X).obj ⋙ (E) where
  app U := toSheaf x U.point o
  naturality _ _ f := arrow_change x f o

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
