module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAffineZero
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralIndex
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralFactor

/-!
# Normalization of restrictions along the residue arrows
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


local notation "W" => affineModel (pull x Y)
local notation "V" => affineModel x
local notation "N" => nerve x U.obj.point
local notation "M" => nerve (pull x Y) (residueMark Y)


open ArcTopology LiftConstants DerivedCategory

local notation "H" => DerivedCategory.homologyFunctor
local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "B₀" r:arg => Functor.obj (arcSections X) (C₀ r)
local notation:max "m₀" r:arg => (Subtype.val p) ^ (PNat.val r)
local notation "𝒰" => PerfectChart.baseTest x
local notation "F" => perfectResidue p R
local notation "ρ" => perfectMarking p R
local notation "L" => PerfectChart.functions p.val

private theorem restrict_congr {A₁ B C D E G : AddCommGrpCat.{u}}
    (s : C ⟶ A₁) (t : C ≅ G) (v : G ⟶ D) (j : A₁ ≅ D)
    (k : A₁ ⟶ B) (l : B ≅ E) (w : D ⟶ E)
    (h : s ≫ j.hom = t.hom ≫ v) (q : k ≫ l.hom = j.hom ≫ w)
    (x : D) (z : G) (hx : w x = w (v z)) :
    k (j.inv x) = k (s (t.inv z)) := by
  have h₁ : j.inv ≫ k ≫ l.hom = w := by rw [q, j.inv_hom_id_assoc]
  have h₂ : t.inv ≫ s ≫ k ≫ l.hom = v ≫ w := by
    rw [q, reassoc_of% h, t.inv_hom_id_assoc]
  apply (ConcreteCategory.bijective_of_isIso l.hom).1
  exact (ConcreteCategory.congr_hom h₁ x).trans (hx.trans (ConcreteCategory.congr_hom h₂ z).symm)

variable (o : P.obj.prism.Orientation)

theorem restrict_value (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark) (r : ℕ+)
    (w : (ClosedFibre.cohom 0).obj (value U.obj.point o r))
    (z : (ClosedFibre.cohom 0).obj ((ClosedFibre.red (m₀ r)).obj
      (AddCommGrpCat.of (ULift.{u+1} ℤ))))
    (hw : (ClosedFibre.cohom 0).map (changeValue f o r) w =
      (ClosedFibre.cohom 0).map (changeValue f o r)
        ((ClosedFibre.cohom 0).map (valueUnit U.obj.point o r) z)) :
    ((H _ 0).obj (K r)).map (arrow x Y).op ((targetIso x o U.obj.point hp U.property hm r 0).inv w) =
      ((H _ 0).obj (K r)).map (arrow x Y).op
        (((H _ 0).map (fixedUnit P X r)).app (op V) ((sourceIso x r 0).inv z)) :=
  restrict_congr _ _ _ _ _ _ _ (unit_square x o U.obj.point hp U.property hm r 0)
    (targetIso_natural x f o hp hm r 0) w z hw

theorem normalized_restriction (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+)
    (y : ((H _ 0).obj (K r)).obj (op V)) (c : ((H _ 0).obj (C₀ r)).obj (op V))
    (h : ((H _ 0).obj (K r)).map (arrow x Y).op y =
      ((H _ 0).obj (K r)).map (arrow x Y).op (((H _ 0).map (fixedUnit P X r)).app (op V) c)) :
    (L (m₀ r)).map ((ρ).app Y).op.op
      ((PerfectChart.sections X (m₀ r)).hom.app (op (𝒰))
        (((H _ 0).map (fixedToConstants X o hp r)).app (op V) y)) =
      LocallyConstant.const _ ((PerfectChart.scalars X (m₀ r)).hom.app (op (𝒰)) c) := by
  let a := (H _ 0).map (fixedToConstants X o hp r)
  let b := (H _ 0).map (fixedUnit P X r)
  let j := (PerfectChart.sections X (m₀ r)).hom
  let l := ((𝒰).arrow (marking Y)).op
  have hw := a.naturality (arrow x Y).op
  have hn := j.naturality l
  have he (s : ((H _ 0).obj (K r)).obj (op V)) :
      (L (m₀ r)).map ((ρ).app Y).op.op (j.app (op (𝒰)) (a.app (op V) s)) =
        j.app (op ((𝒰).restrict (marking Y))) (a.app (op W) (((H _ 0).obj (K r)).map (arrow x Y).op s)) :=
    (ConcreteCategory.congr_hom hn (a.app (op V) s)).symm.trans
      (congrArg (j.app (op ((𝒰).restrict (marking Y)))) (ConcreteCategory.congr_hom hw s).symm)
  refine (he y).trans ((congrArg (fun z => j.app (op ((𝒰).restrict (marking Y))) (a.app (op W) z)) h).trans ?_)
  have h₁ : b ≫ a = (H _ 0).map ((arcUnit X).app (C₀ r)) :=
    ((H _ 0).map_comp _ _).symm.trans (congrArg (H _ 0).map (fixedToConstants_one X o hp r))
  have h₂ := (congrArg (j.app (op (𝒰))) (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op V)) c)).trans
    (ConcreteCategory.congr_hom (PerfectChart.sections_unit X (m₀ r) (𝒰)) c)
  exact (he (b.app (op V) c)).symm.trans (congrArg ((L (m₀ r)).map ((ρ).app Y).op.op) h₂)

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
