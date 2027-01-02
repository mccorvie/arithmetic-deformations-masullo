module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralArrows
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Natural

/-!
# Restricting the one-test formula along perfect refinements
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

variable (o : P.obj.prism.Orientation)
local notation "D" => Coherent.coefficients p R o.gen
local notation "φ" => Coherent.operation p R o.gen
local notation "E" => additiveLocalization (denominators P)
local notation "g" => CategoryTheory.Functor.map (D) f.hom

private def changeHom :
    Localization (Completed.orbit p o.gen U.obj.ring) →+*
      Localization (Completed.orbit p o.gen Y.obj.ring) :=
  (g).hom

private theorem change_loc (z : U.obj.ring) :
    changeHom f o ((Choices.canonical U.obj.point o.gen).loc z) =
      (Choices.canonical (residueMark Y) o.gen).loc (f.hom.val.hom z) :=
  Choices.changeRing_loc U.obj.point Y.obj.point o.gen f.hom.val z

private theorem fraction_change (i : SimplexCategory) (y : Localization (Completed.orbit p o.gen U.obj.ring)) :
    toPre (pull x Y) (residueMark Y) o (changeHom f o y) =
      (E).map ((deltaPre P X).map ((ambient x f).app i)) (toPre x U.obj.point o y) := by
  obtain ⟨z, s, h⟩ := (isFraction U.obj.point o).surj y
  have hb : f.hom.val.hom (base U.obj.ring s) = base Y.obj.ring s := f.hom.val.hom.commutes _
  have h₁ : (Choices.canonical (residueMark Y) o.gen).loc (base Y.obj.ring s) * changeHom f o y =
      (Choices.canonical (residueMark Y) o.gen).loc (f.hom.val.hom z) := by
    rw [← hb, ← change_loc f o, ← change_loc f o, ← map_mul, h]
  rw [toPre_eq x U.obj.point o s h, toPre_eq (pull x Y) (residueMark Y) o s h₁]
  refine Eq.trans ?_ (additiveLocalization_mk (denominators P)
    ((deltaPre P X).map ((ambient x f).app i)) _ _).symm
  exact congrArg (fun t => LocalizedModule.mk t (⟨s, orbit_le o s.2⟩ : denominators P))
    (ambient_apply x f i z).symm

theorem sheaf_change (i : SimplexCategory) :
    ClosedFibre.additive.map (g) ≫ toSheaf (pull x Y) (residueMark Y) o =
      toSheaf x U.obj.point o ≫ (E).map ((deltaO P X).obj.map ((ambient x f).app i)) := by
  let a := (ambient x f).app i
  have he : (E).map ((deltaPre P X).map a) ≫ sheafUnit (pull x Y) (residueMark Y) =
      sheafUnit x U.obj.point ≫ (E).map ((deltaO P X).obj.map a) :=
    ((E).map_comp _ _).symm.trans ((congrArg (E).map
      ((toSheafify (flatTopology P X) (deltaPre P X)).naturality a)).trans ((E).map_comp _ _))
  refine AddCommGrpCat.ext fun y => ?_
  exact (congrArg (sheafUnit (pull x Y) (residueMark Y)) (fraction_change x f o i y.down)).trans
    (ConcreteCategory.congr_hom he (toPre x U.obj.point o y.down))

theorem cochains_change :
    (singleFunctor _ 0).map (ClosedFibre.additive.map (g)) ≫ cochains (pull x Y) (residueMark Y) o =
      cochains x U.obj.point o ≫ cechRestriction P X (arrow x Y) (nerveMap x f) := by
  let k := (alternatingCofaceMapComplex _).map (Functor.whiskerRight
    (Functor.whiskerRight (ambient x f) (deltaO P X).obj) (E))
  let b := toSheaf x U.obj.point o ≫ (E).map ((deltaO P X).obj.map ((ambient x f).app ⦋0⦌))
  have hb := zero_d (pull x Y) (residueMark Y) b
  have h₁ := zeroSection_precomp (ClosedFibre.additive.map (g)) _
    (zero_d (pull x Y) (residueMark Y) (toSheaf (pull x Y) (residueMark Y) o)) b
    (sheaf_change x f o ⦋0⦌) hb
  have h₂ := zeroSection_comp _ (zero_d x U.obj.point (toSheaf x U.obj.point o)) k b rfl hb
  have h₃ : cechRestriction P X (arrow x Y) (nerveMap x f) = extendMap k embeddingUpNat :=
    cochainsRestriction_app _ _ _ _ _ _ _ _
  exact h₁.trans (h₂.symm.trans (congrArg (cochains x U.obj.point o ≫ ·) h₃.symm))

/-- Restriction on the explicit fixed fibre. -/
@[expose] def changeValue (r : ℕ+) :
    value U.obj.point o r ⟶ value (residueMark Y) o r :=
  ClosedFibre.rawMap (g) ((φ).naturality f.hom).symm (p.val ^ r.val)

theorem toCech_change (r : ℕ+) :
    changeValue f o r ≫ toCech (pull x Y) (residueMark Y) o r =
      toCech x U.obj.point o r ≫ cechFibreRestriction P X (arrow x Y) (nerveMap x f) r :=
  fibreSquare_comm _ (ClosedFibre.square (g) ClosedFibre.additive ((φ).naturality f.hom).symm)
    (one_sub_square _ (cochains_frob (pull x Y) (residueMark Y) o))
    (one_sub_square _ (cochains_frob x U.obj.point o))
    (cechRestriction_square P X (arrow x Y) (nerveMap x f)) (cochains_change x f o) (cochains_change x f o)

/-- Paper: Complete II.3.8.4.1, p. 211. The one-test comparison commutes
with presheaf restriction along the arrow of the residue refinement. -/
theorem comparison_change (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark) (r : ℕ+) :
    DerivedCategory.Q.map (presheafRestriction P X (arrow x Y) r) ≫
        (comparison (pull x Y) (residueMark Y) o hp Y.property Function.bijective_id r).hom =
      (comparison x U.obj.point o hp U.property hm r).hom ≫
        DerivedCategory.Q.map (changeValue f o r) := by
  refine factor_square (comparison_roof x U.obj.point o hp U.property hm r)
    (comparison_roof (pull x Y) (residueMark Y) o hp Y.property Function.bijective_id r)
    (chartComparison_natural P X (arrow x Y) (nerveMap x f) hp
      (isNerve x U.obj.point o hp U.property hm)
      (isNerve (pull x Y) (residueMark Y) o hp Y.property Function.bijective_id) r) ?_
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (toCech_quasi (pull x Y) (residueMark Y) o r))
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (toCech_change x f o r)).trans (DerivedCategory.Q.map_comp _ _))

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
