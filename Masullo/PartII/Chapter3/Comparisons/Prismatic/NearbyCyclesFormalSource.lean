module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalLimit

/-!
# The common source of the two comparisons

Complete II.3.8.4.1, p. 211. The square in degree zero on the sheafified
complexes uses the same sheafification isomorphism as the first column
of the residue sequence.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough pushAdditive

universe u

local notation "Z" => ComplexShape.up ℤ

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R) {e : P.obj.carrier}

local notation "U" => Functor.op (pullPerfect g)
local notation:max "J" A:arg => LiftConstants.testTopology p A
local notation:max "L" T:arg => Functor.sheafPushforwardContinuous U T (J S) (J R)
local notation:max "Δ" A:arg => ResidueFibre.sheafSequence p A e

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]
    [(pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]

open GenericZero

private theorem lift_natural (he : P.obj.prism.ideal = Ideal.span {e}) :
    (L AddCommGrpCat.{u+1}).map ((presheafToSheaf (J R) AddCommGrpCat.{u+1}).map (liftTerm R he)) ≫
        (genericMap g).hom.f 0 =
      constants g e ≫ (presheafToSheaf (J S) AddCommGrpCat.{u+1}).map (liftTerm S he) := by
  have h := (sheafifyIso.{u+1} U (J S) (J R)).hom.naturality (liftTerm R he)
  rw [Functor.comp_map, Functor.comp_map, liftTerm_change] at h
  exact h

/-- The integral generic comparison commutes with restriction on the very
same single complex as the map to the Frobenius fibre. -/
theorem source_square (he : P.obj.prism.ideal = Ideal.span {e}) :
    sourceMap g e ≫ GenericZero.comparison he =
      (reindex g).map (GenericZero.comparison he) ≫ genericMap g := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    change (singleChange (L AddCommGrpCat.{u+1}) (constants g e) ≫ (GenericZero.comparison he).hom).f 0 =
      (((L AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map (GenericZero.comparison he).hom ≫
        (genericMap g).hom).f 0
    erw [comp_f, singleChange_zero, comp_f _ (genericMap g).hom, comparison_zero, assoc, assoc,
      Iso.inv_hom_id_assoc, Functor.mapHomologicalComplex_map_f, comparison_zero]
    erw [Functor.map_comp_assoc _ (singleObjXSelf Z 0 (Δ R).X₁).hom]
    exact congrArg ((L AddCommGrpCat.{u+1}).map
      (singleObjXSelf Z 0 (Δ R).X₁).hom ≫ ·) (lift_natural g he).symm
  · exact ((L AddCommGrpCat.{u+1}).map_isZero (isZero_single_obj_X Z 0 (Δ R).X₁ i hi)).eq_of_src _ _

variable [PreservesFiniteLimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]
  [PreservesFiniteColimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)

/-- Paper: Complete II.3.8.4.1, p. 211. At every precision the action on
constants is the derived map of the first term of the residue sequence. -/
theorem along_constants (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    (red r).map (along g (sourceMap g o.gen)) = formalConstants o hp g r := by
  have := GenericZero.lift_pow (B := S) P.obj.prism o.ideal_eq hp.bijective r
  apply (cancel_mono ((red r).map (GenericZero.lift (p := p) (R := S) o.ideal_eq))).mp
  erw [← Functor.map_comp, generic_square g o.ideal_eq _ _ (source_square g o.ideal_eq),
    Functor.map_comp, along_generic g hp r, formalConstants_lift]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
