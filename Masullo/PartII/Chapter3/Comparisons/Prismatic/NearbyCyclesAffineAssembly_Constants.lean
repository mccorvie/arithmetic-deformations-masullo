module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Completion

/-!
# Generic restriction of the tilted constants

Complete, Theorem II.3.8.4.1, p. 211. Extend the generic action on the tilted
constants to formal maps and compare it with the algebraic action.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
section Constants

open GenericNatural

variable {R S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (o : P.obj.prism.Orientation)

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)

/-- Compare tilted constants with the generic fibre using only the generic lift. -/
@[expose] def constantsIso (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (r : ℕ) :
    (red r).obj (ResidueFibre.constants p R o.gen) ≅
      EtaleCoefficients.value (fibre p.val (CommRingCat.of R)) (p.val ^ r) :=
  have := GenericZero.lift_pow (B := R) P.obj.prism o.ideal_eq hp.bijective r
  asIso ((red r).map (GenericZero.lift o.ideal_eq)) ≪≫
    (etaleComparison P.obj.prism R hp.bijective r).symm

/-- The generic restriction on the tilted constants for an arbitrary formal arrow. -/
def formalConstants (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (r : ℕ) :
    (red r).obj (ResidueFibre.constants p R o.gen) ⟶
      (red r).obj (ResidueFibre.constants p S o.gen) :=
  (constantsIso o hp R r).hom ≫ formalMap g r ≫ (constantsIso o hp S r).inv

theorem formalConstants_spec (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (r : ℕ) :
    (constantsIso o hp R r).hom ≫ formalMap g r =
      formalConstants o hp g r ≫ (constantsIso o hp S r).hom := by
  rw [formalConstants, assoc, assoc, Iso.inv_hom_id, comp_id]

theorem formalConstants_algebra (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (f : R ⟶ S) (r : ℕ) :
    formalConstants o hp ((models P).map f.op) r =
      constantsMap P.obj.prism o.ideal_eq hp.bijective f r := by
  change (constantsIso o hp R r).hom ≫ formalMap ((models P).map f.op) r ≫
    (constantsIso o hp S r).inv = _
  rw [formalMap_algebra f, ← assoc, Iso.comp_inv_eq]
  simp only [constantsIso, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  rw [← cancel_mono (etaleComparison P.obj.prism S hp.bijective r).hom,
    assoc _ (etaleMap _ _ _), etaleComparison_natural, assoc, Iso.inv_hom_id_assoc,
    assoc, assoc, Iso.inv_hom_id, comp_id, constantsMap_lift]

theorem formalConstants_one (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (r : ℕ) :
    constantsOne P.obj.prism R o.ideal_eq hp.bijective r ≫ formalConstants o hp g r =
      constantsOne P.obj.prism S o.ideal_eq hp.bijective r := by
  have q (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) :
      constantsOne P.obj.prism A o.ideal_eq hp.bijective r ≫ (constantsIso o hp A r).hom =
        etaleOne P.obj.prism A r := by
    rw [constantsIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, ← assoc, constantsOne_lift,
      ← etaleComparison_one P.obj.prism A hp.bijective, assoc, Iso.hom_inv_id, comp_id]
  rw [formalConstants, ← assoc, q, ← assoc, formalMap_one, ← q, assoc, Iso.hom_inv_id, comp_id]

theorem formalConstants_comp (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P T ⟶ target P S) (f : target P S ⟶ target P R) (r : ℕ) :
    formalConstants o hp (g ≫ f) r = formalConstants o hp f r ≫ formalConstants o hp g r := by
  simp only [formalConstants, formalMap_comp, assoc, Iso.inv_hom_id_assoc]

end Constants

end Masullo.Foundations.PrismaticSite.NearbyAssembly
