module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent

/-!
# Frobenius on the crystalline projection

Complete II.3.8.2.1, display (II.3.8.2.3), p. 208. We treat the first
comparison arrow, with the given prismatic Frobenius on the geometric twist.
For a chosen model of the source the input is a specified semilinear action
and a proof that the identification of that model respects the action.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u

section Comparison

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q)
  [(Under.map a).op.IsCocontinuous (testTopology Q) (testTopology P)]
  {U : PadicFormalTarget P} {V : PadicFormalTarget Q}
  {K : DerivedCategory (ModuleCat.{u+1} P.obj.carrier)}
local notation "σ" => DeltaRing.frobenius l P.obj.carrier
local notation "τ" => DeltaRing.frobenius l Q.obj.carrier

private theorem compare_frob (g : V ⟶ bc a U) (α : RGammaDelta P U ≅ K)
    (F : K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K)
    (e : α.hom ≫ F = deltaFrob P U ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map α.hom)
    (r : (ext a).obj K ⟶ RGammaDelta Q V)
    (hr : (ext a).map α.hom ≫ r = rawBC a U ≫ deltaPullback Q g) :
    Semilinear.extend a.hom.toRingHom σ τ (prism_frob_square a) F ≫
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map r = r ≫ deltaFrob Q V := by
  let T := (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory
  have h : (ext a).map α.hom ≫ Semilinear.extend a.hom.toRingHom σ τ (prism_frob_square a) F =
      Semilinear.extend a.hom.toRingHom σ τ (prism_frob_square a) (deltaFrob P U) ≫
      T.map ((ext a).map α.hom) :=
    Semilinear.extend_map _ _ _ _ _ _ _ e
  apply (cancel_epi ((ext a).map α.hom)).mp
  erw [← Category.assoc, h, Category.assoc, ← T.map_comp, hr, T.map_comp,
    ← Category.assoc, rawBC_frob, ← Category.assoc _ r, hr,
    Category.assoc (rawBC a U) (deltaFrob Q (bc a U)),
    Category.assoc (rawBC a U) (deltaPullback Q g)]
  exact congrArg (rawBC a U ≫ ·) (deltaPullback_frob Q g).symm

end Comparison

variable (p : Nat.Primes)
local instance projectionFrobPrime : Fact p.val.Prime := ⟨p.property⟩

section Projection
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π" => crystallineProjection p N
local notation "σ" => DeltaRing.frobenius p.val (PrismCat.carrier (ObjectProperty.FullSubcategory.obj 𝐏))
local notation "τ" => DeltaRing.frobenius p.val (PrismCat.carrier (ObjectProperty.FullSubcategory.obj 𝐐))
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))

/-- Paper: Complete II.3.8.2.1, p. 208. Given an independently specified
action on the model and an equivariant identification, the global projection
intertwines its scalar extension with Frobenius on the geometric twist. -/
theorem globalProjectionComparison_frob_of_intertwines [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)]
    {K : DerivedCategory (ModuleCat.{u+1} (CompletedBase G p))}
    (α : RGammaDelta 𝐏 (adamsOver p N f) ≅ K)
    (F : K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K)
    (e : α.hom ≫ F = deltaFrob 𝐏 (adamsOver p N f) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map α.hom) :
    Semilinear.extend (π).hom.toRingHom σ τ (prism_frob_square π) F ≫
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map
        (globalProjectionComparison p N f α).hom =
    (globalProjectionComparison p N f α).hom ≫ deltaFrob 𝐐 𝐓 :=
  compare_frob π (adamsTwistIso p N f).inv α F e _ (globalProjectionComparison_factor p N f α)

/-- Paper: Complete II.3.8.2.1, p. 208. For the prismatic source itself
the global projection respects the two actual prism Frobenii. -/
theorem globalProjectionComparison_frob [Smooth f]
    [(Under.map π).op.IsCocontinuous (testTopology 𝐐) (testTopology 𝐏)] :
    Semilinear.extend (π).hom.toRingHom σ τ (prism_frob_square π)
        (deltaFrob 𝐏 (adamsOver p N f)) ≫
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map
        (globalProjectionComparison p N f (Iso.refl _)).hom =
    (globalProjectionComparison p N f (Iso.refl _)).hom ≫ deltaFrob 𝐐 𝐓 := by
  apply globalProjectionComparison_frob_of_intertwines
  rw [Iso.refl_hom, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

end Projection
end Masullo.ADIV.PrimeComparison.Prismatic
