module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineAdamsFrobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius

/-!
# Frobenius on the primewise projection
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti DerivedCategory
open Masullo.Foundations.PrismaticSite Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard instCocontinuous_of_bs_3_12

universe u

section

private theorem transport_action {B S : Type u} [CommRing B] [CommRing S]
    (q : B →+* S) (σ σ₁ : B →+* B) (τ : S →+* S) (e : σ = σ₁)
    (h : q.comp σ = τ.comp q) (h₁ : q.comp σ₁ = τ.comp q)
    {X Y : DerivedCategory (ModuleCat.{u+1} B)}
    (a : X ⟶ Y) (x : X ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj X)
    (y : Y ⟶ (ModuleCat.restrictScalars.{u+1} σ₁).mapDerivedCategory.obj Y)
    (w : a ≫ y = (x ≫ (NatTrans.mapDerivedCategory
      (ModuleCat.restrictScalarsCongr.{u,u,u+1} e).hom).app X) ≫
        (ModuleCat.restrictScalars.{u+1} σ₁).mapDerivedCategory.map a) :
    ∃ z : Y ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj Y,
      a ≫ z = x ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map a ∧
      Semilinear.extend q σ₁ τ h₁ y = Semilinear.extend q σ τ h z := by
  subst σ₁
  have he : NatTrans.mapDerivedCategory
      (ModuleCat.restrictScalarsCongr.{u,u,u+1} (rfl : σ = σ)).hom = 𝟙
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory := by
    refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso (ModuleCat.{u+1} B) (.up ℤ))
      fun K => ?_
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    have hi : ((ModuleCat.restrictScalarsCongr.{u,u,u+1} (rfl : σ = σ)).hom.mapHomologicalComplex
        (.up ℤ)).app K = 𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro n
      rfl
    erw [hi, Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  rw [he, NatTrans.id_app, Category.comp_id] at w
  exact ⟨y, w, rfl⟩

end

variable (p : Nat.Primes) {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (J : JointCompletion N) [Smooth f]

local instance firstProjectionPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "π" => crystallineProjection p J.normalization
local notation "𝐐" => crystallineBP p J.normalization
local notation "f̂" => J.structureMap f
local notation "σ" => completedFrobenius p J.normalization
local notation "τ" => DeltaRing.frobenius p.val (PrismCat.carrier (ObjectProperty.FullSubcategory.obj 𝐐))
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p J.normalization) (pullback.snd f̂ (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p J.prism))))

/-- Paper: Complete II.3.8.2.1, p. 208. The first arrow of (II.3.8.2.3)
intertwines the scalar extension of the marked envelope action and the
intrinsic Frobenius on the geometric twist. -/
theorem globalPrimewiseProjection_frobenius :
    Semilinear.extend (π).hom.toRingHom σ τ
        (by rw [← completedBP_frobenius p J.normalization]; exact prism_frob_square π)
        (KpBFrobenius f N k p J) ≫
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map
        (globalPrimewiseProjection p f N k J).hom =
    (globalPrimewiseProjection p f N k J).hom ≫ deltaFrob 𝐐 𝐓 := by
  have : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance
  obtain ⟨z, hz, hw⟩ := transport_action (π).hom.toRingHom (prismFrobOnBase p J.normalization)
    σ τ (completedBP_frobenius p J.normalization) (prism_frob_square π)
    (by rw [← completedBP_frobenius p J.normalization]; exact prism_frob_square π)
    (adamsAlphaB f N k p J).hom (deltaFrob _ _) (KpBFrobenius f N k p J)
    (adamsAlphaB_frobenius f N k p J)
  rw [hw, globalPrimewiseProjection_hom, ← globalProjectionComparison_hom]
  exact globalProjectionComparison_frob_of_intertwines p J.normalization f̂
    (adamsAlphaB f N k p J) z hz

end Masullo.ADIV.PrimeComparison.Prismatic
