module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleMatePlusProperBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedDirectImagePasting
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-!
# Pasting a compactification square with proper base change
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

/-- Invertibility of a natural transformation at an isomorphic object. -/
theorem iso_at {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (τ : F ⟶ G) {X Y : C} (e : X ≅ Y) (h : IsIso (τ.app X)) : IsIso (τ.app Y) := by
  have eq : τ.app Y = F.map e.inv ≫ τ.app X ≫ G.map e.hom := by
    rw [← τ.naturality, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp]
  rw [eq]
  infer_instance

end

section
variable {V D S W E T : Scheme.{0}} (y : T ⟶ S) (q : D ⟶ S) (r : E ⟶ T)
  (a : E ⟶ D) (j : V ⟶ D) (k : W ⟶ E) (b : W ⟶ V)
  (m : ℕ) [NeZero m]

private theorem proper_on_image [IsProper q] (ha : IsPullback a r q y)
    (M : DerivedCategory.Plus (EtaleModules.{0,0} (ZMod m) V)) :
    IsIso ((smallEtaleDerivedBaseChangeAb y q r a ha.w.symm).app
      ((smallEtalePushforwardAb j).rightDerivedFunctorPlus.obj
        ((etaleModuleForgetAb.{0,0} (ZMod m) V).mapDerivedCategoryPlus.obj M))) := by
  let K := (etaleModuleDirectImage.{0,0} (ZMod m) j).rightDerivedFunctorPlus.obj M
  have ht : isTorsionPlus.{0,0} (ZMod m) D K := fun _ =>
    isTorsionEtaleModule_of_natCast_eq_zero (ZMod m) m (Nat.pos_of_ne_zero (NeZero.ne m))
      (ZMod.natCast_self m) _
  let e := (Functor.rightDerivedFunctorPlusExactSquareIso
    (etaleModuleDirectImageForgetAbIso (ZMod m) j)
    (rightAcyclic_smallEtalePushforwardAb_etaleModuleForgetAb_obj (ZMod m) j)).app M
  exact iso_at _ e
    (isIso_smallEtaleDerivedBaseChangeAb_app_of_isProper (ZMod m) y q r a ha K ht)

/-- Proper base change for the compactification and base change for
the open immersion imply base change for the composite. -/
theorem paste_proper [IsProper q] (ha : IsPullback a r q y) (hb : IsPullback b k j a)
    (f : V ⟶ S) (hf : f = j ≫ q) (p : W ⟶ T) (hp : p = k ≫ r) (e : p ≫ y = b ≫ f)
    (M : DerivedCategory.Plus (EtaleModules.{0,0} (ZMod m) V))
    (h : IsIso ((smallEtaleDerivedBaseChangeAb a j k b hb.w.symm).app
      ((etaleModuleForgetAb.{0,0} (ZMod m) V).mapDerivedCategoryPlus.obj M))) :
    IsIso ((smallEtaleDerivedBaseChangeAb y f p b e).app
      ((etaleModuleForgetAb.{0,0} (ZMod m) V).mapDerivedCategoryPlus.obj M)) := by
  have := proper_on_image y q r a j m ha M
  rw [smallEtaleDerivedBaseChangeAb_eq_derivedVPaste_app y q r a j k b ha.w.symm hb.w.symm
    f hf p hp e]
  infer_instance

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
