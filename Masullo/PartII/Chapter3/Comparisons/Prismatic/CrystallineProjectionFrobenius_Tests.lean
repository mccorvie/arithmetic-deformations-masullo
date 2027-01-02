module

public import Masullo.Foundations.PrismaticSite.BaseChange
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius_Action

/-!
# Semilinear restriction to test prisms

As for restriction of points in BaseChange.Scalars, precomposition commutes with
restriction of scalars by the pre/post identity for limits.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Restrict
variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q)
  [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]
  (R S : Type (u+1)) [CommRing R] [CommRing S] (σ : R →+* S) (H : Under P ⥤ Type u)
  {M : Sheaf (onElements H (testTopology P)) (ModuleCat.{u+1} S)}
  {N : Sheaf (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.{u+1} S)}
  (v : (restrictTests f S H).obj M ⟶ N)

private theorem resTransfer_tests :
    resTransfer (onElements H (testTopology P)) R S σ M ≫ transferZero _ _ (restrictTests f R H)
        (preTests f R H)
        (M := (sheafCompose (onElements H (testTopology P)) (ModuleCat.restrictScalars.{u+1} σ)).obj M)
        ((sheafCompose (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.restrictScalars.{u+1} σ)).map v) =
      transferZero (globalSections S (onElements H (testTopology P)) ⋙ (ModuleCat.restrictScalars.{u+1} σ))
        (globalSections S (onElements (Under.map f ⋙ H) (testTopology Q)) ⋙ (ModuleCat.restrictScalars.{u+1} σ))
        (restrictTests f S H) (Functor.whiskerRight (preTests f S H) (ModuleCat.restrictScalars.{u+1} σ)) v ≫
      resTransfer (onElements (Under.map f ⋙ H) (testTopology Q)) R S σ N := by
  have e : (restrictLimit (onElements H (testTopology P)) R S σ).hom ≫
        Functor.whiskerLeft (sheafCompose (onElements H (testTopology P)) (ModuleCat.restrictScalars.{u+1} σ))
        (preTests f R H) =
      Functor.whiskerRight (preTests f S H) (ModuleCat.restrictScalars.{u+1} σ) ≫
        Functor.whiskerLeft (restrictTests f S H) (restrictLimit (onElements (Under.map f ⋙ H) (testTopology Q)) R S σ).hom := by
    apply NatTrans.ext
    funext X
    exact (limit.pre_post (reindex (Under.map f) H).op X.obj (ModuleCat.restrictScalars.{u+1} σ)).symm
  unfold resTransfer
  erw [← transferZero_comp, ← transferZero_comp, e, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

private theorem resSections_tests :
    transferZero _ _ (restrictTests f R H) (preTests f R H)
        (M := (sheafCompose (onElements H (testTopology P)) (ModuleCat.restrictScalars.{u+1} σ)).obj M)
        ((sheafCompose (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.restrictScalars.{u+1} σ)).map v) ≫
      resSections (onElements (Under.map f ⋙ H) (testTopology Q)) R S σ N =
    resSections (onElements H (testTopology P)) R S σ M ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map
      (transferZero _ _ (restrictTests f S H) (preTests f S H) v) := by
  unfold resSections
  apply (cancel_epi (resTransfer (onElements H (testTopology P)) R S σ M)).mp
  erw [← Category.assoc, resTransfer_tests f R S σ H v, Category.assoc,
    IsIso.hom_inv_id_assoc, Category.assoc (inv _), IsIso.hom_inv_id_assoc]
  exact transferZero_postDerived _ _ _ _ _ _

variable (B : Under P ⥤ ModuleCat.{u+1} S) {D : Under P ⥤ ModuleCat.{u+1} R}
  (τ : D ⟶ B ⋙ ModuleCat.restrictScalars.{u+1} σ)
local notation "𝓥" => Functor.whiskerLeft (Under.map f) τ

private theorem pasteRight {I E E' : Type*} [Category* I] [Category* E] [Category* E']
    (V : E ⥤ E') {A A' : I ⥤ E'} {M N T : I ⥤ E}
    (u : A ⟶ A') (v : A' ⟶ N ⋙ V) (d : A ⟶ M ⋙ V)
    (a : M ⟶ N) (b : N ⟶ T) (c : M ⟶ T)
    (h : u ≫ v = d ≫ Functor.whiskerRight a V) (k : a ≫ b = c) :
    u ≫ v ≫ Functor.whiskerRight b V = d ≫ Functor.whiskerRight c V := by
  rw [← Category.assoc, h, Category.assoc, ← Functor.whiskerRight_comp, k]

/-- Sheafification of a semilinear coefficient map commutes with restriction of tests. -/
theorem scalarCoeff_tests :
    (testCoefficients f R H D).hom ≫ scalarCoeff (testTopology Q) R S σ (Under.map f ⋙ B) 𝓥 (Under.map f ⋙ H) =
      (restrictTests f R H).map (scalarCoeff (testTopology P) R S σ B τ H) ≫
        (sheafCompose (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.restrictScalars.{u+1} σ)).map (testCoefficients f S H B).hom := by
  let a := testCoefficients f R H D
  let b := (sheafCompose (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.restrictScalars.{u+1} σ)).mapIso (testCoefficients f S H B)
  suffices scalarCoeff (testTopology Q) R S σ (Under.map f ⋙ B) 𝓥 (Under.map f ⋙ H) ≫ b.inv =
      a.inv ≫ (restrictTests f R H).map (scalarCoeff (testTopology P) R S σ B τ H) by
    change a.hom ≫ _ = _ ≫ b.hom
    erw [← cancel_mono b.inv, Category.assoc, this, a.hom_inv_id_assoc,
      Category.assoc, b.hom_inv_id, Category.comp_id]
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _
    ((sheafCompose (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.restrictScalars.{u+1} σ)).obj
      ((restrictTests f S H).obj (onTests (testTopology P) S B H))).property
  change toSheafify (onElements (Under.map f ⋙ H) (testTopology Q)) ((forgetPoint (Under.map f ⋙ H)).leftOp ⋙ Under.map f ⋙ D) ≫
      (scalarCoeff (testTopology Q) R S σ (Under.map f ⋙ B) 𝓥 (Under.map f ⋙ H)).hom ≫
        Functor.whiskerRight (testCoefficients f S H B).inv.hom (ModuleCat.restrictScalars.{u+1} σ) =
    _ ≫ (testCoefficients f R H D).inv.hom ≫
      Functor.whiskerLeft (reindex (Under.map f) H).op (scalarCoeff (testTopology P) R S σ B τ H).hom
  exact (pasteRight (ModuleCat.restrictScalars.{u+1} σ) _ _ _ _ _ _
    (scalarCoeff_unit (testTopology Q) R S σ (Under.map f ⋙ B) 𝓥 (Under.map f ⋙ H))
      (testCoefficients_unit f S H B)).trans
      (pasteCoeff (reindex (Under.map f) H).op _ _ _ _ _
        (testCoefficients_unit f R H D) (scalarCoeff_unit (testTopology P) R S σ B τ H)).symm

/-- Derived restriction of tests commutes with semilinear change of coefficients. -/
theorem scalarSections_tests :
    pullTests f R H D ≫ scalarSections (testTopology Q) R S σ (Under.map f ⋙ B) 𝓥 (Under.map f ⋙ H) =
      scalarSections (testTopology P) R S σ B τ H ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryPlus.map (pullTests f S H B) := by
  unfold scalarSections pullTests
  erw [Category.assoc _ (resSections (onElements H (testTopology P)) R S σ _), ← resSections_tests f R S σ H (testCoefficients f S H B).hom,
    ← Category.assoc, ← Category.assoc _ _ (resSections (onElements (Under.map f ⋙ H) (testTopology Q)) R S σ _)]
  apply congrArg (· ≫ _)
  erw [← transferZero_comp, ← transferZero_comp, CategoryTheory.Functor.id_map,
    scalarCoeff_tests, Category.id_comp]
  have e : Functor.whiskerLeft (restrictTests f R H) (𝟙 (globalSections R (onElements (Under.map f ⋙ H) (testTopology Q)))) =
      𝟙 (restrictTests f R H ⋙ globalSections R (onElements (Under.map f ⋙ H) (testTopology Q))) := rfl
  erw [e, Category.comp_id]
  rfl

end Restrict

section Frobenius
variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)
local notation "A" => P.obj.carrier
local notation "φ" => DeltaRing.frobenius p A

/-- Frobenius of the test rings before passing to pointed tests. -/
@[expose] def frobTests : testModules P ⟶ testModules P ⋙
    ModuleCat.restrictScalars.{u+1} (φ).ulift.{u+1,u+1} where
  app := testFrob P
  naturality T U f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.up (f.right.hom.map_frobenius (ULift.down x)).symm

/-- On the presheaf of full test rings this is the given prism Frobenius. -/
theorem frobTests_pre (X : PadicFormalTarget P) :
    Functor.whiskerLeft (toUnder P X) (frobTests P) = deltaPreFrob P X := rfl

/-- The sheafified coefficient map is the independently defined sheaf Frobenius. -/
theorem frobTests_sheaf (X : PadicFormalTarget P) :
    scalarCoeff (testTopology P) (ULift.{u+1} A) (ULift.{u+1} A) (φ).ulift
      (testModules P) (frobTests P) (points P X) =
      deltaOFrob P X := rfl

/-- The derived scalar transfer for the actual test Frobenius. -/
theorem frobTests_sections (X : PadicFormalTarget P) :
    twistedAction (flatTopology P X) (ULift.{u+1} A) (φ).ulift (deltaO P X) (deltaOFrob P X) =
      Plus.ι.map (scalarSections (testTopology P) (ULift.{u+1} A) (ULift.{u+1} A) (φ).ulift
        (testModules P) (frobTests P) (points P X)) := by
  rw [twistedAction_transfer]
  rfl

/-- Paper: Complete II.3.8.2.1, p. 208. Geometric pullback commutes with
the semilinear Frobenius induced by the test rings. -/
theorem deltaPullback_frob {X Y : PadicFormalTarget P} (g : X ⟶ Y) :
    deltaPullback P g ≫ deltaFrob P X =
      deltaFrob P Y ≫ (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map (deltaPullback P g) := by
  let L := (ModuleCat.restrictScalars.{u+1}
    (ULift.ringEquiv.{u,u+1} (R := A)).symm.toRingHom).mapDerivedCategory
  rw [deltaFrob_def, deltaFrob_def, frobTests_sections, frobTests_sections]
  unfold deltaPullback
  erw [← Category.assoc, ← L.map_comp, ← Plus.ι.map_comp, scalarSections_natural,
    Plus.ι.map_comp, L.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((twistLiftIso P).hom.naturality
    (Plus.ι.map (pullSections (testTopology P) (ULift.{u+1} A) (pointMap g) (testModules P))))

end Frobenius
end Masullo.Foundations.PrismaticSite
