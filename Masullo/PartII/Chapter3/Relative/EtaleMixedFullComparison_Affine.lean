module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Derived
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalTotal_Chart

/-!
# Affine crystalline sections in the actual inverse system
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open AffineCris
attribute [local instance] CrisNerve.finiteType ModuleCat.hasLimitsOfShape

variable (C a n) (W : Chart (fibreStructure f C))
local notation "M" => Functor.obj (fibreInclusion f C) W
local notation "Dn" => truncation (baseEnvelope C (SimplexCategory.len a)) n
local notation "B" => CrisNerve.base M a n

private theorem transfer {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {U V W T : C} (α : V ≅ W) (c : W ⟶ T) (r : U ⟶ T)
    (h : ∃! e : Q.obj U ≅ Q.obj W, e.hom ≫ Q.map c = Q.map r) :
    ∃! e : Q.obj U ≅ Q.obj V, e.hom ≫ Q.map (α.hom ≫ c) = Q.map r := by
  obtain ⟨e, he, hu⟩ := h
  refine ⟨e ≪≫ (Q.mapIso α).symm, ?_, fun z hz => ?_⟩
  · dsimp only
    rw [Iso.trans_hom, Q.map_comp, Category.assoc, ← Category.assoc (Q.mapIso α).symm.hom]
    simpa only [Iso.symm_hom, Functor.mapIso_inv, ← Q.map_comp, Iso.inv_hom_id,
      Q.map_id, Category.id_comp] using he
  · have hz₁ : z ≪≫ Q.mapIso α = e := hu _ (by
      dsimp only
      rw [Iso.trans_hom, Category.assoc]
      exact (congrArg (z.hom ≫ ·) (Q.map_comp _ _).symm).trans hz)
    rw [← hz₁, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- On each affine chart, the lifted alternating complex consists of
structure-module sections on the given polynomial crystalline nerve. -/
@[expose] def chartNerveIso :
    ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex (.up ℕ)).obj
        ((AlternatingRoof.diagram f C a n).obj W) ≅
      (cechAlexander _).obj (CrisNerve.sections M a n) :=
  HorizontalTotal.liftCechIso (A := SpecialDiagonal.truncation
    (baseEnvelope C a.len) n) (AlternatingRoof.fibreNerve f C a n W)

/-- Paper: Complete II.3.5.2.2, p. 189, GB Proposition 5.2.1, p. 28.
The chart value used to form the tower computes the derived sections
of the structure sheaf on the small affine crystalline site. The
augmentation equation fixes the comparison for every injective resolution. -/
theorem chart_crystalline (I : InjectiveResolution (structureModule B).sheaf) :
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u+1} Dn) ⋙ DerivedCategory.Q
    let E := evaluate (CrisNerve.site M a n)
    let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let c := ordinaryEdge (CrisNerve.site M a n) I
    let r := sectionEdge (derivedSections I) K (restriction (CrisNerve.site M a n) I)
    ∃! e : Q.obj (derivedSections I) ≅ Q.obj
        (((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex (.up ℕ)).obj
          ((AlternatingRoof.diagram f C a n).obj W)),
      e.hom ≫ Q.map ((chartNerveIso f C a n W).hom ≫ c) = Q.map r := by
  intro F E K c r
  have h := structure_isCrystal B
  exact transfer F (chartNerveIso f C a n W) c r
    (chaoticH (CrisNerve.present M a n) (CrisNerve.present_surjective M a n)
      (structureModule B) (fun _ _ t _ ↦ h t) (crystal_vanishingLimOne _ _ _ h) I)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
