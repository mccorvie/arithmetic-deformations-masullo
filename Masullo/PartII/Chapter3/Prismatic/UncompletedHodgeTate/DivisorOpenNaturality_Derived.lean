module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Sheaves
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Spectral
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorBoundedBelow
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusExactSquare
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection

/-! # Étale hypercohomology of all smooth schemes at once

Complete, Part II, §II.3.1.3, p. 176. A bounded below complex of étale sheaves on all smooth schemes
restricts to the small étale site of each of them. Its hypercohomology on `Y` is the derived functor
of sections over `Y`, so it is a contravariant functor of `Y` for arbitrary morphisms. The
truncation filtration is respected.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory
open Masullo.PartII.Chapter2 (globalSections derivedGlobalSections)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Truncation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

private theorem image_of_epi {X Y Z : B} (p : X ⟶ Y) (m : Y ⟶ Z) [Epi p] [Mono m] :
    imageSubobject (p ≫ m) = Subobject.mk m := by
  have h : imageSubobject (p ≫ m) = imageSubobject m := by
    apply le_antisymm (imageSubobject_comp_le p m)
    have : IsIso (Subobject.ofLE _ _ (imageSubobject_comp_le p m)) := by
      have : Epi (Subobject.ofLE _ _ (imageSubobject_comp_le p m)) := inferInstance
      exact isIso_of_mono_of_epi _
    exact Subobject.le_of_comm
      (CategoryTheory.inv (Subobject.ofLE _ _ (imageSubobject_comp_le p m))) (by
        rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow])
  rw [h, imageSubobject_mono]

private theorem mk_image {X Y Z : B} (f : X ⟶ Y) (e : Y ⟶ Z) [IsIso e] :
    Subobject.mk ((imageSubobject f).arrow ≫ e) = imageSubobject (f ≫ e) := by
  rw [← image_of_epi (factorThruImageSubobject f), ← Category.assoc, imageSubobject_arrow_comp]

private theorem exact_truncation (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : Plus A) (m : ℤ) :
    ∃ e : F.mapDerivedCategoryPlus.obj ((Plus.TStructure.t.truncLT m).obj K) ≅
        (Plus.TStructure.t.truncLT m).obj (F.mapDerivedCategoryPlus.obj K),
      F.mapDerivedCategoryPlus.map ((Plus.TStructure.t.truncLTι m).app K) =
        e.hom ≫ (Plus.TStructure.t.truncLTι m).app (F.mapDerivedCategoryPlus.obj K) := by
  let T := F.mapDerivedCategoryPlus
  let t := Plus.TStructure.t (C := A)
  let t' := Plus.TStructure.t (C := B)
  have h₁ : (T.obj ((t.truncLT m).obj K)).IsLE (m - 1) := by
    rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    intro i hi
    have : (Plus.ι.obj ((t.truncLT m).obj K)).IsLE (m - 1) :=
      (Plus.isLE_ι_obj_iff _ _).mpr (t.isLE_truncLT_obj _ _ _)
    exact (F.map_isZero ((DerivedCategory.isLE_iff _ _).1 this i hi)).of_iso
      ((Stacks.Homology.derivedHomologyIso F i).app _)
  have h₂ : (T.obj ((t.truncGE m).obj K)).IsGE m :=
    F.isGE_mapDerivedCategoryPlus_obj _ m (t.isGE_truncGE_obj _ _ _)
  obtain ⟨e, he⟩ := t'.triangle_iso_exists
    (T.map_distinguished _ (t.triangleLTGE_distinguished m K))
    (t'.triangleLTGE_distinguished m (T.obj K)) (Iso.refl _) (m - 1) m h₁ h₂
    (t'.isLE_truncLT_obj _ _ _) (t'.isGE_truncGE_obj _ _ _)
  refine ⟨Pretriangulated.Triangle.π₁.mapIso e, ?_⟩
  have h := e.hom.comm₁
  rw [he] at h
  exact (Category.comp_id _).symm.trans h

end Truncation

variable {k : Type} [CommRing k] {C : Type 1} [Category.{0} C]
  (ι : C ⥤ (smoothOver k).FullSubcategory) (R : Type) [CommRing R]

local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver k)
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k

/-- Paper: Complete §II.3.1.3, p. 176. The sections of a sheaf on all smooth schemes, as a
contravariant functor on a category of smooth schemes. -/
@[expose] def diagramSections : Sheaf J V ⥤ (Cᵒᵖ ⥤ V) :=
  sheafToPresheaf J V ⋙ (Functor.whiskeringLeft _ _ V).obj ι.op

/-- Paper: Complete §II.3.1.3, p. 176. Sections are left exact. -/
instance instDiagramSectionsLimits : PreservesFiniteLimits (diagramSections ι R) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J V ⋙
    (Functor.whiskeringLeft _ _ V).obj ι.op))

/-- Paper: Complete §II.3.1.3, p. 176. Sections are additive. -/
instance instDiagramSectionsAdditive : (diagramSections ι R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Paper: Complete §II.3.1.3, p. 176. The hypercohomology groups of a complex of étale sheaves on
all smooth schemes, as a contravariant functor on a category of smooth schemes. -/
@[expose] def hypercohomology (d : ℤ) : Plus (Sheaf J V) ⥤ (Cᵒᵖ ⥤ V) :=
  (diagramSections ι R).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ d

/-- Paper: Complete §II.3.1.3, p. 176. The étale hypercohomology on `Y` of a complex of étale sheaves
on all smooth schemes: restrict to the small étale site of `Y` and take derived global sections. -/
@[expose] def etaleCohomology (Y : Sm) (d : ℤ) : Plus (Sheaf J V) ⥤ V :=
  (restrictSheaf Y R).mapDerivedCategoryPlus ⋙
    derivedGlobalSections R (Scheme.AffineEtale.topology Y.obj.left) ⋙ Plus.homologyFunctor _ d

/-- Paper: Complete §II.3.1.3, p. 176. The value of the hypercohomology functor at `Y` is the
hypercohomology on the small étale site of `Y`. -/
@[expose] def hypercohomologyIso (c : C) (d : ℤ) :
    hypercohomology ι R d ⋙ (evaluation _ V).obj (op c) ≅ etaleCohomology R (ι.obj c) d :=
  let E := (evaluation Cᵒᵖ V).obj (op c)
  let e : diagramSections ι R ⋙ E ≅ restrictSheaf (ι.obj c) R ⋙
    globalSections R (Scheme.AffineEtale.topology (ι.obj c).obj.left) := sectionsAtIso (ι.obj c) R
  (Functor.isoWhiskerLeft ((diagramSections ι R).rightDerivedFunctorPlus ⋙ Plus.ι)
      (Stacks.Homology.derivedHomologyIso E d)).symm ≪≫
    Functor.isoWhiskerRight (Functor.rightDerivedFunctorPlusExactSquareIso e (fun I hI => by
      have := (restrictSheaf (ι.obj c) R).injective_obj_of_injective hI
      exact Functor.rightAcyclic_of_injective _ _)) (Plus.homologyFunctor V d)

/-- Paper: Complete §II.3.1.3, p. 176. The value of the hypercohomology functor at `Y`, computed by
any complex on the small étale site of `Y` isomorphic to the restriction. -/
@[expose] def hypercohomologyAt (c : C) (d : ℤ) {K : Plus (Sheaf J V)}
    {L : Plus (Sheaf (Scheme.AffineEtale.topology (ι.obj c).obj.left) V)}
    (e : (restrictSheaf (ι.obj c) R).mapDerivedCategoryPlus.obj K ≅ L) :
    ((hypercohomology ι R d).obj K).obj (op c) ≅
      (Plus.homologyFunctor _ d).obj ((derivedGlobalSections R _).obj L) :=
  (hypercohomologyIso ι R c d).app K ≪≫
    (derivedGlobalSections R _ ⋙ Plus.homologyFunctor _ d).mapIso e

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. At each smooth scheme, the truncation filtration
on the hypercohomology functor is the truncation filtration on the hypercohomology of the small étale
site. -/
theorem hypercohomology_step (c : C) (K : Plus (Sheaf J V))
    (L : Plus (Sheaf (Scheme.AffineEtale.topology (ι.obj c).obj.left) V))
    (e : (restrictSheaf (ι.obj c) R).mapDerivedCategoryPlus.obj K ≅ L) (d i : ℕ) :
    imageSubobject ((show Subobject ((hypercohomology ι R d).obj K) from
        truncationStep (diagramSections ι R) K d i).arrow.app (op c) ≫
      (hypercohomologyAt ι R c d e).hom) =
    truncationStep (globalSections R (Scheme.AffineEtale.topology (ι.obj c).obj.left)) L d i := by
  let t := Plus.TStructure.t (C := Sheaf J V)
  let j := Scheme.AffineEtale.topology (ι.obj c).obj.left
  let t' := Plus.TStructure.t (C := Sheaf j V)
  let m : ℤ := (d : ℤ) + 1 - i
  let F := (restrictSheaf (ι.obj c) R).mapDerivedCategoryPlus
  let H := derivedGlobalSections R j ⋙ Plus.homologyFunctor _ (d : ℤ)
  let φ := (hypercohomology ι R d).map ((t.truncLTι m).app K)
  let α := hypercohomologyIso ι R c d
  obtain ⟨a, ha⟩ := exact_truncation (restrictSheaf (ι.obj c) R) K m
  have h₁ : φ.app (op c) ≫ α.hom.app K ≫ H.map e.hom =
      (α.app _ ≪≫ H.mapIso (a ≪≫ (t'.truncLT m).mapIso e)).hom ≫ H.map ((t'.truncLTι m).app L) := by
    have h₂ := α.hom.naturality ((t.truncLTι m).app K)
    have h₃ : H.map (F.map ((t.truncLTι m).app K)) ≫ H.map e.hom =
        H.map (a.hom ≫ (t'.truncLT m).map e.hom) ≫ H.map ((t'.truncLTι m).app L) := by
      rw [← H.map_comp, ← H.map_comp, ha, Category.assoc, Category.assoc]
      exact congrArg (fun x => H.map (a.hom ≫ x)) ((t'.truncLTι m).naturality e.hom).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ H.map e.hom) h₂).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (fun x => α.hom.app _ ≫ x) h₃
  have h₄ : (factorThruImageSubobject φ).app (op c) ≫ (imageSubobject φ).arrow.app (op c) =
      φ.app (op c) := NatTrans.congr_app (imageSubobject_arrow_comp φ) (op c)
  have h₅ : Epi ((factorThruImageSubobject φ).app (op c)) := inferInstance
  have h₆ : Mono ((imageSubobject φ).arrow.app (op c)) := inferInstance
  let β := hypercohomologyAt ι R c d e
  have h₇ : Mono ((imageSubobject φ).arrow.app (op c) ≫ β.hom) := mono_comp _ _
  have h₈ := @image_of_epi _ _ _ _ _ _ ((factorThruImageSubobject φ).app (op c)) _ h₅ h₇
  have h₉ : (factorThruImageSubobject φ).app (op c) ≫ (imageSubobject φ).arrow.app (op c) ≫
      β.hom = (α.app _ ≪≫ H.mapIso (a ≪≫ (t'.truncLT m).mapIso e)).hom ≫
        H.map ((t'.truncLTι m).app L) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ β.hom) h₄).trans h₁)
  refine (@imageSubobject_mono _ _ _ _ _ h₇).trans (h₈.symm.trans ?_)
  exact (congrArg (fun x => imageSubobject x) h₉).trans (imageSubobject_iso_comp _ _)

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
