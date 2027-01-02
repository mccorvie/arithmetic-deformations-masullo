module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBase
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAdams

/-!
# Affine models under restriction of residue scalars
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {A B : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)}
local notation:max "mP" D:arg => Functor.obj (models P) (op D)
local notation:max "mQ" D:arg => Functor.obj (models Q) (op D)
local notation:max "pMap" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
local notation:max "qMap" f:arg => CategoryTheory.Functor.map (models Q) (Quiver.Hom.op f)

open Masullo.ADIV.PrimeComparison.Prismatic

/-- Restriction of the residue algebra of an affine model. -/
@[expose] def restrictAlg (A : CommAlgCat.{u} S) : CommAlgCat.{u} R :=
  letI := ((algebraMap S A).comp (residueMap a)).toAlgebra
  CommAlgCat.of R A

@[expose] def restrictMap (f : A ⟶ B) : restrictAlg a A ⟶ restrictAlg a B :=
  CommAlgCat.ofHom (X := restrictAlg a A) (Y := restrictAlg a B)
    { f.hom.toRingHom with commutes' := fun t => f.hom.commutes (residueMap a t) }

theorem affine_square (A : CommAlgCat.{u} S) (n : ℕ) :
    IsPullback (modelFst A n) (((forgetBase a).obj (mQ A)).proj n)
      (Spec.map (CommRingCat.ofHom (algebraMap R (restrictAlg a A)))) (baseMap P n) := by
  have h := (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap S A)))
    (baseMap Q n)).paste_vert (residue_square a n)
  rw [← Spec.map_comp] at h
  exact h

/-- Changing the residue base commutes with passage to the formal spectrum. -/
@[expose] def affineIso (A : CommAlgCat.{u} S) :
    (forgetBase a).obj (mQ A) ≅ mP (restrictAlg a A) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (restrictAlg a A)))
  have h (n : ℕ) : IsPullback (modelFst (restrictAlg a A) n)
      ((mP (restrictAlg a A)).proj n) f (baseMap P n) :=
    IsPullback.of_hasPullback f (baseMap P n)
  let e := sameFibre (T := (forgetBase a).obj (mQ A)) (W := mP (restrictAlg a A)) f
    (modelFst A) (modelFst (restrictAlg a A)) (affine_square a A) h
    (modelFst_step (T := A)) (modelFst_step (T := restrictAlg a A))
  let i := sameFibre (W := (forgetBase a).obj (mQ A)) (T := mP (restrictAlg a A)) f
    (modelFst (restrictAlg a A)) (modelFst A) h (affine_square a A)
    (modelFst_step (T := restrictAlg a A)) (modelFst_step (T := A))
  refine ⟨e, i, PadicFormalTarget.Hom.ext (funext fun n => ?_),
    PadicFormalTarget.Hom.ext (funext fun n => ?_)⟩
  · exact (IsPullback.isoIsPullback _ _ (affine_square a A n) (h n)).hom_inv_id
  · exact (IsPullback.isoIsPullback _ _ (h n) (affine_square a A n)).hom_inv_id

@[reassoc] theorem affineIso_fst (A : CommAlgCat.{u} S) (n : ℕ) :
    ((affineIso a A).hom.app n) ≫ modelFst (restrictAlg a A) n = modelFst A n :=
  IsPullback.isoIsPullback_hom_fst _ _ (affine_square a A n)
    (IsPullback.of_hasPullback _ _)

theorem affineIso_natural (f : A ⟶ B) :
    (forgetBase a).map (qMap f) ≫ (affineIso a A).hom =
      (affineIso a B).hom ≫ pMap (restrictMap a f) := by
  apply models_hom_ext
  intro n
  change ((qMap f).app n ≫ (affineIso a A).hom.app n) ≫ _ =
    ((affineIso a B).hom.app n ≫ (pMap (restrictMap a f)).app n) ≫ _
  erw [assoc, assoc, affineIso_fst a A, models_map_fst f, models_map_fst (restrictMap a f),
    affineIso_fst_assoc a B]
  rfl

@[expose] def extendAlg {D : CommAlgCat.{u} R} (f : restrictAlg a A ⟶ D) :
    CommAlgCat.{u} S :=
  letI := (f.hom.toRingHom.comp (algebraMap S A)).toAlgebra
  CommAlgCat.of S D

@[expose] def extendMap {D : CommAlgCat.{u} R} (f : restrictAlg a A ⟶ D) :
    A ⟶ extendAlg a f :=
  CommAlgCat.ofHom (X := A) (Y := extendAlg a f) { f.hom.toRingHom with commutes' := fun _ => rfl }

theorem restrict_extend {D : CommAlgCat.{u} R} (f : restrictAlg a A ⟶ D) :
    ∃ l : D ⟶ restrictAlg a (extendAlg a f), f ≫ l = restrictMap a (extendMap a f) := by
  let l : D ⟶ restrictAlg a (extendAlg a f) :=
    CommAlgCat.ofHom (X := D) (Y := restrictAlg a (extendAlg a f))
      { RingHom.id D with commutes' := fun r => (f.hom.commutes r).symm }
  exact ⟨l, rfl⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
