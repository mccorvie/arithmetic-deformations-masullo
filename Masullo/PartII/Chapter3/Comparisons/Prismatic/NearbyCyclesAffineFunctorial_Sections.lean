module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Laurent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Evaluate

/-!
# Cocycles of degree zero

Used for Complete, Theorem II.3.8.4.1, p. 211. An element of degree zero with zero differential in a
complex in non-negative degrees gives a map from a complex concentrated in degree zero. We record how
these maps behave under maps of complexes and additive functors, and how they induce sections of finite
fixed points.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex AlgebraicTopology Simplicial
open ComplexShape (embeddingUpNat)

section Degree

variable {B : Type*} [Category* B] [Abelian B] {K L : CochainComplex B ℕ} {Z Z' : B}

/-- The map from an object in degree zero given by a cocycle of degree zero. -/
@[expose] def zeroSection (K : CochainComplex B ℕ) (a : Z ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0) :
    (singleFunctor B 0).obj Z ⟶ K.extend embeddingUpNat :=
  (singleExt B).inv.app Z ≫ extendMap ((fromSingle₀Equiv K Z).symm ⟨a, h⟩) embeddingUpNat

/-- Every map from an object in degree zero is given by its component of degree zero. -/
theorem zeroSection_eq (g : (CochainComplex.single₀ B).obj Z ⟶ K) (h : g.f 0 ≫ K.d 0 1 = 0) :
    (singleExt B).inv.app Z ≫ extendMap g embeddingUpNat = zeroSection K (g.f 0) h := by
  refine congrArg (fun z => (singleExt B).inv.app Z ≫ extendMap z embeddingUpNat) ?_
  exact ((fromSingle₀Equiv K Z).symm_apply_apply g).symm

theorem zeroSection_f (a : Z ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0) (e : embeddingUpNat.f 0 = (0 : ℤ)) :
    (zeroSection K a h).f 0 =
      (singleObjXSelf (.up ℤ) 0 Z).hom ≫ a ≫ (K.extendXIso embeddingUpNat e).inv := by
  have e₁ := extendSingleIso_inv_f embeddingUpNat Z 0 0 e
  have e₂ := extendMap_f ((fromSingle₀Equiv K Z).symm ⟨a, h⟩) embeddingUpNat e
  have e₃ : ((fromSingle₀Equiv K Z).symm ⟨a, h⟩).f 0 = a := fromSingle₀Equiv_symm_apply_f_zero _ _
  refine (congrArg₂ (· ≫ ·) e₁ e₂).trans ?_
  rw [e₃, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

theorem zeroSection_comp (a : Z ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0) (g : K ⟶ L) (b : Z ⟶ L.X 0)
    (hb : a ≫ g.f 0 = b) (h' : b ≫ L.d 0 1 = 0) :
    zeroSection K a h ≫ extendMap g embeddingUpNat = zeroSection L b h' := by
  have e : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  apply from_single_hom_ext
  rw [comp_f, zeroSection_f a h e, zeroSection_f b h' e, extendMap_f g embeddingUpNat e, ← hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem zeroSection_precomp (s : Z' ⟶ Z) (a : Z ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0) (b : Z' ⟶ K.X 0)
    (hb : s ≫ a = b) (h' : b ≫ K.d 0 1 = 0) :
    (single B (.up ℤ) 0).map s ≫ zeroSection K a h = zeroSection K b h' := by
  have e : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  apply from_single_hom_ext
  rw [comp_f, zeroSection_f a h e, zeroSection_f b h' e, single_map_f_self, ← hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {B' : Type*} [Category* B'] [Abelian B'] (F : B ⥤ B') [F.Additive]

/-- An additive functor maps the section of a cocycle to the section of its image. -/
theorem zeroSection_map (a : Z ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0)
    (h' : F.map a ≫ ((F.mapHomologicalComplex (.up ℕ)).obj K).d 0 1 = 0) :
    (F.mapHomologicalComplex (.up ℤ)).map (zeroSection K a h) ≫
        (mapHomologicalComplexExtendIso F K embeddingUpNat).inv =
      (singleValue F Z).hom ≫ zeroSection ((F.mapHomologicalComplex (.up ℕ)).obj K) (F.map a) h' := by
  have e : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  rw [← Iso.inv_comp_eq]
  apply from_single_hom_ext
  have i₁ : (singleValue F Z).inv.f 0 =
      (singleObjXSelf (.up ℤ) 0 (F.obj Z)).hom ≫ F.map (singleObjXSelf (.up ℤ) 0 Z).inv :=
    singleMapHomologicalComplex_inv_app_self _ _ _ _
  have i₂ := zeroSection_f a h e
  have i₃ := zeroSection_f (K := (F.mapHomologicalComplex (.up ℕ)).obj K) (F.map a) h' e
  have i₄ : (mapHomologicalComplexExtendIso F K embeddingUpNat).inv.f 0 =
      F.map (K.extendXIso embeddingUpNat e).hom ≫
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat e).inv := by
    have h' := mapHomologicalComplexExtendIso_hom_f F K embeddingUpNat e
    rw [← cancel_epi ((mapHomologicalComplexExtendIso F K embeddingUpNat).hom.f 0), ← comp_f,
      Iso.hom_inv_id, h', Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
    rfl
  refine Eq.trans ?_ i₃.symm
  refine (congrArg₂ (· ≫ ·) i₁ (congrArg₂ (· ≫ ·) (congrArg F.map i₂) i₄)).trans ?_
  rw [F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp, ← F.map_comp_assoc
    (K.extendXIso embeddingUpNat e).inv, Iso.inv_hom_id, F.map_id, Category.id_comp]

end Degree

end Masullo.Foundations.PrismaticSite.NearbyRoof

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex AlgebraicTopology Simplicial
open ComplexShape (embeddingUpNat)
open NearbyRoof

universe v

section Mapped

variable {B : Type*} [Category* B] [Abelian B] (F : B ⥤ AddCommGrpCat.{v}) [F.Additive]
  (Y : CosimplicialObject B) {Z : B}

/-- A cocycle of degree zero in the alternating complex of a cosimplicial object, followed by an
additive functor. -/
theorem zeroSection_cochains (a : Z ⟶ Y.obj ⦋0⦌) (h : a ≫ ((alternatingCofaceMapComplex B).obj Y).d 0 1 = 0)
    (h' : F.map a ≫ ((alternatingCofaceMapComplex _).obj
      (((CosimplicialObject.whiskering _ _).obj F).obj Y)).d 0 1 = 0) :
    (F.mapHomologicalComplex (.up ℤ)).map (zeroSection ((alternatingCofaceMapComplex B).obj Y) a h) ≫
        (mappedCochains F Y).hom = (singleValue F Z).hom ≫ zeroSection ((alternatingCofaceMapComplex _).obj
          (((CosimplicialObject.whiskering _ _).obj F).obj Y)) (F.map a) h' := by
  have h₀ : F.map a ≫ ((F.mapHomologicalComplex (.up ℕ)).obj
      ((alternatingCofaceMapComplex B).obj Y)).d 0 1 = 0 :=
    (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_zero _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (zeroSection_map
    (K := (alternatingCofaceMapComplex B).obj Y) F a h h₀)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact zeroSection_comp _ h₀
    ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app Y).hom _
      (Category.comp_id _) h'

end Mapped

section Fibres

variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C] (F : B ⥤ C) [F.Additive]
  {K : CochainComplex B ℤ} {φ : K ⟶ K} {L : CochainComplex C ℤ} {ψ : L ⟶ L}

/-- The map of finite fixed points given by an equivariant map respects invariant sections. -/
theorem mappedFibre_section (c : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ c = c ≫ ψ) (m : ℕ) {Z : CochainComplex B ℤ}
    {Z' : CochainComplex C ℤ} (z : Z ⟶ K) (hz : z ≫ (𝟙 K - φ) = 0)
    (e : Z' ≅ (F.mapHomologicalComplex (.up ℤ)).obj Z) (z' : Z' ⟶ L) (hz' : z' ≫ (𝟙 L - ψ) = 0)
    (he : e.hom ≫ (F.mapHomologicalComplex (.up ℤ)).map z ≫ c = z') :
    (reduceMap m e.hom ≫ (scalarValue F m Z).inv ≫
        (F.mapHomologicalComplex (.up ℤ)).map (finiteSection m z _ hz)) ≫ mappedFibre F c h m =
      finiteSection m z' _ hz' := by
  have h₀ : (F.mapHomologicalComplex (.up ℤ)).map z ≫ (F.mapHomologicalComplex (.up ℤ)).map (𝟙 K - φ) = 0 := by
    rw [← Functor.map_comp, hz, Functor.map_zero]
  have h₁ : ((F.mapHomologicalComplex (.up ℤ)).map z ≫ c) ≫ (𝟙 L - ψ) = 0 := by
    rw [Category.assoc, ← mapped_square F c h, ← Category.assoc, h₀, zero_comp]
  have s := fibreValue_section F m z (𝟙 K - φ) hz h₀
  have t := finiteSection_square m _ h₀ c c (mapped_square F c h) _ h₁ rfl
  have r : (F.mapHomologicalComplex (.up ℤ)).map (finiteSection m z _ hz) ≫ mappedFibre F c h m =
      (scalarValue F m Z).hom ≫ finiteSection m _ _ h₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) s).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) t)))
  rw [Category.assoc, Category.assoc, r, Iso.inv_hom_id_assoc]
  subst he
  exact finiteSection_precomp m e.hom _ _ h₁ hz'

end Fibres

end Masullo.Foundations.PrismaticSite.NearbyLaurent
