module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalCone
/-!
# Transporting a single complex and the fibre of an endomorphism

Complete II.3.8.4.1, p. 211. Work before localization, with the shift by
minus one in the mapping cocone and the actual zero homotopy.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough

universe u

local notation "Z" => ComplexShape.up ℤ
section Sequence

open ResidueFibre HomComplex Preadditive FixedNatural

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    (L : C ⥤ B) [L.Additive]

local notation "H" => L.mapHomologicalComplex Z

private theorem into_f (s : ShortComplex (CochainComplex C ℤ)) (i : ℤ) :
    (into s).f i = s.f.f i ≫ (mappingCocone.inl s.g).v i i (add_zero _) := by
  rw [← comp_id ((into s).f i), ← mappingCocone.id_X s.g i (i + -1) rfl]
  simp [into, comp_add, ← assoc]

theorem cone_inv_left {M : CochainComplex C ℤ} (d : M ⟶ M) (i : ℤ) :
    (mappingCone.inl ((H).map d)).v i (i + -1) rfl ≫ (mapCone L d).inv.f i =
      L.map ((mappingCone.inl d).v i (i + -1) rfl) := by
  change _ ≫ (mappingCone.mapHomologicalComplexXIso d L (i + -1)).inv ≫ 𝟙 _ = _
  rw [comp_id, mappingCone.mapHomologicalComplexXIso_eq d L (i + -1) i (by lia)]
  simp [mappingCone.mapHomologicalComplexXIso']

theorem cone_inv_right {M : CochainComplex C ℤ} (d : M ⟶ M) (i : ℤ) :
    (mappingCone.inr ((H).map d)).f (i + -1) ≫ (mapCone L d).inv.f i =
      L.map ((mappingCone.inr d).f (i + -1)) := by
  change _ ≫ (mappingCone.mapHomologicalComplexXIso d L (i + -1)).inv ≫ 𝟙 _ = _
  simp [mappingCone.mapHomologicalComplexXIso, mappingCone.mapHomologicalComplexXIso']

private theorem map_into {K M : CochainComplex C ℤ} (a : K ⟶ M) (d : M ⟶ M)
    (h : a ≫ d = 0) :
    (H).map (into (ShortComplex.mk a d h)) ≫ (mapCone L d).hom =
      into ((ShortComplex.mk a d h).map (H)) := by
  rw [← Iso.eq_comp_inv]
  ext i
  erw [Functor.mapHomologicalComplex_map_f, into_f, comp_f, into_f]
  change L.map (a.f i ≫ (mappingCone.inl d).v i (i + -1) rfl ≫ 𝟙 _) =
    (L.map (a.f i) ≫ (mappingCone.inl ((H).map d)).v i (i + -1) rfl ≫ 𝟙 _) ≫
      (mapCone L d).inv.f i
  erw [comp_id, comp_id, assoc, cone_inv_left, L.map_comp]
  rfl

local notation:max "s₁" A:arg => CochainComplex.singleFunctor A 0

/-- Apply an additive functor to the single complex and change its coefficient. -/
@[expose] def singleChange {K : C} {M : B} (x : L.obj K ⟶ M) :
    (H).obj ((s₁ C).obj K) ⟶ (s₁ B).obj M :=
  (singleMapHomologicalComplex L Z 0).hom.app K ≫ (s₁ B).map x

theorem singleChange_comm {K K₁ : C} {M M₁ : B} {x : L.obj K ⟶ M} {y : L.obj K₁ ⟶ M₁}
    (a : K ⟶ K₁) (b : M ⟶ M₁) (h : L.map a ≫ y = x ≫ b) :
    (H).map ((s₁ C).map a) ≫ singleChange L y = singleChange L x ≫ (s₁ B).map b := by
  have n := (singleMapHomologicalComplex L Z 0).hom.naturality a
  dsimp only [Functor.comp_map] at n
  erw [singleChange, singleChange, ← assoc, n, assoc, assoc, ← Functor.map_comp,
    h, Functor.map_comp]

theorem singleChange_zero {K : C} {M : B} (x : L.obj K ⟶ M) :
    (singleChange L x).f 0 = L.map (singleObjXSelf Z 0 K).hom ≫
      x ≫ (singleObjXSelf Z 0 M).inv := by
  erw [singleChange, comp_f, singleMapHomologicalComplex_hom_app_self,
    single_map_f_self, assoc, Iso.inv_hom_id_assoc]

/-- The map of shifted cones, using the same vertical map on both columns. -/
@[expose] def coneChange {K : CochainComplex C ℤ} {M : CochainComplex B ℤ}
    (d : K ⟶ K) (b : M ⟶ M) (y : (H).obj K ⟶ M)
    (hy : (H).map d ≫ y = y ≫ b) :
    (H).obj (mappingCocone d) ⟶ mappingCocone b :=
  (mapCone L d).hom ≫ (mappingCone.map _ _ y y hy)⟦(-1 : ℤ)⟧'

/-- The map associated to the zero composite commutes with restriction. -/
theorem into_change {K M : C} {V W : B}
    (a : K ⟶ M) (d : M ⟶ M) (h : a ≫ d = 0)
    (b : V ⟶ W) (t : W ⟶ W) (k : b ≫ t = 0)
    (x : L.obj K ⟶ V) (y : L.obj M ⟶ W) (hx : L.map a ≫ y = x ≫ b)
    (hy : L.map d ≫ y = y ≫ t) :
    singleChange L x ≫ into ((ShortComplex.mk b t k).map (s₁ B)) =
      (H).map (into ((ShortComplex.mk a d h).map (s₁ C))) ≫
        coneChange L ((s₁ C).map d) ((s₁ B).map t) (singleChange L y)
          (singleChange_comm L d t hy) := by
  let u : (((ShortComplex.mk a d h).map (s₁ C)).map (H)) ⟶
      ((ShortComplex.mk b t k).map (s₁ B)) :=
    { τ₁ := singleChange L x
      τ₂ := singleChange L y
      τ₃ := singleChange L y
      comm₁₂ := (singleChange_comm L a b hx).symm
      comm₂₃ := (singleChange_comm L d t hy).symm }
  erw [coneChange, ← assoc, map_into L ((s₁ C).map a) ((s₁ C).map d)]
  exact (into_natural u).symm

end Sequence

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
