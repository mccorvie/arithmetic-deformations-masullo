module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsScalars
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Exact functors on the complexes of cosimplicial objects

Complete, Theorem II.3.7.1.2, p. 202 (setup). An exact functor `V` commutes with the complex of a
cosimplicial object in the derived category (`realizeIso`). The isomorphism is natural
(`realizeIso_naturality`), it is compatible with the projections in degree zero
(`realizeIso_projection`), and for an adjunction `F ⊣ V` of exact functors the termwise unit is
universal in the derived category (`universalMap_strings`).
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat

section Coface

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

variable (C) in
/-- The complex of a cosimplicial object, extended by zero to all degrees. -/
@[expose] def cochains : CosimplicialObject C ⥤ CochainComplex C ℤ :=
  alternatingCofaceMapComplex C ⋙ (emb).extendFunctor C

variable (V : D ⥤ C) [V.Additive]

/-- An additive functor commutes with the alternating sum of the cofaces. -/
@[expose] def cofaceIso (S : CosimplicialObject D) :
    (alternatingCofaceMapComplex C).obj (S ⋙ V) ≅
      (V.mapHomologicalComplex _).obj ((alternatingCofaceMapComplex D).obj S) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i _ rfl
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change V.map ((AlternatingCofaceMapComplex.obj S).d i (i + 1)) =
      (AlternatingCofaceMapComplex.obj (S ⋙ V)).d i (i + 1)
    simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
      AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)

/-- An additive functor commutes with the extended complex of a cosimplicial object. -/
@[expose] def cochainsIso (S : CosimplicialObject D) :
    (cochains C).obj (S ⋙ V) ≅ (V.mapHomologicalComplex _).obj ((cochains D).obj S) :=
  ((emb).extendFunctor C).mapIso (cofaceIso V S) ≪≫
    mapHomologicalComplexExtendIso V ((alternatingCofaceMapComplex D).obj S) emb

private theorem csr_iso_f (S : CosimplicialObject D) {i : ℤ} {n : ℕ} (h : (emb).f n = i) :
    (cochainsIso V S).hom.f i =
      (((alternatingCofaceMapComplex C).obj (S ⋙ V)).extendXIso emb h).hom ≫
        V.map (((alternatingCofaceMapComplex D).obj S).extendXIso emb h).inv := by
  have h₁ : (extendMap (cofaceIso V S).hom emb).f i =
      (((alternatingCofaceMapComplex C).obj (S ⋙ V)).extendXIso emb h).hom ≫
        𝟙 (V.obj (S.obj ⦋n⦌)) ≫ (extendXIso (((V.mapHomologicalComplex _).obj
          ((alternatingCofaceMapComplex D).obj S))) emb h).inv :=
    extendMap_f (cofaceIso V S).hom emb h
  refine (congrArg₂ (· ≫ ·) h₁ (mapHomologicalComplexExtendIso_hom_f V _ emb h)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

private theorem csr_hom_ext {K : CochainComplex C ℕ} {L : CochainComplex C ℤ}
    {f g : K.extend emb ⟶ L} (h : ∀ n : ℕ, f.f ((emb).f n) = g.f ((emb).f n)) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  by_cases hj : ∃ n, (emb).f n = j
  · obtain ⟨n, rfl⟩ := hj
    exact h n
  · exact (K.isZero_extend_X emb j fun n hn => hj ⟨n, hn⟩).eq_of_src _ _

private theorem csr_square {A₁ B₁ : C} {A' B' A'' B'' : D} (V : D ⥤ C) {iA : A₁ ⟶ V.obj A'}
    {iB : B₁ ⟶ V.obj B'} {jB : V.obj B' ⟶ B₁} (h : jB ≫ iB = 𝟙 _) {a : A'' ⟶ A'} {a' : A' ⟶ A''}
    (h' : a' ≫ a = 𝟙 _) (t : A' ⟶ B') (b : B' ⟶ B'') :
    (iA ≫ V.map t ≫ jB) ≫ iB ≫ V.map b = (iA ≫ V.map a') ≫ V.map (a ≫ t ≫ b) := by
  simp only [Category.assoc, reassoc_of% h, ← V.map_comp, reassoc_of% h']

private theorem csr_cancel {A₀ A₁ B₀ B₁ E : C} {i : A₁ ⟶ A₀} {j : B₀ ⟶ B₁} {k : B₁ ⟶ B₀}
    (g : A₀ ⟶ B₀) (h : j ≫ k = 𝟙 _) (b : B₀ ⟶ E) : (i ≫ g ≫ j) ≫ k ≫ b = i ≫ g ≫ b := by
  simp only [Category.assoc, reassoc_of% h]

/-- The comparison of complexes is natural in the cosimplicial object. -/
theorem cochainsIso_naturality {S S' : CosimplicialObject D} (t : S ⟶ S') :
    (cochains C).map (Functor.whiskerRight t V) ≫ (cochainsIso V S').hom =
      (cochainsIso V S).hom ≫ (V.mapHomologicalComplex _).map ((cochains D).map t) := by
  refine csr_hom_ext fun n => ?_
  have h₁ : ((cochains C).map (Functor.whiskerRight t V)).f ((emb).f n) =
      (extendXIso _ emb rfl).hom ≫ V.map (t.app ⦋n⦌) ≫ (extendXIso _ emb rfl).inv :=
    extendMap_f _ emb rfl
  have h₂ : ((cochains D).map t).f ((emb).f n) =
      (extendXIso _ emb rfl).hom ≫ t.app ⦋n⦌ ≫ (extendXIso _ emb rfl).inv :=
    extendMap_f _ emb rfl
  refine (congrArg₂ (· ≫ ·) h₁ (csr_iso_f V S' rfl)).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) (csr_iso_f V S rfl) (congrArg V.map h₂)).symm)
  exact csr_square V (Iso.inv_hom_id _) (Iso.inv_hom_id _) _ _

section Realize

variable [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- The derived functor of an exact functor, on the complex of a cosimplicial object. -/
@[expose] def realizeIso (S : CosimplicialObject D) :
    DerivedCategory.Q.obj ((cochains C).obj (S ⋙ V)) ≅
      V.mapDerivedCategory.obj (DerivedCategory.Q.obj ((cochains D).obj S)) :=
  DerivedCategory.Q.mapIso (cochainsIso V S) ≪≫ (V.mapDerivedCategoryFactors.app _).symm

private theorem csr_nat {K K' E : Type*} [Category* K] [Category* K'] [Category* E] (Q : K ⥤ E)
    {P : K' ⥤ K} {R : K' ⥤ E} (i : P ⋙ Q ⟶ R) {X Y : K} {X' Y' : K'} (a : X ⟶ Y)
    (b : X' ⟶ Y') (x : X ⟶ P.obj X') (y : Y ⟶ P.obj Y') (h : a ≫ y = x ≫ P.map b) :
    Q.map a ≫ Q.map y ≫ i.app Y' = (Q.map x ≫ i.app X') ≫ R.map b := by
  have n := i.naturality b
  rw [Functor.comp_map] at n
  rw [← Q.map_comp_assoc, h, Q.map_comp, Category.assoc, Category.assoc, n]

/-- The realization is natural in the cosimplicial object. -/
theorem realizeIso_naturality {S S' : CosimplicialObject D} (t : S ⟶ S') :
    DerivedCategory.Q.map ((cochains C).map (Functor.whiskerRight t V)) ≫ (realizeIso V S').hom =
      (realizeIso V S).hom ≫
        V.mapDerivedCategory.map (DerivedCategory.Q.map ((cochains D).map t)) :=
  csr_nat DerivedCategory.Q V.mapDerivedCategoryFactors.inv _ _ _ _ (cochainsIso_naturality V t)

variable {V} {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The unit of an adjunction on every term of a cosimplicial object. -/
@[expose] def unitStrings (ad : F ⊣ V) (S : CosimplicialObject C) : S ⟶ (S ⋙ F) ⋙ V where
  app a := ad.unit.app (S.obj a)
  naturality _ _ g := ad.unit.naturality (S.map g)

/-- The unit on every term of a cosimplicial object is universal in the derived category. -/
theorem universalMap_strings (ad : F ⊣ V) (S : CosimplicialObject C) :
    UniversalMap V.mapDerivedCategory
      (DerivedCategory.Q.map ((cochains C).map (unitStrings ad S)) ≫ (realizeIso V (S ⋙ F)).hom) := by
  let x := (cochains C).map (unitStrings ad S) ≫ (cochainsIso V (S ⋙ F)).hom
  have h := universalMap_termwise ad (P := (cochains C).obj S) (R := (cochains D).obj (S ⋙ F)) x
    fun j => by
      by_cases hj : ∃ n, (emb).f n = j
      · obtain ⟨n, rfl⟩ := hj
        have h₁ : ((cochains C).map (unitStrings ad S)).f ((emb).f n) =
            (extendXIso _ emb rfl).hom ≫ ad.unit.app (S.obj ⦋n⦌) ≫
              (extendXIso ((alternatingCofaceMapComplex C).obj ((S ⋙ F) ⋙ V)) emb rfl).inv :=
          extendMap_f _ emb rfl
        have h₂ : x.f ((emb).f n) = (extendXIso _ emb rfl).hom ≫ ad.unit.app (S.obj ⦋n⦌) ≫
            V.map (extendXIso ((alternatingCofaceMapComplex D).obj (S ⋙ F)) emb rfl).inv :=
          (congrArg₂ (· ≫ ·) h₁ (csr_iso_f V (S ⋙ F) rfl)).trans
            (csr_cancel _ (Iso.inv_hom_id _) _)
        exact cast (congrArg (UniversalMap V) h₂.symm)
          (((UniversalMap.unit ad (S.obj ⦋n⦌)).comp_iso
            (extendXIso ((alternatingCofaceMapComplex D).obj (S ⋙ F)) emb rfl).symm).iso_comp
              (extendXIso ((alternatingCofaceMapComplex C).obj S) emb rfl))
      · exact universalMap_zero (isZero_extend_X _ emb j fun n hn => hj ⟨n, hn⟩)
          (isZero_extend_X _ emb j fun n hn => hj ⟨n, hn⟩) _
  refine cast (congrArg (UniversalMap _) ?_) h
  exact (congrArg (· ≫ _) (DerivedCategory.Q.map_comp _ _)).trans (Category.assoc _ _ _)

end Realize

end Coface

section Projection

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The projection in degree zero as a map of complexes. -/
@[expose] def projectionMap {K : CochainComplex C ℕ} {M : C} (g : K.X 0 ⟶ M) :
    K.extend emb ⟶ (single C (.up ℤ) 0).obj M :=
  extendMap ((CochainComplex.toSingle₀Equiv K M).symm g) emb ≫
    (extendSingleIso emb M 0 0 rfl).hom

/-- The value of `projectionMap` in degree zero. -/
theorem projectionMap_zero {K : CochainComplex C ℕ} {M : C} (g : K.X 0 ⟶ M) :
    (projectionMap g).f 0 =
      (extendXIso K emb (i := 0) rfl).hom ≫ g ≫ (singleObjXSelf (.up ℤ) 0 M).inv := by
  have h₁ : (extendMap ((CochainComplex.toSingle₀Equiv K M).symm g) emb).f 0 =
      (extendXIso K emb (i := 0) rfl).hom ≫ g ≫
        (extendXIso ((single _ (.up ℕ) 0).obj M) emb (i := 0) rfl).inv :=
    (extendMap_f _ emb (i := 0) rfl).trans (congrArg (fun t => _ ≫ t ≫ _)
      (CochainComplex.toSingle₀Equiv_symm_apply_f_zero g))
  have h₂ := extendSingleIso_hom_f emb M 0 0 rfl
  refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
  refine (csr_cancel g (Iso.inv_hom_id _) _).trans (congrArg (fun t => _ ≫ g ≫ t) ?_)
  exact Category.id_comp _

private theorem csr_projection_paste {K K' E : Type*} [Category* K] [Category* K'] [Category* E]
    (Q : K ⥤ E) (Q' : K' ⥤ E) {P : K' ⥤ K} (i : P ⋙ Q ⟶ Q') {X Y : K} {X' Y' : K'} (x : X ⟶ P.obj X')
    (g : X' ⟶ Y') (s : P.obj Y' ⟶ Y) (t : X ⟶ Y) (m : Q'.obj Y' ⟶ Q.obj Y)
    (h : i.app Y' ≫ m = Q.map s) (h' : x ≫ P.map g ≫ s = t) :
    (Q.map x ≫ i.app X') ≫ Q'.map g ≫ m = Q.map t := by
  have n := i.naturality g
  rw [Functor.comp_map] at n
  rw [Category.assoc, ← reassoc_of% n, h, ← Q.map_comp, ← Q.map_comp, h']

private theorem csr_projection_cancel {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C)
    {X₁ : C} {X₀ X₂ Y₀ Y₁ : D} (a : X₁ ⟶ V.obj X₀) {b : X₀ ⟶ X₂} {b' : X₂ ⟶ X₀} (h : b ≫ b' = 𝟙 _)
    (g : X₀ ⟶ Y₀) {c : Y₀ ⟶ Y₁} {c' : Y₁ ⟶ Y₀} (h' : c ≫ c' = 𝟙 _) {Z : C} (d : V.obj Y₀ ⟶ Z) :
    (a ≫ V.map b) ≫ V.map (b' ≫ g ≫ c) ≫ V.map c' ≫ d = a ≫ V.map g ≫ d := by
  simp only [Category.assoc, ← V.map_comp_assoc, reassoc_of% h, h', Category.comp_id]

private theorem csr_projection_iso (V : D ⥤ C) [V.Additive] (T : CosimplicialObject D) {M : D}
    (g : ((alternatingCofaceMapComplex D).obj T).X 0 ⟶ M) :
    (cochainsIso V T).hom ≫ (V.mapHomologicalComplex _).map (projectionMap g) ≫
      (singleMapHomologicalComplex V (.up ℤ) 0).hom.app M =
    projectionMap (K := (alternatingCofaceMapComplex C).obj (T ⋙ V)) (V.map g) := by
  apply to_single_hom_ext
  refine Eq.trans ?_ (projectionMap_zero (K := (alternatingCofaceMapComplex C).obj (T ⋙ V))
    (V.map g)).symm
  refine (congrArg₂ (fun a b => a ≫ V.map b ≫ _) (csr_iso_f V T (n := 0) rfl)
    (projectionMap_zero g)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t)
    (singleMapHomologicalComplex_hom_app_self V (.up ℤ) 0 M)).trans ?_
  exact csr_projection_cancel V _ (Iso.inv_hom_id _) _ (Iso.inv_hom_id _) _

variable {A S : Type u} [CommRing A] [CommRing S] (φ : A →+* S)
open Masullo.ADIV.CompletedSupplements

/-- The realization commutes with the projections in degree zero. -/
theorem realizeIso_projection (T : CosimplicialObject (ModuleCat.{u + 1} S))
    {M : ModuleCat.{u + 1} S} (g : T.obj ⦋0⦌ ⟶ M) :
    (realizeIso (ModuleCat.restrictScalars.{u + 1} φ) T).hom ≫
        (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map
          (degreeZeroProjection (K := AlternatingCofaceMapComplex.obj T) g) ≫
        ((ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategorySingleFunctor 0).hom.app M =
      degreeZeroProjection
        (K := AlternatingCofaceMapComplex.obj (T ⋙ ModuleCat.restrictScalars.{u + 1} φ))
        ((ModuleCat.restrictScalars.{u + 1} φ).map g) := by
  exact csr_projection_paste DerivedCategory.Q
    (DerivedCategory.Q ⋙ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory)
    (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.inv
    (cochainsIso (ModuleCat.restrictScalars.{u + 1} φ) T).hom (projectionMap g)
    ((singleMapHomologicalComplex (ModuleCat.restrictScalars.{u + 1} φ) (.up ℤ) 0).hom.app M) _ _
    ((ModuleCat.restrictScalars.{u + 1}
      φ).mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M)
    (csr_projection_iso _ T g)

end Projection

end Masullo.ADIV.StringCobar
