module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryResult
import StacksFrontier.Homology.DerivedIndexing.Extend

/-! Complete II.3.8.4.1, p. 211. Compute the fibre on a resolution using the derived unit. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


variable {C A : Type*} [Category* C] [Abelian C] [Category* A] [Abelian A]
  (G : C ⥤ A) [G.Additive]
local notation "E" => ComplexShape.embeddingUpNat.extendFunctor
local notation "H" => G.mapHomologicalComplex (ComplexShape.up ℤ)

section
variable {K L : CochainComplex C ℤ} (f : K ⟶ K) (g : L ⟶ L)

/-- Apply an additive functor to a shifted cone. -/
@[expose] def mapCone : (H).obj (mappingCocone f) ≅ mappingCocone ((H).map f) :=
  ((H).commShiftIso (-1 : ℤ)).app (mappingCone f) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (mappingCone.mapHomologicalComplexIso f G)

private theorem cone_natural (x : K ⟶ L) (h : f ≫ x = x ≫ g)
    (k : (H).map f ≫ (H).map x = (H).map x ≫ (H).map g) :
    (H).map (mappingCone.map f g x x h) ≫ (mappingCone.mapHomologicalComplexIso g G).hom =
      (mappingCone.mapHomologicalComplexIso f G).hom ≫
        mappingCone.map _ _ ((H).map x) ((H).map x) k := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n
  apply mappingCone.ext_from _ (n + 1) n rfl
  · simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]
  · simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]

theorem mapCone_natural (x : K ⟶ L) (h : f ≫ x = x ≫ g)
    (k : (H).map f ≫ (H).map x = (H).map x ≫ (H).map g) :
    (H).map ((mappingCone.map f g x x h)⟦(-1 : ℤ)⟧') ≫ (mapCone G g).hom =
      (mapCone G f).hom ≫ (mappingCone.map _ _ ((H).map x) ((H).map x) k)⟦(-1 : ℤ)⟧' := by
  have a := ((H).commShiftIso (-1 : ℤ)).hom.naturality (mappingCone.map f g x x h)
  have b := congrArg (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map (cone_natural G f g x h k)
  rw [Functor.map_comp, Functor.map_comp] at b
  dsimp only [Functor.comp_map] at a
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans
    ((assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans (assoc _ _ _).symm)))

end

variable [EnoughInjectives C] {M : C} {g : M ⟶ M}
  {I : InjectiveResolution M} (v : InjectiveResolution.Hom I I g)

local notation "U" => 𝟙 I.cochainComplex - v.hom'
variable {d : M ⟶ M}
local notation "S" => CategoryTheory.Functor.map (CochainComplex.singleFunctor C 0) d

private theorem square (hd : d = 𝟙 M - g) : (S) ≫ I.ι' = I.ι' ≫ (U) := by
  rw [hd, Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp,
    Preadditive.comp_sub, id_comp, comp_id, v.ι'_comp_hom']

/-- The resolution of the two-term sheaf complex, still before taking sections. -/
@[expose] def resolved : CochainComplex.Plus C := by
  have h := isStrictlyGE_mappingCone (U) 0 0 (-1)
  exact ⟨mappingCocone (U), 0, isStrictlyGE_shift _ (-1) (-1) 0 (by lia)⟩

/-- The augmentation uses the same resolution in both columns. -/
private def augment (hd : d = 𝟙 M - g) {N : C} (a : N ⟶ M) (ha : a ≫ d = 0) :
    ResidueFibre.fibre (ShortComplex.mk a d ha) ⟶ resolved v :=
  ObjectProperty.homMk ((mappingCone.map (S) (U) I.ι' I.ι' (square v hd))⟦(-1 : ℤ)⟧')

private theorem unitIso : IsIso (G.rightDerivedFunctorPlusUnit.app (resolved v)) := by
  have hi (n : ℤ) : Injective (((resolved v).obj).X n) :=
    Injective.of_iso (homotopyCofiber.XIsoBiprod (U) (n + -1) (n + -1 + 1) rfl).symm
      inferInstance
  let L : CochainComplex (InjectiveObject C) ℤ :=
    liftObjectProperty _ (resolved v).obj hi
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    have := isStrictlyGE_mappingCone (U) 0 0 (-1)
    exact isStrictlyGE_shift (mappingCone (U)) (-1) (-1) 0 (by lia)
  let B : CochainComplex.Plus (InjectiveObject C) := ⟨L, 0, hL⟩
  exact inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj B)))

variable {N : C} (a : N ⟶ M)

private theorem augIso (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) : IsIso (DerivedCategory.Plus.Q.map (augment v hd a ha)) := by
  have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (augment v hd a ha))) := by
    exact (isIso_Q_map_iff_quasiIso C _).mpr
      (BaseOpen.quasiIso_cocone (S) (U) I.ι' (square v hd) inferInstance)
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

local notation "V" => CategoryTheory.Functor.map (G.mapHomologicalComplex (ComplexShape.up ℕ)) v.hom
local notation "W" => extendMap (V) ComplexShape.embeddingUpNat

open Stacks.DerivedIndexing

private def exchange :
    mappingCocone (𝟙 _ - (W)) ≅ (H).obj (mappingCocone (U)) := by
  let i : (((G.mapHomologicalComplex _).obj I.cocomplex).extend ComplexShape.embeddingUpNat) ≅ (H).obj I.cochainComplex := (mapExtendNatIso G ComplexShape.embeddingUpNat).app I.cocomplex
  have h : (W) ≫ i.hom = i.hom ≫ (H).map v.hom' :=
    (mapExtendNatIso G ComplexShape.embeddingUpNat).hom.naturality v.hom
  have k : (𝟙 _ - (W)) ≫ i.hom = i.hom ≫ (H).map (U) := by
    erw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_comm _ _ _ h
  let j : mappingCone (𝟙 _ - (W)) ≅ mappingCone ((H).map (U)) :=
    { hom := mappingCone.map _ _ i.hom i.hom k
      inv := mappingCone.map _ _ i.inv i.inv (by
        rw [Iso.comp_inv_eq, Category.assoc, k, i.inv_hom_id_assoc])
      hom_inv_id := by rw [← mappingCone.map_comp]; simp only [i.hom_inv_id, mappingCone.map_id]
      inv_hom_id := by rw [← mappingCone.map_comp]; simp only [i.inv_hom_id, mappingCone.map_id] }
  exact (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso j ≪≫ (mapCone G (U)).symm

/-- Canonical comparison via the augmentation of the actual sheaf cone. -/
def compute (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) :
    Q.obj (mappingCocone (𝟙 _ - (W))) ≅
    (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj
      (ResidueFibre.fibre (ShortComplex.mk a d ha)) := by
  have := unitIso G v
  have := augIso v a ha hd
  exact Q.mapIso (exchange G v) ≪≫ DerivedCategory.Plus.ι.mapIso
    (asIso (G.rightDerivedFunctorPlusUnit.app (resolved v)) ≪≫
    G.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map (augment v hd a ha))).symm)


section
variable {J : InjectiveResolution M} (w : InjectiveResolution.Hom J J g)
    (x : I.cocomplex ⟶ J.cocomplex)

local notation "Y" => extendMap x ComplexShape.embeddingUpNat
local notation "Z" => 𝟙 J.cochainComplex - w.hom'
local notation "W₂" => extendMap (CategoryTheory.Functor.map
  (G.mapHomologicalComplex (ComplexShape.up ℕ)) w.hom) ComplexShape.embeddingUpNat
local notation "X" => extendMap (CategoryTheory.Functor.map
  (G.mapHomologicalComplex (ComplexShape.up ℕ)) x) ComplexShape.embeddingUpNat

private theorem shifted {B : Type*} [Category* B] [Abelian B]
    {K L P : CochainComplex B ℤ} (f : K ⟶ K) (b : L ⟶ L) (c : P ⟶ P)
    (l : K ⟶ L) (r : L ⟶ P) (t : K ⟶ P)
    (hl : f ≫ l = l ≫ b) (hr : b ≫ r = r ≫ c) (ht : f ≫ t = t ≫ c)
    (h : l ≫ r = t) :
    (mappingCone.map f b l l hl)⟦(-1 : ℤ)⟧' ≫ (mappingCone.map b c r r hr)⟦(-1 : ℤ)⟧' =
      (mappingCone.map f c t t ht)⟦(-1 : ℤ)⟧' := by
  subst t
  rw [← Functor.map_comp, ← mappingCone.map_comp]

private theorem shifted_square {B : Type*} [Category* B] [Abelian B]
    {K L P R : CochainComplex B ℤ} (f : K ⟶ K) (b : L ⟶ L) (c : P ⟶ P) (d : R ⟶ R)
    (l : K ⟶ L) (r : L ⟶ P) (s : K ⟶ R) (t : R ⟶ P)
    (hl : f ≫ l = l ≫ b) (hr : b ≫ r = r ≫ c) (hs : f ≫ s = s ≫ d) (ht : d ≫ t = t ≫ c)
    (h : l ≫ r = s ≫ t) :
    (mappingCone.map f b l l hl)⟦(-1 : ℤ)⟧' ≫ (mappingCone.map b c r r hr)⟦(-1 : ℤ)⟧' =
      (mappingCone.map f d s s hs)⟦(-1 : ℤ)⟧' ≫ (mappingCone.map d c t t ht)⟦(-1 : ℤ)⟧' := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 2

private theorem exchange_natural (h : (U) ≫ (Y) = (Y) ≫ (Z))
    (k : (W) ≫ (X) = (X) ≫ (W₂)) :
    fibreMap _ _ _ k ≫ (exchange G w).hom =
      (exchange G v).hom ≫ (H).map ((mappingCone.map (U) (Z) (Y) (Y) h)⟦(-1 : ℤ)⟧') := by
  have hG : (H).map (U) ≫ (H).map (Y) = (H).map (Y) ≫ (H).map (Z) := by
    erw [← Functor.map_comp, h, Functor.map_comp]
    rfl
  have he := (mapExtendNatIso G ComplexShape.embeddingUpNat).hom.naturality x
  dsimp only [exchange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, fibreMap]
  erw [← assoc, Iso.comp_inv_eq, assoc, assoc, mapCone_natural G _ _ _ h hG,
    Iso.inv_hom_id_assoc]
  refine shifted_square _ _ _ _ _ _ _ _ (sub_comm _ _ _ k) ?_ ?_ hG he
  · erw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_comm _ _ _ ((mapExtendNatIso G ComplexShape.embeddingUpNat).hom.naturality w.hom)
  · erw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_comm _ _ _ ((mapExtendNatIso G ComplexShape.embeddingUpNat).hom.naturality v.hom)

/-- An equivariant comparison over the identity gives the same derived identification. -/
theorem compute_natural (ha : a ≫ d = 0) (hd : d = 𝟙 M - g)
    (hx : I.ι ≫ x = J.ι) (h : v.hom ≫ x = x ≫ w.hom)
    (k : (W) ≫ (X) = (X) ≫ (W₂)) :
    Q.map (fibreMap _ _ _ k) ≫ (compute G w a ha hd).hom = (compute G v a ha hd).hom := by
  have hy : (U) ≫ (Y) = (Y) ≫ (Z) := sub_comm _ _ _ (by
    erw [InjectiveResolution.Hom.hom', InjectiveResolution.Hom.hom',
      ← extendMap_comp, h, extendMap_comp]
    rfl)
  let y : resolved v ⟶ resolved w :=
    ObjectProperty.homMk ((mappingCone.map (U) (Z) (Y) (Y) hy)⟦(-1 : ℤ)⟧')
  have hi : I.ι' ≫ (Y) = J.ι' := by
    unfold InjectiveResolution.ι'
    erw [assoc, ← extendMap_comp, hx]
    rfl
  have hu : augment v hd a ha ≫ y = augment w hd a ha := by
    apply ObjectProperty.hom_ext
    exact shifted (S) (U) (Z) I.ι' (Y) J.ι' (square v hd) hy (square w hd) hi
  have h₁ := G.rightDerivedFunctorPlusUnit.naturality y
  have h₂ := congrArg (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map hu
  rw [Functor.map_comp] at h₂
  have := augIso v a ha hd
  have := augIso w a ha hd
  have eh : (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus).map y ≫
      G.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map (augment w hd a ha))) =
      G.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map (augment v hd a ha))) := by
    dsimp only [Functor.comp_map] at h₂ ⊢
    rw [Functor.map_inv, Functor.map_inv, ← cancel_epi
      (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (augment v hd a ha))),
      ← assoc, h₂, IsIso.hom_inv_id, IsIso.hom_inv_id]
  dsimp only [compute, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv]
  erw [← assoc, ← Q.map_comp, exchange_natural G v w x hy k, Q.map_comp, assoc]
  congr 1
  have e := congrArg (DerivedCategory.Plus.ι (C := A)).map
    ((assoc _ _ (G.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map
      (augment w hd a ha))))).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((assoc _ _ _).trans (congrArg (_ ≫ ·) eh))))
  rw [Functor.map_comp] at e
  exact e
end

/-- The resolution comparison after composing with the augmentation.
The change of extension is recorded in degree zero. -/
theorem compute_map (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) :
    ∃ (i : ((G.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat ⟶ (H).obj I.cochainComplex)
      (k : (𝟙 _ - (W)) ≫ i = i ≫ (H).map (U))
      (l : (S) ≫ I.ι' = I.ι' ≫ (U)),
      i.f 0 = (((G.mapHomologicalComplex _).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫
        G.map (I.cochainComplexXIso 0 0 rfl).inv ∧
      (compute G v a ha hd).hom ≫
          (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
            (ObjectProperty.homMk
              ((mappingCone.map (S) (U) I.ι' I.ι' l)⟦(-1 : ℤ)⟧') :
              ResidueFibre.fibre (ShortComplex.mk a d ha) ⟶ resolved v) =
        Q.map ((mappingCone.map _ _ i i k)⟦(-1 : ℤ)⟧' ≫ (mapCone G (U)).inv) ≫
          DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app (resolved v)) := by
  let i := (mapExtendNatIso G ComplexShape.embeddingUpNat).app I.cocomplex
  have k : (𝟙 _ - (W)) ≫ i.hom = i.hom ≫ (H).map (U) := by
    erw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_comm _ _ _ ((mapExtendNatIso G ComplexShape.embeddingUpNat).hom.naturality v.hom)
  refine ⟨i.hom, k, square v hd, mapExtendIso_hom_f_eq G _ I.cocomplex (i := 0) rfl, ?_⟩
  have := augIso v a ha hd
  let b := DerivedCategory.Plus.Q.map (augment v hd a ha)
  let t := G.rightDerivedFunctorPlusUnit.app (resolved v)
  let D := DerivedCategory.Plus.ι (C := A)
  change (Q.map (exchange G v).hom ≫ D.map (t ≫ G.rightDerivedFunctorPlus.map (inv b))) ≫
    D.map (G.rightDerivedFunctorPlus.map b) = Q.map (exchange G v).hom ≫ D.map t
  erw [assoc, ← D.map_comp, assoc, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, comp_id]

/-- The comparison is computed on the actual shifted cone, with the
two vertical arrows induced by the same resolution augmentation. -/
theorem compute_cone (ha : a ≫ d = 0) (hd : d = 𝟙 M - g)
    (hs : (S) ≫ I.ι' = I.ι' ≫ (U))
    (hk : (𝟙 _ - (W)) ≫ ((mapExtendNatIso G ComplexShape.embeddingUpNat).app I.cocomplex).hom =
      ((mapExtendNatIso G ComplexShape.embeddingUpNat).app I.cocomplex).hom ≫ (H).map (U)) :
    let i := (mapExtendNatIso G ComplexShape.embeddingUpNat).app I.cocomplex
    let b : ResidueFibre.fibre (ShortComplex.mk a d ha) ⟶ resolved v :=
      ObjectProperty.homMk ((mappingCone.map (S) (U) I.ι' I.ι' hs)⟦(-1 : ℤ)⟧')
    (compute G v a ha hd).hom ≫
        (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map b =
      Q.map ((mappingCone.map _ _ i.hom i.hom hk)⟦(-1 : ℤ)⟧' ≫ (mapCone G (U)).inv) ≫
        DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app (resolved v)) := by
  have := augIso v a ha hd
  change (Q.map (exchange G v).hom ≫ DerivedCategory.Plus.ι.map
    (G.rightDerivedFunctorPlusUnit.app (resolved v) ≫
      G.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map (augment v hd a ha))))) ≫
    DerivedCategory.Plus.ι.map
      (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (augment v hd a ha))) =
    Q.map (exchange G v).hom ≫ _
  erw [assoc, ← Functor.map_comp, assoc, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, comp_id]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
