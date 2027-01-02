module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_DerivedLimit
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Factorizations.CM5a
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Comparison with the derived limit of a resolved tower

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `a : X ⟶ T` be a map from a constant diagram to a tower in `E`. Resolutions `K` of `X` and `I`
of the tower `T` and an additive functor `F` define one map `augmentation F a K I` from `F K` to
the ordinary limit of the strict tower `F I`. Any extension of `a` to the resolutions, up to
homotopy, computes it. At the level `n` it is the canonical map induced by `X ⟶ T.obj n`.

Suppose that `0 → X → ∏ Tₙ → ∏ Tₙ → 0` is exact and that `F` preserves limits of towers. Then
the map is an isomorphism, as we show in `CanonicalCrystallineTower_LimitComparison`. Here we reduce
this to the case where `F` is the identity. The map is constructed without Milnor triangles, and
they enter only in the proof that it is invertible.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open Opposite

variable {E A : Type*} [Category* E] [Abelian E] [Category* A] [Abelian A]
  [HasLimitsOfShape ℕᵒᵖ A] (F : E ⥤ A) [F.Additive]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "con" => (Functor.const ℕᵒᵖ : E ⥤ ℕᵒᵖ ⥤ E)
local notation "lw" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ E A) F
local notation "limT" => (lim : (ℕᵒᵖ ⥤ A) ⥤ A)
local notation:max "ev" j:arg => Functor.obj (evaluation ℕᵒᵖ E) j

private instance const_additive : (con).Additive where
  map_add := rfl

private instance const_limits : PreservesFiniteLimits (con) where
  preservesFiniteLimits _ _ _ := inferInstance

private instance const_colimits : PreservesFiniteColimits (con) where
  preservesFiniteColimits _ _ _ := inferInstance

section Strict

-- The diagonal from `F X` to the limit of the constant tower.
private def diagonalCone (X : E) : Cone ((lw).obj ((con).obj X)) :=
  Cone.mk (F.obj X)
    { app := fun _ => 𝟙 (F.obj X)
      naturality := fun _ _ _ => congrArg (fun t => 𝟙 (F.obj X) ≫ t) (F.map_id X).symm }

private def diagonalApp (X : E) : F.obj X ⟶ limit ((lw).obj ((con).obj X)) :=
  limit.lift _ (diagonalCone F X)

private theorem diagonalApp_π (X : E) (j : ℕᵒᵖ) :
    diagonalApp F X ≫ limit.π ((lw).obj ((con).obj X)) j = 𝟙 (F.obj X) :=
  limit.lift_π _ _

private theorem diagonalApp_natural {X Y : E} (g : X ⟶ Y) :
    F.map g ≫ diagonalApp F Y = diagonalApp F X ≫ limMap ((lw).map ((con).map g)) := by
  refine limit.hom_ext fun j => ?_
  have h₁ : (F.map g ≫ diagonalApp F Y) ≫ limit.π _ j = F.map g :=
    (Category.assoc _ _ _).trans ((congrArg (F.map g ≫ ·) (diagonalApp_π F Y j)).trans
      (Category.comp_id _))
  have h₂ : (diagonalApp F X ≫ limMap ((lw).map ((con).map g))) ≫ limit.π _ j = F.map g :=
    (Category.assoc _ _ _).trans ((congrArg (diagonalApp F X ≫ ·) (limMap_π _ j)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F.map g) (diagonalApp_π F X j)).trans (Category.id_comp _))))
  exact h₁.trans h₂.symm

private def diagonal : F ⟶ con ⋙ lw ⋙ limT where
  app X := diagonalApp F X
  naturality _ _ g := diagonalApp_natural F g

private def strict {K : CochainComplex E ℤ} {I : CochainComplex (ℕᵒᵖ ⥤ E) ℤ}
    (φ : (mc (con)).obj K ⟶ I) : (mc F).obj K ⟶ (mc (limT)).obj ((mc (lw)).obj I) :=
  (NatTrans.mapHomologicalComplex (diagonal F) (.up ℤ)).app K ≫
    (mc (limT)).map ((mc (lw)).map φ)

private theorem strict_homotopy [HasDerivedCategory A] {K : CochainComplex E ℤ}
    {I : CochainComplex (ℕᵒᵖ ⥤ E) ℤ}
    {φ ψ : (mc (con)).obj K ⟶ I} (h : Homotopy φ ψ) :
    Q.map (strict F φ) = Q.map (strict F ψ) :=
  Q_map_eq_of_homotopy _ (((limT).mapHomotopy ((lw).mapHomotopy h)).compLeft _)

private theorem strict_level {K : CochainComplex E ℤ} {I : CochainComplex (ℕᵒᵖ ⥤ E) ℤ}
    (φ : (mc (con)).obj K ⟶ I) (n : ℕ) :
    strict F φ ≫ limitLevel ((mc (lw)).obj I) n = (mc F).map ((mc (ev (op n))).map φ) := by
  ext q
  have h : (diagonalApp F (K.X q) ≫ limMap ((lw).map (φ.f q))) ≫
      limit.π _ (op n) = F.map ((φ.f q).app (op n)) :=
    (Category.assoc _ _ _).trans ((congrArg (diagonalApp F (K.X q) ≫ ·) (limMap_π _ (op n))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F.map ((φ.f q).app (op n))) (diagonalApp_π F (K.X q) (op n))).trans
          (Category.id_comp _))))
  exact h

private theorem strict_source {K K' : CochainComplex E ℤ} {I : CochainComplex (ℕᵒᵖ ⥤ E) ℤ}
    (x : K ⟶ K') (φ : (mc (con)).obj K' ⟶ I) :
    strict F ((mc (con)).map x ≫ φ) = (mc F).map x ≫ strict F φ := by
  have h := (NatTrans.mapHomologicalComplex (diagonal F) (.up ℤ)).naturality x
  unfold strict
  rw [(mc (lw)).map_comp, (mc (limT)).map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

private theorem strict_target {K : CochainComplex E ℤ} {I I' : CochainComplex (ℕᵒᵖ ⥤ E) ℤ}
    (φ : (mc (con)).obj K ⟶ I) (y : I ⟶ I') :
    strict F (φ ≫ y) = strict F φ ≫ (mc (limT)).map ((mc (lw)).map y) := by
  unfold strict
  rw [(mc (lw)).map_comp, (mc (limT)).map_comp, Category.assoc]

end Strict

section Extension

variable [HasDerivedCategory A] {X : E} {T : ℕᵒᵖ ⥤ E} (a : (Functor.const ℕᵒᵖ).obj X ⟶ T)

-- The map from the constant tower to the resolution of `T`.
private def toResolution (I : InjectiveResolution T) :
    (mc (con)).obj ((single).obj X) ⟶ I.cochainComplex :=
  (HomologicalComplex.singleMapHomologicalComplex (con) (.up ℤ) 0).hom.app X ≫
    (single).map a ≫ I.ι'

/-- A map from the constant tower on a resolution of `X` to a resolution of `T` extends
`a : X ⟶ T` up to homotopy. -/
@[expose] def Extends (K : InjectiveResolution X) (I : InjectiveResolution T)
    (φ : ((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).obj K.cochainComplex ⟶
      I.cochainComplex) : Prop :=
  Nonempty (Homotopy (((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).map K.ι' ≫ φ)
    ((HomologicalComplex.singleMapHomologicalComplex (Functor.const ℕᵒᵖ) (.up ℤ) 0).hom.app X ≫
      (CochainComplex.singleFunctor _ (0 : ℤ)).map a ≫ I.ι'))

/-- Extensions exist. -/
theorem extends_exists (K : InjectiveResolution X) (I : InjectiveResolution T) :
    ∃ φ, Extends a K I φ := by
  have := CochainComplex.isKInjective_of_injective I.cochainComplex 0
  obtain ⟨φ, hφ⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    ((mc (con)).map K.ι') (toResolution a I)).1
  exact ⟨φ, hφ⟩

/-- Extensions are unique up to homotopy. -/
theorem extends_unique {K : InjectiveResolution X} {I : InjectiveResolution T} {φ ψ}
    (hφ : Extends a K I φ) (hψ : Extends a K I ψ) : Nonempty (Homotopy φ ψ) := by
  have := CochainComplex.isKInjective_of_injective I.cochainComplex 0
  exact CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso ((mc (con)).map K.ι')
    (hφ.some.trans hψ.some.symm)

/-- The canonical map from the value of `F` on `X` to the limit of the strict tower of values
of `F` on `T`. -/
def augmentation (K : InjectiveResolution X) (I : InjectiveResolution T) :
    resolved F K ⟶ Q.obj ((mc (limT)).obj (towerComplex F I)) :=
  Q.map (strict F (extends_exists a K I).choose)

private theorem augmentation_eq {K : InjectiveResolution X} {I : InjectiveResolution T} {φ}
    (h : Extends a K I φ) : augmentation F a K I = Q.map (strict F φ) :=
  strict_homotopy F (extends_unique a (extends_exists a K I).choose_spec h).some

/-- The canonical map is natural in the constant diagram and in the tower. -/
theorem augmentation_natural {X' : E} {T' : ℕᵒᵖ ⥤ E} (a' : (Functor.const ℕᵒᵖ).obj X' ⟶ T')
    (g : X ⟶ X') (t : T ⟶ T') (h : a ≫ t = (Functor.const ℕᵒᵖ).map g ≫ a')
    (K : InjectiveResolution X) (I : InjectiveResolution T)
    (K' : InjectiveResolution X') (I' : InjectiveResolution T') :
    augmentation F a K I ≫ Q.map ((mc (limT)).map ((mc (lw)).map (extension t I I').hom')) =
      resolvedMap F g K K' ≫ augmentation F a' K' I' := by
  obtain ⟨φ, hφ⟩ := extends_exists a K I
  obtain ⟨ψ, hψ⟩ := extends_exists a' K' I'
  let x := extension g K K'
  let y := extension t I I'
  have h₁ : Homotopy ((mc (con)).map K.ι' ≫ φ ≫ y.hom') (toResolution a I ≫ y.hom') :=
    (Homotopy.ofEq (Category.assoc _ _ _).symm).trans (hφ.some.compRight _)
  have h₂ : Homotopy ((mc (con)).map K.ι' ≫ (mc (con)).map x.hom' ≫ ψ)
      ((mc (con)).map ((single).map g) ≫ toResolution a' I') :=
    (Homotopy.ofEq (by rw [← (mc (con)).map_comp_assoc, x.ι'_comp_hom', (mc (con)).map_comp,
      Category.assoc])).trans (hψ.some.compLeft _)
  have e : toResolution a I ≫ y.hom' = (mc (con)).map ((single).map g) ≫ toResolution a' I' := by
    have n := (HomologicalComplex.singleMapHomologicalComplex (con) (.up ℤ) 0).hom.naturality_assoc
      g ((single).map a' ≫ I'.ι')
    refine Eq.trans ?_ n.symm
    unfold toResolution
    rw [Category.assoc, Category.assoc, y.ι'_comp_hom', ← (single).map_comp_assoc, h,
      (single).map_comp, Category.assoc]
    rfl
  have := CochainComplex.isKInjective_of_injective I'.cochainComplex 0
  obtain ⟨k⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    ((mc (con)).map K.ι') ((h₁.trans (Homotopy.ofEq e)).trans h₂.symm)
  rw [augmentation_eq F a hφ, augmentation_eq F a' hψ]
  refine (Q.map_comp _ _).symm.trans (Eq.trans ?_ (Q.map_comp _ _))
  refine (congrArg (fun t => Q.map t) (strict_target F φ y.hom')).symm.trans
    (Eq.trans ?_ (congrArg (fun t => Q.map t) (strict_source F x.hom' ψ)))
  exact strict_homotopy F k

private theorem toResolution_level (I : InjectiveResolution T) (n : ℕᵒᵖ) :
    (mc (ev n)).map (toResolution a I) ≫ (imageComplexIso (ev n) I).hom =
      (single).map (a.app n) ≫ (levelResolution n I).ι' := by
  have h₁ := imageResolution_augmentation (ev n) I
  have h₂ := (HomologicalComplex.singleMapHomologicalComplex (ev n) (.up ℤ) 0).inv.naturality_assoc
    a ((mc (ev n)).map I.ι' ≫ (imageComplexIso (ev n) I).hom)
  have h₃ : (mc (ev n)).map
      ((HomologicalComplex.singleMapHomologicalComplex (con) (.up ℤ) 0).hom.app X) =
      (HomologicalComplex.singleMapHomologicalComplex (ev n) (.up ℤ) 0).inv.app ((con).obj X) := by
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    rfl
  unfold toResolution
  rw [(mc (ev n)).map_comp, (mc (ev n)).map_comp, h₃, Category.assoc, Category.assoc]
  exact h₂.symm.trans (congrArg ((single).map (a.app n) ≫ ·) h₁.symm)

/-- At the level `n` the canonical map is the map induced by `X ⟶ T.obj n`. -/
theorem augmentation_level (K : InjectiveResolution X) (I : InjectiveResolution T) (n : ℕ) :
    augmentation F a K I ≫ Q.map (limitLevel (towerComplex F I) n) ≫
        Q.map ((mc F).map (imageComplexIso (ev (op n)) I).hom) =
      resolvedMap F (a.app (op n)) K (levelResolution (op n) I) := by
  obtain ⟨φ, hφ⟩ := extends_exists a K I
  let x : K.cochainComplex ⟶ (levelResolution (op n) I).cochainComplex :=
    (mc (ev (op n))).map φ ≫ (imageComplexIso (ev (op n)) I).hom
  have hx : Homotopy (K.ι' ≫ x)
      ((single).map (a.app (op n)) ≫ (levelResolution (op n) I).ι') := by
    have k := ((ev (op n)).mapHomotopy hφ.some).compRight (imageComplexIso (ev (op n)) I).hom
    refine (Homotopy.ofEq ?_).trans (k.trans (Homotopy.ofEq ?_))
    · rw [(mc (ev (op n))).map_comp, Category.assoc]
      rfl
    · exact toResolution_level a I (op n)
  have h : Q.map (strict F φ) ≫ Q.map (limitLevel ((mc (lw)).obj I.cochainComplex) n) ≫
      Q.map ((mc F).map (imageComplexIso (ev (op n)) I).hom) = Q.map ((mc F).map x) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Q.map ((mc F).map (imageComplexIso (ev (op n)) I).hom))
        ((Q.map_comp _ _).symm.trans (congrArg (fun t => Q.map t) (strict_level F φ n)))).trans
          ((Q.map_comp _ _).symm.trans
            (congrArg (fun t => Q.map t) ((mc F).map_comp _ _).symm)))
  exact (congrArg (· ≫ _) (augmentation_eq F a hφ)).trans
    (h.trans (resolvedMap_of_homotopy F _ _ _ x hx).symm)

end Extension

section Transport

variable [HasLimitsOfShape ℕᵒᵖ E]

local notation "li" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ E E) (𝟭 E)
local notation "limE" => (lim : (ℕᵒᵖ ⥤ E) ⥤ E)

-- Quasi-isomorphisms of K-injective complexes stay invertible after `F`.
private theorem injective_image [HasDerivedCategory A] {K L : CochainComplex E ℤ}
    [K.IsKInjective] [L.IsKInjective]
    (f : K ⟶ L) [QuasiIso f] : IsIso (Q.map ((mc F).map f)) := by
  obtain ⟨r, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso f (𝟙 K)).1
  obtain ⟨k⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso f
    (((Homotopy.ofEq (Category.assoc f r f).symm).trans (h.compRight f)).trans
      (Homotopy.ofEq ((Category.id_comp f).trans (Category.comp_id f).symm)))
  refine ⟨Q.map ((mc F).map r), ?_, ?_⟩
  · rw [← Q.map_comp, ← (mc F).map_comp]
    exact (Q_map_eq_of_homotopy _ (F.mapHomotopy h)).trans (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])
  · rw [← Q.map_comp, ← (mc F).map_comp]
    exact (Q_map_eq_of_homotopy _ (F.mapHomotopy k)).trans (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])

private def exchange [PreservesLimitsOfShape ℕᵒᵖ F] : (li) ⋙ (limE) ⋙ F ≅ lw ⋙ limT :=
  Functor.isoWhiskerLeft (li) (preservesLimitNatIso F)

private theorem exchange_π [PreservesLimitsOfShape ℕᵒᵖ F] (T : ℕᵒᵖ ⥤ E) (j : ℕᵒᵖ) :
    (exchange F).hom.app T ≫ limit.π ((lw).obj T) j = F.map (limit.π ((li).obj T) j) :=
  preservesLimitIso_hom_π F ((li).obj T) j

private theorem exchange_diagonal [PreservesLimitsOfShape ℕᵒᵖ F] {X : E} {T : ℕᵒᵖ ⥤ E}
    (f : (con).obj X ⟶ T) :
    F.map (diagonalApp (𝟭 E) X ≫ limMap ((li).map f)) ≫ (exchange F).hom.app T =
      diagonalApp F X ≫ limMap ((lw).map f) := by
  refine limit.hom_ext fun j => ?_
  have h₁ : (diagonalApp (𝟭 E) X ≫ limMap ((li).map f)) ≫ limit.π ((li).obj T) j = f.app j :=
    (Category.assoc _ _ _).trans ((congrArg (diagonalApp (𝟭 E) X ≫ ·) (limMap_π _ j)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f.app j) (diagonalApp_π (𝟭 E) X j)).trans (Category.id_comp _))))
  have h₂ : (diagonalApp F X ≫ limMap ((lw).map f)) ≫ limit.π ((lw).obj T) j = F.map (f.app j) :=
    (Category.assoc _ _ _).trans ((congrArg (diagonalApp F X ≫ ·) (limMap_π _ j)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F.map (f.app j)) (diagonalApp_π F X j)).trans (Category.id_comp _))))
  refine Eq.trans ?_ h₂.symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (exchange_π F T j)).trans
    ((F.map_comp _ _).symm.trans (congrArg (fun t => F.map t) h₁)))

private theorem strict_exchange [PreservesLimitsOfShape ℕᵒᵖ F] {K : CochainComplex E ℤ}
    {I : CochainComplex (ℕᵒᵖ ⥤ E) ℤ} (φ : (mc (con)).obj K ⟶ I) :
    (mc F).map (strict (𝟭 E) φ) ≫
      (NatTrans.mapHomologicalComplex (exchange F).hom (.up ℤ)).app I = strict F φ := by
  ext q
  exact exchange_diagonal F (φ.f q)

/-- If `X` is the derived limit of `T` in the derived category of `E`, by the canonical map, then
the canonical map is an isomorphism after every additive functor `F` which preserves limits
of towers. -/
theorem augmentation_isIso_of_identity [HasDerivedCategory A] [HasDerivedCategory E]
    [PreservesLimitsOfShape ℕᵒᵖ F]
    {X : E} {T : ℕᵒᵖ ⥤ E} (a : (con).obj X ⟶ T) (K : InjectiveResolution X)
    (I : InjectiveResolution T) (h : IsIso (augmentation (𝟭 E) a K I)) :
    IsIso (augmentation F a K I) := by
  obtain ⟨φ, hφ⟩ := extends_exists a K I
  have hq : QuasiIso (strict (𝟭 E) φ) := by
    rw [augmentation_eq (𝟭 E) a hφ] at h
    exact (isIso_Q_map_iff_quasiIso _ _).1 h
  have : CochainComplex.IsKInjective ((mc (𝟭 E)).obj K.cochainComplex) :=
    CochainComplex.isKInjective_of_injective K.cochainComplex 0
  have hL (q : ℤ) : Injective (((mc (limE)).obj ((mc (li)).obj I.cochainComplex)).X q) :=
    constLimAdj.map_injective (I.cochainComplex.X q) inferInstance
  have : CochainComplex.IsKInjective ((mc (limE)).obj ((mc (li)).obj I.cochainComplex)) :=
    CochainComplex.isKInjective_of_injective _ 0
  have h₁ := injective_image F (strict (𝟭 E) φ)
  have h₂ : IsIso ((NatTrans.mapHomologicalComplex (exchange F).hom (.up ℤ)).app
      I.cochainComplex) :=
    inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex (exchange F) (.up ℤ)).hom.app
      I.cochainComplex))
  rw [augmentation_eq F a hφ, ← strict_exchange]
  have h₃ := (Q (C := A)).map_isIso ((NatTrans.mapHomologicalComplex (exchange F).hom (.up ℤ)).app
      I.cochainComplex)
  exact (congrArg (fun t => IsIso t) (Q.map_comp _ _)).mpr (IsIso.comp_isIso' h₁ h₃)

end Transport

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
