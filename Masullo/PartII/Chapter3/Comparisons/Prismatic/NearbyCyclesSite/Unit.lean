module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Fixed
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! # The unit into the Laurent Frobenius fibre -/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti CochainComplex
attribute [local instance] HasDerivedCategory.standard

universe u

section Unit

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {M : C} (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
    (F : C ⥤ D) [F.Additive] (u : T ⋙ F ⟶ F) (φ : M ⟶ T.obj M)

theorem twistComparison_zero :
    T.map (I.ι.f 0) ≫ (twistComparison T I J).f 0 = J.ι.f 0 := by
  have h := congrArg (fun g => g.f 0) (twistComparison_comm T I J)
  dsimp only [twistAugmentation, HomologicalComplex.comp_f] at h
  erw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, single₀ObjXSelf,
    single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, T.map_id, Category.id_comp,
    Category.id_comp] at h
  exact h

variable {Z : D} (a : Z ⟶ F.obj M)

/-- The degree zero cocycle obtained from a section via the augmentation. -/
@[expose] def resolvedSection :
    (single₀ D).obj Z ⟶ (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
  (fromSingle₀Equiv _ _).symm ⟨a ≫ F.map (I.ι.f 0), by
    change _ ≫ F.map (I.cocomplex.d 0 1) = _
    rw [Category.assoc, ← F.map_comp, I.ι_f_zero_comp_complex_d, F.map_zero, comp_zero]⟩

/-- The section and its Frobenius image in the twisted resolution. -/
@[expose] def fixedPair :
    (single₀ D).obj Z ⟶ (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⊞
      ((T ⋙ F).mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
  biprod.lift (resolvedSection I F a) (resolvedSection I (T ⋙ F) (a ≫ F.map φ))

theorem fixedPair_comp (ha : a ≫ F.map φ ≫ u.app M = a) :
    fixedPair T I F φ a ≫ fixedDifferential T I J F u φ = 0 := by
  apply biprod.hom_ext
  · simp only [fixedDifferential, fixedPair, Category.assoc, biprod.lift_fst,
      Preadditive.comp_sub, biprod.lift_snd_assoc, zero_comp, sub_eq_zero]
    apply (fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    dsimp only [fromSingle₀Equiv, Equiv.coe_fn_mk, HomologicalComplex.comp_f]
    rw [resolvedSection, resolvedSection, fromSingle₀Equiv_symm_apply_f_zero,
      fromSingle₀Equiv_symm_apply_f_zero]
    change a ≫ F.map (I.ι.f 0) = ((a ≫ F.map φ) ≫ (T ⋙ F).map (I.ι.f 0)) ≫ u.app _
    rw [Category.assoc, u.naturality, ← Category.assoc, Category.assoc a (F.map φ), ha]
  · simp only [fixedDifferential, fixedPair, Category.assoc, biprod.lift_snd,
      Preadditive.comp_sub, zero_comp, sub_eq_zero]
    erw [← Category.assoc, biprod.lift_snd, ← Category.assoc, biprod.lift_fst]
    apply (fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    dsimp only [fromSingle₀Equiv, Equiv.coe_fn_mk, HomologicalComplex.comp_f]
    rw [resolvedSection, resolvedSection, fromSingle₀Equiv_symm_apply_f_zero,
      fromSingle₀Equiv_symm_apply_f_zero]
    change ((a ≫ F.map φ) ≫ F.map (T.map (I.ι.f 0))) ≫ F.map ((twistComparison T I J).f 0) =
      (a ≫ F.map (I.ι.f 0)) ≫ F.map ((InjectiveResolution.desc φ J I).f 0)
    simp only [Category.assoc, ← F.map_comp, twistComparison_zero, InjectiveResolution.desc_commutes_zero]

/-- Extend the degree-zero section and its strict fixedness to integer cochains. -/
@[expose] def integralPair :
    (singleFunctor D 0).obj Z ⟶
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⊞
        ((T ⋙ F).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend ComplexShape.embeddingUpNat :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Z 0 0 rfl).inv ≫
    HomologicalComplex.extendMap (fixedPair T I F φ a) ComplexShape.embeddingUpNat

theorem integralPair_comp (ha : a ≫ F.map φ ≫ u.app M = a) :
    integralPair T I F φ a ≫ HomologicalComplex.extendMap
      (fixedDifferential T I J F u φ) ComplexShape.embeddingUpNat = 0 := by
  unfold integralPair
  rw [Category.assoc, ← HomologicalComplex.extendMap_comp, fixedPair_comp T I J F u φ a ha,
    HomologicalComplex.extendMap_zero, comp_zero]

end Unit

section Reduction

variable {C : Type*} [Category* C] [Abelian C] {A B Z : CochainComplex C ℤ}

/-- A strictly invariant section gives a map into the derived fixed points,
with the zero null-homotopy on the entire reduction cone. -/
@[expose] def finiteSection (m : ℕ) (a : Z ⟶ A) (f : A ⟶ B) (ha : a ≫ f = 0) :
    mappingCone (m • 𝟙 Z) ⟶ finiteFibre m f :=
  mappingCocone.lift (reduceMap m f) (reduceMap m a) 0 (by
    have h : reduceMap m a ≫ reduceMap m f = 0 := by
      unfold reduceMap
      rw [← mappingCone.map_comp]
      ext n
      simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map, ha]
    simp [h])

end Reduction

section Constants

/-- Integral coefficients and their reduction. -/
@[expose] def integralSequence (m : ℕ) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (m • 𝟙 (AddCommGrpCat.of ℤ))
    (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m))) (by
      apply AddCommGrpCat.ext
      intro a
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m • (a : ℤ)) m).2
        ((nsmul_eq_mul m (a : ℤ)).symm ▸ dvd_mul_right _ _))

theorem integralSequence_exact (m : ℕ) [NeZero m] : (integralSequence m).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 ?_)
    ((AddCommGrpCat.epi_iff_surjective _).2 ZMod.intCast_surjective)
  · intro a ha
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) m).1 ha
    exact ⟨b, (nsmul_eq_mul m b).trans hb.symm⟩
  · intro a b h
    change ℤ at a b
    change m • (a : ℤ) = m • (b : ℤ) at h
    erw [nsmul_eq_mul, nsmul_eq_mul] at h
    change (a : ℤ) = b
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)) h

variable {D : Type*} [Category* D] [Abelian D]
    (L : AddCommGrpCat.{0} ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The canonical equivalence from the cone model to finite constant coefficients. -/
@[expose] def constantConeIso (m : ℕ) [NeZero m] :
    DerivedCategory.Q.obj (mappingCone (m • 𝟙 ((singleFunctor D 0).obj
      (L.obj (AddCommGrpCat.of ℤ))))) ≅
    (DerivedCategory.singleFunctor D 0).obj (L.obj (AddCommGrpCat.of (ZMod m))) :=
  let S := (integralSequence m).map (L ⋙ singleFunctor D 0)
  have h : S.ShortExact := (integralSequence_exact m).map_of_exact _
  have he : S.f = m • 𝟙 ((singleFunctor D 0).obj (L.obj (AddCommGrpCat.of ℤ))) := by
    change (L ⋙ singleFunctor D 0).map (m • 𝟙 _) = _
    erw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso D _).mpr (mappingCone.quasiIso_descShortComplex h)
  let e := asIso (DerivedCategory.Q.map (mappingCone.descShortComplex S))
  DerivedCategory.Q.mapIso (eqToIso (congrArg (fun g : S.X₁ ⟶ S.X₂ => mappingCone g) he.symm)) ≪≫ e

end Constants

end Masullo.Foundations.PrismaticSite
