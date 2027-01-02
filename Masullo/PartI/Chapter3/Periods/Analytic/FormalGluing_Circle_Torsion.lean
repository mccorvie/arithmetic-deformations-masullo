module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Shift
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# The torsion in an injective resolution

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `I` be an injective resolution of `C`, with
divisible terms, and let multiplication by `m` be injective on `C`. The complex of `m`-torsion in
`I` has only one cohomology object. It is `C/m`, placed in degree one and not in degree zero.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
universe w w' v v' u u'

variable {A : Type u} [Category.{v} A] [Abelian A] {C : A} (I : InjectiveResolution C) {m : ℕ}

/-- The identification of the resolved object with cohomology in degree zero. -/
private def zeroIso : C ≅ I.cocomplex.homology 0 :=
  (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 C).symm ≪≫ isoOfQuasiIsoAt I.ι 0

private theorem zeroIso_smul (m : ℕ) : (zeroIso I).hom ≫ homologyMap (m • 𝟙 I.cocomplex) 0 =
    (m • 𝟙 C) ≫ (zeroIso I).hom := by
  have e : homologyMap (m • 𝟙 I.cocomplex) 0 = m • 𝟙 _ := by
    have := (homologyFunctor A (ComplexShape.up ℕ) 0).map_nsmul (f := 𝟙 I.cocomplex) (n := m)
    exact this.trans (congrArg (m • ·) (homologyMap_id _ _))
  rw [e, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion complex has cohomology only in degree
one. -/
public theorem torsion_onlyFirst (hd : TorsionTotal.Divisible m I.cocomplex) (hm : Mono (m • 𝟙 C)) :
    OnlyFirst ((TorsionTotal.part m A).obj I.cocomplex) := by
  have hS := TorsionTotal.sequence_exact m I.cocomplex hd
  constructor
  · rw [exactAt_iff_isZero_homology]
    have h₁ : Mono (homologyMap (TorsionTotal.sequence m I.cocomplex).f 0) := by
      have := hS.mono_f
      exact mono_homologyMap_of_mono_of_not_rel _ 0 (by simp)
    have h₂ : Mono (homologyMap (m • 𝟙 I.cocomplex) 0) := by
      have e : homologyMap (m • 𝟙 I.cocomplex) 0 =
          (zeroIso I).inv ≫ (m • 𝟙 C) ≫ (zeroIso I).hom := by
        rw [Iso.eq_inv_comp, zeroIso_smul]
      rw [e]; infer_instance
    have z : homologyMap (TorsionTotal.sequence m I.cocomplex).f 0 ≫
        homologyMap (m • 𝟙 I.cocomplex) 0 = 0 := by
      refine (homologyMap_comp _ _ _).symm.trans ?_
      exact (congrArg (fun f ↦ homologyMap f 0) (TorsionTotal.sequence m I.cocomplex).zero).trans
        (homologyMap_zero _ _ _)
    have z' := (cancel_mono (homologyMap (m • 𝟙 I.cocomplex) 0)).mp (z.trans zero_comp.symm)
    exact (IsZero.iff_id_eq_zero _).mpr
      ((cancel_mono (homologyMap (TorsionTotal.sequence m I.cocomplex).f 0)).mp
        ((congrArg (𝟙 _ ≫ ·) z').trans (comp_zero.trans zero_comp.symm)))
  · intro i
    rw [exactAt_iff_isZero_homology]
    exact (hS.homology_exact₁ (i + 1) (i + 2) rfl).isZero_of_both_zeros
      ((I.cocomplex_exactAt_succ i).isZero_homology.eq_of_src _ _)
      ((I.cocomplex_exactAt_succ (i + 1)).isZero_homology.eq_of_tgt _ _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the torsion complex in degree one
is the cokernel of multiplication by `m` on the resolved object. -/
public def torsionFirst (hd : TorsionTotal.Divisible m I.cocomplex)
    {Q : A} {c : C ⟶ Q} (z : (m • 𝟙 C) ≫ c = 0)
    (hc : IsColimit (CokernelCofork.ofπ c z)) :
    ((TorsionTotal.part m A).obj I.cocomplex).homology 1 ≅ Q := by
  have hS := TorsionTotal.sequence_exact m I.cocomplex hd
  let δ : I.cocomplex.homology 0 ⟶ ((TorsionTotal.part m A).obj I.cocomplex).homology 1 :=
    hS.δ 0 1 rfl
  have he : Epi δ := (hS.homology_exact₁ 0 1 rfl).epi_f
    ((I.cocomplex_exactAt_succ 0).isZero_homology.eq_of_tgt _ _)
  have hx := (hS.homology_exact₃ 0 1 rfl)
  have zδ : homologyMap (m • 𝟙 I.cocomplex) 0 ≫ δ = 0 := hS.comp_δ 0 1 rfl
  have hx' : (ShortComplex.mk _ _ zδ).Exact := hx
  have z' : (m • 𝟙 C) ≫ (zeroIso I).hom ≫ δ = 0 := by
    rw [← Category.assoc, ← zeroIso_smul, Category.assoc, zδ, comp_zero]
  have hy : (ShortComplex.mk _ _ z').Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ z')
      (S₂ := ShortComplex.mk _ _ zδ) (zeroIso I) (zeroIso I) (Iso.refl _) (zeroIso_smul I m)
      (Category.comp_id _).symm)).mpr hx'
  have he' : Epi (ShortComplex.mk _ _ z').g := epi_comp _ _
  exact hy.gIsCokernel.coconePointUniqueUpToIso hc

/-- Maps into an injective object extend over multiplication by `m`, so the torsion in it has no
higher extensions from an object without `m`-torsion. -/
public theorem torsion_acyclic {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (P : B) (hP : Mono (m • 𝟙 P)) {J : A} [Injective J]
    (hJ : Epi (m • 𝟙 J)) (j : ℕ) :
    Subsingleton (Ext.{w'} P (F.obj ((TorsionTotal.torsion m A).obj J)) (j + 1)) := by
  have hS : (ShortComplex.mk (kernel.ι (m • 𝟙 J)) (m • 𝟙 J) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have hF : (ShortComplex.mk (F.map (kernel.ι (m • 𝟙 J))) (F.map (m • 𝟙 J))
      ((ShortComplex.mk _ _ (kernel.condition (m • 𝟙 J))).map F).zero).ShortExact :=
    hS.map_of_exact F
  have : Injective (F.obj J) := F.injective_obj J
  refine ⟨fun a b ↦ ?_⟩
  suffices h : ∀ x : Ext.{w'} P (F.obj ((TorsionTotal.torsion m A).obj J)) (j + 1), x = 0 from
    (h a).trans (h b).symm
  intro x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ P hF x (Ext.eq_zero_of_injective _) rfl
  cases j with
  | succ j =>
    exact hy.symm.trans ((congrArg (fun a ↦ Ext.comp a hF.extClass rfl)
      (Ext.eq_zero_of_injective y)).trans (Ext.zero_comp _ _ _ _ _))
  | zero =>
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    have e : Injective.factorThru y (m • 𝟙 P) ≫ F.map (m • 𝟙 J) = y := by
      have := Injective.comp_factorThru y (m • 𝟙 P)
      rw [Preadditive.nsmul_comp, Category.id_comp] at this
      have k : F.map (m • 𝟙 J) = m • 𝟙 (F.obj J) :=
        F.map_nsmul.trans (congrArg (m • ·) (F.map_id J))
      refine (congrArg (Injective.factorThru y (m • 𝟙 P) ≫ ·) k).trans ?_
      exact (Preadditive.comp_nsmul _ _ _).trans
        ((congrArg (m • ·) (Category.comp_id _)).trans this)
    rw [← hy, ← e]
    refine (congrArg (fun a ↦ Ext.comp a hF.extClass rfl) (Ext.mk₀_comp_mk₀ _ _).symm).trans ?_
    refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans ?_
    exact (congrArg (fun a ↦ Ext.comp _ a rfl) hF.comp_extClass).trans (Ext.comp_zero _ _ _ _ _)

end Masullo.Complete.BettiLattices.FormalGluing
