module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Descent of the cone of multiplication by `m`

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

Complexes with descent are closed under shifts and under cones and fibres (`local_first`,
`local_third`). We use this to compare finite coefficients. Let `f : K ⟶ L` be a map of complexes
in nonnegative degrees, on whose terms multiplication by `m` is surjective. If `f` induces a
quasi-isomorphism on the subcomplexes killed by `m` and `L` has descent, then the cone of
multiplication by `m` on `K` has descent (`local_cone`). The map `f` need not be a
quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits DerivedCategory Pretriangulated
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

attribute [local instance] HasDerivedCategory.standard

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]

section Triangles

variable (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private def killed : ObjectProperty (DerivedCategory B) :=
  fun T ↦ IsZero (L.mapDerivedCategory.obj T)

private theorem killed_shift : (killed L).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun T hT ↦
    ((shiftFunctor (DerivedCategory D) n).map_isZero hT).of_iso
      ((L.mapDerivedCategory.commShiftIso n).app T)⟩

private theorem local_iff (K : DerivedCategory B) :
    IsLocalComplex L K ↔ (killed L).rightOrthogonal K :=
  ⟨fun h T g hT ↦ h T hT g, fun h _ hT g ↦ h g hT⟩

/-- Descent passes along isomorphisms. -/
theorem local_congr {K M : DerivedCategory B} (e : K ≅ M) (h : IsLocalComplex L K) :
    IsLocalComplex L M := by
  intro T hT g
  rw [← cancel_mono e.inv, h T hT (g ≫ e.inv), zero_comp]

/-- The fibre of a map of complexes with descent has descent. -/
theorem local_first (T : Triangle (DerivedCategory B)) (hT : T ∈ distTriang (DerivedCategory B))
    (h₂ : IsLocalComplex L T.obj₂) (h₃ : IsLocalComplex L T.obj₃) : IsLocalComplex L T.obj₁ := by
  have := killed_shift L
  rw [local_iff] at h₂ h₃ ⊢
  exact (killed L).rightOrthogonal.ext_of_isTriangulatedClosed₁ T hT h₂ h₃

/-- The cone of a map of complexes with descent has descent. -/
theorem local_third (T : Triangle (DerivedCategory B)) (hT : T ∈ distTriang (DerivedCategory B))
    (h₁ : IsLocalComplex L T.obj₁) (h₂ : IsLocalComplex L T.obj₂) : IsLocalComplex L T.obj₃ := by
  have := killed_shift L
  rw [local_iff] at h₁ h₂ ⊢
  exact (killed L).rightOrthogonal.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- Descent is invariant under shifts. -/
theorem local_shift (K : DerivedCategory B) (h : IsLocalComplex L K) (n : ℤ) :
    IsLocalComplex L (K⟦n⟧) := by
  have := killed_shift L
  rw [local_iff] at h ⊢
  exact (killed L).rightOrthogonal.le_shift n _ h

end Triangles

section Extension

local notation "emb" => ComplexShape.embeddingUpNat

/-- A short exact sequence of complexes in nonnegative degrees gives a distinguished triangle. -/
theorem exists_triangle (S : ShortComplex (CochainComplex B ℕ)) (hS : S.ShortExact) :
    ∃ δ, Triangle.mk (Q.map (HomologicalComplex.extendMap S.f emb))
      (Q.map (HomologicalComplex.extendMap S.g emb)) δ ∈ distTriang (DerivedCategory B) := by
  let E := ComplexShape.embeddingUpNat.extendFunctor B
  have h : (S.map E).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      exact ShortComplex.shortExact_of_iso
        (S.mapNatIso (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso B hn)).symm
        ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n)
    · have hz (K : CochainComplex B ℕ) : IsZero ((K.extend emb).X i) :=
        K.isZero_extend_X emb i fun n h ↦ hi ⟨n, h⟩
      exact
        { exact := ShortComplex.exact_of_isZero_X₂ _ (hz _)
          mono_f := (hz S.X₁).mono _
          epi_g := (hz S.X₃).epi _ }
  exact ⟨_, triangleOfSES_distinguished h⟩

variable (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Descent for the cone of multiplication by `m`, from a comparison of the subcomplexes killed by
`m` with a complex which has descent. -/
theorem local_cone (m : ℕ) {K M : CochainComplex B ℕ} (f : K ⟶ M)
    (hK : TorsionTotal.Divisible m K) (hM : TorsionTotal.Divisible m M)
    (hf : QuasiIso ((TorsionTotal.part m B).map f))
    (hl : IsLocalComplex L (Q.obj (M.extend emb)))
    (T : Triangle (DerivedCategory B)) (hT : T ∈ distTriang (DerivedCategory B))
    (e : T.obj₁ ≅ Q.obj (K.extend emb)) (e' : T.obj₂ ≅ Q.obj (K.extend emb))
    (he : T.mor₁ ≫ e'.hom = e.hom ≫ (m • 𝟙 _)) : IsLocalComplex L T.obj₃ := by
  have key (N : CochainComplex B ℕ) :
      Q.map (HomologicalComplex.extendMap (m • 𝟙 N) emb) = m • 𝟙 (Q.obj (N.extend emb)) := by
    have h : HomologicalComplex.extendMap (m • 𝟙 N) emb = m • 𝟙 (N.extend emb) :=
      ((ComplexShape.embeddingUpNat.extendFunctor B).map_nsmul).trans
        (congrArg (m • ·) ((ComplexShape.embeddingUpNat.extendFunctor B).map_id N))
    rw [h, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  obtain ⟨δ, hδ⟩ := exists_triangle _ (TorsionTotal.sequence_exact m K hK)
  obtain ⟨ε, hε⟩ := exists_triangle _ (TorsionTotal.sequence_exact m M hM)
  have h₁ := local_first L _ hε hl hl
  have : IsIso (Q.map (HomologicalComplex.extendMap ((TorsionTotal.part m B).map f) emb)) := by
    have := (HomologicalComplex.quasiIso_extendMap_iff ((TorsionTotal.part m B).map f) emb).mpr hf
    infer_instance
  have h₂ : IsLocalComplex L (Q.obj (((TorsionTotal.part m B).obj K).extend emb)) :=
    local_congr L (asIso (Q.map (HomologicalComplex.extendMap
      ((TorsionTotal.part m B).map f) emb))).symm h₁
  have hr := rot_of_distTriang _ hδ
  let i := isoTriangleOfIso₁₂ _ _ hr hT e.symm e'.symm (by
    change Q.map (HomologicalComplex.extendMap (m • 𝟙 K) emb) ≫ e'.inv = e.inv ≫ T.mor₁
    rw [key, Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc])
  exact local_congr L (Triangle.π₃.mapIso i) (local_shift L _ h₂ 1)

end Extension

end Masullo.Foundations.PrismaticSite.ArcTopology
