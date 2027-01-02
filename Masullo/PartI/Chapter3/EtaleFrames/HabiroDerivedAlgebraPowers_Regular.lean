module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraPowers_Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.Homology.TorAmplitude.Comparison

/-!
# Derived reduction on complexes regular term by term

Paper: Complete I.3.2.1.4, p. 85. For such a complex, tensoring with
the principal quotient is already derived, even if the complex is
unbounded or not given with a flatness witness.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.PrincipalTensor
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open CochainComplex.DerivedTensor StacksDraft.TorAmplitude DerivedCategory
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open scoped TensorProduct Pointwise
universe u
variable {R : Type u} [CommRing R]
local notation "upZ" => ComplexShape.up ℤ
local notation "ι₀" => CochainComplex.singleFunctor (ModuleCat R) 0
local notation "R₀" => ModuleCat.of R R
local notation "unitR" => (𝟙_ (CochainComplex (ModuleCat R) ℤ))
variable (r : R)
local notation "I" => (Ideal.span (singleton r : Set R))
local notation "Y" => (ModuleCat.of R (R ⧸ (I)))

attribute [local instance] HasDerivedCategory.standard

variable {K L : CochainComplex (ModuleCat.{u} R) ℤ}

/-- Surjectivity and kernel formula for quotienting by a principal ideal,
on the actual morphism in every cochain degree. -/
@[expose] def IsQuotient (q : K ⟶ L) : Prop :=
  ∀ n, Function.Surjective (q.f n) ∧ ∀ x, q.f n x = 0 ↔ ∃ y, r • y = x

private def sequence (q : K ⟶ L) (hq : IsQuotient r q) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K) q (by
    ext1 n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((hq n).2 (r • x)).mpr ⟨x, rfl⟩)

private theorem sequence_exact {q : K ⟶ L} (hq : IsQuotient r q)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (sequence r q hq).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (hq n).1
  exact (hq n).2

/-- Identify an explicit quotient complex with tensoring by the ring quotient. -/
def identify {q : K ⟶ L} (hq : IsQuotient r q) (hK : ∀ n, IsSMulRegular (K.X n) r) :
    K ⊗ (ι₀).obj Y ≅ L :=
  (sequence_exact r (reduce_quotient r K) hK).gIsCokernel.coconePointUniqueUpToIso
    (sequence_exact r hq hK).gIsCokernel

theorem reduce_identify {q : K ⟶ L} (hq : IsQuotient r q) (hK : ∀ n, IsSMulRegular (K.X n) r) :
    reduce r K ≫ (identify r hq hK).hom = q :=
  (sequence_exact r (reduce_quotient r K) hK).gIsCokernel.comp_coconePointUniqueUpToIso_hom
    (sequence_exact r hq hK).gIsCokernel WalkingParallelPair.one

theorem reduce_epi (hK : ∀ n, IsSMulRegular (K.X n) r) : Epi (reduce r K) :=
  (sequence_exact r (reduce_quotient r K) hK).epi_g

theorem reduce_natural (f : K ⟶ L) :
    f ≫ reduce r L = reduce r K ≫ (f ⊗ₘ 𝟙 ((ι₀).obj Y)) := by
  unfold reduce
  rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

private theorem reduce_quasiIso (f : K ⟶ L) (hf : QuasiIso f)
    (hK : ∀ n, IsSMulRegular (K.X n) r) (hL : ∀ n, IsSMulRegular (L.X n) r) :
    QuasiIso (f ⊗ₘ 𝟙 ((ι₀).obj Y)) := by
  let φ : sequence r _ (reduce_quotient r K) ⟶ sequence r _ (reduce_quotient r L) :=
    { τ₁ := f, τ₂ := f, τ₃ := f ⊗ₘ 𝟙 ((ι₀).obj Y)
      comm₁₂ := by
        change f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      comm₂₃ := reduce_natural r f }
  exact HomologySequence.quasiIso_τ₃ φ (sequence_exact r (reduce_quotient r K) hK)
    (sequence_exact r (reduce_quotient r L) hL) hf hf

/-- The actual comparison from derived to ordinary tensor is invertible. -/
theorem comparison_iso (hr : IsRegular r) (hK : ∀ n, IsSMulRegular (K.X n) r) :
    IsIso (tensorComparison K ((ι₀).obj Y)) := by
  obtain ⟨P, p, hP, hfl, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  obtain ⟨N, q, hN, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} ((ι₀).obj Y)
  have hreg (i) : IsSMulRegular (P.X i) r := Module.Flat.isSMulRegular_of_isRegular hr
  have ht : QuasiIso (p ⊗ₘ q) := by
    have h₁ : QuasiIso (𝟙 P ⊗ₘ q) := by
      rw [id_tensorHom]
      exact quasiIso_tensorLeft_map P hP q
    have h₂ := reduce_quasiIso r p hp hreg hK
    have he : (𝟙 P ⊗ₘ q) ≫ (p ⊗ₘ 𝟙 ((ι₀).obj Y)) = (p ⊗ₘ q) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [← he]
    exact quasiIso_comp _ _
  apply (isIso_comp_left_iff (tensorMap (Q.map p) (Q.map q)) _).mp
  rw [tensorComparison_spec p q hP hN]
  infer_instance

end Masullo.Complete.EInfinity.PrincipalTensor
