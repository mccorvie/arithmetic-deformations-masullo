module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatCokernels
public import StacksFrontier.Homology.KFlat.Flat
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import StacksFrontier.Homology.KFlat.Closure
import StacksFrontier.Homology.KFlat.TensorExactAbove
import Mathlib.Algebra.Homology.Embedding.Basic
import Mathlib.RingTheory.Flat.Basic

/-! Complete II.3.8.2.5, p. 208. A nonnegative complex with flat terms and flat
cokernels of its differentials is K-flat. No bound on its flat dimension is
needed: its canonical truncations have flat terms. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.FlatCokernels

open CategoryTheory CategoryTheory.Limits CochainComplex.KFlat

universe u v

variable {R : Type u} [CommRing R]

private theorem flat_of_ker {A B : Type (max u v)} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Flat R A] [Module.Flat R B] (f : A →ₗ[R] B)
    (hf : Function.Surjective f) (N : Submodule R A) (hN : LinearMap.ker f = N) :
    Module.Flat R N := by
  subst hN
  exact flat_ker_of_surjective f hf

private theorem flat_cycles (C : CochainComplex (ModuleCat.{max u v} R) ℤ)
    [∀ i, Module.Flat R (C.X i)] (k : ℤ)
    (hk : Module.Flat R (C.X (k + 1) ⧸ LinearMap.range (C.d k (k + 1)).hom)) :
    Module.Flat R (C.cycles k) := by
  let g := (C.d k (k + 1)).hom
  have hrange : Module.Flat R (LinearMap.range g) :=
    flat_of_ker.{u, v} (LinearMap.range g).mkQ (Submodule.mkQ_surjective _) _ (Submodule.ker_mkQ _)
  have hker : Module.Flat R (LinearMap.ker g) :=
    flat_of_ker.{u, v} g.rangeRestrict g.surjective_rangeRestrict _ (LinearMap.ker_rangeRestrict g)
  let e : C.cycles k ≅ ModuleCat.of R (LinearMap.ker g) :=
    (C.cyclesIsKernel k (k + 1) (by simp)).conePointUniqueUpToIso (kernelIsKernel _) ≪≫
      ModuleCat.kernelIsoKer (C.d k (k + 1))
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- A complex with flat terms and flat cokernels is the union of its canonical
truncations, which are bounded above with flat terms. -/
theorem kFlat_of_cokernels (C : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (hC : ∀ i, Module.Flat R (C.X i))
    (hk : ∀ k, Module.Flat R (C.X (k + 1) ⧸ LinearMap.range (C.d k (k + 1)).hom)) :
    CochainComplex.KFlat.{u, v} C := by
  have hseq : ∀ k : ℕ, CochainComplex.KFlat.{u, v} ((truncLEFromSequence C 0).obj k) := by
    intro k
    change CochainComplex.KFlat.{u, v} (C.truncLE (0 + k))
    have := flat_cycles.{u, v} C (0 + k) (hk _)
    have : ∀ i, Module.Flat R ((C.truncLE (0 + k)).X i) := flat_truncLE_X.{u, v} C (0 + k)
    exact kFlat_of_flat.{u, v} (C.truncLE (0 + k)) (0 + k)
  exact CochainComplex.kFlat_of_iso.{u, v} ((colimit.isColimit _).coconePointUniqueUpToIso
    (truncLEFromCocone_isColimit C 0)) (kFlat_colimit.{u, 0, 0, v} _ hseq)

private theorem flat_coker_equiv {M N M' N' : Type (max u v)} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N') (e : M' ≃ₗ[R] M) (f : N ≃ₗ[R] N')
    (h : ∀ x, d' x = f (d (e x))) (hd : Module.Flat R (N ⧸ LinearMap.range d)) :
    Module.Flat R (N' ⧸ LinearMap.range d') := by
  refine Module.Flat.of_linearEquiv (Submodule.Quotient.equiv (LinearMap.range d)
    (LinearMap.range d') f ?_).symm
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e.symm x, by rw [h, e.apply_symm_apply]; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨e x, rfl⟩, (h x).symm⟩

/-- The same criterion for a complex in nonnegative degrees. -/
theorem kFlat_extend (K : CochainComplex (ModuleCat.{max u v} R) ℕ)
    (hK : ∀ i, Module.Flat R (K.X i))
    (hk : ∀ k, Module.Flat R (K.X (k + 1) ⧸ LinearMap.range (K.d k (k + 1)).hom)) :
    CochainComplex.KFlat.{u, v} (K.extend ComplexShape.embeddingUpNat) := by
  have hX (i : ℤ) : Module.Flat R ((K.extend ComplexShape.embeddingUpNat).X i) := by
    by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      exact Module.Flat.of_linearEquiv (K.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
      infer_instance
  refine kFlat_of_cokernels.{u, v} _ hX fun k => ?_
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = k
  · obtain ⟨n, hn⟩ := hi
    have hn' : ComplexShape.embeddingUpNat.f (n + 1) = k + 1 := by
      rw [← hn]
      rfl
    refine flat_coker_equiv.{u, v} (K.d n (n + 1)).hom _
      (K.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
      (K.extendXIso ComplexShape.embeddingUpNat hn').symm.toLinearEquiv (fun x => ?_) (hk n)
    rw [K.extend_d_eq ComplexShape.embeddingUpNat hn hn']
    rfl
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat k (fun n hn => hi ⟨n, hn⟩))
    have h : LinearMap.range ((K.extend ComplexShape.embeddingUpNat).d k (k + 1)).hom = ⊥ := by
      rw [LinearMap.range_eq_bot]
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
    have := hX (k + 1)
    exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ h)

/-- Raise the universe of the modules in a complex. -/
abbrev lift (K : CochainComplex (ModuleCat.{u} R) ℕ) : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  ((ModuleCat.uliftFunctor.{v, u} R).mapHomologicalComplex _).obj K

private theorem flat_coker_lift {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (d : M →ₗ[R] N) (d' : ULift.{v} M →ₗ[R] ULift.{v} N)
    (h : ∀ x, d' x = ⟨d x.down⟩) (hd : Module.Flat R (N ⧸ LinearMap.range d)) :
    Module.Flat R (ULift.{v} N ⧸ LinearMap.range d') := by
  refine Module.Flat.of_linearEquiv (Submodule.Quotient.equiv (LinearMap.range d')
    (LinearMap.range d) ULift.moduleEquiv ?_)
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.down, (congrArg ULift.down (h x)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨⟨x⟩, rfl⟩, congrArg ULift.down (h ⟨x⟩)⟩

/-- Paper: Complete Theorem II.3.8.2.5, p. 208. The closed fibre of a complex
with flat terms and cokernels is K-flat over the residue ring. -/
theorem kFlat_fibre {T : Type u} [CommRing T] {H : Ideal T}
    {L : CosimplicialObject (CommAlgCat.{u} T)} (h : Flat H L) :
    CochainComplex.KFlat.{u, v} ((lift.{u, v} (fibreComplex H L)).extend ComplexShape.embeddingUpNat) := by
  refine kFlat_extend.{u, v} _ (fun i => ?_) fun k => ?_
  · have := h.1 i
    exact Module.Flat.of_linearEquiv (ULift.moduleEquiv (R := T ⧸ H) (M := (fibreComplex H L).X i))
  · exact flat_coker_lift.{u, v} ((fibreComplex H L).d k (k + 1)).hom _ (fun _ => rfl) (h.2 k)

end Masullo.ADIV.PrimeComparison.FlatCokernels
