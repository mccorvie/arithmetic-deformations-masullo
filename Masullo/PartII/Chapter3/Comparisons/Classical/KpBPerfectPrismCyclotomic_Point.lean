module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBAffineEtaleComparison
import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# The generic fibre at a point

Paper: Complete Theorem II.3.8.4.1 and Example II.3.8.4.2, p. 211. Let `X = Spec(A/I)`. The Adams
pullback of `A/I` is `C = B/J`, because `C` is `p`-adically complete. Hence the ring `T` in the
étale comparison is the residue ring `C₁ = B'/J'` of the perfect target when `C₁` is `p`-adically
complete, and `Spec(T[1/p])` is the spectrum of `C₁[1/p]`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory AlgebraicGeometry TauCeti Prismatic
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open scoped TensorProduct

universe u

local instance pointFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Rings

private theorem tensor_bijective {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (h : Function.Bijective (algebraMap R T)) :
    Function.Bijective (algebraMap S (S ⊗[R] T)) := by
  let e : R ≃ₐ[R] T := AlgEquiv.ofBijective (Algebra.ofId R T) h
  let i : S ≃ₐ[S] S ⊗[R] T :=
    (Algebra.TensorProduct.rid R S S).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e)
  have hi : ⇑(algebraMap S (S ⊗[R] T)) = i := funext fun x => (i.commutes x).symm
  rw [hi]
  exact i.bijective

private theorem completion_bijective (p : ℕ) {S Q : Type u} [CommRing S] [CommRing Q]
    (e : S ≃+* Q) (h : IsAdicComplete (Ideal.span {(p : S)}) S) :
    Function.Bijective (algebraMap Q (AdicCompletion (Ideal.span {(p : Q)}) Q)) := by
  have hQ := (IsAdicComplete.congr_ringEquiv (Ideal.span {(p : S)}) e).mpr h
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hQ
  exact AdicCompletion.of_bijective _ _

private theorem localization_equiv (n : ℕ) {O Q : Type u} (L : Type u) [CommRing O] [CommRing Q]
    [CommRing L] [Algebra O L] [IsLocalization.Away (n : O) L] (k : O ≃+* Q) :
    Nonempty (L ≃+* Localization.Away (n : Q)) := by
  have hk : (Submonoid.powers (n : O)).map k.toMonoidHom = Submonoid.powers (n : Q) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers (map_natCast k n)
  exact ⟨IsLocalization.ringEquivOfRingEquiv L (Localization.Away (n : Q)) k hk⟩

end Rings

section Point

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} {N : Normalization G}
  {B' : CommAlgCat.{u} (CompletedBase G p)} (T : PerfectTarget p N B')

local notation "C₀" => CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "C₁" => B' ⧸ (@Prism.ideal p.val _ B' _ (PerfectTarget.delta T) (PerfectTarget.prism T))

include N in
private theorem cartier_complete : IsAdicComplete (Ideal.span {(p.val : C₀)}) C₀ := by
  let P := completedBP p N
  have h : P.obj.prism.ideal = Ideal.span {toCompletedBase G p (N.d p)} := by
    change (G.J p).map (toCompletedBase G p) = _
    rw [← N.generates p, Ideal.map_span, Set.image_singleton]
  exact boundedPrism_residue_complete P.obj.prism P.property ⟨_, h⟩

include N in
/-- The Adams pullback of `A/I` is `C = B/J`. -/
private theorem pullback_bijective (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]
    (h : Function.Bijective (algebraMap (A ⧸ G.I) R)) :
    Function.Bijective (algebraMap C₀ (adamsPullback G R p)) := by
  let := (completedResidue G p).toAlgebra
  have h₁ := tensor_bijective (S := C₀) h
  have h₂ := completion_bijective p.val (RingEquiv.ofBijective _ h₁) (cartier_complete (N := N))
  exact h₂.comp h₁

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Suppose `A/I → R` is an isomorphism and the residue
ring `B'/J'` of the perfect target is a `p`-adically complete ring `O`. Then `Spec(T[1/p])` is the
spectrum of `O[1/p]`. -/
theorem genericFibre_point (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]
    (h : Function.Bijective (algebraMap (A ⧸ G.I) R)) {O L : Type u} [CommRing O] [CommRing L]
    [Algebra O L] [IsLocalization.Away (p.val : O) L]
    (hO : IsAdicComplete (Ideal.span {(p.val : O)}) O) (e : C₁ ≃+* O) :
    Nonempty (EtaleCoefficients.genericFibre T R ≅ Spec (CommRingCat.of L)) := by
  let alg : Algebra C₀ C₁ := T.residue.toAlgebra
  have h₀ : Function.Bijective (algebraMap C₀ (adamsPullback G R p)) :=
    pullback_bijective (N := N) R h
  have h₁ := tensor_bijective (S := C₁) h₀
  let i := e.symm.trans (RingEquiv.ofBijective _ h₁)
  obtain ⟨l⟩ := localization_equiv p.val L
    (i.trans (RingEquiv.ofBijective _ (completion_bijective p.val i hO)))
  exact ⟨Scheme.Spec.mapIso l.toCommRingCatIso.op⟩

end Point

section Joint

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) {R : Type u} [CommRing R]
  (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

private theorem affineScalars_bijective [IsIso g] : Function.Bijective (affineScalars J g) := by
  have h : Function.Bijective ((affineScalars J g) ∘ J.residueMap) := by
    have he : (affineScalars J g) ∘ J.residueMap = (Spec.preimage g).hom :=
      funext (affineScalars_residue J g)
    have : IsIso (Spec.preimage g) := by
      have h₁ : IsIso (Spec.map (Spec.preimage g)) := by rw [Spec.map_preimage]; infer_instance
      have : IsIso (Scheme.Spec.map (Spec.preimage g).op) := h₁
      have : IsIso (Spec.preimage g).op := isIso_of_reflects_iso _ Scheme.Spec
      exact isIso_of_op _
    rw [he]
    exact ConcreteCategory.bijective_of_isIso (Spec.preimage g)
  exact (Function.Bijective.of_comp_iff _ J.residueMap_bijective).mp h

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The generic fibre in the affine étale comparison for
an isomorphism `Spec R → Spec(A/I)`. -/
theorem affineGenericFibre_point [IsIso g] {p : Nat.Primes}
    {B' : CommAlgCat.{u} (CompletedBase J.prism p)} (T : PerfectTarget p J.normalization B')
    {O L : Type u} [CommRing O] [CommRing L] [Algebra O L] [IsLocalization.Away (p.val : O) L]
    (hO : IsAdicComplete (Ideal.span {(p.val : O)}) O)
    (e : (B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism)) ≃+* O) :
    Nonempty (affineGenericFibre J g T ≅ Spec (CommRingCat.of L)) := by
  let := (affineScalars J g).toAlgebra
  exact genericFibre_point T R (affineScalars_bijective J g) hO e

end Joint

end Masullo.ADIV.PrimeComparison.KpBMarked
