module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Adams
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Envelope
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.EnvelopeFlat
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Masullo.PartII.Chapter3.PrimewiseComparison.Toric

/-! Complete II.3.8.2.5, p. 208. The affine crystalline situation over a
crystalline prism (D,(p)) with a PD ideal H containing p, and the toric
coordinates in its completed PD envelopes. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory MvPolynomial TauCeti
open Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
    (p : Nat.Primes) [Fact p.val.Prime]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The coefficients of the
crystalline specialization: a Frobenius-compatible map b to a p-torsion-free
δ-ring D with bJ = (p), and a PD ideal H of D containing p and b(I). -/
structure CrystallineTarget (D : Type u) [CommRing D] [DeltaRing p.val D] where
  b : B →+* D
  regular : IsRegular (p.val : D)
  complete : IsAdicComplete (Ideal.span {(p.val : D)}) D
  ideal : Ideal.map b (Ideal.map (toCompletedBase G p) (G.J p)) = Ideal.span {(p.val : D)}
  frobenius (x) : b (completedFrobenius p N x) = DeltaRing.frobenius p.val D (b x)
  H : Ideal D
  powers : DividedPowers H
  mem : (p.val : D) ∈ H
  le : G.I ≤ H.comap (b.comp (toCompletedBase G p))
  atPrime : Algebra (DividedPowers.IntegersAtPrime p.val) D

namespace CrystallineTarget

variable {N p} {D : Type u} [CommRing D] [DeltaRing p.val D] (S : CrystallineTarget N p D)
    (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]

/-- The map on residue rings, A/I → D/H. -/
@[expose] def u : A ⧸ G.I →+* D ⧸ S.H :=
  Ideal.quotientMap S.H (S.b.comp (toCompletedBase G p)) S.le

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The affine crystalline
situation over (D,H,γ) with special fibre (D/H) ⊗_{A/I} R. -/
@[expose] def situation : AffineCrystallineSituation.{u,u} where
  p := p.val
  prime := ⟨p.property⟩
  A := DividedPowerRing.of D S.H S.powers
  C := fibre S.u R
  algebraAtPrime := S.atPrime
  algebraC := ((algebraMap (D ⧸ S.H) (fibre S.u R)).comp (Ideal.Quotient.mk S.H)).toAlgebra
  ideal_map_eq_bot := by
    change Ideal.map ((algebraMap (D ⧸ S.H) (fibre S.u R)).comp (Ideal.Quotient.mk S.H)) S.H = ⊥
    rw [← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]
  prime_nilpotent := by
    have h : (p.val : D ⧸ S.H) = 0 := (map_natCast (Ideal.Quotient.mk S.H) p.val).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr S.mem)
    have h' : (p.val : fibre S.u R) = 0 :=
      (map_natCast (algebraMap (D ⧸ S.H) (fibre S.u R)) p.val).symm.trans
        ((congrArg _ h).trans (map_zero _))
    exact h' ▸ IsNilpotent.zero

/-- The coordinate 1 ⊗ r on the special fibre. -/
@[expose] def coordinate : R →+* fibre S.u R :=
  letI := S.u.toAlgebra
  (Algebra.TensorProduct.includeRight (R := A ⧸ G.I) (A := D ⧸ S.H) («B» := R)).toRingHom

theorem coordinate_algebraMap (a : A ⧸ G.I) :
    S.coordinate R (algebraMap _ R a) = algebraMap (D ⧸ S.H) (fibre S.u R) (S.u a) := by
  let := S.u.toAlgebra
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := D ⧸ S.H) («B» := R) (R := A ⧸ G.I) a).symm

variable {R} (V : Chart G R)

/-- The polynomial presentation of the special fibre by the generators of
the chart, with no Frobenius applied. -/
@[expose] def presentation :
    MvPolynomial V.generators (S.situation R).A →ₐ[(S.situation R).A] (S.situation R).C :=
  aeval (fun v : V.generators => S.coordinate R v.val)

theorem presentation_surjective : Function.Surjective (S.presentation V) := by
  let := S.u.toAlgebra
  have hs : Function.Surjective (aeval (R := A ⧸ G.I) (Subtype.val : V.generators → R)) :=
    (AlgHom.range_eq_top _).mp ((Algebra.adjoin_eq_range (A ⧸ G.I)
      (V.generators : Set R)).symm.trans V.generate)
  have hr (r : R) : S.coordinate R r ∈ (S.presentation V).range := by
    obtain ⟨z, rfl⟩ := hs r
    induction z using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (S.u a)
      rw [aeval_C, coordinate_algebraMap, ← hd]
      exact (S.presentation V).range.algebraMap_mem d
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | mul_X x i hx =>
      rw [map_mul, map_mul]
      refine mul_mem hx ⟨X i, ?_⟩
      exact (aeval_X _ i).trans (congrArg (S.coordinate R) (aeval_X _ i).symm)
  intro y
  change y ∈ (S.presentation V).range
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul d r =>
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    have he : (Ideal.Quotient.mk S.H d ⊗ₜ[A ⧸ G.I] r : (D ⧸ S.H) ⊗[A ⧸ G.I] R) =
        (Ideal.Quotient.mk S.H d ⊗ₜ[A ⧸ G.I] (1 : R)) * ((1 : D ⧸ S.H) ⊗ₜ[A ⧸ G.I] r) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [he]
    exact mul_mem ((S.presentation V).range.algebraMap_mem d) (hr r)

/-- The cosimplicial D-algebra of completed PD envelopes attached to the
chart on the special fibre. -/
@[expose] def diagram : CosimplicialObject (CommAlgCat.{u} D) :=
  completedPDChart (S.situation R) (S.presentation V) (S.presentation_surjective V)

/-- The presentation map of the completed PD envelope in degree n. -/
@[expose] def poly (n : ℕ) : MvPolynomial (Fin (n+1) × V.generators) D →+* (S.diagram V).obj ⦋n⦌ :=
  tensorPowerEnvelopeMap (S.situation R) (S.presentation V) (S.presentation_surjective V) n

end CrystallineTarget
end Masullo.ADIV.PrimeComparison
