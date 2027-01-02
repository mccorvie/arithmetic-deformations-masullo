module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Restriction
import Masullo.PartII.Chapter3.PrimewiseComparison.Imports
import StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion
import StacksFrontier.RingTheory.AdicCompletion.QuotEquivMapPow

/-!
# Regularity on the completed marked terms

Paper: Complete Theorem II.3.8.2.1, p. 208. Pass to the joint completion of the flat uncompleted envelope.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory TauCeti AlgebraicGeometry
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

private theorem complete_flat {S : Type u} [CommRing S] [IsNoetherianRing A]
    (c : A →+* S) (hc : c.Flat) (I : Ideal A) :
    ((algebraMap S (AdicCompletion (I.map c) S)).comp c).Flat := by
  let := c.toAlgebra
  have : Module.Flat A S := hc
  have := adicCompletion_flat_of_flat I S
  let e := adicCompletionLinearEquivMap I S
  let D := AdicCompletion (I.map c) S
  let f := (algebraMap S D).comp c
  have he (x : A) (y : AdicCompletion I S) : e (x • y) = f x * e y := by
    rw [map_smul, RingHom.comp_apply, ← Algebra.smul_def]
    exact (IsScalarTower.algebraMap_smul S x (e y)).symm
  let := f.toAlgebra
  let a : AdicCompletion I S ≃ₗ[A] D := { e.toAddEquiv with map_smul' := he }
  exact Module.Flat.of_linearEquiv a.symm

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
  {N : Normalization G} {V : Chart G R} {p : Nat.Primes}

local notation "baseIdeal" => Ideal.span {((p : ℕ) : A)} ⊔ G.I
local notation "P" => fun a : ℕ => MvPolynomial (Fin (a+1) × V.generators) A
local notation "K" => fun a => RingHom.ker (V.augmentation a)
local notation "E" => fun a => N.envelope (V.toric a) (K a)
local notation "coeff" => fun a : ℕ => RingHom.comp (algebraMap (P a) (E a)) (algebraMap A (P a))
local notation "HE" => fun a : ℕ => Ideal.map (algebraMap (P a) (E a))
  (Ideal.map (algebraMap A (P a)) (baseIdeal))
local notation "B" => CompletedBase G p

/-- Transfer the flatness of the coefficient homomorphism to any marked Adams
presentation, using its specified compatibility on the original coefficients. -/
theorem marked_flat (D : MarkedDiagram N V p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) (ha : (coeff a.len).Flat) :
    ((algebraMap B (D.algebras.obj a)).comp (algebraMap A B)).Flat := by
  let C := AdicCompletion (HE a.len) (E a.len)
  let f := (algebraMap (E a.len) C).comp (coeff a.len)
  let e := hD.choose a
  have eg : e.toRingHom.comp f =
      (algebraMap B (D.algebras.obj a)).comp (algebraMap A B) :=
    RingHom.ext (hD.choose_spec.1 a)
  rw [← eg]
  have : IsNoetherianRing A := N.noetherian
  have hh : (baseIdeal).map (coeff a.len) = HE a.len := (Ideal.map_map _ _).symm
  have hf := complete_flat (coeff a.len) ha (baseIdeal)
  rw [hh] at hf
  exact hf.comp (RingHom.Flat.of_bijective e.bijective)

end Masullo.ADIV.PrimeComparison.MarkedDescent
