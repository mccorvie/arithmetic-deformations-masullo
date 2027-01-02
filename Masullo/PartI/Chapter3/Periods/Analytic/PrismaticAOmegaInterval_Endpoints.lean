module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Pointed
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Difference

/-!
# Interpolation in a pointed interval

Paper: Complete I.3.5.3.1, p. 102. Coordinates may be combined as soon as their difference is
divisible by q − 1. The left coordinate fixes the residue class.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

open CategoryTheory
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p} (D : QTest b)
local notation "A" => D.U.right.obj.carrier
local notation "q" => D.U.hom.hom.toRingHom b.q
local notation "t₀" => q - 1
local notation "E" => pairs t₀
local notation "ι" => algebraMap A E

theorem join_delta (ht : IsRegular (param D))
    {x y : A} (h : param D ∣ y - x)
    (hx : delta p.val x = 0) (hy : delta p.val y = 0) :
    @delta p.val (test D ht).U.right.obj.carrier inferInstance inferInstance
      (join (param D) x y h) = 0 := by
  let := deltaStructure D.pair.delta_q D.pair.pRegular
  change delta p.val (join t₀ x y h) = 0
  apply ext
  · exact (left_delta D.pair.delta_q D.pair.pRegular (join t₀ x y h)).trans
      (hx.trans (map_zero (left t₀)).symm)
  · exact (right_delta D.pair.delta_q D.pair.pRegular (join t₀ x y h)).trans
      (hy.trans (map_zero (right t₀)).symm)

theorem join_reduce (ht : IsRegular (param D))
    {x y : A} (h : param D ∣ y - x) :
    Ideal.Quotient.mk (test D ht).J (join (param D) x y h) =
      QTest.modJ b (base D ht) (Ideal.Quotient.mk D.J x) := by
  rw [QTest.modJ_mk]
  apply Ideal.Quotient.eq.mpr
  change x - x ∈ D.J
  rw [sub_self]
  exact D.J.zero_mem

theorem finish_next (ht : IsRegular (param D)) (k : ℕ) {x : (test D ht).U.right.obj.carrier}
    (hx : param (test D ht) ^ k ∣ x) (h0 : (start D ht).map.right.hom.toRingHom x = 0) :
    param D ^ (k + 1) ∣ (finish D ht).map.right.hom.toRingHom x := by
  rw [param_test D ht] at hx
  exact next_power (param D) ht k hx h0

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
