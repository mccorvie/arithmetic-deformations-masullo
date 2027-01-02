module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Pair

/-!
# Interval test and its projections

Paper: Complete I.3.5.3.1, p. 102. The interval has the same residue algebra. The two
retractions agree there, so both are pointed over the point induced from the ground test.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

open CategoryTheory

section Retract
variable {p : ℕ} [Fact p.Prime] {P : BP.{0} p}
  {q : P.obj.carrier} {J : Ideal P.obj.carrier}
local notation "A" => P.obj.carrier
local notation "E" => pairs (q - 1)
local notation "ι" => algebraMap A E
local notation "d₀" => qInteger q p

theorem diag_first (s : IsQPD P q J) (ht : IsRegular (q - 1)) :
    diagonal s ht ≫ first s ht = 𝟙 P := by
  apply ObjectProperty.hom_ext
  apply PrismCat.hom_ext
  apply RingHom.ext
  intro x
  exact (Prism.Hom.comp_apply _ _ x).trans (Prism.Hom.id_apply _ x).symm

theorem diag_last (s : IsQPD P q J) (ht : IsRegular (q - 1)) :
    diagonal s ht ≫ last s ht = 𝟙 P := by
  apply ObjectProperty.hom_ext
  apply PrismCat.hom_ext
  apply RingHom.ext
  intro x
  exact (Prism.Hom.comp_apply _ _ x).trans (Prism.Hom.id_apply _ x).symm
end Retract

open CategoryTheory
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p} (D : QTest b)
local notation "A" => D.U.right.obj.carrier
local notation "q" => D.U.hom.hom.toRingHom b.q
local notation "t₀" => q - 1
local notation "E" => pairs t₀
local notation "ι" => algebraMap A E

theorem diagonal_mem {x : A} (hx : x ∈ D.J) : ι x ∈ ideal t₀ D.J := hx

theorem diagonal_apply (ht : IsRegular t₀) (x : b.P.obj.carrier) :
    (D.U.hom ≫ diagonal D.pair ht).hom.toRingHom x = ι (D.U.hom.hom.toRingHom x) :=
  Prism.Hom.comp_apply _ _ _

@[expose] def test (ht : IsRegular t₀) : QTest b where
  U := Under.mk (D.U.hom ≫ diagonal D.pair ht)
  J := ideal t₀ D.J
  pair := by
    change IsQPD (bp D.pair ht)
      ((D.U.hom ≫ diagonal D.pair ht).hom.toRingHom b.q) (ideal t₀ D.J)
    rw [diagonal_apply D ht]
    exact pair D.pair ht
  over := by
    intro x hx
    change (D.U.hom ≫ diagonal D.pair ht).hom.toRingHom x ∈ ideal t₀ D.J
    rw [diagonal_apply]
    exact diagonal_mem D (D.over hx)
  scalar := (Ideal.quotientMap (I := D.J) (ideal t₀ D.J) ι
    (fun _ hx => diagonal_mem D hx)).comp D.scalar
  scalar_reduce x := by
    let u := Ideal.quotientMap (I := D.J) (ideal t₀ D.J) ι (fun _ hx => diagonal_mem D hx)
    change u (D.scalar (b.reduce x)) =
      Ideal.Quotient.mk (ideal t₀ D.J) ((D.U.hom ≫ diagonal D.pair ht).hom.toRingHom x)
    rw [D.scalar_reduce]
    refine (show u (Ideal.Quotient.mk D.J (D.U.hom.hom.toRingHom x)) =
      Ideal.Quotient.mk (ideal t₀ D.J) (ι (D.U.hom.hom.toRingHom x)) from
        Ideal.quotientMap_mk).trans ?_
    exact congrArg (Ideal.Quotient.mk (ideal t₀ D.J)) (diagonal_apply D ht x).symm

@[expose] def base (ht : IsRegular t₀) : D ⟶ test D ht :=
  ⟨Under.homMk (diagonal D.pair ht) rfl, fun _ hx => diagonal_mem D hx⟩

@[expose] def start (ht : IsRegular t₀) : test D ht ⟶ D :=
  ⟨Under.homMk (first D.pair ht) (by
    change (D.U.hom ≫ diagonal D.pair ht) ≫ first D.pair ht = D.U.hom
    rw [Category.assoc, diag_first, Category.comp_id]), fun _ hx => hx⟩

@[expose] def finish (ht : IsRegular t₀) : test D ht ⟶ D :=
  ⟨Under.homMk (last D.pair ht) (by
    change (D.U.hom ≫ diagonal D.pair ht) ≫ last D.pair ht = D.U.hom
    rw [Category.assoc, diag_last, Category.comp_id]),
    fun _ hx => right_mem _ D.pair.sub_one hx⟩

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
