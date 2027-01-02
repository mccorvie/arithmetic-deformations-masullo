module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Test

/-!
# The interval over a pointed test

Paper: Complete I.3.5.3.1, p. 102. Both projections preserve the point given by the coordinates
of the base. The new parameter is again regular.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

section
open CategoryTheory
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p} (D : QTest b)
local notation "A" => D.U.right.obj.carrier
local notation "q" => D.U.hom.hom.toRingHom b.q
local notation "t₀" => q - 1
local notation "E" => pairs t₀
local notation "ι" => algebraMap A E

/-- The image of q − 1 on an arbitrary test. -/
@[expose] def param : A := t₀

theorem base_start (ht : IsRegular (param D)) : base D ht ≫ start D ht = 𝟙 D := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  exact diag_first D.pair ht

theorem base_finish (ht : IsRegular (param D)) : base D ht ≫ finish D ht = 𝟙 D := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  exact diag_last D.pair ht

theorem param_test (ht : IsRegular (param D)) :
    param (test D ht) = ι (param D) := by
  change (D.U.hom ≫ diagonal D.pair ht).hom.toRingHom b.q - 1 = ι (q - 1)
  exact (congrArg (fun x => x - 1) (diagonal_apply D ht b.q)).trans
    (by rw [map_sub, map_one]; rfl)

theorem param_regular (ht : IsRegular (param D)) :
    IsRegular (param (test D ht)) := by
  rw [param_test]
  exact regular _ ht

end

open CategoryTheory Opposite
local notation "SmoothZ" => smoothZ.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p} {S : SmoothZ}
local notation "Tests" => Functor.Elements (Functor.obj (qPoints b) (op S))

section
variable {C : Type 1} [Category.{0} C]

@[expose] def pushPoint {F : C ⥤ Type} (x : F.Elements) {y : C} (f : x.obj ⟶ y) :
    F.Elements := F.elementsMk y (F.map f x.val)

@[expose] def retractPoint {F : C ⥤ Type} (x : F.Elements) {y : C} (f : x.obj ⟶ y)
    (g : y ⟶ x.obj) (h : f ≫ g = 𝟙 _) : pushPoint x f ⟶ x :=
  ⟨g, by
    change F.map g (F.map f x.val) = x.val
    rw [← Functor.map_comp_apply, h, Functor.map_id_apply]⟩
end

@[expose] def pointed (D : Tests) (ht : IsRegular (param (b := b) D.obj)) : Tests :=
  pushPoint (F := (qPoints b).obj (op S)) D (base (b := b) D.obj ht)

@[expose] def source (D : Tests) (ht : IsRegular (param (b := b) D.obj)) : pointed D ht ⟶ D :=
  retractPoint (F := (qPoints b).obj (op S)) D (base D.obj ht)
    (start D.obj ht) (base_start D.obj ht)

@[expose] def target (D : Tests) (ht : IsRegular (param (b := b) D.obj)) : pointed D ht ⟶ D :=
  retractPoint (F := (qPoints b).obj (op S)) D (base D.obj ht)
    (finish D.obj ht) (base_finish D.obj ht)

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
