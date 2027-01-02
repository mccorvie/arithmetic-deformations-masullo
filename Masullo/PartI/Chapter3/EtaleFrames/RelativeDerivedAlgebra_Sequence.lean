module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Cochains

/-!
# Successive principal reductions of cosimplicial algebras

Paper: Complete I.3.5.4.1, p. 106. Use each scalar at its first power. Factorial parameters
are allowed, with divisibility in place of the laws of a power sequence.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTower

open CategoryTheory Limits Opposite

/-- The precision elements of a descending tower of principal ideals. -/
structure Precision (R : Type) [CommRing R] where
  step : ℕ → R
  dvd : ∀ {m n : ℕ}, m ≤ n → step m ∣ step n

variable {R : Type} [CommRing R] (t : Precision R)
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg
open PrincipalTower

variable {m n : ℕ} {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}

/-- Quotient by the single element of the current precision. -/
@[expose] def stage (X : Nerve) (n : ℕ) : Nerve := level (t.step n) X 1

/-- Quotient projection before totalization. -/
@[expose] def projectAt (X : Nerve) (n : ℕ) : X ⟶ stage t X n :=
  (reductions (t.step n) X).π.app (op 1)

theorem projectAt_epi (X : Nerve) (n : ℕ) : Epi (projectAt t X n) where
  left_cancellation _ _ h := NatTrans.ext (funext fun a =>
    project_ext (t.step n) (n := 1) (A := X.obj a) (NatTrans.congr_app h a))

private theorem killed (h : m ≤ n) (A : Alg) (x : A)
    (hx : x ∈ ideal (t.step n) 1 A) : (project (t.step m) 1 A).hom x = 0 := by
  apply (project_zero _ _ _ _).mpr
  rw [ideal, pow_one, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨b, hb⟩ := t.dvd h
  exact ⟨b • y, by rw [pow_one, hb, ← mul_smul, Algebra.smul_def]⟩

private def downAt (h : m ≤ n) (A : Alg) :
    quotient (t.step n) 1 A ⟶ quotient (t.step m) 1 A :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (project (t.step m) 1 A).hom (killed t h A))

private theorem project_down (h : m ≤ n) (A : Alg) :
    project (t.step n) 1 A ≫ downAt t h A = project (t.step m) 1 A :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Decrease the precision at all simplices. -/
def transition (X : Nerve) (h : m ≤ n) : stage t X n ⟶ stage t X m where
  app a := downAt t h (X.obj a)
  naturality a b g := by
    apply project_ext (t.step n) (n := 1) (A := X.obj a)
    change _ ≫ change (t.step n) le_rfl (X.map g) ≫ _ =
      _ ≫ _ ≫ change (t.step m) le_rfl (X.map g)
    rw [← Category.assoc, project_change, Category.assoc, project_down, ← Category.assoc,
      project_down, project_change]

theorem transition_project (X : Nerve) (h : m ≤ n) :
    projectAt t X n ≫ transition t X h = projectAt t X m :=
  NatTrans.ext (funext fun a => project_down t h (X.obj a))

end Masullo.Complete.EInfinity.RelativeTower
