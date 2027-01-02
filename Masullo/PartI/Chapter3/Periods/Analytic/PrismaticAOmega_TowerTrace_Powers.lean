module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry

/-!
# The first projection and the faces on singleton powers

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry

open Stacks.CechSite
attribute [local instance] singleProducts

variable {D : Type 1} [Category.{0} D] {U : D} (E : Over U)
local notation "copies" Z:max n:max => fun _ : Fin (n + 1) => Z
local notation "P" Z:max n:max => ∏ᶜ (copies Z n)
variable [∀ n : ℕ, HasProduct (copies E n)]

/-- Projection to the first factor. -/
@[expose] def first (n : ℕ) : (P E n).left ⟶ E.left := (Pi.π (copies E n) 0).left

/-- The actual face of the singleton complex. -/
@[expose] def face (n : ℕ) (i : Fin (n+2)) : (P E (n+1)).left ⟶ (P E n).left :=
  Amitsur.omitFace (PreZeroHypercover.singleton.{1} E.hom) (fun _ => PUnit.unit) i

private theorem face_proj (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)) :
    face E n i ≫ (Pi.π (copies E n) j).left = (Pi.π (copies E (n+1)) (i.succAbove j)).left :=
  Amitsur.omitFace_proj (PreZeroHypercover.singleton.{1} E.hom) (fun _ => PUnit.unit) i j

theorem face_over (n : ℕ) (i : Fin (n+2)) :
    face E n i ≫ (P E n).hom = (P E (n+1)).hom :=
  Amitsur.omitFace_over (PreZeroHypercover.singleton.{1} E.hom) (fun _ => PUnit.unit) i

theorem face_first (n : ℕ) (i : Fin (n+1)) :
    face E n i.succ ≫ first E n = first E (n+1) := by
  rw [first, face_proj, Fin.succ_succAbove_zero]
  rfl

private theorem extPower (n : ℕ) {W : D} {f g : W ⟶ (P E n).left}
    (h : ∀ i, f ≫ (Pi.π (copies E n) i).left = g ≫ (Pi.π (copies E n) i).left) : f = g := by
  let Z := Over.mk (f ≫ (P E n).hom)
  have e : g ≫ (P E n).hom = f ≫ (P E n).hom := by
    rw [← Over.w (Pi.π (copies E n) 0), ← Category.assoc, ← Category.assoc, h 0]
  let u : Z ⟶ P E n := Over.homMk f rfl
  let v : Z ⟶ P E n := Over.homMk g e
  have uv : u = v := by
    apply Pi.hom_ext
    intro i
    apply (Over.forget U).map_injective
    exact h i
  exact congrArg (fun k => Over.Hom.left k) uv

theorem face_square (n : ℕ) (i : Fin (n+2)) :
    face E (n+1) i.succ ≫ face E n 0 = face E (n+1) 0 ≫ face E n i := by
  apply extPower E
  intro j
  rw [Category.assoc, face_proj, face_proj, Category.assoc, face_proj, face_proj,
    Fin.zero_succAbove, Fin.zero_succAbove, Fin.succ_succAbove_succ]

private def insert {Z : Over U} (n : ℕ) (x : Z ⟶ E) (y : Z ⟶ P E n) :
    Z ⟶ P E (n+1) := Pi.lift (Fin.cases x (fun i => y ≫ Pi.π (copies E n) i))

private theorem insert_first {Z : Over U} (n : ℕ) (x : Z ⟶ E) (y : Z ⟶ P E n) :
    (insert E n x y).left ≫ first E (n+1) = x.left := by
  have h : insert E n x y ≫ Pi.π (copies E (n+1)) 0 = x := by
    rw [insert, Pi.lift_comp_π, Fin.cases_zero]
  exact congrArg (fun k => Over.Hom.left k) h

private theorem insert_face {Z : Over U} (n : ℕ) (x : Z ⟶ E) (y : Z ⟶ P E n) :
    (insert E n x y).left ≫ face E n 0 = y.left := by
  apply extPower E
  intro i
  rw [Category.assoc, face_proj, Fin.zero_succAbove]
  have h : insert E n x y ≫ Pi.π (copies E (n+1)) i.succ = y ≫ Pi.π (copies E n) i := by
    rw [insert, Pi.lift_comp_π, Fin.cases_succ]
  exact congrArg (fun k => Over.Hom.left k) h

theorem first_pullback (n : ℕ) :
    IsPullback (first E (n+1)) (face E n 0) E.hom (P E n).hom := by
  have w : first E (n+1) ≫ E.hom = face E n 0 ≫ (P E n).hom :=
    (Over.w (Pi.π (copies E (n+1)) 0)).trans (face_over E n 0).symm
  let Z (s : PullbackCone E.hom (P E n).hom) := Over.mk (s.fst ≫ E.hom)
  let x (s : PullbackCone E.hom (P E n).hom) : Z s ⟶ E := Over.homMk s.fst rfl
  let y (s : PullbackCone E.hom (P E n).hom) : Z s ⟶ P E n := Over.homMk s.snd s.condition.symm
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (insert E n (x s) (y s)).left)
    (fun s => insert_first E n (x s) (y s)) (fun s => insert_face E n (x s) (y s)) ?_⟩⟩
  intro s m h k
  apply extPower E
  intro i
  cases i using Fin.cases with
  | zero => exact h.trans (insert_first E n (x s) (y s)).symm
  | succ j =>
    have e : m ≫ face E n 0 = (insert E n (x s) (y s)).left ≫ face E n 0 :=
      k.trans (insert_face E n (x s) (y s)).symm
    have r := congrArg (· ≫ (Pi.π (copies E n) j).left) e
    rw [Category.assoc, Category.assoc, face_proj, Fin.zero_succAbove] at r
    exact r

theorem first_zero :
    IsPullback (first E 0) (P E 0).hom E.hom (𝟙 U) := by
  let u := Pi.π (copies E 0) 0
  have hi : IsIso u := by
    let v : E ⟶ P E 0 := Pi.lift (fun _ => 𝟙 E)
    refine ⟨v, ?_, Pi.lift_comp_π (fun _ : Fin 1 => 𝟙 E) 0⟩
    apply Pi.hom_ext
    intro i
    have hi : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
    subst i
    rw [Category.assoc, show v ≫ _ = 𝟙 E from Pi.lift_comp_π (fun _ : Fin 1 => 𝟙 E) 0,
      Category.comp_id, Category.id_comp]
  have : IsIso (first E 0) := inferInstanceAs (IsIso ((Over.forget U).map u))
  exact IsPullback.of_horiz_isIso ⟨(Over.w u).trans (Category.comp_id _).symm⟩

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
