module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension

/-!
# Integral changes of Kummer towers on different base rings

Paper: Complete I.3.5.3.1, p. 102. For a morphism between two framed
charts, an enlarged list on the target can contain the images of all
entries on the source. This gives a map on the finite models including
the base change between the two different formal coordinate rings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Γ" k:max => gamma q k O

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [IsAdicComplete (span {(p.val : A)}) A] [IsAdicComplete (span {(p.val : B)}) B]
  [IsAdicComplete (span {(p.val : C)}) C]
  {b : 𝒪[c.C] →+* A} {b' : 𝒪[c.C] →+* B} {b'' : 𝒪[c.C] →+* C} {d e l : ℕ}
  {U : Fin d → Aˣ} {V : Fin e → Bˣ} {W : Fin l → Cˣ}

local notation "S" n:max => Aux(q, c, b, U, n)
local notation "T" n:max => Aux(q, c, b', V, n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "K'" n:max => Kn(q, c, b', V, n)


/-- Change of a finite list of units along a homomorphism of the base
rings over the valuation ring. Repeated images are allowed. -/
structure Change (c : Cyclo p) {A B : Type} [CommRing A] [CommRing B]
    (b : 𝒪[c.C] →+* A) (b' : 𝒪[c.C] →+* B) {d e : ℕ}
    (U : Fin d → Aˣ) (V : Fin e → Bˣ) where
  baseMap : A →+* B
  over : ∀ x, baseMap (b x) = b' x
  index : Fin d → Fin e
  image : ∀ i, baseMap (U i).val = (V (index i)).val

namespace Change

variable (u : Change c b b' U V) (v : Change c b' b'' V W)

/-- Keep all entries and the same base. -/
@[expose] def identity (c : Cyclo p) (b : 𝒪[c.C] →+* A) (U : Fin d → Aˣ) : Change c b b U U :=
  ⟨RingHom.id _, fun _ => rfl, id, fun _ => rfl⟩

/-- Compose the scalar maps and the changes of index. -/
@[expose] def comp : Change c b b'' U W :=
  ⟨v.baseMap.comp u.baseMap, fun x => (congrArg v.baseMap (u.over x)).trans (v.over x),
    v.index ∘ u.index, fun i =>
      (congrArg v.baseMap (u.image i)).trans (v.image (u.index i))⟩

/-- The map of the finite integral presentations sends the root of every
entry to the chosen root of its image, with no choice of root of unity. -/
def atLevel (n : ℕ) : S n →+* T n :=
  liftRoots c b U n ((base c b' V n).comp u.baseMap)
    (fun i => (unitRoot_unit c b' V n (u.index i)).unit)
    (fun i => by rw [RingHom.comp_apply, u.image]; exact unitRoot_pow c b' V n (u.index i))

theorem atLevel_base (n : ℕ) (x : A) :
    u.atLevel n (base c b U n x) = base c b' V n (u.baseMap x) :=
  liftRoots_base c b U n _ _ _ _

theorem atLevel_root (n : ℕ) (i : Fin d) :
    u.atLevel n (unitRoot c b U n i) = unitRoot c b' V n (u.index i) :=
  liftRoots_root c b U n _ _ _ _

theorem atLevel_natural {m n : ℕ} (h : m ≤ n) (x : S m) :
    u.atLevel n (advance c b U h x) = advance c b' V h (u.atLevel m x) := by
  induction h with
  | refl => rw [advance_id, advance_id]
  | @step n h ih =>
    have e : (u.atLevel (n+1)).comp (advance c b U n.le_succ) =
        (advance c b' V n.le_succ).comp (u.atLevel n) := by
      apply aux_ext c b U n
      · intro a
        rw [RingHom.comp_apply, advance_base, atLevel_base, RingHom.comp_apply,
          atLevel_base, advance_base]
      · intro i
        rw [RingHom.comp_apply, advance_root, map_pow, atLevel_root, RingHom.comp_apply,
          atLevel_root, advance_root]
    rw [← advance_comp c b U h n.le_succ, ← advance_comp c b' V h n.le_succ,
      ← RingHom.comp_apply, e, RingHom.comp_apply, ih]

theorem atLevel_comp (n : ℕ) :
    (u.comp v).atLevel n = (v.atLevel n).comp (u.atLevel n) := by
  apply aux_ext c b U n
  · intro x
    rw [atLevel_base, RingHom.comp_apply, atLevel_base, atLevel_base]
    rfl
  · intro i
    rw [atLevel_root, RingHom.comp_apply, atLevel_root, atLevel_root]
    rfl

theorem atLevel_id (n : ℕ) :
    (identity c b U).atLevel n = RingHom.id _ := by
  apply aux_ext c b U n
  · exact atLevel_base (identity c b U) n
  · exact atLevel_root (identity c b U) n

theorem atLevel_twist (n : ℕ) (t : Fin e → rootsOfUnity (q ^ n) O) (x : S n) :
    finiteTwist c b' V n t (u.atLevel n x) =
      u.atLevel n (finiteTwist c b U n (t ∘ u.index) x) := by
  suffices (finiteTwist c b' V n t).toAlgHom.toRingHom.comp (u.atLevel n) =
      (u.atLevel n).comp (finiteTwist c b U n (t ∘ u.index)).toAlgHom.toRingHom from
    DFunLike.congr_fun this x
  apply aux_ext c b U n
  · intro a
    change finiteTwist c b' V n t (u.atLevel n (base c b U n a)) =
      u.atLevel n (finiteTwist c b U n (t ∘ u.index) (base c b U n a))
    rw [finiteTwist_base, atLevel_base, finiteTwist_base]
  · intro i
    change finiteTwist c b' V n t (u.atLevel n (unitRoot c b U n i)) =
      u.atLevel n (finiteTwist c b U n (t ∘ u.index) (unitRoot c b U n i))
    rw [atLevel_root, finiteTwist_root, finiteTwist_root, map_mul, atLevel_base,
      atLevel_root, u.over, Function.comp_apply]

end Change
end Masullo.Foundations.PrismaticSite.EnlargedKummer
