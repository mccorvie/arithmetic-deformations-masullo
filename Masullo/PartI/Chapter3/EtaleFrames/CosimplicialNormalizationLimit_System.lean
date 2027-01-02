module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Coherent systems of complexes and their total complexes

A coherent system on a small category `J` assigns a complex of modules to every object and, to
every string of arrows, the coherence cochains of a map from the nerve of `J` to the differential
graded nerve. Its total complex is the complex of compatible families of elements, normalized on
degenerate strings. For a strict diagram this is the Bousfield–Kan complex of normalized cochains
on the nerve of `J`.

Paper: Complete, I.1.6.4.3, p. 46. The totalization is the homotopy limit of the diagram.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

variable (R : Type) [CommRing R] (J : Type) [Category.{0} J]

/-- A monotone map carries the interior vertices `S` injectively to interior vertices between the
images of `i` and `j`. -/
@[expose] def Keeps {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) (i j : Fin (m + 1))
    (S : Finset (Fin (m + 1))) : Prop :=
  #(S.image α) = #S ∧ S.image α ⊆ Ioo (α i) (α j)

/-- A monotone map carries the vertices `S` injectively to vertices before the image of `j`. -/
@[expose] def KeepsTo {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) (j : Fin (m + 1))
    (S : Finset (Fin (m + 1))) : Prop :=
  #(S.image α) = #S ∧ S.image α ⊆ Iio (α j)

instance decidableKeepsTo {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) (j : Fin (m + 1))
    (S : Finset (Fin (m + 1))) : Decidable (KeepsTo α j S) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableKeeps {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) (i j : Fin (m + 1))
    (S : Finset (Fin (m + 1))) : Decidable (Keeps α i j S) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sign `(-1) ^ #{s ∈ S | t ≤ s}` of the face at `t`. -/
@[expose] def sg {k : ℕ} (S : Finset (Fin (k + 1))) (t : Fin (k + 1)) : ℤˣ :=
  (#{s ∈ S | t ≤ s} : ℤ).negOnePow

/-- A string reindexed along a monotone map. -/
abbrev pull {J : Type} [Category.{0} J] {m k : ℕ} (κ : ComposableArrows J k)
    (α : Fin (m + 1) →o Fin (k + 1)) : ComposableArrows J m where
  obj i := κ.obj (α i)
  map f := κ.map (homOfLE (α.monotone f.le))
  map_id i := κ.map_id (α i)
  map_comp f g := κ.map_comp (homOfLE (α.monotone f.le)) (homOfLE (α.monotone g.le))

/-- A coherent system of complexes on `J`: for a string `κ` of arrows, vertices `i ≤ j` and
interior vertices `S`, a graded map of degree `-#S`, with the equation of the differential graded
nerve, natural in the string. -/
structure System where
  /-- The complexes at the objects. -/
  A : J → CochainComplex (ModuleCat.{0} R) ℤ
  /-- The coherences, as linear maps between the terms. -/
  act {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (p q : ℤ) : (A (κ.obj i)).X p →ₗ[R] (A (κ.obj j)).X q
  /-- The coherence from a vertex to itself is the identity. -/
  act_self {k : ℕ} (κ : ComposableArrows J k) (i : Fin (k + 1)) (p : ℤ) :
    act κ i i ∅ p p = LinearMap.id
  /-- The equation of the differential graded nerve. -/
  act_d {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (p p' q q' : ℤ) (hp : p + 1 = p') (hq : q' + 1 = q)
    (h : q' + #S = p) (x : (A (κ.obj i)).X p) :
    ((A (κ.obj j)).d q' q).hom (act κ i j S p q' x) +
        (#S + 1 : ℤ).negOnePow • act κ i j S p' q (((A (κ.obj i)).d p p').hom x) =
      ∑ t ∈ S, sg S t • (act κ i j (S.erase t) p q x -
        act κ t j {s ∈ S | t < s} (p - #{s ∈ S | s < t}) q
          (act κ i t {s ∈ S | s < t} p (p - #{s ∈ S | s < t}) x))
  /-- Reindexing a string. -/
  act_pull {m k : ℕ} (κ : ComposableArrows J k) (α : Fin (m + 1) →o Fin (k + 1))
    (i j : Fin (m + 1)) (S : Finset (Fin (m + 1))) (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (p q : ℤ) (h : q + #S = p) :
    act (pull κ α) i j S p q =
      if Keeps α i j S then act κ (α i) (α j) (S.image α) p q else 0

namespace System

variable {R J} (P : System R J)

/-- Total families of elements, without any condition. -/
abbrev Family : Type :=
  ∀ (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1)), Finset (Fin (k + 1)) →
    ∀ d : ℤ, (P.A (κ.obj j)).X d

/-- The differential of a family of total degree `m`, at one index. -/
@[expose] def diffAt (m : ℤ) (c : P.Family) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (q : ℤ) : (P.A (κ.obj j)).X q :=
  (#S : ℤ).negOnePow • (((P.A (κ.obj j)).d (q - 1) q).hom (c k κ j S (q - 1)) -
    ∑ t ∈ S, sg S t • (c k κ j (S.erase t) q -
      P.act κ t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) q
        (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))))

section Counts

variable {k : ℕ} {S : Finset (Fin (k + 1))} {t u : Fin (k + 1)}

private theorem indicator (P Q₁ Q₂ E₁ E₂ : Prop) [Decidable P] [Decidable Q₁] [Decidable Q₂]
    [Decidable E₁] [Decidable E₂] (a b : ℕ) (h₁ : E₁ → ¬ Q₁ ∧ ¬ Q₂ ∧ ¬ E₂ ∧ (P ↔ a = 1) ∧ a ≤ 1)
    (h₂ : E₂ → ¬ Q₁ ∧ ¬ Q₂ ∧ (P ↔ b = 1) ∧ b ≤ 1) (h₃ : ¬ E₁ → ¬ E₂ → (P ↔ Q₁ ∨ Q₂) ∧ ¬ (Q₁ ∧ Q₂)) :
    (if P then 1 else 0) = (if Q₁ then 1 else 0) + (if Q₂ then 1 else 0) +
      a * (if E₁ then 1 else 0) + b * (if E₂ then 1 else 0) := by
  by_cases e₁ : E₁ <;> by_cases e₂ : E₂ <;> by_cases q₁ : Q₁ <;> by_cases q₂ : Q₂ <;>
    by_cases p : P <;> simp_all <;> omega

private theorem count (P Q₁ Q₂ : Fin (k + 1) → Prop) [DecidablePred P] [DecidablePred Q₁]
    [DecidablePred Q₂] (ht : t ∈ S) (hu : u ∈ S) (a b : ℕ)
    (h : ∀ s, (if P s then 1 else 0) = (if Q₁ s then 1 else 0) + (if Q₂ s then 1 else 0) +
      a * (if s = t then 1 else 0) + b * (if s = u then 1 else 0)) :
    #{s ∈ S | P s} = #{s ∈ S | Q₁ s} + #{s ∈ S | Q₂ s} + a + b := by
  simp only [card_filter, sum_congr rfl fun s _ ↦ h s, sum_add_distrib, ← mul_sum,
    sum_ite_eq' S, ht, hu, ite_true, mul_one]

private theorem counts (ht : t ∈ S) (hu : u ∈ S) (htu : t < u) :
    ∃ a b e : ℕ, #{s ∈ S | s < t} = a ∧ #{s ∈ S | u < s} = e ∧ #S = a + b + e + 2 ∧
      #{s ∈ S | t ≤ s} = b + e + 2 ∧ #{s ∈ S | t < s} = b + e + 1 ∧
      #{s ∈ S | u ≤ s} = e + 1 ∧ #{s ∈ S | s < u} = a + b + 1 ∧
      #{s ∈ S.erase t | u ≤ s} = e + 1 ∧ #{s ∈ S.erase t | s < u} = a + b ∧
      #{s ∈ S.erase u | t ≤ s} = b + e + 1 ∧ #{s ∈ S.erase u | s < t} = a ∧
      #{s ∈ {s ∈ S | s < u} | t ≤ s} = b + 1 ∧ #{s ∈ {s ∈ S | t < s} | u ≤ s} = e + 1 ∧
      #{s ∈ {s ∈ S | s < u} | s < t} = a ∧ #{s ∈ {s ∈ S | t < s} | s < u} = b := by
  refine ⟨_, #{s ∈ S | t < s ∧ s < u}, _, rfl, rfl, ?_⟩
  have h0 := count (fun _ ↦ True) (fun s ↦ s < t) (fun s ↦ t < s ∧ s ≠ u) ht hu 1 1
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h0' := count (fun s ↦ t < s ∧ s ≠ u) (fun s ↦ t < s ∧ s < u) (u < ·) ht hu 0 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h1 := count (t ≤ ·) (fun s ↦ t < s ∧ s < u) (u < ·) ht hu 1 1
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h2 := count (t < ·) (fun s ↦ t < s ∧ s < u) (u < ·) ht hu 0 1
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h3 := count (u ≤ ·) (u < ·) (fun _ ↦ False) ht hu 0 1 fun s ↦ indicator _ _ _ _ _ _ _
      (by grind) (by grind) (by grind)
  have h4 := count (· < u) (· < t) (fun s ↦ t < s ∧ s < u) ht hu 1 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h5 := count (fun s ↦ s ≠ t ∧ u ≤ s) (u < ·) (fun _ ↦ False) ht hu 0 1
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h6 := count (fun s ↦ s ≠ t ∧ s < u) (· < t) (fun s ↦ t < s ∧ s < u) ht hu 0 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h8 := count (fun s ↦ s ≠ u ∧ t ≤ s) (fun s ↦ t < s ∧ s < u) (u < ·) ht hu 1 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h9 := count (fun s ↦ s ≠ u ∧ s < t) (· < t) (fun _ ↦ False) ht hu 0 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h11 := count (fun s ↦ s < u ∧ t ≤ s) (fun s ↦ t < s ∧ s < u) (fun _ ↦ False) ht hu 1 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h12 := count (fun s ↦ t < s ∧ u ≤ s) (u < ·) (fun _ ↦ False) ht hu 0 1
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h13 := count (fun s ↦ s < u ∧ s < t) (· < t) (fun _ ↦ False) ht hu 0 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  have h14 := count (fun s ↦ t < s ∧ s < u) (fun s ↦ t < s ∧ s < u) (fun _ ↦ False) ht hu 0 0
    fun s ↦ indicator _ _ _ _ _ _ _ (by grind) (by grind) (by grind)
  simp only [filter_true, filter_false, card_empty, add_zero] at h0 h3 h5 h9 h11 h12 h13
  simp only [← filter_ne', filter_filter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

end Counts

variable {P}

private theorem chain_congr (c : P.Family) {k : ℕ} (κ : ComposableArrows J k) {u j : Fin (k + 1)}
    {H H' L L' : Finset (Fin (k + 1))} {p p' q : ℤ} (hH : H = H') (hL : L = L') (hp : p = p') :
    P.act κ u j H p q (c k κ u L p) = P.act κ u j H' p' q (c k κ u L' p') := by
  subst hH hL hp
  rfl

private theorem chain_congr₂ (c : P.Family) {k : ℕ} (κ : ComposableArrows J k)
    {t u j : Fin (k + 1)} {H H' M M' L L' : Finset (Fin (k + 1))} {p p' r r' q : ℤ} (hH : H = H')
    (hM : M = M') (hL : L = L') (hp : p = p') (hr : r = r') :
    P.act κ u j H r q (P.act κ t u M p r (c k κ t L p)) =
      P.act κ u j H' r' q (P.act κ t u M' p' r' (c k κ t L' p')) := by
  subst hH hM hL hp hr
  rfl

private theorem d_congr (c : P.Family) {k : ℕ} (κ : ComposableArrows J k) {u : Fin (k + 1)}
    {L : Finset (Fin (k + 1))} {p p' q : ℤ} (hp : p = p') :
    ((P.A (κ.obj u)).d p q).hom (c k κ u L p) = ((P.A (κ.obj u)).d p' q).hom (c k κ u L p') := by
  subst hp
  rfl

section Square

variable (m : ℤ) (c : P.Family) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
  (S : Finset (Fin (k + 1))) (q : ℤ)

/-- The faces of a face. -/
private def pairFace (t u : Fin (k + 1)) : (P.A (κ.obj j)).X q :=
  ((#S : ℤ).negOnePow * sg S t * sg (S.erase t) u) • (c k κ j ((S.erase t).erase u) q -
    P.act κ u j {s ∈ S.erase t | u < s} (m - #{s ∈ S.erase t | s < u}) q
      (c k κ u {s ∈ S.erase t | s < u} (m - #{s ∈ S.erase t | s < u})))

private def pairLeft (t u : Fin (k + 1)) : (P.A (κ.obj j)).X q :=
  ((#{s ∈ S | s < t} : ℤ).negOnePow * sg S t * sg {s ∈ S | s < t} u) •
    (P.act κ t j {s ∈ S | t < s} (m + 1 - #{s ∈ S | s < t}) q
        (c k κ t ({s ∈ S | s < t}.erase u) (m + 1 - #{s ∈ S | s < t})) -
      P.act κ t j {s ∈ S | t < s} (m + 1 - #{s ∈ S | s < t}) q
        (P.act κ u t {s ∈ {s ∈ S | s < t} | u < s} (m - #{s ∈ {s ∈ S | s < t} | s < u})
          (m + 1 - #{s ∈ S | s < t})
          (c k κ u {s ∈ {s ∈ S | s < t} | s < u} (m - #{s ∈ {s ∈ S | s < t} | s < u}))))

private def pairRight (t u : Fin (k + 1)) : (P.A (κ.obj j)).X q :=
  ((#S : ℤ).negOnePow * sg S t * sg {s ∈ S | t < s} u) •
    (P.act κ t j ({s ∈ S | t < s}.erase u) (m - #{s ∈ S | s < t}) q
        (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t})) -
      P.act κ u j {s ∈ {s ∈ S | t < s} | u < s}
        (m - #{s ∈ S | s < t} - #{s ∈ {s ∈ S | t < s} | s < u}) q
        (P.act κ t u {s ∈ {s ∈ S | t < s} | s < u} (m - #{s ∈ S | s < t})
          (m - #{s ∈ S | s < t} - #{s ∈ {s ∈ S | t < s} | s < u})
          (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))))

private def pair (t u : Fin (k + 1)) : (P.A (κ.obj j)).X q :=
  (if t < u then pairRight m c κ j S q t u else 0) - (if u ≠ t then pairFace m c κ j S q t u else 0)
    - (if u < t then pairLeft m c κ j S q t u else 0)

private theorem pair_cancel {t u : Fin (k + 1)} (ht : t ∈ S) (hu : u ∈ S) (htu : t < u) :
    pair m c κ j S q t u + pair m c κ j S q u t = 0 := by
  obtain ⟨a, b, e, ha, he, h0, h1, h2, h3, h4, h5, h6, h8, h9, h11, h12, h13, h14⟩ :=
    counts ht hu htu
  have f1 : {s ∈ S.erase t | s < u} = {s ∈ S | s < u}.erase t := filter_erase _ _ _
  have f2 : {s ∈ S.erase t | u < s} = {s ∈ S | u < s} := by
    rw [filter_erase, erase_eq_of_notMem (by simp [htu.le])]
  have f3 : {s ∈ S.erase u | t < s} = {s ∈ S | t < s}.erase u := filter_erase _ _ _
  have f4 : {s ∈ S.erase u | s < t} = {s ∈ S | s < t} := by
    rw [filter_erase, erase_eq_of_notMem (by simp [htu.le])]
  have f5 : {s ∈ {s ∈ S | s < u} | s < t} = {s ∈ S | s < t} := by
    rw [filter_filter]
    exact filter_congr fun s _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans htu, h⟩⟩
  have f6 : {s ∈ {s ∈ S | s < u} | t < s} = {s ∈ {s ∈ S | t < s} | s < u} := by
    rw [filter_filter, filter_filter]
    exact filter_congr fun s _ ↦ and_comm
  have f7 : {s ∈ {s ∈ S | t < s} | u < s} = {s ∈ S | u < s} := by
    rw [filter_filter]
    exact filter_congr fun s _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨htu.trans h, h⟩⟩
  simp only [pair, htu, htu.ne, htu.ne', not_lt_of_gt htu, ne_eq, not_false_eq_true, ite_true,
    ite_false, pairFace, pairLeft, pairRight, sg]
  have e1 : (S.erase u).erase t = (S.erase t).erase u := erase_right_comm
  rw [e1]
  rw [chain_congr c κ f2 f1 (p' := m + 1 - #{s ∈ S | s < u}) (by rw [h6, h4]; push_cast; ring),
    chain_congr c κ f3 f4 (p' := m - #{s ∈ S | s < t}) (by rw [h9, ha]),
    chain_congr₂ c κ (H' := {s ∈ S | u < s}) (M' := {s ∈ {s ∈ S | t < s} | s < u})
      (L' := {s ∈ S | s < t}) (p' := m - #{s ∈ S | s < t})
      (r' := m - #{s ∈ S | s < t} - #{s ∈ {s ∈ S | t < s} | s < u}) rfl f6 f5 (by rw [f5])
      (by rw [h4, ha, h14]; push_cast; ring), f7]
  generalize c k κ j ((S.erase t).erase u) q = x₁
  generalize P.act κ t j ({s ∈ S | t < s}.erase u) (m - #{s ∈ S | s < t}) q
    (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t})) = x₂
  generalize P.act κ u j {s ∈ S | u < s} (m + 1 - #{s ∈ S | s < u}) q
    (c k κ u ({s ∈ S | s < u}.erase t) (m + 1 - #{s ∈ S | s < u})) = x₃
  generalize P.act κ u j {s ∈ S | u < s} _ q (P.act κ t u _ _ _ (c k κ t _ _)) = x₄
  rw [h0, h1, h3, h4, h5, h8, h11, h12]
  push_cast
  simp only [Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_even 2 even_two]
  rcases Int.units_eq_one_or (Int.negOnePow a) with h | h <;>
    rcases Int.units_eq_one_or (Int.negOnePow b) with h' | h' <;>
    rcases Int.units_eq_one_or (Int.negOnePow e) with h'' | h'' <;>
    rw [h, h', h''] <;> simp <;> abel

private theorem pair_sum : ∑ t ∈ S, ∑ u ∈ S, pair m c κ j S q t u = 0 := by
  rw [← sum_product']
  refine sum_involution (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun p hp h ↦ ?_)
    (fun p hp ↦ mem_product.2 ⟨(mem_product.1 hp).2, (mem_product.1 hp).1⟩) fun p _ ↦ rfl
  · obtain ⟨t, u⟩ := p
    obtain ⟨ht, hu⟩ := mem_product.1 hp
    rcases lt_trichotomy t u with h | h | h
    · exact pair_cancel m c κ j S q ht hu h
    · obtain rfl : t = u := h
      simp [pair]
    · exact (add_comm _ _).trans (pair_cancel m c κ j S q hu ht h)
  · obtain ⟨t, u⟩ := p
    intro h'
    obtain rfl : u = t := (Prod.ext_iff.1 h').1
    simp [pair] at h

private theorem halves {S : Finset (Fin (k + 1))} {t : Fin (k + 1)} (ht : t ∈ S) :
    #S = #{s ∈ S | s < t} + #{s ∈ S | t < s} + 1 := by
  rw [← card_erase_add_one ht, ← card_filter_add_card_filter_not (s := S.erase t) (· < t),
    filter_erase, filter_erase, erase_eq_of_notMem (by simp)]
  congr 3
  ext s
  simp only [mem_erase, mem_filter, not_lt]
  exact ⟨fun h ↦ ⟨h.2.1, lt_of_le_of_ne h.2.2 h.1.symm⟩, fun h ↦ ⟨h.2.ne', h.1, h.2.le⟩⟩

/-- The square of the differential vanishes. -/
theorem diffAt_diffAt (hS : S ⊆ Iio j) (hq : q + #S = m + 2) :
    P.diffAt (m + 1) (fun _ κ j S d ↦ P.diffAt m c κ j S d) κ j S q = 0 := by
  rw [diffAt]
  have key (t : Fin (k + 1)) (ht : t ∈ S) :
      ((P.A (κ.obj j)).d (q - 1) q).hom ((#S : ℤ).negOnePow • sg S t •
        (c k κ j (S.erase t) (q - 1) - P.act κ t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) (q - 1)
          (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t})))) +
      sg S t • (P.diffAt m c κ j (S.erase t) q -
        P.act κ t j {s ∈ S | t < s} (m + 1 - #{s ∈ S | s < t}) q
          (P.diffAt m c κ t {s ∈ S | s < t} (m + 1 - #{s ∈ S | s < t}))) =
      - ∑ u ∈ S, pair m c κ j S q t u := by
    have hh := halves ht
    have hj : t < j := mem_Iio.1 (hS ht)
    have hs : {s ∈ S | t < s} ⊆ Ioo t j := fun s hs ↦
      mem_Ioo.2 ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩
    have hd := P.act_d κ t j {s ∈ S | t < s} hj.le hs (m - #{s ∈ S | s < t})
      (m + 1 - #{s ∈ S | s < t}) q (q - 1) (by ring) (by ring) (by omega)
      (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))
    have he := card_erase_add_one ht
    have h1 : ∑ u ∈ S, pair m c κ j S q t u =
        ∑ u ∈ {s ∈ S | t < s}, pairRight m c κ j S q t u -
          ∑ u ∈ S.erase t, pairFace m c κ j S q t u -
            ∑ u ∈ {s ∈ S | s < t}, pairLeft m c κ j S q t u := by
      simp only [pair, sum_sub_distrib]
      rw [← sum_filter, ← sum_filter, ← sum_filter, filter_ne']
    have h2 : ∑ u ∈ {s ∈ S | t < s}, pairRight m c κ j S q t u =
        ((#S : ℤ).negOnePow * sg S t) • ∑ u ∈ {s ∈ S | t < s}, sg {s ∈ S | t < s} u •
          (P.act κ t j ({s ∈ S | t < s}.erase u) (m - #{s ∈ S | s < t}) q
              (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t})) -
            P.act κ u j {s ∈ {s ∈ S | t < s} | u < s}
              (m - #{s ∈ S | s < t} - #{s ∈ {s ∈ S | t < s} | s < u}) q
              (P.act κ t u {s ∈ {s ∈ S | t < s} | s < u} (m - #{s ∈ S | s < t})
                (m - #{s ∈ S | s < t} - #{s ∈ {s ∈ S | t < s} | s < u})
                (c k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t})))) := by
      rw [smul_sum]
      exact sum_congr rfl fun u _ ↦ mul_smul _ _ _
    have h3 : ∑ u ∈ S.erase t, pairFace m c κ j S q t u =
        ((#S : ℤ).negOnePow * sg S t) • ∑ u ∈ S.erase t, sg (S.erase t) u •
          (c k κ j ((S.erase t).erase u) q -
            P.act κ u j {s ∈ S.erase t | u < s} (m - #{s ∈ S.erase t | s < u}) q
              (c k κ u {s ∈ S.erase t | s < u} (m - #{s ∈ S.erase t | s < u}))) := by
      rw [smul_sum]
      exact sum_congr rfl fun u _ ↦ mul_smul _ _ _
    have h4 : ∑ u ∈ {s ∈ S | s < t}, pairLeft m c κ j S q t u =
        ((#{s ∈ S | s < t} : ℤ).negOnePow * sg S t) •
          P.act κ t j {s ∈ S | t < s} (m + 1 - #{s ∈ S | s < t}) q
            (∑ u ∈ {s ∈ S | s < t}, sg {s ∈ S | s < t} u •
              (c k κ t ({s ∈ S | s < t}.erase u) (m + 1 - #{s ∈ S | s < t}) -
                P.act κ u t {s ∈ {s ∈ S | s < t} | u < s} (m - #{s ∈ {s ∈ S | s < t} | s < u})
                  (m + 1 - #{s ∈ S | s < t})
                  (c k κ u {s ∈ {s ∈ S | s < t} | s < u} (m - #{s ∈ {s ∈ S | s < t} | s < u})))) :=
                      by
      rw [map_sum, smul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [map_zsmul_unit, map_sub]
      exact mul_smul _ _ _
    rw [h1, h2, h3, h4, map_zsmul_unit, map_zsmul_unit, map_sub, eq_sub_of_add_eq hd, diffAt,
      diffAt, d_congr c κ (u := t) (p := m + 1 - #{s ∈ S | s < t} - 1)
        (p' := m - #{s ∈ S | s < t}) (by ring), map_zsmul_unit, map_sub]
    rw [hh, show (#(S.erase t) : ℤ) = #{s ∈ S | s < t} + #{s ∈ S | t < s} by omega]
    push_cast
    simp only [Int.negOnePow_add, Int.negOnePow_one]
    rcases Int.units_eq_one_or (Int.negOnePow #{s ∈ S | s < t}) with h | h <;>
      rcases Int.units_eq_one_or (Int.negOnePow #{s ∈ S | t < s}) with h' | h' <;>
      rcases Int.units_eq_one_or (sg S t) with h'' | h'' <;>
      rw [h, h', h''] <;>
      simp only [mul_one, mul_neg, neg_neg, one_smul, Units.neg_smul, smul_neg, smul_sub] <;> abel
  have hc : ((P.A (κ.obj j)).d (q - 1) q).hom (((P.A (κ.obj j)).d (q - 1 - 1) (q - 1)).hom
      (c k κ j S (q - 1 - 1))) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
    rfl
  rw [diffAt.eq_1 P m c κ j S (q - 1), map_zsmul_unit, map_sub, hc, zero_sub,
    smul_neg, ← map_zsmul_unit, smul_sum, map_sum, ← neg_add', ← sum_add_distrib,
    sum_congr rfl key, sum_neg_distrib, pair_sum]
  simp

end Square

section Reindex

variable {m k : ℕ} (α : Fin (m + 1) →o Fin (k + 1)) {i j : Fin (m + 1)}
  {S : Finset (Fin (m + 1))}

private theorem keepsTo_iff (hS : S ⊆ Iio j) :
    KeepsTo α j S ↔ StrictMonoOn α (insert j S : Finset _) := by
  constructor
  · rintro ⟨h, h'⟩
    have hi := card_image_iff.1 h
    intro a ha b hb hab
    refine lt_of_le_of_ne (α.monotone hab.le) fun e ↦ ?_
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases hb with rfl | hb
    · rcases ha with rfl | ha
      · exact hab.ne rfl
      · exact (mem_Iio.1 (h' (mem_image_of_mem α ha))).ne e
    · rcases ha with rfl | ha
      · exact (hab.trans (mem_Iio.1 (hS hb))).ne rfl
      · exact hab.ne (hi ha hb e)
  · intro h
    refine ⟨card_image_iff.2 fun a ha b hb e ↦ h.injOn (mem_insert_of_mem ha)
      (mem_insert_of_mem hb) e, fun x hx ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact mem_Iio.2 (h (mem_insert_of_mem hs) (mem_insert_self _ _) (mem_Iio.1 (hS hs)))

private theorem keeps_iff (hij : i < j) (hS : S ⊆ Ioo i j) :
    Keeps α i j S ↔ (S.Nonempty → StrictMonoOn α (insert i (insert j S) : Finset _)) := by
  constructor
  · rintro ⟨h, h'⟩ hne
    have hi := card_image_iff.1 h
    have hl (a) (ha : a ∈ S) : α i < α a ∧ α a < α j := mem_Ioo.1 (h' (mem_image_of_mem α ha))
    have hil : α i < α j := (hl _ hne.choose_spec).1.trans (hl _ hne.choose_spec).2
    have hs (a) (ha : a ∈ S) := mem_Ioo.1 (hS ha)
    intro a ha b hb hab
    refine lt_of_le_of_ne (α.monotone hab.le) fun e ↦ ?_
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact hab.ne rfl
    · exact hil.ne e
    · exact (hl _ hb).1.ne e
    · exact hil.ne e.symm
    · exact hab.ne rfl
    · exact (hs _ hb).2.not_gt hab
    · exact (hs _ ha).1.not_gt hab
    · exact (hl _ ha).2.ne e
    · exact hab.ne (hi ha hb e)
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [Keeps]
    have h := h hne
    refine ⟨card_image_iff.2 fun a ha b hb e ↦ h.injOn (by simp [mem_coe.1 ha])
      (by simp [mem_coe.1 hb]) e, fun x hx ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact mem_Ioo.2 ⟨h (by simp) (by simp [hs]) (mem_Ioo.1 (hS hs)).1,
      h (by simp [hs]) (by simp) (mem_Ioo.1 (hS hs)).2⟩

/-- Two adjacent vertices which are identified. -/
private theorem exists_collapse (hS : S ⊆ Iio j) (h : ¬ KeepsTo α j S) :
    ∃ u ∈ S, ∃ v, (v = j ∨ v ∈ S) ∧ u < v ∧ α u = α v ∧ ∀ s ∈ S, ¬ (u < s ∧ s < v) := by
  rw [keepsTo_iff α hS] at h
  simp only [StrictMonoOn, not_forall, not_lt] at h
  obtain ⟨a, ha, b, hb, hab, he⟩ := h
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  have ha' : a ∈ S := by
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · exact absurd (mem_Iio.1 (hS hb)) hab.not_gt
    · exact ha
  have hne : ((insert j S).filter (a < ·)).Nonempty :=
    ⟨b, mem_filter.2 ⟨mem_insert.2 hb, hab⟩⟩
  have hv := min'_mem _ hne
  have hm := mem_filter.1 hv
  have hvb : ((insert j S).filter (a < ·)).min' hne ≤ b :=
    min'_le _ _ (mem_filter.2 ⟨mem_insert.2 hb, hab⟩)
  refine ⟨a, ha', _, mem_insert.1 hm.1, hm.2,
    le_antisymm (α.monotone hm.2.le) ((α.monotone hvb).trans he), fun s hs ⟨h₁, h₂⟩ ↦ ?_⟩
  exact h₂.not_ge (min'_le _ _ (mem_filter.2 ⟨mem_insert_of_mem hs, h₁⟩))

end Reindex

/-- A compatible family of total degree `m`: supported in the right degrees, and natural for
reindexing of strings, in particular zero on degenerate strings. -/
structure Compatible (m : ℤ) (c : P.Family) : Prop where
  support {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (d : ℤ) (h : ¬ (S ⊆ Iio j ∧ d + #S = m)) : c k κ j S d = 0
  natural {l k : ℕ} (κ : ComposableArrows J k) (α : Fin (l + 1) →o Fin (k + 1))
    (j : Fin (l + 1)) (S : Finset (Fin (l + 1))) (d : ℤ) (hS : S ⊆ Iio j) :
    c l (pull κ α) j S d = if KeepsTo α j S then c k κ (α j) (S.image α) d else 0

section Differential

variable {m : ℤ} {c : P.Family}

private theorem zero_of_collapse (hc : P.Compatible m c) {l k : ℕ} (κ : ComposableArrows J k)
    (α : Fin (l + 1) →o Fin (k + 1)) {j : Fin (l + 1)} {S : Finset (Fin (l + 1))} (d : ℤ)
    {u v : Fin (l + 1)} (hu : u ∈ S) (hv : v = j ∨ v ∈ S) (huv : u ≠ v) (h : α u = α v) :
    c l (pull κ α) j S d = 0 := by
  by_cases hS : S ⊆ Iio j
  · refine (hc.natural κ α j S d hS).trans (ite_eq_right fun H ↦ ?_)
    rw [keepsTo_iff α hS] at H
    exact huv (H.injOn (by simp [hu]) (by simpa using hv) h)
  · exact hc.support _ _ _ _ fun H ↦ hS H.1

private theorem act_of_collapse {l k : ℕ} (κ : ComposableArrows J k)
    (α : Fin (l + 1) →o Fin (k + 1)) {i j : Fin (l + 1)} {S : Finset (Fin (l + 1))} (hij : i < j)
    (hS : S ⊆ Ioo i j) (p q : ℤ) (hq : q + #S = p)
    {u v : Fin (l + 1)} (hu : u ∈ S) (hv : v = i ∨ v = j ∨ v ∈ S) (huv : u ≠ v) (h : α u = α v) :
    P.act (pull κ α) i j S p q = 0 := by
  refine (P.act_pull κ α i j S hij.le hS p q hq).trans (ite_eq_right fun H ↦ ?_)
  rw [keeps_iff α hij hS] at H
  exact huv ((H ⟨u, hu⟩).injOn (by simp [hu]) (by simpa using hv) h)

private theorem act_same {k : ℕ} (κ : ComposableArrows J k) {a b : Fin (k + 1)} (e : a = b)
    (T : Finset (Fin (k + 1))) (p : ℤ) :
    P.act κ a b ∅ p p (c k κ a T p) = c k κ b T p := by
  subst e
  rw [P.act_self]
  rfl

private theorem erase_natural (hc : P.Compatible m c) {l k : ℕ} (κ : ComposableArrows J k)
    (α : Fin (l + 1) →o Fin (k + 1)) {j : Fin (l + 1)} {S : Finset (Fin (l + 1))} (q : ℤ)
    (hS : S ⊆ Iio j) {u v : Fin (l + 1)} (hu : u ∈ S) (hv : v ∈ S) (h : α u = α v) :
    c l (pull κ α) j (S.erase u) q = c l (pull κ α) j (S.erase v) q := by
  have hi : (S.erase u).image α = (S.erase v).image α := by
    ext y
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨s, ⟨hsu, hs⟩, rfl⟩
      by_cases hsv : s = v
      · exact ⟨u, ⟨fun e ↦ hsu (hsv.trans e.symm), hu⟩, h.trans (congrArg α hsv.symm)⟩
      · exact ⟨s, ⟨hsv, hs⟩, rfl⟩
    · rintro ⟨s, ⟨hsv, hs⟩, rfl⟩
      by_cases hsu : s = u
      · exact ⟨v, ⟨fun e ↦ hsv (hsu.trans e.symm), hv⟩, h.symm.trans (congrArg α hsu.symm)⟩
      · exact ⟨s, ⟨hsu, hs⟩, rfl⟩
  rw [hc.natural κ α j _ q ((erase_subset _ _).trans hS),
    hc.natural κ α j _ q ((erase_subset _ _).trans hS)]
  have hk : KeepsTo α j (S.erase u) ↔ KeepsTo α j (S.erase v) := by
    simp only [KeepsTo, hi, card_erase_of_mem hu, card_erase_of_mem hv]
  by_cases hk' : KeepsTo α j (S.erase v)
  · rw [ite_eq_left hk', ite_eq_left (hk.2 hk'), hi]
  · rw [ite_eq_right hk', ite_eq_right (mt hk.1 hk')]

private theorem diffAt_natural (hc : P.Compatible m c) {l k : ℕ} (κ : ComposableArrows J k)
    (α : Fin (l + 1) →o Fin (k + 1)) (j : Fin (l + 1)) (S : Finset (Fin (l + 1))) (q : ℤ)
    (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    P.diffAt m c (pull κ α) j S q =
      if KeepsTo α j S then P.diffAt m c κ (α j) (S.image α) q else 0 := by
  have hio (t : Fin (l + 1)) (ht : t ∈ S) : t < j ∧ {s ∈ S | t < s} ⊆ Ioo t j ∧
      {s ∈ S | s < t} ⊆ Iio t :=
    ⟨mem_Iio.1 (hS ht), fun s hs ↦ mem_Ioo.2 ⟨(mem_filter.1 hs).2,
      mem_Iio.1 (hS (mem_filter.1 hs).1)⟩, fun s hs ↦ mem_Iio.2 (mem_filter.1 hs).2⟩
  split_ifs with h
  · have hm := (keepsTo_iff α hS).1 h
    have hmS : StrictMonoOn α S := hm.mono (by simp)
    have hcd (T : Finset (Fin (l + 1))) (hT : T ⊆ S) : #(T.image α) = #T :=
      card_image_of_injOn (hmS.injOn.mono (coe_subset.2 hT))
    rw [diffAt, diffAt, hcd S subset_rfl, hc.natural κ α j S _ hS, ite_eq_left h,
      sum_image (fun a ha b hb e ↦ hmS.injOn ha hb e)]
    congr 2
    refine sum_congr rfl fun t ht ↦ ?_
    obtain ⟨htj, h₁, h₂⟩ := hio t ht
    have e₁ : (S.erase t).image α = (S.image α).erase (α t) := by
      simpa only [sdiff_singleton_eq_erase, image_singleton] using
        image_sdiff_of_injOn hmS.injOn (singleton_subset_iff.2 ht)
    have e₂ : {s ∈ S | s < t}.image α = {y ∈ S.image α | y < α t} := by
      rw [filter_image, filter_congr fun s hs ↦ hmS.lt_iff_lt hs ht]
    have e₃ : {s ∈ S | t < s}.image α = {y ∈ S.image α | α t < y} := by
      rw [filter_image, filter_congr fun s hs ↦ hmS.lt_iff_lt ht hs]
    have e₄ : {s ∈ S | t ≤ s}.image α = {y ∈ S.image α | α t ≤ y} := by
      rw [filter_image, filter_congr fun s hs ↦ hmS.le_iff_le ht hs]
    have hj : (insert j S : Finset _) = (insert j S : Finset _) := rfl
    have k₁ : KeepsTo α j (S.erase t) := (keepsTo_iff α ((erase_subset _ _).trans hS)).2
      (hm.mono (coe_subset.2 (insert_subset_insert _ (erase_subset _ _))))
    have k₂ : KeepsTo α t {s ∈ S | s < t} := (keepsTo_iff α h₂).2
      (hm.mono (coe_subset.2 (insert_subset (mem_insert_of_mem ht)
        ((filter_subset _ _).trans (subset_insert _ _)))))
    have k₃ : Keeps α t j {s ∈ S | t < s} := (keeps_iff α htj h₁).2 fun _ ↦
      hm.mono (coe_subset.2 (insert_subset (mem_insert_of_mem ht)
        (insert_subset_insert _ (filter_subset _ _))))
    have hh := halves ht
    rw [hc.natural κ α j _ _ ((erase_subset _ _).trans hS), ite_eq_left k₁,
      hc.natural κ α t _ _ h₂, ite_eq_left k₂,
      P.act_pull κ α t j _ htj.le h₁ _ _ (by omega), ite_eq_left k₃, sg, sg, ← e₄, ← e₂, ← e₃, e₁,
      hcd _ (filter_subset _ _), hcd _ (filter_subset _ _)]
  · obtain ⟨u, hu, v, hv, huv, he, hn⟩ := exists_collapse α hS h
    have hz (t : Fin (l + 1)) (ht : t ∈ S) (htu : t ≠ u) (htv : t ≠ v) :
        sg S t • (c l (pull κ α) j (S.erase t) q -
          P.act (pull κ α) t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) q
            (c l (pull κ α) t {s ∈ S | s < t} (m - #{s ∈ S | s < t}))) = 0 := by
      have hh := halves ht
      obtain ⟨htj, h₁, -⟩ := hio t ht
      rw [zero_of_collapse hc κ α q (mem_erase.2 ⟨htu.symm, hu⟩)
        (hv.imp_right fun hv ↦ mem_erase.2 ⟨htv.symm, hv⟩) huv.ne he, zero_sub]
      rcases lt_or_gt_of_ne htu with h' | h'
      · rw [act_of_collapse κ α htj h₁ _ _ (by omega) (mem_filter.2 ⟨hu, h'⟩)
          (.inr (hv.imp_right fun hv ↦ mem_filter.2 ⟨hv, h'.trans huv⟩)) huv.ne he]
        simp
      · have hvt : v < t := lt_of_le_of_ne (not_lt.1 fun H ↦ hn t ht ⟨h', H⟩) htv.symm
        have hvS : v ∈ S := hv.resolve_left fun e ↦ (e ▸ hvt).not_gt htj
        rw [zero_of_collapse hc κ α _ (mem_filter.2 ⟨hu, h'⟩)
          (.inr (mem_filter.2 ⟨hvS, hvt⟩)) huv.ne he]
        simp
    rw [diffAt, zero_of_collapse hc κ α _ hu hv huv.ne he, map_zero, zero_sub]
    refine (congrArg (_ • ·) (neg_eq_zero.2 ?_)).trans (smul_zero _)
    have hhu := halves hu
    obtain ⟨huj, h₁, h₂⟩ := hio u hu
    rcases hv with rfl | hv
    · rw [sum_eq_single_of_mem u hu fun t ht htu ↦ hz t ht htu (mem_Iio.1 (hS ht)).ne]
      have e₁ : {s ∈ S | u < s} = ∅ := filter_eq_empty_iff.2 fun s hs H ↦
        hn s hs ⟨H, mem_Iio.1 (hS hs)⟩
      have e₂ : S.erase u = {s ∈ S | s < u} := by
        ext s
        simp only [mem_erase, mem_filter]
        exact ⟨fun H ↦ ⟨H.2, lt_of_le_of_ne (not_lt.1 fun H' ↦
          hn s H.2 ⟨H', mem_Iio.1 (hS H.2)⟩) H.1⟩, fun H ↦ ⟨H.2.ne, H.1⟩⟩
      rw [e₁, card_empty] at hhu
      obtain rfl : q = m - #{s ∈ S | s < u} := by omega
      rw [e₁, e₂, P.act_pull κ α u v ∅ huj.le (empty_subset _) _ _ (by simp),
        ite_eq_left (by simp [Keeps]), hc.natural κ α v _ _ (h₂.trans (Iio_subset_Iio huv.le)),
        hc.natural κ α u _ _ h₂]
      have hk : KeepsTo α u {s ∈ S | s < u} ↔ KeepsTo α v {s ∈ S | s < u} := by
        simp only [KeepsTo, he]
      by_cases hk' : KeepsTo α v {s ∈ S | s < u}
      · rw [ite_eq_left hk', ite_eq_left (hk.2 hk'), image_empty, act_same κ he, sub_self,
            smul_zero]
      · rw [ite_eq_right hk', ite_eq_right (mt hk.1 hk'), map_zero, sub_self, smul_zero]
    · have hhv := halves hv
      obtain ⟨hvj, h₃, h₄⟩ := hio v hv
      rw [sum_eq_add_of_mem u v hu hv huv.ne fun t ht H ↦ hz t ht H.1 H.2,
        act_of_collapse κ α huj h₁ _ _ (by omega) (mem_filter.2 ⟨hv, huv⟩) (.inl rfl) huv.ne'
            he.symm,
        zero_of_collapse hc κ α (j := v) _ (mem_filter.2 ⟨hu, huv⟩) (.inl rfl) huv.ne he, map_zero,
        LinearMap.zero_apply, sub_zero, sub_zero, erase_natural hc κ α q hS hu hv he]
      have hs : #{s ∈ S | u ≤ s} = #{s ∈ S | v ≤ s} + 1 := by
        rw [← card_erase_add_one (mem_filter.2 ⟨hu, le_rfl⟩)]
        congr 2
        ext s
        simp only [mem_erase, mem_filter]
        exact ⟨fun H ↦ ⟨H.2.1, not_lt.1 fun H' ↦ hn s H.2.1 ⟨lt_of_le_of_ne H.2.2 H.1.symm, H'⟩⟩,
          fun H ↦ ⟨(huv.trans_le H.2).ne', H.1, huv.le.trans H.2⟩⟩
      rw [sg, hs, sg]
      push_cast
      rw [Int.negOnePow_succ, Units.neg_smul, neg_add_cancel]

end Differential

variable (P)

/-- The families of total degree `m`. -/
@[expose] def total (m : ℤ) : Submodule R P.Family where
  carrier := {c | P.Compatible m c}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ (ite_self _).symm⟩
  add_mem' {a b} ha hb := ⟨fun κ j S d h ↦ by
      change a _ κ j S d + b _ κ j S d = 0
      rw [ha.support κ j S d h, hb.support κ j S d h, add_zero], fun κ α j S d hS ↦ by
      change a _ (pull κ α) j S d + b _ (pull κ α) j S d = _
      rw [ha.natural κ α j S d hS, hb.natural κ α j S d hS]
      split_ifs
      · rfl
      · exact add_zero _⟩
  smul_mem' r a ha := ⟨fun κ j S d h ↦ by
      change r • a _ κ j S d = 0
      rw [ha.support κ j S d h, smul_zero], fun κ α j S d hS ↦ by
      change r • a _ (pull κ α) j S d = _
      rw [ha.natural κ α j S d hS]
      split_ifs
      · rfl
      · exact smul_zero _⟩

theorem mem_total {m : ℤ} {c : P.Family} : c ∈ P.total m ↔ P.Compatible m c := Iff.rfl

theorem diffAt_add (m : ℤ) (a b : P.Family) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (q : ℤ) :
    P.diffAt m (a + b) κ j S q = P.diffAt m a κ j S q + P.diffAt m b κ j S q := by
  simp only [diffAt, Pi.add_apply, map_add, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib]
  abel

theorem diffAt_smul (m : ℤ) (r : R) (a : P.Family) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q : ℤ) :
    P.diffAt m (r • a) κ j S q = r • P.diffAt m a κ j S q := by
  simp only [diffAt, Pi.smul_apply, map_smul]
  rw [smul_comm r]
  congr 1
  rw [smul_sub, smul_sum]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← smul_sub, smul_comm r]

/-- The differential of the total complex. -/
@[expose] def diff (m : ℤ) (c : P.Family) : P.Family := fun _ κ j S q ↦
  if S ⊆ Iio j ∧ q + #S = m + 1 then P.diffAt m c κ j S q else 0

theorem diff_apply (m : ℤ) (c : P.Family) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (q : ℤ) (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    P.diff m c k κ j S q = P.diffAt m c κ j S q := ite_eq_left ⟨hS, hq⟩

theorem diff_mem {m : ℤ} {c : P.Family} (hc : c ∈ P.total m) : P.diff m c ∈ P.total (m + 1) := by
  refine ⟨fun κ j S d h ↦ ite_eq_right h, fun κ α j S d hS ↦ ?_⟩
  by_cases hd : d + #S = m + 1
  · rw [diff_apply P m c _ j S d hS hd, diffAt_natural hc κ α j S d hS hd]
    split_ifs with h
    · rw [diff_apply P m c _ _ _ d h.2 (by rw [h.1, hd])]
    · rfl
  · rw [diff, ite_eq_right fun h ↦ hd h.2]
    split_ifs with h
    · rw [diff, ite_eq_right fun h' ↦ hd (by rw [← h.1]; exact h'.2)]
    · rfl

/-- The differential as a linear map. -/
@[expose] def diffHom (m : ℤ) : P.total m →ₗ[R] P.total (m + 1) where
  toFun c := ⟨P.diff m c.val, P.diff_mem c.property⟩
  map_add' a b := Subtype.ext <| by
    funext k κ j S q
    change (if _ then P.diffAt m (a.val + b.val) κ j S q else 0) =
      (if _ then _ else 0) + (if _ then _ else 0)
    split_ifs
    · exact diffAt_add _ _ _ _ _ _ _ _
    · exact (add_zero _).symm
  map_smul' r a := Subtype.ext <| by
    funext k κ j S q
    change (if _ then P.diffAt m (r • a.val) κ j S q else 0) = r • (if _ then _ else 0)
    split_ifs
    · exact diffAt_smul _ _ _ _ _ _ _ _
    · exact (smul_zero _).symm

theorem diffHom_diffHom (m : ℤ) (c : P.total m) : P.diffHom (m + 1) (P.diffHom m c) = 0 := by
  refine Subtype.ext ?_
  funext k κ j S q
  change P.diff (m + 1) (P.diff m c.val) k κ j S q = 0
  by_cases h : S ⊆ Iio j ∧ q + #S = m + 1 + 1
  · rw [diff_apply P _ _ _ _ _ _ h.1 h.2, ← diffAt_diffAt (P := P) m c.val κ j S q h.1 (by omega)]
    simp only [diffAt]
    congr 2
    · rw [diff_apply P _ _ _ _ _ _ h.1 (by omega), diffAt]
    · refine sum_congr rfl fun t ht ↦ ?_
      have hh := halves ht
      have he := card_erase_add_one ht
      rw [diff_apply P _ _ _ _ _ _ ((erase_subset _ _).trans h.1) (by omega),
        diff_apply P _ _ _ _ _ _ (fun s hs ↦ mem_Iio.2 (mem_filter.1 hs).2) (by omega)]
      rfl
  · exact ite_eq_right h

/-- The total complex of a coherent system. For the system of a diagram this is a model of the
homotopy limit. -/
@[expose] def lim : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun m ↦ ModuleCat.of R (P.total m)) (fun m ↦ ModuleCat.ofHom (P.diffHom m))
    fun m ↦ by
      ext c : 2
      exact P.diffHom_diffHom m c



theorem lim_d (m : ℤ) : P.lim.d m (m + 1) = ModuleCat.ofHom (P.diffHom m) :=
  CochainComplex.of_d (fun m ↦ ModuleCat.of R (P.total m)) (fun m ↦ ModuleCat.ofHom (P.diffHom m)) m

theorem lim_d_apply (m : ℤ) (c : P.total m) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (q : ℤ) (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    ((P.lim.d m (m + 1)).hom c : P.total (m + 1)).val k κ j S q = P.diffAt m c.val κ j S q := by
  rw [lim_d]
  exact P.diff_apply m c.val κ j S q hS hq

@[ext] theorem total_ext {m : ℤ} {a b : P.total m}
    (h : ∀ (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ),
      S ⊆ Iio j → d + #S = m → a.val k κ j S d = b.val k κ j S d) : a = b := by
  refine Subtype.ext ?_
  funext k κ j S d
  by_cases h' : S ⊆ Iio j ∧ d + #S = m
  · exact h k κ j S d h'.1 h'.2
  · rw [a.property.support κ j S d h', b.property.support κ j S d h']

section Restrict

variable {J' J'' : Type} [Category.{0} J'] [Category.{0} J'']

/-- Restriction of a system along a functor. -/
@[expose] def comap (u : J' ⥤ J) : System R J' where
  A j := P.A (u.obj j)
  act κ := P.act (κ ⋙ u)
  act_self κ := P.act_self (κ ⋙ u)
  act_d κ := P.act_d (κ ⋙ u)
  act_pull κ := P.act_pull (κ ⋙ u)

/-- Restriction of families along a functor. -/
@[expose] def restrictHom (u : J' ⥤ J) (m : ℤ) : P.total m →ₗ[R] (P.comap u).total m where
  toFun c := ⟨fun k κ ↦ c.val k (κ ⋙ u), fun κ ↦ c.property.support (κ ⋙ u),
    fun κ ↦ c.property.natural (κ ⋙ u)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of the total complex along a functor. -/
@[expose] def restrict (u : J' ⥤ J) : P.lim ⟶ (P.comap u).lim where
  f m := ModuleCat.ofHom (P.restrictHom u m)
  comm' m n h := by
    obtain rfl : m + 1 = n := h
    rw [lim_d, lim_d]
    rfl

theorem restrict_f (u : J' ⥤ J) (m : ℤ) (c : P.total m) :
    ((P.restrict u).f m).hom c = P.restrictHom u m c := rfl

theorem restrict_id : P.restrict (𝟭 J) = 𝟙 P.lim := rfl

theorem restrict_comp (u : J' ⥤ J) (v : J'' ⥤ J') :
    P.restrict (v ⋙ u) = P.restrict u ≫ (P.comap u).restrict v := rfl

end Restrict

end System

end Masullo.Complete.EInfinity.Holim
