module

public import Masullo.PartIV.Chapter1.LargeGenericCovers
public import Masullo.PartIV.Chapter1.ParameterSpecialization
import Masullo.PartIV.Chapter1.LargeGenericLocus_Tails_Imports

/-! Specialization and transport of finite étale isomorphisms on the larger locus. -/

public section
noncomputable section

namespace Masullo.PartIV.Chapter1.LargeComparison

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped nonZeroDivisors TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

/-- The constants inverted in a family of large generic tests. -/
@[reducible, expose] def Inverts {ρ : ℝ} (A : AdmissibleFamily M ρ) : Prop :=
  ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b)

/-- The member evaluated as a large generic test. -/
@[reducible, expose] def member {ρ : ℝ} (A : AdmissibleFamily M ρ) (h : Inverts A) (i : ℕ) :
    LargeGenericTest M := ⟨A.member i, h i⟩

/-- Paper: Complete IV.1.3.2 and IV.1.5.2, pp. 384–385, 390.
The pullbacks and scalar translations on the functor of isomorphisms. -/
structure Transport (M : IntegralModel c) where
  I : LargeGenericTest M → Type u
  pull : ∀ {U V : LargeGenericTest M}, (U.toTestOverX ⟶ V.toTestOverX) → I U → I V
  id : ∀ {U} (x : I U), pull (𝟙 U.toTestOverX) x = x
  comp : ∀ {U V W : LargeGenericTest M} (p : U.toTestOverX ⟶ V.toTestOverX) (q : V.toTestOverX ⟶ W.toTestOverX)
    (x : I U), pull q (pull p x) = pull (p ≫ q) x
  act : ∀ (U : LargeGenericTest M) (a : Fˣ), I (U.scalar a) ≃ I U
  natural : ∀ {U V : LargeGenericTest M} (p : U.toTestOverX ⟶ V.toTestOverX) (a : Fˣ) (x : I (U.scalar a)),
    pull p (act U a x) = act V a (pull (scalarEndoMap M a p) x)
  mul : ∀ (U : LargeGenericTest M) (a b : Fˣ) (x : I (U.scalar (a * b))),
    act U (a * b) x = act U b (act (U.scalar b) a
      (pull (scalarEndoMulIso M a b U.toTestOverX).hom x))
  injective : ∀ {U V : LargeGenericTest M} (p : U.toTestOverX ⟶ V.toTestOverX),
    Function.Injective p.hom.toRingHom → Function.Injective (pull p)

/-- A family test from the invertibility of its constants, including the finitely
many members on which the norm of an inverse can be large. -/
@[reducible, expose] def family {ρ : ℝ} (A : AdmissibleFamily M ρ) (h : Inverts A)
    (hi : ∀ {r : ℝ} (B : AdmissibleFamily M r), Inverts B →
      ∀ b, b ≠ 0 → IsUnit ((familyTestObj B).test.algebraMapB b)) :
    LargeGenericTest M := ⟨familyTestObj A, hi A h⟩

/-- Paper: Complete IV.1.3.1.1, p. 384. Boundary value and its extension and
uniqueness properties on cofinite tails, in the functor of isomorphisms. -/
structure Boundary (S : Transport M) where
  inv : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ), Inverts A →
    ∀ b, b ≠ 0 → IsUnit ((familyTestObj A).test.algebraMapB b)
  value : S.I (LargeGenericTest.horizontal M)
  scalar : ∀ a, S.act (LargeGenericTest.horizontal M) a (S.pull (horizontalActionTestHom M a) value) = value
  lift : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ) (h : Inverts A),
    ∃ n : ℕ, ∃ x : S.I (family (A.tail n) (fun i ↦ h (i+n)) inv),
      S.pull (familyTestToHorizontalHom (A.tail n)) x = value
  unique : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ) (h : Inverts A)
    (x y : S.I (family A h inv)),
    S.pull (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) x =
      S.pull (familyTestToHorizontalHom A) y →
    ∀ᶠ i in cofinite, S.pull (V := member A h i) (familyTestProjHom A i) x =
      S.pull (familyTestProjHom A i) y

namespace Boundary

variable {ρ σ : ℝ} {S : Transport M} (E : Boundary S)
  {A : AdmissibleFamily M ρ} {B : AdmissibleFamily M σ}

/-- Evaluation of the chosen extension at an index of the original family.
It is left undefined on the discarded finite set. -/
def At (A : AdmissibleFamily M ρ) (h : Inverts A) (i : ℕ) (x : S.I (member A h i)) : Prop :=
  let n := (E.lift A h).choose
  let k := (E.lift A h).choose_spec.choose
  ∃ j, ∃ e : j + n = i,
    S.pull (familyTestProjHom (A.tail n) j ≫ eqToHom (congrArg A.member e)) k = x

private theorem at_iff (h : Inverts A) (i j : ℕ) (e : j + (E.lift A h).choose = i) :
    let n := (E.lift A h).choose
    let k := (E.lift A h).choose_spec.choose
    ∀ x, E.At A h i x ↔
      S.pull (familyTestProjHom (A.tail n) j ≫ eqToHom (congrArg A.member e)) k = x := by
  intro n k x
  refine ⟨?_, fun hx ↦ ⟨j, e, hx⟩⟩
  rintro ⟨l, hl, hx⟩
  obtain rfl : l = j := Nat.add_right_cancel (hl.trans e.symm)
  exact hx

/-- The member value exists and is unique off a finite set. -/
theorem defined (h : Inverts A) : ∀ᶠ i in cofinite, ∃! x, E.At A h i x := by
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (E.lift A h).choose] with i hi
  simp only [E.at_iff h i _ (Nat.sub_add_cancel hi)]
  exact ⟨_, rfl, fun _ e ↦ e.symm⟩

private theorem restrict (h : Inverts A) (μ : ℕ → ℕ) (hm : Tendsto μ cofinite cofinite)
    (hn : ∀ i, (E.lift A h).choose ≤ μ i) :
    let D := A.subfamily μ hm
    ∃ y : S.I (family D (fun i ↦ h (μ i)) E.inv),
      S.pull (familyTestToHorizontalHom D) y = E.value ∧
      ∀ i x, E.At A h (μ i) x ↔
        S.pull (V := member A h (μ i)) (familyTestProjHom D i) y = x := by
  intro D
  let n := (E.lift A h).choose
  let k := (E.lift A h).choose_spec.choose
  let τ := fun i ↦ μ i - n
  have ht : Tendsto τ cofinite cofinite := by
    rw [Nat.cofinite_eq_atTop] at hm ⊢
    refine tendsto_atTop.mpr fun m ↦ ?_
    filter_upwards [hm.eventually (eventually_ge_atTop (m+n))] with i hi
    exact Nat.le_sub_of_add_le hi
  let C := (A.tail n).subfamily τ ht
  let f (i : ℕ) : C.member i ⟶ D.member i := eqToHom (congrArg A.member (Nat.sub_add_cancel (hn i)))
  obtain ⟨p, _, hp, hb⟩ := large_subfamily_map (A.tail n) τ ht
  obtain ⟨q, hq, hπ⟩ := memberMap C D f
  refine ⟨S.pull (p ≫ q) k, ?_, fun i x ↦ ?_⟩
  · erw [S.comp, Category.assoc, hq, hb]
    exact (E.lift A h).choose_spec.choose_spec
  · erw [S.comp, Category.assoc, hπ, ← Category.assoc, hp]
    exact E.at_iff h _ _ (Nat.sub_add_cancel (hn i)) x

/-- A finite shift does not change eventual truth on the natural numbers. -/
theorem shift_iff (P : ℕ → Prop) (N : ℕ) :
    (∀ᶠ i in cofinite, P (i + N)) ↔ ∀ᶠ i in cofinite, P i := by
  rw [Nat.cofinite_eq_atTop, eventually_atTop, eventually_atTop]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k+N, fun i hi ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (show N ≤ i by omega)] using hk (i-N) (by omega)
  · rintro ⟨k, hk⟩
    exact ⟨k, fun i hi ↦ hk _ (by omega)⟩

/-- Any other lift of the boundary gives the chosen values eventually. -/
theorem of_lift (h : Inverts A) (x : S.I (family A h E.inv))
    (hx : S.pull (familyTestToHorizontalHom A) x = E.value) :
    ∀ᶠ i in cofinite, E.At A h i (S.pull (familyTestProjHom A i) x) := by
  let n := (E.lift A h).choose
  have ht : Tendsto (fun i ↦ i+n) cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat n
  obtain ⟨p, _, hp, hb⟩ := large_subfamily_map A (fun i ↦ i+n) ht
  obtain ⟨k, hk, hm⟩ := E.restrict h (fun i ↦ i+n) ht (fun i ↦ Nat.le_add_left n i)
  apply (shift_iff _ n).mp
  have hd : S.pull (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom (A.tail n))
      (S.pull (V := family (A.tail n) (fun i ↦ h (i+n)) E.inv) p x) = E.value := by
    erw [S.comp, hb, hx]
  filter_upwards [E.unique (A.tail n) (fun i ↦ h (i+n)) k _ (hk.trans hd.symm)] with i hi
  apply (hm i _).mpr
  exact hi.trans (by erw [S.comp, hp]; rfl)

/-- Restriction and reindexing of chosen values. -/
theorem map (ha : Inverts A) (hb : Inverts B) (μ : ℕ → ℕ) (hm : Tendsto μ cofinite cofinite)
    (f : ∀ i, A.member (μ i) ⟶ B.member i) :
    ∀ᶠ i in cofinite, ∀ x, E.At A ha (μ i) x → E.At B hb i (S.pull (f i) x) := by
  have hc : ∀ᶠ i in cofinite, (E.lift A ha).choose ≤ μ i ∧ (E.lift B hb).choose ≤ i :=
    (hm.eventually (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _)).and
      (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _)
  rw [Nat.cofinite_eq_atTop] at hc
  obtain ⟨n, hn⟩ := eventually_atTop.mp hc
  let τ := fun i ↦ i+n
  have ht : Tendsto τ cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat n
  obtain ⟨x, hx, hx'⟩ := E.restrict ha (μ ∘ τ) (hm.comp ht) (fun i ↦ (hn _ (Nat.le_add_left n i)).1)
  obtain ⟨y, hy, hy'⟩ := E.restrict hb τ ht (fun i ↦ (hn _ (Nat.le_add_left n i)).2)
  obtain ⟨p, hπ, hp⟩ := memberMap (A.subfamily (μ ∘ τ) (hm.comp ht)) (B.tail n) (fun i ↦ f (τ i))
  apply (shift_iff _ n).mp
  have hd : S.pull (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom (B.tail n))
      (S.pull (V := family (B.tail n) (fun i ↦ hb (τ i)) E.inv) p x) = E.value := by
    erw [S.comp, hπ, hx]
  filter_upwards [E.unique (B.tail n) (fun i ↦ hb (τ i)) _ y (hd.trans hy.symm)] with i hi z hz
  apply (hy' i _).mpr
  rw [← (hx' i _).mp hz]
  exact hi.symm.trans (by erw [S.comp, hp, S.comp]; rfl)

/-- Values of a lift on a tail give the values of the original family. -/
theorem from_tail (h : Inverts A) (n : ℕ)
    (x : S.I (family (A.tail n) (fun i ↦ h (i+n)) E.inv))
    (hx : S.pull (familyTestToHorizontalHom (A.tail n)) x = E.value) :
    ∀ᶠ i in cofinite, E.At A h (i+n) (S.pull (familyTestProjHom (A.tail n) i) x) := by
  have ht : Tendsto (fun i ↦ i+n) cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat n
  let h' : Inverts (A.tail n) := fun i ↦ h (i+n)
  filter_upwards [E.of_lift h' x hx, E.defined h', ht.eventually (E.defined h),
    E.map h h' _ ht (fun i ↦ 𝟙 (A.member (i+n)))] with i hi hu hv hm
  obtain ⟨z, hz, _⟩ := hv
  have hg := hm z hz
  erw [S.id] at hg
  exact hu.unique hg hi ▸ hz

/-- A prescribed sequence of cofinite values can be realized on every member
of a single tail. -/
theorem realize (h : Inverts A) (f : ∀ i, S.I (member A h i))
    (hf : ∀ᶠ i in cofinite, E.At A h i (f i)) :
    ∃ n : ℕ, ∃ x : S.I (family (A.tail n) (fun i ↦ h (i+n)) E.inv),
      S.pull (familyTestToHorizontalHom (A.tail n)) x = E.value ∧
      ∀ i, S.pull (familyTestProjHom (A.tail n) i) x = f (i+n) := by
  rw [Nat.cofinite_eq_atTop] at hf
  obtain ⟨m, hm⟩ := eventually_atTop.mp hf
  let n := max m (E.lift A h).choose
  have ht : Tendsto (fun i ↦ i+n) cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat n
  obtain ⟨x, hx, hi⟩ := E.restrict h _ ht
    (fun i ↦ (le_max_right _ _).trans (Nat.le_add_left n i))
  exact ⟨n, x, hx, fun i ↦ (hi i _).mp (hm _ ((le_max_left _ _).trans (Nat.le_add_left n i)))⟩

/-- Paper: Complete IV.1.3.2 and IV.1.5.1, pp. 385, 388.
Boundary equivariance gives equivariance of the chosen sections off a finite set.
This applies both to a single row and to the shift of the double array. -/
theorem translate {B : AdmissibleFamily M ρ} (ha : Inverts A) (hb : Inverts B) (a : Fˣ)
    (Φ : FamilyHom A B) (hs : Function.Bijective Φ.toRingHom)
    (hφ : Φ.boundaryMap = (horizontalActionEquiv c a).toRingHom)
    (f : ∀ i, A.member i ⟶ (scalarEndo M a).obj (B.member i))
    (hf : ∀ i, (f i).hom = Φ.memberHom i)
    (hi : ∀ i, Function.Injective (f i).hom.toRingHom) :
    ∀ᶠ i in cofinite, ∀ x, E.At A ha i x →
      E.At B hb i (S.act (member B hb i) a (S.pull (f i) x)) := by
  let n := (E.lift A ha).choose
  let k := (E.lift A ha).choose_spec.choose
  let V := family (B.tail n) (fun i ↦ hb (i+n)) E.inv
  obtain ⟨p, hπ, hp⟩ := scalarTail a Φ hs hφ f hf hi n
  let y := S.act V a (S.pull p k)
  have hy : S.pull (familyTestToHorizontalHom (B.tail n)) y = E.value := by
    dsimp only [y]
    erw [S.natural, S.comp, hπ, ← S.comp (V := LargeGenericTest.horizontal M),
      (E.lift A ha).choose_spec.choose_spec, E.scalar]
  apply (shift_iff _ n).mp
  filter_upwards [E.from_tail hb n y hy] with i h x hx
  have he := (E.at_iff ha (i+n) i rfl x).mp hx
  rw [← he]
  dsimp only [y] at h
  erw [S.natural, S.comp, hp] at h
  erw [eqToHom_refl, Category.comp_id, S.comp]
  exact h

end Boundary

end Masullo.PartIV.Chapter1.LargeComparison
