module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Descent of an isomorphism on extension classes along resolutions

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `Φ` be an exact functor between abelian
categories and let `M` be an object of the source. We study the maps `Ext^n(A, M) ⟶ Ext^n(Φ A, Φ M)`.

* `InjectiveAt`, `SurjectiveAt`: the map for `A` is injective, or surjective, in degree `n`.
* `Resolution`: a tower of short exact sequences `0 ⟶ Oᵢ₊₁ ⟶ Xᵢ ⟶ Oᵢ ⟶ 0` in which every `Xᵢ` is a finite sum of
  copies of one object `B`. In the application `Xᵢ` is the free sheaf on the `i`-th Čech power.
* `Resolution.syzygies`: injectivity up to degree `n` and surjectivity below degree `n` pass from `B` to all `Oᵢ`.
* `bijective_of_tower`: let `A₀ ⟵ A₁ ⟵ ⋯` be a tower such that `Aₘ` has a resolution by sums of `Aₘ'` for all
  `m ≤ m'`. Suppose that classes which die after `Φ` die at a later level, and that classes of `Φ Aₘ` come from
  `Ext(Aₘ', M)` at a later level `m'`. Then the map is bijective for every `Aₘ` in every degree.
-/

public section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe w v₁ v₂ u₁ u₂

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasExt.{w} ℬ]
  (Φ : 𝒜 ⥤ ℬ) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (M : 𝒜)

/-- The functor `Φ` is injective on extension classes of `A` by `M` in degree `n`. -/
@[expose] def InjectiveAt (n : ℕ) (A : 𝒜) : Prop :=
  ∀ x : Ext.{w} A M n, x.mapExactFunctor Φ = 0 → x = 0

/-- The functor `Φ` is surjective on extension classes of `A` by `M` in degree `n`. -/
@[expose] def SurjectiveAt (n : ℕ) (A : 𝒜) : Prop :=
  ∀ y : Ext.{w} (Φ.obj A) (Φ.obj M) n, ∃ x : Ext.{w} A M n, x.mapExactFunctor Φ = y

/-- Restriction of an extension class along a morphism of the source. -/
@[expose] noncomputable def pull {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞] {N A B : 𝒞} (f : A ⟶ B)
    {n : ℕ} (x : Ext.{w} B N n) : Ext.{w} A N n := (Ext.mk₀ f).comp x (zero_add n)

section Pull
variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞] {N A B E : 𝒞} {n : ℕ}

theorem pull_comp (f : A ⟶ B) (g : B ⟶ E) (x : Ext.{w} E N n) : pull (f ≫ g) x = pull f (pull g x) :=
  (Ext.mk₀_comp_mk₀_assoc f g x).symm

theorem pull_id (x : Ext.{w} A N n) : pull (𝟙 A) x = x := Ext.mk₀_id_comp x

theorem pull_zero (f : A ⟶ B) : pull f (0 : Ext.{w} B N n) = 0 := Ext.comp_zero _ _ _ _ _

theorem pull_sub (f : A ⟶ B) (x y : Ext.{w} B N n) : pull f (x - y) = pull f x - pull f y := by
  rw [sub_eq_add_neg, pull, Ext.comp_add, Ext.comp_neg, ← sub_eq_add_neg]; rfl

theorem pull_zero_map (x : Ext.{w} B N n) : pull (0 : A ⟶ B) x = 0 := by
  rw [pull, Ext.mk₀_zero, Ext.zero_comp]

theorem pull_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (x : Ext.{w} B N n) :
    pull (∑ i ∈ s, f i) x = ∑ i ∈ s, pull (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => exact pull_zero_map x
  | insert i s hi h =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pull, Ext.mk₀_add, Ext.add_comp, ← h]; rfl

theorem pull_bijective {N : 𝒞} (f : A ⟶ B) [IsIso f] (n : ℕ) :
    Function.Bijective (pull (N := N) f : Ext.{w} B N n → Ext.{w} A N n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨pull (inv f), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← pull_comp, IsIso.inv_hom_id, pull_id]
  · rw [← pull_comp, IsIso.hom_inv_id, pull_id]

/-- Composition with an isomorphism of the target is bijective. -/
theorem push_bijective {N N' : 𝒞} (i : N ⟶ N') [IsIso i] (n : ℕ) :
    Function.Bijective fun x : Ext.{w} A N n ↦ x.comp (Ext.mk₀ i) (add_zero n) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ x.comp (Ext.mk₀ (inv i)) (add_zero n), fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.comp_mk₀_id]

end Pull

section Map
variable {Φ M} {A B : 𝒜} {n : ℕ}

theorem map_pull (f : A ⟶ B) (x : Ext.{w} B M n) :
    (pull f x).mapExactFunctor Φ = pull (Φ.map f) (x.mapExactFunctor Φ) := by
  rw [pull, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl

theorem map_sub (x y : Ext.{w} B M n) :
    (x - y).mapExactFunctor Φ = x.mapExactFunctor Φ - y.mapExactFunctor Φ :=
  _root_.map_sub (Φ.mapExtAddHom B M n) x y

/-- Surjectivity for a finite sum of copies of `B`. -/
theorem SurjectiveAt.of_sum {ι : Type*} [Fintype ι] (π : ι → (A ⟶ B)) (i : ι → (B ⟶ A))
    (h : ∑ j, π j ≫ i j = 𝟙 A) (hB : SurjectiveAt Φ M n B) : SurjectiveAt Φ M n A := fun y ↦ by
  choose x hx using fun j ↦ hB (pull (Φ.map (i j)) y)
  refine ⟨∑ j, pull (π j) (x j), ?_⟩
  refine (map_sum (Φ.mapExtAddHom A M n) _ _).trans ?_
  have e : ∀ j, Φ.mapExtAddHom A M n (pull (π j) (x j)) = pull (Φ.map (π j ≫ i j)) y := fun j ↦ by
    refine (map_pull (π j) (x j)).trans ?_
    rw [hx, ← pull_comp, Φ.map_comp]
  rw [Finset.sum_congr rfl fun j _ ↦ e j, ← pull_sum, ← Φ.map_sum, h, Φ.map_id, pull_id]

/-- Injectivity for a finite sum of copies of `B`. -/
theorem InjectiveAt.of_sum {ι : Type*} [Fintype ι] (π : ι → (A ⟶ B)) (i : ι → (B ⟶ A))
    (h : ∑ j, π j ≫ i j = 𝟙 A) (hB : InjectiveAt Φ M n B) : InjectiveAt Φ M n A := fun x hx ↦ by
  have e : ∀ j, pull (π j ≫ i j) x = 0 := fun j ↦ by
    rw [pull_comp, hB (pull (i j) x) (by rw [map_pull, hx, pull_zero]), pull_zero]
  rw [← pull_id x, ← h, pull_sum, Finset.sum_eq_zero fun j _ ↦ e j]

end Map

section Sequence
variable {Φ M} {S : ShortComplex 𝒜}

theorem map_boundary (hS : S.ShortExact) {n m : ℕ} (x : Ext.{w} S.X₁ M n) (h : 1 + n = m) :
    (hS.extClass.comp x h).mapExactFunctor Φ =
      (hS.map_of_exact Φ).extClass.comp (x.mapExactFunctor Φ) h := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

/-- A class which vanishes on the middle term and after `Φ` is zero, if `Φ` is surjective on the middle term and
injective on the kernel in the previous degree. -/
theorem eq_zero_of_middle (hS : S.ShortExact) {n : ℕ}
    (h₂ : ∀ k, k + 1 = n → SurjectiveAt.{w} Φ M k S.X₂) (h₁ : ∀ k, k + 1 = n → InjectiveAt.{w} Φ M k S.X₁) (x : Ext.{w} S.X₃ M n) (hx : pull S.g x = 0)
    (h : x.mapExactFunctor Φ = 0) : x = 0 := by
  match n with
  | 0 =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective S.X₃ M).2 x
    have := hS.epi_g
    have e : Ext.mk₀ (S.g ≫ f) = 0 := (Ext.mk₀_comp_mk₀ S.g f).symm.trans hx
    have e' : S.g ≫ f = 0 := (Ext.mk₀_bijective S.X₂ M).1 (e.trans (Ext.mk₀_zero _ _).symm)
    rw [(cancel_epi S.g).mp (e'.trans comp_zero.symm), Ext.mk₀_zero]
  | k + 1 =>
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x hx (add_comm 1 k)
    rw [map_boundary hS] at h
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact Φ) (Φ.obj M) _ (add_comm 1 k) h
    obtain ⟨y, rfl⟩ := h₂ k rfl y
    have e : z = pull S.f y := sub_eq_zero.mp (h₁ k rfl _ (by
      rw [map_sub, map_pull, sub_eq_zero]; exact hy.symm))
    subst e
    exact hS.extClass_comp_assoc y

/-- A class whose restriction to the middle term comes from the source of `Φ` comes from the source, if `Φ` is
injective on the kernel in this degree and surjective on it in the previous degree. -/
theorem exists_of_middle (hS : S.ShortExact) {n : ℕ} (h₁ : InjectiveAt.{w} Φ M n S.X₁)
    (h₀ : ∀ k, k + 1 = n → SurjectiveAt.{w} Φ M k S.X₁) (y : Ext.{w} (Φ.obj S.X₃) (Φ.obj M) n)
    (x : Ext.{w} S.X₂ M n) (hx : x.mapExactFunctor Φ = pull (Φ.map S.g) y) :
    ∃ z : Ext.{w} S.X₃ M n, z.mapExactFunctor Φ = y := by
  have e : pull S.f x = 0 := h₁ _ (by
    rw [map_pull, hx, ← pull_comp, ← Φ.map_comp, S.zero, Φ.map_zero, pull_zero_map])
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS M x e
  have e' : pull (Φ.map S.g) (y - z.mapExactFunctor Φ) = 0 := by
    rw [pull_sub, ← hx, sub_eq_zero]; exact map_pull S.g z
  suffices h : ∃ t : Ext.{w} S.X₃ M n, t.mapExactFunctor Φ = y - z.mapExactFunctor Φ by
    obtain ⟨t, ht⟩ := h
    refine ⟨t + z, ?_⟩
    rw [Ext.mapExactFunctor_add, ht, sub_add_cancel]
  generalize y - z.mapExactFunctor Φ = y' at e'
  match n with
  | 0 =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y'
    have := (hS.map_of_exact Φ).epi_g
    have h : Ext.mk₀ (Φ.map S.g ≫ f) = 0 := (Ext.mk₀_comp_mk₀ _ f).symm.trans e'
    have h' : Φ.map S.g ≫ f = 0 := (Ext.mk₀_bijective _ _).1 (h.trans (Ext.mk₀_zero _ _).symm)
    have : Epi (Φ.map S.g) := (hS.map_of_exact Φ).epi_g
    refine ⟨0, ?_⟩
    rw [(cancel_epi (Φ.map S.g)).mp (h'.trans comp_zero.symm), Ext.mk₀_zero, Ext.mapExactFunctor_zero]
  | k + 1 =>
    obtain ⟨t, rfl⟩ := Ext.contravariant_sequence_exact₃ (hS.map_of_exact Φ) (Φ.obj M) y' e' (add_comm 1 k)
    obtain ⟨t, rfl⟩ := h₀ k rfl t
    exact ⟨_, map_boundary hS t (add_comm 1 k)⟩

end Sequence

/-- A tower of short exact sequences `0 ⟶ Oᵢ₊₁ ⟶ Xᵢ ⟶ Oᵢ ⟶ 0` which ends with `A`, in which every `Xᵢ` is a finite
sum of copies of `B` and `X₀` is `B`. The composite `B ⟶ X₀ ⟶ O₀ ⟶ A` is the given morphism. -/
structure Resolution {A B : 𝒜} (f : B ⟶ A) where
  /-- The complexes `Oᵢ₊₁ ⟶ Xᵢ ⟶ Oᵢ`. -/
  seq : ℕ → ShortComplex 𝒜
  exact (i : ℕ) : (seq i).ShortExact
  /-- The kernel in one sequence is the quotient in the next. -/
  next (i : ℕ) : (seq i).X₁ ≅ (seq (i + 1)).X₃
  /-- The index set of the summands. -/
  index : ℕ → Type
  fin (i : ℕ) : Fintype (index i)
  /-- The projections to the summands. -/
  proj (i : ℕ) : index i → ((seq i).X₂ ⟶ B)
  /-- The inclusions of the summands. -/
  incl (i : ℕ) : index i → (B ⟶ (seq i).X₂)
  total (i : ℕ) : letI := fin i; ∑ j, proj i j ≫ incl i j = 𝟙 (seq i).X₂
  /-- The term in degree zero. -/
  zero : (seq 0).X₂ ≅ B
  /-- The resolved object. -/
  last : (seq 0).X₃ ≅ A
  comm : (seq 0).g ≫ last.hom = zero.hom ≫ f

section Iso
variable {Φ M} {A B : 𝒜} {n : ℕ}

theorem InjectiveAt.of_iso (e : A ≅ B) (h : InjectiveAt.{w} Φ M n A) : InjectiveAt.{w} Φ M n B :=
  InjectiveAt.of_sum (ι := Unit) (fun _ ↦ e.inv) (fun _ ↦ e.hom) (by simp) h

theorem SurjectiveAt.of_iso (e : A ≅ B) (h : SurjectiveAt.{w} Φ M n A) : SurjectiveAt.{w} Φ M n B :=
  SurjectiveAt.of_sum (ι := Unit) (fun _ ↦ e.inv) (fun _ ↦ e.hom) (by simp) h

end Iso

namespace Resolution
variable {Φ M} {A B : 𝒜} {f : B ⟶ A} (R : Resolution f)

/-- A resolution of a morphism is one of every isomorphic morphism. -/
@[expose] def transport {A' B' : 𝒜} {f' : B' ⟶ A'} (u : B ≅ B') (v : A ≅ A') (h : f ≫ v.hom = u.hom ≫ f') :
    Resolution f' where
  seq := R.seq
  exact := R.exact
  next := R.next
  index := R.index
  fin := R.fin
  proj i j := R.proj i j ≫ u.hom
  incl i j := u.inv ≫ R.incl i j
  total i := by
    let := R.fin i
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (R.total i)
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  zero := R.zero ≪≫ u
  last := R.last ≪≫ v
  comm := by rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, R.comm, Category.assoc, Category.assoc, h]

/-- **Passage to the syzygies.** If `Φ` is injective in degrees at most `n` and surjective in degrees less than `n`
on extension classes of `B`, the same holds for all objects `Oᵢ`. -/
theorem syzygies (n : ℕ) (hi : ∀ k ≤ n, InjectiveAt.{w} Φ M k B) (hs : ∀ k < n, SurjectiveAt.{w} Φ M k B) :
    (∀ k ≤ n, ∀ i, InjectiveAt.{w} Φ M k (R.seq i).X₃) ∧
      ∀ k < n, ∀ i, SurjectiveAt.{w} Φ M k (R.seq i).X₃ := by
  have hi' (k : ℕ) (hk : k ≤ n) (i : ℕ) : InjectiveAt.{w} Φ M k (R.seq i).X₂ :=
    letI := R.fin i
    InjectiveAt.of_sum (R.proj i) (R.incl i) (R.total i) (hi k hk)
  have hs' (k : ℕ) (hk : k < n) (i : ℕ) : SurjectiveAt.{w} Φ M k (R.seq i).X₂ :=
    letI := R.fin i
    SurjectiveAt.of_sum (R.proj i) (R.incl i) (R.total i) (hs k hk)
  have h₁ : ∀ k ≤ n, ∀ i, InjectiveAt.{w} Φ M k (R.seq i).X₃ := by
    intro k
    induction k with
    | zero =>
      exact fun hk i x hx ↦ eq_zero_of_middle (R.exact i) (fun _ h ↦ by omega) (fun _ h ↦ by omega) x
        (hi' 0 hk i _ (by rw [map_pull, hx, pull_zero])) hx
    | succ k ih =>
      intro hk i x hx
      refine eq_zero_of_middle (R.exact i) (fun j hj ↦ hs' j (by omega) i) (fun j hj ↦ ?_) x
        (hi' _ hk i _ (by rw [map_pull, hx, pull_zero])) hx
      obtain rfl : j = k := by omega
      exact (ih (by omega) (i + 1)).of_iso (R.next i).symm
  refine ⟨h₁, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro hk i y
    obtain ⟨x, hx⟩ := hs' 0 hk i (pull (Φ.map (R.seq i).g) y)
    exact exists_of_middle (R.exact i) ((h₁ 0 (by omega) (i + 1)).of_iso (R.next i).symm)
      (fun _ h ↦ by omega) y x hx
  | succ k ih =>
    intro hk i y
    obtain ⟨x, hx⟩ := hs' _ hk i (pull (Φ.map (R.seq i).g) y)
    refine exists_of_middle (R.exact i) ((h₁ _ (by omega) (i + 1)).of_iso (R.next i).symm)
      (fun j hj ↦ ?_) y x hx
    obtain rfl : j = k := by omega
    exact (ih (by omega) (i + 1)).of_iso (R.next i).symm

include R

/-- A class of `A` which vanishes on `B` and after `Φ` is zero. -/
theorem eq_zero (n : ℕ) (hi : ∀ k < n, InjectiveAt.{w} Φ M k B) (hs : ∀ k < n, SurjectiveAt.{w} Φ M k B)
    (x : Ext.{w} A M n) (hx : pull f x = 0) (h : x.mapExactFunctor Φ = 0) : x = 0 := by
  have e : pull R.last.hom x = 0 := by
    refine eq_zero_of_middle (Φ := Φ) (R.exact 0) (fun k hk ↦ ?_) (fun k hk ↦ ?_) _ ?_ ?_
    · exact (hs k (by omega)).of_iso R.zero.symm
    · exact (((R.syzygies k (fun j hj ↦ hi j (by omega)) fun j hj ↦ hs j (by omega)).1 k le_rfl
        1)).of_iso (R.next 0).symm
    · rw [← pull_comp, R.comm, pull_comp, hx, pull_zero]
    · rw [map_pull, h, pull_zero]
  rw [← pull_id x, ← R.last.inv_hom_id, pull_comp, e, pull_zero]

/-- A class of `Φ A` whose restriction to `Φ B` comes from `B` comes from `A`. -/
theorem exists_class (n : ℕ) (hi : ∀ k ≤ n, InjectiveAt.{w} Φ M k B) (hs : ∀ k < n, SurjectiveAt.{w} Φ M k B)
    (y : Ext.{w} (Φ.obj A) (Φ.obj M) n) (x : Ext.{w} B M n) (hx : x.mapExactFunctor Φ = pull (Φ.map f) y) :
    ∃ z : Ext.{w} A M n, z.mapExactFunctor Φ = y := by
  obtain ⟨h₁, h₀⟩ := R.syzygies n hi hs
  obtain ⟨z, hz⟩ := exists_of_middle (R.exact 0) ((h₁ n le_rfl 1).of_iso (R.next 0).symm)
    (fun k hk ↦ (h₀ k (by omega) 1).of_iso (R.next 0).symm) (pull (Φ.map R.last.hom) y)
    (pull R.zero.hom x) (by
      rw [map_pull, hx, ← pull_comp, ← pull_comp, ← Φ.map_comp, ← Φ.map_comp, R.comm])
  refine ⟨pull R.last.inv z, ?_⟩
  rw [map_pull, hz, ← pull_comp, ← Φ.map_comp, R.last.inv_hom_id, Φ.map_id, pull_id]

end Resolution

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Descent from the limit of a tower.** Let
`A₀ ⟵ A₁ ⟵ ⋯` be a tower in which every `Aₘ` has a resolution by finite sums of `Aₘ'` for each `m ≤ m'`. Suppose:

* a class of `Aₘ` which is killed by `Φ` vanishes on some later `Aₘ'`;
* a class of `Φ Aₘ` restricts on some later `Φ Aₘ'` to the image of a class of `Aₘ'`.

Then `Ext^n(Aₘ, M) ⟶ Ext^n(Φ Aₘ, Φ M)` is bijective for all `m` and `n`. -/
theorem bijective_of_tower (A : ℕ → 𝒜) (t : ∀ {m m' : ℕ}, m ≤ m' → (A m' ⟶ A m))
    (R : ∀ {m m' : ℕ} (h : m ≤ m'), Resolution (t h))
    (h₀ : ∀ (n m : ℕ) (x : Ext.{w} (A m) M n), x.mapExactFunctor Φ = 0 →
      ∃ (m' : ℕ) (h : m ≤ m'), pull (t h) x = 0)
    (h₁ : ∀ (n m : ℕ) (y : Ext.{w} (Φ.obj (A m)) (Φ.obj M) n), ∃ (m' : ℕ) (h : m ≤ m')
      (x : Ext.{w} (A m') M n), x.mapExactFunctor Φ = pull (Φ.map (t h)) y) (n m : ℕ) :
    Function.Bijective (Φ.mapExtAddHom (A m) M n) := by
  have key : ∀ n m, InjectiveAt.{w} Φ M n (A m) ∧ SurjectiveAt.{w} Φ M n (A m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hi (m : ℕ) : InjectiveAt.{w} Φ M n (A m) := fun x hx ↦ by
        obtain ⟨m', h, e⟩ := h₀ n m x hx
        exact (R h).eq_zero n (fun k hk ↦ (ih k hk m').1) (fun k hk ↦ (ih k hk m').2) x e hx
      refine fun m ↦ ⟨hi m, fun y ↦ ?_⟩
      obtain ⟨m', h, x, hx⟩ := h₁ n m y
      exact (R h).exists_class n (fun k hk ↦ (Nat.lt_or_eq_of_le hk).elim (fun hk ↦ (ih k hk m').1)
        fun hk ↦ hk ▸ hi m') (fun k hk ↦ (ih k hk m').2) y x hx
  exact ⟨(injective_iff_map_eq_zero _).mpr (key n m).1, (key n m).2⟩

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
