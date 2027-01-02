module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_SmallComplex

/-!
# Dimension shifting for a map of complexes

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Let `φ` be a map of complexes of modules in
nonnegative degrees, natural in an object of an abelian category on which both complexes depend
exactly. If every object embeds into one for which `φ` is a quasi-isomorphism, then `φ` is always a
quasi-isomorphism. The argument is by induction on the degree, for the injectivity and the
surjectivity on cohomology at the same time.
-/

public section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory

universe v w
variable {R : Type v} [CommRing R]

/-- The boundaries of a complex in nonnegative degrees. -/
@[expose] def IsBoundary (K : CochainComplex (ModuleCat.{w} R) ℕ) : (n : ℕ) → K.X n → Prop
  | 0, x => x = 0
  | n + 1, x => ∃ z : K.X n, (K.d n (n + 1)).hom z = x

/-- Injectivity on the cohomology in degree `n`, on representatives. -/
@[expose] def InjectiveAt {K L : CochainComplex (ModuleCat.{w} R) ℕ} (φ : K ⟶ L) (n : ℕ) : Prop :=
  ∀ x : K.X n, (K.d n (n + 1)).hom x = 0 → IsBoundary L n ((φ.f n).hom x) → IsBoundary K n x

/-- Surjectivity on the cohomology in degree `n`, on representatives. -/
@[expose] def SurjectiveAt {K L : CochainComplex (ModuleCat.{w} R) ℕ} (φ : K ⟶ L) (n : ℕ) : Prop :=
  ∀ y : L.X n, (L.d n (n + 1)).hom y = 0 →
    ∃ x : K.X n, (K.d n (n + 1)).hom x = 0 ∧ IsBoundary L n (y - (φ.f n).hom x)

/-- A short exact sequence of complexes, on elements. -/
structure ExactPair {K' K K'' : CochainComplex (ModuleCat.{w} R) ℕ} (i : K' ⟶ K) (q : K ⟶ K'') :
    Prop where
  /-- The first map is injective. -/
  inj : ∀ n, Function.Injective (i.f n).hom
  /-- The second map is surjective. -/
  surj : ∀ n, Function.Surjective (q.f n).hom
  /-- The composite is zero. -/
  zero : ∀ n x, (q.f n).hom ((i.f n).hom x) = 0
  /-- The kernel of the second map is the image of the first. -/
  exact : ∀ n x, (q.f n).hom x = 0 → ∃ y, (i.f n).hom y = x

section Boundary
variable {K L : CochainComplex (ModuleCat.{w} R) ℕ}

private theorem comm_apply (φ : K ⟶ L) (n m : ℕ) (x : K.X n) :
    (L.d n m).hom ((φ.f n).hom x) = (φ.f m).hom ((K.d n m).hom x) :=
  ConcreteCategory.congr_hom (φ.comm n m) x

private theorem d_d (n m k : ℕ) (x : K.X n) : (K.d m k).hom ((K.d n m).hom x) = 0 :=
  ConcreteCategory.congr_hom (K.d_comp_d n m k) x

theorem IsBoundary.sub {n : ℕ} {x y : K.X n} (hx : IsBoundary K n x) (hy : IsBoundary K n y) :
    IsBoundary K n (x - y) := by
  cases n with
  | zero => exact (congrArg₂ (· - ·) hx hy).trans (sub_zero 0)
  | succ n =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a - b, map_sub _ _ _⟩

theorem IsBoundary.zero_mem (n : ℕ) : IsBoundary K n 0 := by
  cases n with
  | zero => exact rfl
  | succ n => exact ⟨0, map_zero _⟩

theorem IsBoundary.map (φ : K ⟶ L) {n : ℕ} {x : K.X n} (hx : IsBoundary K n x) :
    IsBoundary L n ((φ.f n).hom x) := by
  cases n with
  | zero => exact (congrArg (φ.f 0).hom hx).trans (map_zero _)
  | succ n =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨(φ.f n).hom a, comm_apply φ _ _ _⟩

theorem IsBoundary.closed {n : ℕ} {x : K.X n} (hx : IsBoundary K n x) :
    (K.d n (n + 1)).hom x = 0 := by
  cases n with
  | zero => exact (congrArg _ hx).trans (map_zero _)
  | succ n =>
    obtain ⟨a, rfl⟩ := hx
    exact d_d _ _ _ _

/-- Boundaries lift along a surjective map of complexes. -/
theorem IsBoundary.lift {φ : K ⟶ L} (hφ : ∀ n, Function.Surjective (φ.f n).hom) {n : ℕ}
    {y : L.X n} (hy : IsBoundary L n y) : ∃ b, IsBoundary K n b ∧ (φ.f n).hom b = y := by
  cases n with
  | zero => exact ⟨0, rfl, (map_zero _).trans hy.symm⟩
  | succ n =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨a', rfl⟩ := hφ n a
    exact ⟨(K.d n (n + 1)).hom a', ⟨a', rfl⟩, (comm_apply φ _ _ _).symm⟩

private theorem boundary_iff (n : ℕ) (x : K.X n) :
    IsBoundary K n x ↔ ∃ z, (K.d ((ComplexShape.up ℕ).prev n) n).hom z = x := by
  cases n with
  | zero =>
    have h : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
    rw [h]
    exact ⟨fun hx => ⟨0, hx.symm⟩, fun ⟨z, hz⟩ => hz.symm⟩
  | succ n =>
    have h : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
    rw [h]
    exact Iff.rfl

/-- A map which is bijective on cohomology, on representatives, is a quasi-isomorphism. -/
theorem quasiIso_of_at (φ : K ⟶ L) (hi : ∀ n, InjectiveAt φ n) (hs : ∀ n, SurjectiveAt φ n) :
    QuasiIso φ := by
  have hn (j : ℕ) : (ComplexShape.up ℕ).next j = j + 1 := (ComplexShape.up ℕ).next_eq' rfl
  refine Masullo.ADIV.SmallModel.quasiIso_of_lifts φ ?_ ?_
  · intro j x hx y hy
    rw [hn] at hx
    exact (boundary_iff j x).mp (hi j x hx ((boundary_iff j _).mpr ⟨y, hy⟩))
  · intro j y hy
    rw [hn] at hy ⊢
    obtain ⟨x, hx, hz⟩ := hs j y hy
    obtain ⟨z, hz⟩ := (boundary_iff j _).mp hz
    exact ⟨x, z, hx, by rw [hz, add_sub_cancel]⟩

end Boundary

section Step
variable {K' K K'' L' L L'' : CochainComplex (ModuleCat.{w} R) ℕ} {i : K' ⟶ K} {q : K ⟶ K''}
  {j : L' ⟶ L} {r : L ⟶ L''} {φ' : K' ⟶ L'} {φ : K ⟶ L} {φ'' : K'' ⟶ L''}

private theorem sq_apply {P Q' S T : CochainComplex (ModuleCat.{w} R) ℕ} {a : P ⟶ Q'} {b : Q' ⟶ T}
    {c : P ⟶ S} {d : S ⟶ T} (h : a ≫ b = c ≫ d) (n : ℕ) (x : P.X n) :
    (b.f n).hom ((a.f n).hom x) = (d.f n).hom ((c.f n).hom x) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x

theorem injectiveAt_zero (hK : ExactPair i q) (h₁ : i ≫ φ = φ' ≫ j) (h : InjectiveAt φ 0) :
    InjectiveAt φ' 0 := by
  intro x hx hy
  refine hK.inj 0 ?_
  refine (h ((i.f 0).hom x) ?_ ?_).trans (map_zero _).symm
  · rw [comm_apply, hx, map_zero]
  · rw [sq_apply h₁]
    exact IsBoundary.map j hy

theorem injectiveAt_succ (hK : ExactPair i q) (hL : ExactPair j r) (h₁ : i ≫ φ = φ' ≫ j)
    (h₂ : q ≫ φ'' = φ ≫ r) (n : ℕ) (hi : InjectiveAt φ (n + 1)) (hs : SurjectiveAt φ n)
    (hi' : InjectiveAt φ'' n) : InjectiveAt φ' (n + 1) := by
  rintro x hx ⟨y, hy⟩
  have hφ : (L.d n (n + 1)).hom ((j.f n).hom y) = (φ.f (n + 1)).hom ((i.f (n + 1)).hom x) := by
    rw [comm_apply, hy, sq_apply h₁]
  obtain ⟨z, hz⟩ := hi ((i.f (n + 1)).hom x) (by rw [comm_apply, hx, map_zero]) ⟨_, hφ⟩
  obtain ⟨a, ha, hb⟩ := hs ((φ.f n).hom z - (j.f n).hom y) (by
    rw [map_sub, hφ, comm_apply, hz, sub_self])
  have hc : IsBoundary K'' n ((q.f n).hom (z - a)) := by
    refine hi' _ ?_ ?_
    · rw [comm_apply, map_sub, hz, ha, sub_zero, hK.zero]
    · have h := IsBoundary.map r hb
      have e : (r.f n).hom ((φ.f n).hom z - (j.f n).hom y - (φ.f n).hom a) =
          (φ''.f n).hom ((q.f n).hom (z - a)) := by
        rw [sq_apply h₂, map_sub, map_sub, hL.zero, sub_zero, map_sub, map_sub]
      exact e ▸ h
  obtain ⟨b, hb₁, hb₂⟩ := hc.lift hK.surj
  obtain ⟨z', hz'⟩ := hK.exact n (z - a - b) (by rw [map_sub, hb₂, sub_self])
  refine ⟨z', hK.inj (n + 1) ?_⟩
  rw [← comm_apply, hz', map_sub, map_sub, hz, ha, hb₁.closed, sub_zero, sub_zero]

theorem surjectiveAt_step (hK : ExactPair i q) (hL : ExactPair j r) (h₁ : i ≫ φ = φ' ≫ j)
    (h₂ : q ≫ φ'' = φ ≫ r) (n : ℕ) (hs : SurjectiveAt φ n) (hi' : InjectiveAt φ'' n)
    (hs' : ∀ m, m + 1 = n → SurjectiveAt φ'' m) : SurjectiveAt φ' n := by
  intro y hy
  obtain ⟨x, hx, hb⟩ := hs ((j.f n).hom y) (by rw [comm_apply, hy, map_zero])
  have hc : IsBoundary K'' n ((q.f n).hom x) := by
    refine hi' _ (by rw [comm_apply, hx, map_zero]) ?_
    have h := (IsBoundary.zero_mem n).sub (IsBoundary.map r hb)
    have e : 0 - (r.f n).hom ((j.f n).hom y - (φ.f n).hom x) =
        (φ''.f n).hom ((q.f n).hom x) := by
      rw [sq_apply h₂, map_sub, hL.zero, zero_sub, zero_sub, neg_neg]
    exact e ▸ h
  obtain ⟨b, hb₁, hb₂⟩ := hc.lift hK.surj
  obtain ⟨x', hx'⟩ := hK.exact n (x - b) (by rw [map_sub, hb₂, sub_self])
  have hxc : (K'.d n (n + 1)).hom x' = 0 := hK.inj (n + 1) (by
    rw [← comm_apply, hx', map_sub, hx, hb₁.closed, sub_zero, map_zero])
  have hd : IsBoundary L n ((j.f n).hom (y - (φ'.f n).hom x')) := by
    have h := hb.sub ((IsBoundary.zero_mem n).sub (IsBoundary.map φ hb₁))
    have e : (j.f n).hom y - (φ.f n).hom x - (0 - (φ.f n).hom b) =
        (j.f n).hom (y - (φ'.f n).hom x') := by
      rw [map_sub, ← sq_apply h₁, hx', map_sub]
      abel
    exact e ▸ h
  cases n with
  | zero => exact ⟨x', hxc, hL.inj 0 (hd.trans (map_zero _).symm)⟩
  | succ m =>
    obtain ⟨z, hz⟩ := hd
    obtain ⟨a, ha, hab⟩ := hs' m rfl ((r.f m).hom z) (by rw [comm_apply, hz, hL.zero])
    obtain ⟨a, rfl⟩ := hK.surj m a
    obtain ⟨c, hc₁, hc₂⟩ := hab.lift hL.surj
    obtain ⟨z', hz'⟩ := hL.exact m (z - (φ.f m).hom a - c) (by
      rw [map_sub, map_sub, hc₂, ← sq_apply h₂, sub_self])
    obtain ⟨e, he⟩ := hK.exact (m + 1) ((K.d m (m + 1)).hom a) (by rw [← comm_apply, ha])
    refine ⟨x' + e, ?_, z', hL.inj (m + 1) ?_⟩
    · rw [map_add, hxc, zero_add]
      exact hK.inj (m + 2) (by rw [← comm_apply, he, d_d, map_zero])
    · rw [← comm_apply, hz', map_sub, map_sub, hz, hc₁.closed, sub_zero, comm_apply, ← he,
        map_sub, map_sub, map_add, map_add, sq_apply h₁, sub_sub]

end Step

/-- Dimension shifting: if every member of a family of maps of complexes is the first term of a
short exact sequence of maps in which the middle one is bijective on cohomology and the last one is
again in the family, then all its members are quasi-isomorphisms. -/
theorem quasiIso_of_shift {ι : Type*} {K L : ι → CochainComplex (ModuleCat.{w} R) ℕ}
    (φ : ∀ a, K a ⟶ L a)
    (h : ∀ a, ∃ (b c : ι) (i : K a ⟶ K b) (q : K b ⟶ K c) (j : L a ⟶ L b) (r : L b ⟶ L c),
      ExactPair i q ∧ ExactPair j r ∧ i ≫ φ b = φ a ≫ j ∧ q ≫ φ c = φ b ≫ r ∧
        (∀ n, InjectiveAt (φ b) n) ∧ ∀ n, SurjectiveAt (φ b) n) (a : ι) : QuasiIso (φ a) := by
  have H (n : ℕ) : (∀ a, InjectiveAt (φ a) n) ∧ ∀ a, SurjectiveAt (φ a) n := by
    induction n with
    | zero =>
      have h₀ (a : ι) : InjectiveAt (φ a) 0 := by
        obtain ⟨b, c, i, q, j, r, hK, -, h₁, -, hi, -⟩ := h a
        exact injectiveAt_zero hK h₁ (hi 0)
      refine ⟨h₀, fun a => ?_⟩
      obtain ⟨b, c, i, q, j, r, hK, hL, h₁, h₂, -, hs⟩ := h a
      exact surjectiveAt_step hK hL h₁ h₂ 0 (hs 0) (h₀ c)
        fun m hm => absurd hm (Nat.succ_ne_zero m)
    | succ n ih =>
      have h₀ (a : ι) : InjectiveAt (φ a) (n + 1) := by
        obtain ⟨b, c, i, q, j, r, hK, hL, h₁, h₂, hi, hs⟩ := h a
        exact injectiveAt_succ hK hL h₁ h₂ n (hi _) (hs _) (ih.1 c)
      refine ⟨h₀, fun a => ?_⟩
      obtain ⟨b, c, i, q, j, r, hK, hL, h₁, h₂, -, hs⟩ := h a
      refine surjectiveAt_step hK hL h₁ h₂ (n + 1) (hs _) (h₀ c) fun m hm => ?_
      obtain rfl : m = n := Nat.succ_injective hm
      exact ih.2 c
  exact quasiIso_of_at (φ a) (fun n => (H n).1 a) fun n => (H n).2 a

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
