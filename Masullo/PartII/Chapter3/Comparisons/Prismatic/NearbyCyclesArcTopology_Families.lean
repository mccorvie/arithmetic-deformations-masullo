module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Topology
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Finite families of punctured arc covers

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

`IsArcAt p` concerns a single ring map. The punctured arc topology on formal models allows finite
families. A finite family `R → S i` lifts rank-one tests jointly exactly when the single map
`R → ∏ i, S i` does (`jointArc_iff_pi`). This includes the empty family. Its product is the zero
ring, and it covers exactly when `R` has no rank-one test at all (`jointArc_empty_iff`).

The topology `familyTopology p` allows a sieve that contains such a finite family. It is finer than
`topology p`, in which a covering sieve must contain a single covering map. The two differ:
`∏ i, S i` covers under `topology p` only through the product map itself. On the zero ring the
empty sieve covers for the first and not for the second (`bot_mem_family_zero`,
`bot_notMem_topology`).
-/

public section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory Limits Opposite Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

section Rings

variable (p : ℕ) {R : Type u} [CommRing R] {ι : Type*} {S : ι → Type u} [∀ i, CommRing (S i)]

/-- A family of ring maps jointly lifts every rank-one test at `p`, each test along one member
of the family and after an injective local extension. -/
@[expose] def JointArc (f : ∀ i, R →+* S i) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
    (p : V) ≠ 0 → ¬ IsUnit (p : V) → ∀ φ : R →+* V,
    ∃ (i : ι) (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : Ring.KrullDimLE 1 W) (j : V →+* W) (ψ : S i →+* W),
      Function.Injective j ∧ IsLocalHom j ∧ ψ.comp (f i) = j.comp φ

variable {p} {f : ∀ i, R →+* S i}

/-- The parameter `p` is still a nonzero nonunit after an injective local extension. -/
theorem parameter_extend {V W : Type u} [CommRing V] [CommRing W] (j : V →+* W)
    (hj : Function.Injective j) (hl : IsLocalHom j) (hn : (p : V) ≠ 0) (hu : ¬ IsUnit (p : V)) :
    (p : W) ≠ 0 ∧ ¬ IsUnit (p : W) := by
  rw [← map_natCast j, ← map_zero j]
  exact ⟨hj.ne hn, fun h ↦ hu (isUnit_of_map_unit j _ h)⟩

theorem jointArc_single {T : Type u} [CommRing T] (g : R →+* T) :
    JointArc p (fun _ : Unit ↦ g) ↔ IsArcAt p g := by
  constructor
  · intro h V _ _ _ _ hn hu φ
    obtain ⟨_, W⟩ := h V hn hu φ
    exact W
  · intro h V _ _ _ _ hn hu φ
    exact ⟨(), h V hn hu φ⟩

/-- A map from a finite product to a domain factors through one of the factors. -/
theorem exists_factor [Finite ι] {W : Type u} [CommRing W] [IsDomain W]
    (ψ : (∀ i, S i) →+* W) : ∃ (i : ι) (χ : S i →+* W), ∀ x, ψ x = χ (x i) := by
  classical
  have := Fintype.ofFinite ι
  have hs : ∑ i, ψ (Pi.single i 1) = 1 := by
    rw [← map_sum, ← map_one ψ]
    exact congrArg ψ (Finset.univ_sum_single (1 : ∀ i, S i))
  obtain ⟨i, hi⟩ : ∃ i, ψ (Pi.single i 1) ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hs.symm.trans (Finset.sum_eq_zero fun i _ ↦ h i))
  have he : ψ (Pi.single i 1) = 1 := by
    have h : ψ (Pi.single i 1) * ψ (Pi.single i 1) = ψ (Pi.single i 1) * 1 := by
      rw [← map_mul, ← Pi.single_mul, one_mul, mul_one]
    exact mul_left_cancel₀ hi h
  let χ : S i →+* W :=
    { toFun := fun s ↦ ψ (Pi.single i s)
      map_one' := he
      map_mul' := fun a b ↦ by rw [← map_mul, ← Pi.single_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b ↦ by rw [← map_add, ← Pi.single_add] }
  refine ⟨i, χ, fun x ↦ ?_⟩
  have h : (Pi.single i (x i) : ∀ i, S i) = Pi.single i 1 * x := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hk, zero_mul]
  change ψ x = ψ (Pi.single i (x i))
  rw [h, map_mul, he, one_mul]

/-- A finite family lifts all tests jointly if and only if the map to the product lifts them. -/
theorem jointArc_iff_pi {ι : Type} {S : ι → Type u} [∀ i, CommRing (S i)] {f : ∀ i, R →+* S i}
    [Finite ι] : JointArc p f ↔ IsArcAt p (RingHom.pi f) := by
  constructor
  · intro h V _ _ _ _ hn hu φ
    obtain ⟨i, W, c, d, v, r, j, ψ, hj, hl, he⟩ := h V hn hu φ
    refine ⟨W, c, d, v, r, j, ψ.comp (Pi.evalRingHom S i), hj, hl, ?_⟩
    rw [← he]
    rfl
  · intro h V _ _ _ _ hn hu φ
    obtain ⟨W, c, d, v, r, j, ψ, hj, hl, he⟩ := h V hn hu φ
    obtain ⟨i, χ, hχ⟩ := exists_factor ψ
    refine ⟨i, W, c, d, v, r, j, χ, hj, hl, ?_⟩
    rw [← he]
    exact RingHom.ext fun x ↦ (hχ (RingHom.pi f x)).symm

/-- The empty family covers exactly the rings without rank-one tests at `p`. -/
theorem jointArc_empty_iff [IsEmpty ι] : JointArc p f ↔
    ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
      (p : V) ≠ 0 → ¬ IsUnit (p : V) → IsEmpty (R →+* V) := by
  constructor
  · intro h V _ _ _ _ hn hu
    exact ⟨fun φ ↦ isEmptyElim (h V hn hu φ).choose⟩
  · intro h V _ _ _ _ hn hu φ
    exact ((h V hn hu).false φ).elim

/-- If `p` is invertible, there are no tests and the empty family covers. -/
theorem jointArc_empty_of_isUnit [IsEmpty ι] (hu : IsUnit (p : R)) : JointArc p f := by
  refine jointArc_empty_iff.mpr fun V _ _ _ _ _ hn ↦ ⟨fun φ ↦ hn ?_⟩
  rw [← map_natCast φ]
  exact hu.map φ

/-- If `p` is nilpotent, there are no tests and the empty family covers. -/
theorem jointArc_empty_of_isNilpotent [IsEmpty ι] (hu : IsNilpotent (p : R)) :
    JointArc p f := by
  refine jointArc_empty_iff.mpr fun V _ _ _ _ hn _ ↦ ⟨fun φ ↦ hn ?_⟩
  rw [← map_natCast φ]
  exact (hu.map φ).eq_zero

/-- Composites of a cover with covers of its members. -/
theorem JointArc.bind (hf : JointArc p f) {κ : ι → Type*} {T : ∀ i, κ i → Type u}
    [∀ i k, CommRing (T i k)] {g : ∀ i k, S i →+* T i k} (hg : ∀ i, JointArc p (g i)) :
    JointArc p (fun x : Σ i, κ i ↦ (g x.1 x.2).comp (f x.1)) := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨i, W, _, _, _, _, j, ψ, hj, hl, he⟩ := hf V hn hu φ
  obtain ⟨hn', hu'⟩ := parameter_extend j hj hl hn hu
  obtain ⟨k, U, c, d, v, r, a, χ, ha, hal, hc⟩ := hg i W hn' hu' ψ
  refine ⟨⟨i, k⟩, U, c, d, v, r, a.comp j, χ, ha.comp hj, RingHom.isLocalHom_comp _ _, ?_⟩
  change χ.comp ((g i k).comp (f i)) = _
  rw [← RingHom.comp_assoc, hc, RingHom.comp_assoc, he, RingHom.comp_assoc]

/-- A family through which a cover factors is a cover. -/
theorem JointArc.of_factor (hf : JointArc p f) {κ : Type*} {T : κ → Type u}
    [∀ k, CommRing (T k)] {g : ∀ k, R →+* T k}
    (h : ∀ i, ∃ (k : κ) (a : T k →+* S i), a.comp (g k) = f i) : JointArc p g := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨i, W, c, d, v, r, j, ψ, hj, hl, he⟩ := hf V hn hu φ
  obtain ⟨k, a, ha⟩ := h i
  exact ⟨k, W, c, d, v, r, j, ψ.comp a, hj, hl, by rw [RingHom.comp_assoc, ha, he]⟩

end Rings

section Topology

variable (p : ℕ)

/-- Joint covers are stable under pushout. -/
theorem jointArc_pushout {R R' : CommRingCat.{u}} (b : R ⟶ R') {ι : Type*}
    {S : ι → CommRingCat.{u}} (f : ∀ i, R ⟶ S i) (hf : JointArc p fun i ↦ (f i).hom) :
    JointArc p fun i ↦ (pushout.inl b (f i)).hom := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨i, W, c, d, v, r, j, ψ, hj, hl, he⟩ := hf V hn hu (φ.comp b.hom)
  let l : pushout b (f i) ⟶ CommRingCat.of W :=
    pushout.desc (CommRingCat.ofHom (j.comp φ)) (CommRingCat.ofHom ψ)
      (CommRingCat.hom_ext he.symm)
  exact ⟨i, W, c, d, v, r, j, l.hom, hj, hl,
    congrArg CommRingCat.Hom.hom (pushout.inl_desc _ _ _ : pushout.inl b (f i) ≫ l = _)⟩

/-- The punctured arc topology on affines, allowing finite families. -/
@[expose] def familyTopology : GrothendieckTopology (CommRingCat.{u}ᵒᵖ) where
  sieves X := {S | ∃ (ι : Type) (_ : Finite ι) (Y : ι → CommRingCat.{u})
    (f : ∀ i, X.unop ⟶ Y i), (∀ i, S (f i).op) ∧ JointArc p fun i ↦ (f i).hom}
  top_mem' X := ⟨Unit, inferInstance, fun _ ↦ X.unop, fun _ ↦ 𝟙 _, fun _ ↦ trivial,
    (jointArc_single _).mpr (IsArcAt.equiv p (RingEquiv.refl X.unop))⟩
  pullback_stable' {X X' S} b := by
    rintro ⟨ι, hι, Y, f, hS, hf⟩
    refine ⟨ι, hι, _, fun i ↦ pushout.inl b.unop (f i), fun i ↦ ?_, jointArc_pushout p b.unop f hf⟩
    change S ((pushout.inl b.unop (f i)).op ≫ b)
    rw [show (pushout.inl b.unop (f i)).op ≫ b = (pushout.inr b.unop (f i)).op ≫ (f i).op from
      congrArg Quiver.Hom.op (pushout.condition (f := b.unop) (g := f i))]
    exact S.downward_closed (hS i) _
  transitive' {X S} hS R hR := by
    obtain ⟨ι, hι, Y, f, hf, ha⟩ := hS
    choose κ hκ Z g hg hb using fun i ↦ hR (hf i)
    exact ⟨Σ i, κ i, inferInstance, fun x ↦ Z x.1 x.2, fun x ↦ f x.1 ≫ g x.1 x.2,
      fun x ↦ hg x.1 x.2, ha.bind hb⟩

theorem mem_familyTopology_iff (X : CommRingCat.{u}ᵒᵖ) (S : Sieve X) :
    S ∈ familyTopology p X ↔ ∃ (ι : Type) (_ : Finite ι) (Y : ι → CommRingCat.{u})
      (f : ∀ i, X.unop ⟶ Y i), (∀ i, S (f i).op) ∧ JointArc p fun i ↦ (f i).hom := by rfl

/-- Single covering maps are finite families. -/
theorem topology_le_family : topology.{u} p ≤ familyTopology p := by
  rintro X S ⟨Y, f, hf, ha⟩
  exact ⟨Unit, inferInstance, fun _ ↦ Y.unop, fun _ ↦ f.unop, fun _ ↦ hf,
    (jointArc_single _).mpr ha⟩

/-- If a finite family lies in a sieve and covers, the map to its product covers on its own. -/
theorem exists_pi_of_mem_family {X : CommRingCat.{u}ᵒᵖ} {S : Sieve X}
    (hS : S ∈ familyTopology p X) :
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → CommRingCat.{u}) (f : ∀ i, X.unop ⟶ Y i),
      (∀ i, S (f i).op) ∧ IsArcAt p (RingHom.pi fun i ↦ (f i).hom) := by
  obtain ⟨ι, hι, Y, f, hf, ha⟩ := hS
  exact ⟨ι, hι, Y, f, hf, jointArc_iff_pi.mp ha⟩

/-- The empty sieve covers an affine without rank-one tests. -/
theorem bot_mem_familyTopology_iff (X : CommRingCat.{u}ᵒᵖ) :
    (⊥ : Sieve X) ∈ familyTopology p X ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
        (p : V) ≠ 0 → ¬ IsUnit (p : V) → IsEmpty (X.unop →+* V) := by
  constructor
  · rintro ⟨ι, hι, Y, f, hf, ha⟩
    have : IsEmpty ι := ⟨fun i ↦ hf i⟩
    exact jointArc_empty_iff.mp ha
  · intro h
    exact ⟨PEmpty, inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      jointArc_empty_iff.mpr h⟩

/-- On the zero ring the empty sieve covers for finite families. -/
theorem bot_mem_family_zero :
    (⊥ : Sieve (op (CommRingCat.of PUnit.{u + 1}))) ∈ familyTopology p _ := by
  refine (bot_mem_familyTopology_iff p _).mpr fun V _ _ _ _ _ _ ↦ ⟨fun φ ↦ ?_⟩
  exact one_ne_zero ((map_one φ).symm.trans ((congrArg φ (Subsingleton.elim _ _)).trans (map_zero φ)))

/-- The empty sieve never covers in the topology of single maps. -/
theorem bot_notMem_topology (X : CommRingCat.{u}ᵒᵖ) : (⊥ : Sieve X) ∉ topology p X := by
  rintro ⟨Y, f, hf, -⟩
  exact hf

end Topology

end Masullo.Foundations.PrismaticSite.ArcTopology
