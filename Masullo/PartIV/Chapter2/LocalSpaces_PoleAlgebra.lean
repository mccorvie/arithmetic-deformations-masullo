module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces

/-! Rank-one lattice and linearized Frobenius calculations for a simple pole. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

section ClearedFrobenius

variable {A B S N : Type} [CommRing A] [CommRing B] [CommRing S]
  [AddCommGroup N] [Module B N]

/-- Clearing a pole in the ramified coordinate determines the same cleared
Frobenius in the single ordinary cyclic factor. -/
theorem lineClearedFrobenius {f : ℕ} (hf : f = 1) (i : Fin f)
    [Module A (Fin f → N)] (b : A →+* B)
    (hs : ∀ a (x : Fin f → N), (a • x) i = b a • x i)
    (e : N ≃ₗ[B] B) (l : B →+* S) (hl : Function.Injective l)
    {ξ d : A} {τ : A →+* Localization.Away ξ}
    (F : PullbackModule τ (Fin f → N) ≃ₗ[Localization.Away ξ]
      PullbackModule (algebraMap A (Localization.Away ξ)) (Fin f → N)) (x y : N) (k : ℕ)
    (hy : l (b d) • PullbackModule.tmul l 1 y = l (b ξ) ^ k • PullbackModule.tmul l 1 x)
    (hF : algebraMap A (Localization.Away ξ) ξ ^ k • F (PullbackModule.tmul τ 1 (Pi.single i x)) =
      PullbackModule.tmul (algebraMap A (Localization.Away ξ)) 1 (Pi.single i y)) :
    algebraMap A (Localization.Away ξ) d • F (PullbackModule.tmul τ 1 (Pi.single i x)) =
      PullbackModule.tmul (algebraMap A (Localization.Away ξ)) 1 (Pi.single i x) := by
  have he := congrArg ((PullbackModule.mapEquiv l e).trans (PullbackModule.selfEquiv l)) hy
  simp only [map_smul, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    PullbackModule.selfEquiv_tmul, one_mul, smul_eq_mul, ← map_pow, ← map_mul] at he
  have h : d • (Pi.single i y : Fin f → N) = ξ ^ k • Pi.single i x := by
    funext j
    have hj : j = i := by subst f; exact Subsingleton.elim _ _
    rw [hj, hs, hs, Pi.single_eq_same, Pi.single_eq_same]
    apply e.injective
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact hl he
  let ι := algebraMap A (Localization.Away ξ)
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξ) ξ).pow k).smul_left_cancel.mp
  rw [smul_comm (ι ξ ^ k) (ι d), hF]
  have h' := congrArg (PullbackModule.tmul ι 1) h
  simpa only [PullbackModule.tmul_smul, one_mul, map_pow, PullbackModule.smul_tmul, mul_one] using h'

end ClearedFrobenius

section FrobeniusGenerators

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
  {σ : A ≃+* A} {ξ d : A}
local notation "ι" => algebraMap A (Localization.Away ξ)
local notation "φι" => RingHom.comp ι σ.toRingHom

/-- A basis of the free line is fixed by the linearized Frobenius after
clearing the given pole. -/
@[expose] def HasClearedLineBasis
    (F : PullbackModule φι N ≃ₗ[Localization.Away ξ] PullbackModule ι N) (d : A) : Prop :=
  ∃ (e : N ≃ₗ[A] A) (x : N), e x = 1 ∧
    ι d • F (PullbackModule.tmul φι 1 x) = PullbackModule.tmul ι 1 x

/-- On a free line the cleared Frobenius sends the integral generators
to the integral generators by Frobenius in the chosen coordinate. -/
theorem clearedFrobenius_coordinate
    (F : PullbackModule φι N ≃ₗ[Localization.Away ξ] PullbackModule ι N)
    (e : N ≃ₗ[A] A) {x : N} (hx : e x = 1)
    (hF : ι d • F (PullbackModule.tmul φι 1 x) = PullbackModule.tmul ι 1 x) :
    ∀ y : N, ι d • F (PullbackModule.tmul φι 1 y) = PullbackModule.tmul ι 1 (e.symm (σ (e y))) := by
  intro y
  have hy : y = e y • x := by apply e.injective; rw [map_smul, hx, smul_eq_mul, mul_one]
  have hg : e.symm (σ (e y)) = σ (e y) • x := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul, hx, smul_eq_mul, mul_one]
  conv => lhs; rw [hy]
  rw [hg, PullbackModule.tmul_smul, one_mul, ← mul_one (φι (e y)), ← PullbackModule.smul_tmul,
    map_smul, smul_comm (ι d), hF, PullbackModule.smul_tmul, PullbackModule.tmul_smul,
    mul_one, one_mul]
  rfl

/-- The cleared generators exhaust the original integral line. -/
theorem clearedFrobenius_generators
    (F : PullbackModule φι N ≃ₗ[Localization.Away ξ] PullbackModule ι N)
    (e : N ≃ₗ[A] A) {x : N} (hx : e x = 1)
    (hF : ι d • F (PullbackModule.tmul φι 1 x) = PullbackModule.tmul ι 1 x) :
    ∃ g : N ≃ N, ∀ y : N,
      ι d • F (PullbackModule.tmul φι 1 y) = PullbackModule.tmul ι 1 (g y) :=
  ⟨(e.toEquiv.trans σ.toEquiv).trans e.symm.toEquiv, clearedFrobenius_coordinate F e hx hF⟩

/-- A unit times the scalar-extended coordinate is a frame of the line. -/
theorem scaledLineCoordinate {R : Type} [CommRing R] {n : ℕ} (hn : n = 1)
    (e : N ≃ₗ[A] A) (j : Localization.Away ξ →+* R) (u : Rˣ) :
    ∃ E : PullbackModule j (PullbackModule ι N) ≃ₗ[R] (Fin n → R),
      ∀ y i, E (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 y)) i =
        u.val * j (ι (e y)) := by
  subst n
  let l := (PullbackModule.mapEquiv ι e).trans (PullbackModule.selfEquiv ι)
  let k := ((PullbackModule.mapEquiv j l).trans (PullbackModule.selfEquiv j)).trans
    (LinearEquiv.piUnique R fun _ : Fin 1 => R).symm
  refine ⟨k.trans (LinearEquiv.smulOfUnit u), fun y i => ?_⟩
  simp only [k, l, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    PullbackModule.selfEquiv_tmul, one_mul, LinearEquiv.smulOfUnit,
    DistribMulAction.toLinearEquiv_apply, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Any frame of a free line sends an integral basis vector to a unit. -/
theorem lineFrameCoordinate_isUnit {R : Type} [CommRing R] {n : ℕ} (hn : n = 1)
    (e : N ≃ₗ[A] A) {x : N} (hx : e x = 1) (j : Localization.Away ξ →+* R)
    (T : PullbackModule j (PullbackModule ι N) ≃ₗ[R] (Fin n → R)) (i : Fin n) :
    IsUnit (T (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 x)) i) := by
  subst n
  obtain ⟨E, hE⟩ := scaledLineCoordinate rfl e j 1
  let w := PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 x)
  have hw : E w = fun _ => 1 := by
    funext k
    rw [hE, hx, map_one, map_one, Units.val_one, one_mul]
  obtain ⟨y, hy⟩ := T.surjective (fun _ => 1)
  have hy' : y = E y i • w := by
    apply E.injective
    funext k
    rw [map_smul, hw, Pi.smul_apply, smul_eq_mul, mul_one, Subsingleton.elim k i]
  have he : E y i * T w i = 1 := by
    conv at hy => lhs; rw [hy']
    exact congrFun (by simpa only [map_smul] using hy) i
  exact ⟨⟨T w i, E y i, (mul_comm _ _).trans he, he⟩, rfl⟩

/-- A scalar comparison satisfying the cleared difference equation gives
the prescribed Frobenius relation on all integral generators. -/
theorem poleCoordinate_frobenius {R : Type} [CommRing R] {n : ℕ}
    (F : PullbackModule φι N ≃ₗ[Localization.Away ξ] PullbackModule ι N)
    (e : N ≃ₗ[A] A) {x : N} (hx : e x = 1)
    (hF : ι d • F (PullbackModule.tmul φι 1 x) = PullbackModule.tmul ι 1 x)
    (hd : IsUnit (ι d)) (j : Localization.Away ξ →+* R) (s : R ≃+* R)
    (hs : ∀ a, s (j (ι a)) = j (ι (σ a)))
    (u : Rˣ) (c : R) (hu : j (ι d) * c * s u.val = u.val)
    (E : PullbackModule j (PullbackModule ι N) ≃ₗ[R] (Fin n → R))
    (hE : ∀ y i, E (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 y)) i =
      u.val * j (ι (e y))) (y : N) (i : Fin n) :
    E (PullbackModule.tmul j 1 (F (PullbackModule.tmul φι 1 y))) i =
      c * s (E (PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 y)) i) := by
  have hc := clearedFrobenius_coordinate F e hx hF y
  have ht := congrArg (PullbackModule.tmul j 1) hc
  have ht' : j (ι d) • PullbackModule.tmul j 1 (F (PullbackModule.tmul φι 1 y)) =
      PullbackModule.tmul j 1 (PullbackModule.tmul ι 1 (e.symm (σ (e y)))) := by
    simpa only [PullbackModule.tmul_smul, PullbackModule.smul_tmul, one_mul, mul_one] using ht
  have h := congrArg (fun z => E z i) ht'
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hE, e.apply_symm_apply] at h
  apply (hd.map j).mul_left_cancel
  rw [h, hE, map_mul, hs, ← mul_assoc, ← mul_assoc, hu]

end FrobeniusGenerators

section Lattice

variable {B V N : Type} [CommRing B] [AddCommGroup V] [Module B V]

/-- The image of a span of generators under scalar multiplication is the
span of the cleared generators, when they exhaust the prescribed family. -/
theorem span_cleared_generators (d : B) (f g : N → V) (e : N ≃ N)
    (h : ∀ x, d • f x = g (e x)) :
    (Submodule.span B (Set.range f)).map (d • LinearMap.id : V →ₗ[B] V) =
      Submodule.span B (Set.range g) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨e y, (h y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨f z, ⟨z, rfl⟩, h z⟩

end Lattice

section TateLine

open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n : ℕ} [Fact p.Prime] {P : DeRhamPeriods p}

private theorem standardLine_mem_iff (x : PullbackModule P.zp (Fin 1 → ℤ_[p])) :
    x ∈ Submodule.span P.B (Set.range (PullbackModule.toBase P.zp (Fin 1 → ℤ_[p]))) ↔
      (PullbackModule.piEquiv P.zp 1 x) 0 ∈ Set.range (algebraMap P.B P.K) := by
  let e := (PullbackModule.piEquiv P.zp 1).trans (LinearEquiv.funUnique (Fin 1) P.K P.K)
  let q := algebraMap P.B P.K
  have hspan : Submodule.span P.B (Set.range (PullbackModule.toBase P.zp (Fin 1 → ℤ_[p]))) ≤
      (LinearMap.range (Algebra.linearMap P.B P.K)).comap (e.restrictScalars P.B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact ⟨P.inc (algebraMap ℤ_[p] P.A (m 0)), by
      rw [PullbackModule.toBase_apply]
      change q _ = (PullbackModule.piEquiv P.zp 1 (PullbackModule.tmul P.zp 1 m)) 0
      simp only [PullbackModule.piEquiv_tmul, one_mul]
      rfl⟩
  refine ⟨fun hx => hspan hx, ?_⟩
  rintro ⟨b, hb⟩
  have he : x = b • PullbackModule.toBase P.zp (Fin 1 → ℤ_[p]) (fun _ => 1) := by
    apply e.injective
    rw [← algebraMap_smul P.K b, map_smul, PullbackModule.toBase_apply]
    change (PullbackModule.piEquiv P.zp 1 x) 0 = q b *
      (PullbackModule.piEquiv P.zp 1 (PullbackModule.tmul P.zp 1 (fun _ => 1))) 0
    rw [PullbackModule.piEquiv_tmul, map_one, mul_one, mul_one, hb]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

private theorem range_mul_unit_iff {R K : Type} [CommRing R] [CommRing K]
    (q : R →+* K) (u : Rˣ) (x : K) :
    q u.val * x ∈ Set.range q ↔ x ∈ Set.range q := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨u⁻¹.val * y, ?_⟩
    rw [map_mul, hy, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨y, rfl⟩
    exact ⟨u.val * y, map_mul _ _ _⟩

private theorem scalar_one_apply {R : Type} [CommRing R] (u : Rˣ) (v : Fin 1 → R) (i : Fin 1) :
    (GeneralLinearGroup.toLin (GeneralLinearGroup.scalar _ u)).toLinearEquiv v i = u.val * v i := by
  change Matrix.mulVec (Matrix.scalar (Fin 1) u.val) v i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.scalar_apply, Subsingleton.elim i 0,
    Matrix.diagonal_apply_eq]

/-- A scalar matrix acts by the same scalar in every coordinate. -/
theorem scalarGL_apply {R : Type} [CommRing R] (u : Rˣ) (v : Fin n → R) (i : Fin n) :
    (GeneralLinearGroup.toLin (GeneralLinearGroup.scalar _ u)).toLinearEquiv v i = u.val * v i := by
  change (Matrix.diagonal (fun _ : Fin n => u.val)).mulVec v i = _
  exact Matrix.mulVec_diagonal _ _ _

/-- Paper: Complete IV.2.8.1, p. 435. When the pole enlarges the Tate lattice
by exactly one parameter, the inverse image of the target lattice under a
degree-one scalar modification is that enlarged lattice.
Deviation: Uses the accepted stand-in `FarguesPair` (`Masullo.PartIV.Shtukas.FarguesPair`, Ruling C) axiomatizing the Fargues–Fontaine curve pair `(B_dR^+, B_dR)` and period ring data rather than constructing the Fargues–Fontaine curve natively. -/
theorem poleLine_lattice_iff (C : PeriodPoint P) (hn : n = 1)
    (B : FarguesPair P (Fin n → ℤ_[p])) (d : P.B) (u v : C.test.Rˣ)
    (hd : C.plus d = u.val * C.test.inc C.test.ξ)
    (hB : B.Ξ.map (d • LinearMap.id) =
      Submodule.span P.B (Set.range (PullbackModule.toBase P.zp (Fin n → ℤ_[p]))))
    (β : GL (Fin n) C.test.K) (hβ : β = GeneralLinearGroup.scalar _
      (Units.map (algebraMap C.test.R C.test.K).toMonoidHom v * C.test.uniformizer))
    (x : PullbackModule P.zp (Fin n → ℤ_[p])) :
    x ∈ B.Ξ ↔ ∀ i, (GeneralLinearGroup.toLin β).toLinearEquiv
      (fun j => C.field (PullbackModule.piEquiv P.zp n x j)) i ∈
        Set.range (algebraMap C.test.R C.test.K) := by
  subst n
  let q := algebraMap P.B P.K
  let r := algebraMap C.test.R C.test.K
  have hq : C.field (q d) = r u.val * C.test.uniformizer.val := by
    have h := RingHom.congr_fun C.square d
    change C.field (q d) = r (C.plus d) at h
    rw [h, hd, map_mul, LegTest.uniformizer, IsUnit.unit_spec]
  have hnz : q d ≠ 0 := by
    have : Nontrivial C.test.K := C.field.injective.nontrivial
    intro h
    rw [h, map_zero] at hq
    exact ((u.isUnit.map r).mul C.test.uniformizer.isUnit).ne_zero hq.symm
  have hmem : x ∈ B.Ξ ↔ d • x ∈
      Submodule.span P.B (Set.range (PullbackModule.toBase P.zp (Fin 1 → ℤ_[p]))) := by
    rw [← hB, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, he⟩
      have h : d • y = d • x := he
      rw [← algebraMap_smul P.K d, ← algebraMap_smul P.K d] at h
      exact (smul_right_injective _ hnz h) ▸ hy
  have hcoord : (PullbackModule.piEquiv P.zp 1 (d • x)) 0 =
      q d * (PullbackModule.piEquiv P.zp 1 x) 0 := by
    rw [← algebraMap_smul P.K d, map_smul, Pi.smul_apply, smul_eq_mul]
  have hrange (a : P.K) : a ∈ Set.range q ↔ C.field a ∈ Set.range r := by
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨C.plus b, (RingHom.congr_fun C.square b).symm⟩
    · rintro ⟨b, hb⟩
      exact ⟨C.plus.symm b, C.field.injective ((RingHom.congr_fun C.square _).trans
        ((congrArg r (C.plus.apply_symm_apply b)).trans hb))⟩
  rw [hmem, standardLine_mem_iff, hcoord, hrange, map_mul, hq, mul_assoc,
    range_mul_unit_iff]
  constructor
  · intro h i
    rw [hβ, scalar_one_apply, Subsingleton.elim i 0]
    change (r v.val * C.test.uniformizer.val) * C.field (PullbackModule.piEquiv P.zp 1 x 0) ∈ _
    rw [mul_assoc, range_mul_unit_iff]
    exact h
  · intro h
    have he := h 0
    rw [hβ, scalar_one_apply] at he
    change (r v.val * C.test.uniformizer.val) * C.field (PullbackModule.piEquiv P.zp 1 x 0) ∈ _ at he
    rw [mul_assoc, range_mul_unit_iff] at he
    exact he

end TateLine

end Masullo.PartIV.Shtukas
