module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Topology

/-!
# Rings of functions under completion, tilt and Witt vectors

Paper: BMS Definition 5.4, p. 46, and Proposition 9.14, pp. 77–80. Let `B` be a ring with evaluation
maps `ev t : B → A` for the points `t` of a space `T`, such that `B` becomes the ring of locally
constant functions from `T` to `A`. Then the `p`-adic completion of `B` is the ring of functions to
the completion of `A` which are locally constant modulo every power of `p`. The tilt and the Witt
vectors of the tilt are the rings of functions which are continuous for the weak topology. No
assumption is made on `p` in `A` or `B`. In particular both rings can be zero.

* `IsTable`: a ring of functions with a given condition on the functions.
* `IsTable.modPow`, `IsTable.complete`: the completion.
* `IsTable.modP`, `IsTable.tilt`, `IsTable.witt`, `IsTable.truncated`: the tilt and Witt vectors.
* `IsTable.weak`: the Witt vectors as continuous functions for `tiltWeakTopology`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory Ideal KummerTorus LocalizedTower Topology

variable {T : Type} [TopologicalSpace T] {A B : Type} [CommRing A] [CommRing B]

/-- The evaluation maps `ev t` identify the ring `B` with the functions from `T` to `A` which satisfy
the condition `P`. -/
structure IsTable (ev : T → B →+* A) (P : (T → A) → Prop) : Prop where
  /-- An element is determined by its values. -/
  separates : ∀ x y, (∀ t, ev t x = ev t y) → x = y
  /-- The values satisfy the condition. -/
  admissible : ∀ x, P fun t => ev t x
  /-- Every function which satisfies the condition is given by an element. -/
  fill : ∀ φ, P φ → ∃ x, ∀ t, ev t x = φ t

theorem IsTable.congr {ev : T → B →+* A} {P Q : (T → A) → Prop} (h : IsTable ev P)
    (e : ∀ φ, P φ ↔ Q φ) : IsTable ev Q :=
  ⟨h.separates, fun x => (e _).mp (h.admissible x), fun φ hφ => h.fill φ ((e φ).mpr hφ)⟩

section Completion

variable (p : ℕ) {ev : T → B →+* A}

private theorem dvd_ev (h : IsTable ev IsLocallyConstant) (n : ℕ) (x : B) :
    (p : B) ^ n ∣ x ↔ ∀ t, (p : A) ^ n ∣ ev t x := by
  constructor
  · intro hx t
    simpa only [map_pow, map_natCast] using map_dvd (ev t) hx
  · intro hx
    classical
    let F (v : A) : A := if hv : (p : A) ^ n ∣ v then hv.choose else 0
    obtain ⟨y, hy⟩ := h.fill (fun t => F (ev t x)) ((h.admissible x).comp F)
    refine ⟨y, h.separates _ _ fun t => ?_⟩
    rw [map_mul, map_pow, map_natCast, hy t]
    have e : F (ev t x) = (hx t).choose := dite_eq_left (hx t)
    exact (hx t).choose_spec.trans (congrArg (_ * ·) e.symm)

/-- Evaluation on the completions. -/
@[expose] def completeEval (ev : T → B →+* A) (t : T) : PComp(p, B) →+* PComp(p, A) :=
  (extend p (ev t).toIntAlgHom).toRingHom

theorem completeEval_of (ev : T → B →+* A) (t : T) (x : B) :
    completeEval p ev t (algebraMap B _ x) = algebraMap A _ (ev t x) :=
  extend_of p (ev t).toIntAlgHom x

private theorem complete_pow (ev : T → B →+* A) (t : T) (n : ℕ) (z : PComp(p, B)) :
    completeEval p ev t ((p : PComp(p, B)) ^ n * z) = (p : PComp(p, A)) ^ n * completeEval p ev t z := by
  rw [map_mul, map_pow, map_natCast]

/-- Divisibility by powers of `p` in the completion is detected by the values. -/
theorem IsTable.dvd_iff (h : IsTable ev IsLocallyConstant) (n : ℕ) (x : PComp(p, B)) :
    (p : PComp(p, B)) ^ n ∣ x ↔ ∀ t, (p : PComp(p, A)) ^ n ∣ completeEval p ev t x := by
  constructor
  · intro hx t
    simpa only [map_pow, map_natCast] using map_dvd (completeEval p ev t) hx
  · intro hx
    obtain ⟨y, z, hz⟩ := approx p n x
    obtain rfl : x = algebraMap B _ y + (p : PComp(p, B)) ^ n * z := by rw [← hz]; ring
    refine dvd_add ((KummerTorus.dvd_iff p n y).mpr ((dvd_ev p h n y).mpr fun t => ?_))
      (dvd_mul_right _ _)
    have ht := hx t
    rw [map_add, complete_pow, completeEval_of] at ht
    exact (KummerTorus.dvd_iff p n _).mp ((dvd_add_left (dvd_mul_right _ _)).mp ht)

private theorem locallyConstant_mod {n : ℕ} (h : IsTable ev IsLocallyConstant) (x : PComp(p, B)) :
    IsLocallyConstant fun t =>
      Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ n}) (completeEval p ev t x) := by
  obtain ⟨y, z, hz⟩ := approx p n x
  obtain rfl : x = algebraMap B _ y + (p : PComp(p, B)) ^ n * z := by rw [← hz]; ring
  have key := (h.admissible y).comp fun a =>
    Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ n}) (algebraMap A PComp(p, A) a)
  convert key using 2 with t
  rw [map_add, complete_pow, completeEval_of]
  refine Ideal.Quotient.eq.mpr (mem_span_singleton.mpr ?_)
  rw [add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- A function which is locally constant modulo `pⁿ` is approximated by an element of `B`. -/
private theorem approximate (h : IsTable ev IsLocallyConstant) (n : ℕ) (φ : T → PComp(p, A))
    (hφ : IsLocallyConstant fun t => Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ n}) (φ t)) :
    ∃ y : B, ∀ t, (p : PComp(p, A)) ^ n ∣ φ t - completeEval p ev t (algebraMap B _ y) := by
  choose r hr using fun v : PComp(p, A) ⧸ span {(p : PComp(p, A)) ^ n} =>
    approx p n (Function.surjInv Ideal.Quotient.mk_surjective v)
  obtain ⟨y, hy⟩ := h.fill _ (hφ.comp r)
  refine ⟨y, fun t => ?_⟩
  rw [completeEval_of, hy t, Function.comp_apply]
  have h₁ := hr (Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ n}) (φ t))
  have h₂ := mem_span_singleton.mp (Ideal.Quotient.eq.mp (Function.surjInv_eq
    Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ n}) (φ t))).symm)
  simpa only [sub_add_sub_cancel] using dvd_add h₂ h₁

/-- Paper: BMS Definition 5.4, p. 46. The completion of a ring of locally constant functions consists
of the functions to the completion which are locally constant modulo every power of `p`. -/
theorem IsTable.complete (h : IsTable ev IsLocallyConstant) :
    IsTable (completeEval p ev) fun φ => ∀ n, IsLocallyConstant fun t =>
      Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ n}) (φ t) where
  separates x y e := by
    have := KummerTorus.complete p B
    refine eq_of_dvd p fun n => (h.dvd_iff p n _).mpr fun t => ?_
    rw [map_sub, e t, sub_self]
    exact dvd_zero _
  admissible x n := locallyConstant_mod p h x
  fill φ hφ := by
    have := KummerTorus.complete p B
    have := KummerTorus.complete p A
    choose y hy using fun n => approximate p h n φ (hφ n)
    obtain ⟨x, hx⟩ := exists_limit (p := p) (fun n => algebraMap B PComp(p, B) (y n)) fun n =>
      (h.dvd_iff p n _).mpr fun t => by
        have := dvd_sub (hy n t) ((pow_dvd_pow _ n.le_succ).trans (hy (n+1) t))
        rwa [sub_sub_sub_cancel_left, ← map_sub] at this
    refine ⟨x, fun t => eq_of_dvd p fun n => ?_⟩
    convert (dvd_add ((h.dvd_iff p n _).mp (hx n) t) ((dvd_neg.mpr (hy n t)))) using 1
    rw [map_sub]; ring

/-- Paper: BMS Definition 5.4, p. 46. The reduction modulo `p` of the completion is again a ring of
locally constant functions. -/
theorem IsTable.modP (h : IsTable ev IsLocallyConstant) :
    IsTable (fun t => ModP.map p (completeEval p ev t)) IsLocallyConstant where
  separates x y e := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq.mpr (mem_span_singleton.mpr ?_)
    have := (h.dvd_iff p 1 (x - y)).mpr fun t => by
      rw [pow_one, map_sub]
      exact mem_span_singleton.mp (Ideal.Quotient.eq.mp
        ((ModP.map_mk _ _ x).symm.trans ((e t).trans (ModP.map_mk _ _ y))))
    rwa [pow_one] at this
  admissible x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := locallyConstant_mod (n := 1) p h x
    rw [pow_one] at this
    simpa only [ModP.map_mk] using this
  fill φ hφ := by
    let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := span {(p : PComp(p, A))}))
    have hs (t) : Ideal.Quotient.mk (span {(p : PComp(p, A))}) (s (φ t)) = φ t :=
      Function.surjInv_eq Ideal.Quotient.mk_surjective _
    obtain ⟨y, hy⟩ := approximate p h 1 (fun t => s (φ t)) (hφ.comp fun v =>
      Ideal.Quotient.mk (span {(p : PComp(p, A)) ^ 1}) (s v))
    refine ⟨Ideal.Quotient.mk _ (algebraMap B _ y), fun t => Eq.trans ?_ (hs t)⟩
    refine (ModP.map_mk _ _ _).trans (Ideal.Quotient.eq.mpr (mem_span_singleton.mpr ?_)).symm
    have := hy t
    rwa [pow_one] at this

end Completion

section Period

variable (p : ℕ) [hp : Fact p.Prime] {ev : T → B →+* A}

/-- Paper: BMS Definition 5.4(v), p. 46. The tilt of a ring of functions: every component is locally
constant. -/
theorem IsTable.tilt (h : IsTable (fun t => ModP.map p (ev t)) IsLocallyConstant) :
    IsTable (fun t => tiltMap p (ev t)) fun φ => ∀ j, IsLocallyConstant fun t =>
      tiltCoeff j (φ t) where
  separates x y e := tilt_ext fun j => h.separates _ _ fun t => by
    rw [← tiltCoeff_map, ← tiltCoeff_map, e t]
  admissible x j := by simpa only [tiltCoeff_map] using h.admissible (tiltCoeff j x)
  fill φ hφ := by
    choose x hx using fun j => h.fill _ (hφ j)
    refine ⟨tiltMk x fun j => h.separates _ _ fun t => ?_, fun t => tilt_ext fun j => ?_⟩
    · rw [map_pow, hx, hx, tiltCoeff_pow]
    · rw [tiltCoeff_map, tiltCoeff_mk, hx]

variable {P : (T → A) → Prop}

/-- Witt vectors of a ring of functions: every coordinate satisfies the condition. -/
theorem IsTable.witt (h : IsTable ev P) :
    IsTable (fun t => WittVector.map (p := p) (ev t)) fun φ => ∀ i, P fun t => (φ t).coeff i where
  separates x y e := WittVector.ext fun i => h.separates _ _ fun t => by
    rw [← WittVector.map_coeff, ← WittVector.map_coeff, e t]
  admissible x i := by simpa only [WittVector.map_coeff] using h.admissible (x.coeff i)
  fill φ hφ := by
    choose x hx using fun i => h.fill _ (hφ i)
    exact ⟨WittVector.mk p x, fun t => WittVector.ext fun i => by
      rw [WittVector.map_coeff, WittVector.coeff_mk, hx]⟩

/-- Witt vectors of finite length of a ring of functions. -/
theorem IsTable.truncated (h : IsTable ev P) (n : ℕ) :
    IsTable (fun t => TruncatedWittVector.map (p := p) n (ev t)) fun φ => ∀ i, P fun t =>
      (φ t).coeff i where
  separates x y e := TruncatedWittVector.ext fun i => h.separates _ _ fun t => by
    rw [← TruncatedWittVector.map_coeff, ← TruncatedWittVector.map_coeff, e t]
  admissible x i := by simpa only [TruncatedWittVector.map_coeff] using h.admissible (x.coeff i)
  fill φ hφ := by
    choose x hx using fun i => h.fill _ (hφ i)
    exact ⟨TruncatedWittVector.mk p x, fun t => TruncatedWittVector.ext fun i => by
      rw [TruncatedWittVector.map_coeff, TruncatedWittVector.coeff_mk, hx]⟩

/-- A function to the Witt vectors of the tilt is continuous for the weak topology if and only if
every component of every coordinate is locally constant. -/
theorem weak_continuous_iff (φ : T → WittVector p (SpecialTilt p A)) :
    @Continuous _ _ _ (tiltWeakTopology p A) φ ↔
      ∀ i j, IsLocallyConstant fun t => tiltCoeff j ((φ t).coeff i) := by
  let : TopologicalSpace (ModP A p) := ⊥
  have : DiscreteTopology (ModP A p) := ⟨rfl⟩
  refine continuous_induced_rng.trans (continuous_pi_iff.trans (forall_congr' fun i =>
    continuous_pi_iff.trans (forall_congr' fun j => ?_)))
  exact (IsLocallyConstant.iff_continuous _).symm

/-- Paper: BMS Definition 5.4(vi), p. 46, and Lemma 7.3(ii). The Witt vectors of the tilt of the
completion of a ring of locally constant functions are the continuous functions for the weak
topology. -/
theorem IsTable.weak (h : IsTable ev IsLocallyConstant) :
    IsTable (fun t => WittVector.map (p := p) (tiltMap p (completeEval p ev t)))
      (@Continuous _ _ _ (tiltWeakTopology p PComp(p, A))) :=
  ((h.modP p).tilt p |>.witt p).congr fun φ => (weak_continuous_iff p φ).symm

end Period

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
