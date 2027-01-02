module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Detection
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Data.ZMod.Basic

/-!
# The Artin–Schreier map of a sheaf of rings and its kernel

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `F` be a sheaf of commutative
rings on a site in which the prime `p` is zero, and let `G` be the underlying sheaf of abelian groups.

* `artinSchreier`: the map `φ : G ⟶ G`, `φ(x) = x ^ p - x`.
* `residues`: the map `j : L ⟶ G` from the constant sheaf `L = ℤ/p`, `j(n) = n`.
* `residues_exact`, `residues_mono`: suppose that every idempotent section of `F` is locally `0` or
  `1`, and that an object over which `1 = 0` in `F` is covered by the empty sieve. Then `j` is a
  monomorphism and its image is the kernel of `φ`.

Scope: surjectivity of `φ` as a map of sheaves is not claimed and not used.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf
open Masullo.Foundations.PrismaticSite.AOmega (additiveSheaf)
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Ring
variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

/-- The additive map `x ↦ x ^ p - x` of a ring in which `p` is zero. -/
@[expose] def powSub (h : (p : R) = 0) : R →+ R where
  toFun x := x ^ p - x
  map_zero' := by rw [zero_pow hp.out.ne_zero, sub_zero]
  map_add' x y := by
    rw [add_pow_prime_eq hp.out, h, zero_mul, zero_mul, zero_mul, add_zero]
    ring

/-- The additive map from the integers modulo `p` to a ring in which `p` is zero. -/
@[expose] def residueHom (h : (p : R) = 0) : ZMod p →+ R :=
  ZMod.lift p ⟨Int.castAddHom R, (Int.cast_natCast p).trans h⟩

theorem residueHom_intCast (h : (p : R) = 0) (n : ℤ) : residueHom p h (n : ZMod p) = (n : R) :=
  ZMod.lift_coe p _ n

theorem powSub_residueHom (h : (p : R) = 0) (n : ZMod p) : powSub p h (residueHom p h n) = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ p - n) p).mp (by
    rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self])
  have e := congrArg (Int.cast : ℤ → R) hk
  rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast, h, zero_mul] at e
  rw [residueHom_intCast]
  exact e

/-- A nonzero residue which vanishes in the ring forces the ring to be zero. -/
theorem one_eq_zero_of_residueHom (h : (p : R) = 0) {n : ZMod p} (hn : n ≠ 0)
    (e : residueHom p h n = 0) : (1 : R) = 0 := by
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective n
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective n⁻¹
  have hone : (((m * k - 1 : ℤ)) : ZMod p) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, hm, hk, mul_inv_cancel₀ hn, Int.cast_one, sub_self]
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hone
  have e₁ := congrArg (Int.cast : ℤ → R) hl
  rw [← hm, residueHom_intCast] at e
  rw [Int.cast_sub, Int.cast_mul, e, zero_mul, Int.cast_mul, Int.cast_natCast, h, zero_mul,
    Int.cast_one, zero_sub, neg_eq_zero] at e₁
  exact e₁

/-- The idempotent attached to a residue and a solution of `x ^ p = x`. -/
theorem power_idempotent {x : R} (hx : x ^ p = x) : x ^ (p - 1) * x ^ (p - 1) = x ^ (p - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  subst hk
  have e : k + 2 - 1 = k + 1 := rfl
  rw [e]
  calc x ^ (k + 1) * x ^ (k + 1) = x ^ (k + 2) * x ^ k := by ring
    _ = x ^ (k + 1) := by rw [hx]; ring

theorem eq_zero_of_power {x : R} (hx : x ^ p = x) (h : x ^ (p - 1) = 0) : x = 0 := by
  have e : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  rw [← hx, ← e, pow_succ, h, zero_mul]

theorem shift_pow (h : (p : R) = 0) {x : R} (hx : x ^ p = x) (n : ZMod p) :
    (x - residueHom p h n) ^ p = x - residueHom p h n := by
  have e : powSub p h (x - residueHom p h n) = 0 := by
    rw [map_sub, powSub_residueHom, sub_zero]
    exact sub_eq_zero.mpr hx
  exact sub_eq_zero.mp e

/-- If all the differences `x - n` have `(p - 1)`-st power `1`, where `x ^ p = x`, the ring is zero:
the power for `n` residues is a product which contains `x ^ p - x`. -/
theorem eq_residue (h : (p : R) = 0) {x : R} (hx : x ^ p = x)
    (H : ∀ n : ZMod p, (x - residueHom p h n) ^ (p - 1) = 0 ∨
      (x - residueHom p h n) ^ (p - 1) = 1) :
    ∃ n : ZMod p, x = residueHom p h n := by
  by_cases hz : ∃ n : ZMod p, (x - residueHom p h n) ^ (p - 1) = 0
  · obtain ⟨n, hn⟩ := hz
    exact ⟨n, sub_eq_zero.mp (eq_zero_of_power p (shift_pow p h hx n) hn)⟩
  have hu (n : ZMod p) : IsUnit (x - residueHom p h n) := by
    have hn := (H n).resolve_left fun e ↦ hz ⟨n, e⟩
    exact IsUnit.of_pow_eq_one hn (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have hs : Subsingleton R := by
    by_contra hns
    have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hns
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
    let f : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
    have hf (n : ZMod p) : f n = residueHom p h n := by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
      rw [residueHom_intCast, map_intCast]
    have hp' : ∏ n : ZMod p, (Polynomial.X - Polynomial.C n) =
        (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) := by
      have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      have hd := Polynomial.natDegree_X_pow_sub_X (R := ZMod p) hp.out.one_lt
      rw [ZMod.card] at hr
      have hm : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Monic :=
        Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by exact_mod_cast hp.out.one_lt))
      have hq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
        rw [hr, hd, Finset.card_val, Finset.card_univ, ZMod.card])
      rw [hr] at hq
      exact hq
    have e := congrArg (Polynomial.eval₂ f x) hp'
    rw [Polynomial.eval₂_finsetProd] at e
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      hf, hx, sub_self] at e
    have hun : IsUnit (∏ n : ZMod p, (x - residueHom p h n)) :=
      (IsUnit.prod_univ_iff).mpr hu
    rw [e] at hun
    exact not_isUnit_zero hun
  exact ⟨0, hs.elim _ _⟩

/-- The solutions of two Artin–Schreier equations add up to a solution of the sum, here in the form
in which the second solution and the right-hand sides are images under a ring homomorphism. -/
theorem powSub_root (h : (p : R) = 0) {A : Type*} [CommRing A] (r : A →+* R) {y : R} {a x z : A}
    (hy : y ^ p - y = r a) (hz : z = a + (x ^ p - x)) : (y + r x) ^ p - (y + r x) = r z := by
  refine ((powSub p h).map_add y (r x)).trans ?_
  change (y ^ p - y) + (r x ^ p - r x) = _
  rw [hy, hz, map_add, map_sub, map_pow]

end Ring

section Mono
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

theorem shortExact_cokernel {P Q : Sheaf J Ab₁} (f : P ⟶ Q) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_cokernel f

/-- A monomorphism of sheaves of abelian groups is injective on sections. -/
theorem mono_sections {P Q : Sheaf J Ab₁} (f : P ⟶ Q) [Mono f] (U : C) :
    Function.Injective (f.hom.app (op U)) :=
  sections_injective (shortExact_cokernel f) U

end Mono

section Sheaf
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} (F : Sheaf J CommRingCat.{1})
  (p : ℕ) [hp : Fact p.Prime]

/-- The coefficient group `ℤ/p`. -/
local notation "Zp" => (AddCommGrpCat.of (ULift (ZMod p)) : (AddCommGrpCat : Type 2))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The Artin–Schreier map
`x ↦ x ^ p - x` on the additive sheaf of a sheaf of rings in which `p` is zero. -/
@[expose] def artinSchreier (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) :
    additiveSheaf F ⟶ additiveSheaf F where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom (powSub (R := F.obj.obj U) p (h U))
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        change F.obj.obj U at x
        change (F.obj.map f).hom x ^ p - (F.obj.map f).hom x = (F.obj.map f).hom (x ^ p - x)
        rw [map_sub, map_pow] }

/-- The Artin–Schreier map on sections. -/
theorem artinSchreier_apply (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (U : Cᵒᵖ) (x : F.obj.obj U) :
    (show F.obj.obj U from (artinSchreier F p h).hom.app U x) = x ^ p - x := rfl

/-- The residues modulo `p` as sections, before sheafification. -/
@[expose] def residuesPresheaf (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) :
    (Functor.const Cᵒᵖ).obj Zp ⟶ (additiveSheaf F).obj where
  app U := AddCommGrpCat.ofHom ((residueHom (R := F.obj.obj U) p (h U)).comp AddEquiv.ulift.toAddMonoidHom)
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    rintro ⟨n⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
    change residueHom (R := F.obj.obj V) p (h V) (n : ZMod p) =
      (F.obj.map f).hom (residueHom (R := F.obj.obj U) p (h U) (n : ZMod p))
    rw [residueHom_intCast, residueHom_intCast, map_intCast]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map from the constant sheaf
`ℤ/p` to the additive sheaf of a sheaf of rings in which `p` is zero. -/
def residues (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) :
    (constantSheaf J Ab₁).obj Zp ⟶ additiveSheaf F :=
  ((sheafificationAdjunction J Ab₁).homEquiv ((Functor.const Cᵒᵖ).obj Zp) (additiveSheaf F)).symm
    (residuesPresheaf F p h)

theorem residues_presheaf (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) :
    toSheafify J ((Functor.const Cᵒᵖ).obj Zp) ≫ (residues F p h).hom = residuesPresheaf F p h :=
  (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The map from the constant sheaf takes the constant section `n` to `n`. -/
theorem residues_section (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (U : C) (n : ZMod p) :
    (residues F p h).hom.app (op U) (constantSheafSection J _ Zp U (ULift.up n)) =
      residueHom p (h (op U)) n :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (residues_presheaf F p h) (op U)) (ULift.up n)

/-- Sections of the constant sheaf are locally constant. -/
theorem constant_local {U : C} (s : ((constantSheaf J Ab₁).obj Zp).obj.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ n : ZMod p, constantSheafSection J _ Zp V (ULift.up n) =
        res ((constantSheaf J Ab₁).obj Zp) f s := by
  have : Presheaf.IsLocallySurjective J (toSheafify J ((Functor.const Cᵒᵖ).obj Zp)) :=
    Presheaf.isLocallySurjective_toSheafify' _ _
  refine ⟨_, Presheaf.imageSieve_mem J (toSheafify J ((Functor.const Cᵒᵖ).obj Zp)) s, ?_⟩
  rintro V f ⟨⟨n⟩, hn⟩
  exact ⟨n, hn⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The composite
`ℤ/p ⟶ G ⟶ G` is zero. -/
theorem residues_artinSchreier (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) :
    residues F p h ≫ artinSchreier F p h = 0 := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ (additiveSheaf F).property
  refine NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun n ↦ ?_)
  exact (congrArg ((artinSchreier F p h).hom.app U) (residues_section F p h U.unop n.down)).trans
    (powSub_residueHom p (h U) n.down)

/-- Every idempotent section is locally `0` or `1`. -/
@[expose] def LocallyTrivialIdempotents : Prop :=
  ∀ (U : C) (e : F.obj.obj (op U)), e * e = e → ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
    (F.obj.map f.op).hom e = 0 ∨ (F.obj.map f.op).hom e = 1

/-- An object over which the sections form the zero ring is covered by the empty sieve. -/
@[expose] def LocallyNontrivial : Prop :=
  ∀ U : C, (1 : F.obj.obj (op U)) = 0 → (⊥ : Sieve U) ∈ J U

variable {F}

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map from the constant sheaf
`ℤ/p` is injective on sections if objects with zero sections are covered by the empty sieve. -/
theorem residues_injective (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (hz : LocallyNontrivial F)
    (U : C) : Function.Injective ((residues F p h).hom.app (op U)) := by
  let L := (constantSheaf J Ab₁).obj Zp
  refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_
  obtain ⟨R, hR, hl⟩ := constant_local (J := J) p s
  refine res_separated L hR fun V f hf ↦ ?_
  obtain ⟨n, hn⟩ := hl f hf
  rw [map_zero, ← hn]
  have e : residueHom p (h (op V)) n = 0 := by
    rw [← residues_section F p h V n, hn]
    exact (res_app (residues F p h) f s).symm.trans ((congrArg _ hs).trans (map_zero _))
  by_cases hn0 : n = 0
  · rw [hn0]
    exact map_zero (constantSheafSection J _ Zp V).hom
  · exact res_separated L (hz V (one_eq_zero_of_residueHom p (h (op V)) hn0 e))
      fun _ _ hg ↦ hg.elim

theorem residues_mono (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (hz : LocallyNontrivial F) :
    Mono (residues F p h) := by
  have : Sheaf.IsLocallyInjective (residues F p h) :=
    (Sheaf.isLocallyInjective_iff_injective _).mpr fun U ↦ residues_injective p h hz U.unop
  exact Sheaf.mono_of_isLocallyInjective _

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **A solution of `x ^ p = x` is
locally a residue modulo `p`**, if idempotents are locally trivial. -/
theorem fixed_local (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (hi : LocallyTrivialIdempotents F)
    {U : C} (x : F.obj.obj (op U)) (hx : x ^ p = x) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ n : ZMod p, (F.obj.map f.op).hom x = residueHom p (h (op V)) n := by
  choose R hR hl using fun n : ZMod p ↦
    hi U _ (power_idempotent p (shift_pow p (h (op U)) hx n))
  have hmem (s : Finset (ZMod p)) : s.inf R ∈ J U := by
    classical
    induction s using Finset.induction_on with
    | empty => exact J.top_mem U
    | insert a s _ ih =>
      rw [Finset.inf_insert]
      exact J.intersection_covering (hR a) ih
  refine ⟨_, hmem Finset.univ, fun V f hf ↦ ?_⟩
  refine eq_residue p (h (op V)) (by rw [← map_pow, hx]) fun n ↦ ?_
  have hn := hl n f ((Finset.inf_le (Finset.mem_univ n) : _ ≤ R n) f hf)
  have e : (F.obj.map f.op).hom ((x - residueHom p (h (op U)) n) ^ (p - 1)) =
      ((F.obj.map f.op).hom x - residueHom p (h (op V)) n) ^ (p - 1) := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
    rw [map_pow, map_sub, residueHom_intCast, residueHom_intCast, map_intCast]
  rwa [e] at hn

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The kernel of the
Artin–Schreier map.** The sequence `ℤ/p ⟶ G ⟶ G` is exact at the middle term if idempotents are
locally trivial. -/
theorem residues_exact (h : ∀ U : Cᵒᵖ, (p : F.obj.obj U) = 0) (hi : LocallyTrivialIdempotents F) :
    (ShortComplex.mk (residues F p h) (artinSchreier F p h)
      (residues_artinSchreier F p h)).Exact := by
  let φ := artinSchreier F p h
  let l := kernel.lift φ (residues F p h) (residues_artinSchreier F p h)
  have hk (U : C) : Function.Injective ((kernel.ι φ).hom.app (op U)) :=
    mono_sections (kernel.ι φ) U
  refine (ShortComplex.exact_iff_epi_kernel_lift _).mpr ?_
  suffices hs : Sheaf.IsLocallySurjective l from (Sheaf.isLocallySurjective_iff_epi' _ l).mp hs
  refine ⟨fun {U} s ↦ ?_⟩
  let x : F.obj.obj (op U) := (kernel.ι φ).hom.app (op U) s
  have hx : x ^ p = x := by
    have e : φ.hom.app (op U) ((kernel.ι φ).hom.app (op U) s) = 0 :=
      (app_congr (kernel.condition φ) U s)
    exact sub_eq_zero.mp e
  obtain ⟨R, hR, hl⟩ := fixed_local p h hi x hx
  refine J.superset_covering (fun V f hf ↦ ?_) hR
  obtain ⟨n, hn⟩ := hl f hf
  refine ⟨constantSheafSection J _ Zp V (ULift.up n), ?_⟩
  apply hk V
  have e₁ : (kernel.ι φ).hom.app (op V) (l.hom.app (op V)
      (constantSheafSection J _ Zp V (ULift.up n))) = residueHom p (h (op V)) n :=
    (app_congr (kernel.lift_ι φ (residues F p h) (residues_artinSchreier F p h)) V _).trans
      (residues_section F p h V n)
  exact e₁.trans (hn.symm.trans (res_app (kernel.ι φ) f s))

end Sheaf

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
