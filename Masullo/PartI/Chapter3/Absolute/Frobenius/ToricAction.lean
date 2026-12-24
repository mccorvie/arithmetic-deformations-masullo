module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Finite
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Fractions
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.Maps

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete, Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).

Toric Frobenius on the coefficient ring of a single presentation, before
passing to the common diagram. We use the (p,h)-adic model of §I.3.3.1. The
module `Frobenius.ToricAction.Adic` identifies it naturally with the
ordinary p-adic completion of the same h-complete ring. The coordinate
and Jackson formulas are in `Frobenius.ToricAction.Coordinates` and
`Frobenius.ToricAction.Jackson`.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R') (p : Nat.Primes)

/-- The canonical map from a toric coefficient ring to its joint completion. -/
@[expose] public def toricUnit : coefficient U →+* PC(U,p) :=
  algebraMap (coefficient U) (AdicCompletion (primeIdeal p (coefficient U)) (coefficient U))

local notation "ι(" U "," p ")" => toricUnit U p

section Coefficients

/-- The scalar structure from the completed base agrees with the original
polynomial presentation on all of ℤ[q]. -/
public theorem toric_scalar (s : S) :
    algebraMap Sh (coefficient U) (algebraMap S Sh s) = U.polynomial (algebraMap S P[e] s) := by
  let Y := OrderRing.localD U.toPresentation poly
  change Y.completedBaseMap (AdicCompletion.of _ S s) = _
  exact congrArg Y.HSystem.of ((AdicCompletion.mapₐ_of _ _ s).trans
    ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ s)))

/-- The parameter remains regular on the individual completed coefficients. -/
public theorem toric_regular : Function.Injective (parameter (coefficient U) * ·) := by
  rw [parameter, toric_scalar]
  exact (OrderRing.localD U.toPresentation poly).H_limit_regular

/-- A presentation map acts on coefficients over the completed base. -/
@[expose] public def toricMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    coefficient U →ₐ[Sh] coefficient V :=
  { U.localCompletedMap V.toPresentation poly poly g with
    commutes' := RingHom.congr_fun
      (U.toPresentation.localCompletedMap_overBase V.toPresentation poly poly g) }

/-- On underlying rings this is exactly the map of §I.3.3.1. -/
public theorem toricMap_apply (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : coefficient U) :
    toricMap U V g x = U.localCompletedMap V.toPresentation poly poly g x := rfl

end Coefficients

section Finite

variable {T : Type} [CommRing T]
local notation "q(" B ")" => algebraMap Sh B (algebraMap S Sh Polynomial.X)

private theorem unit_scalar (s : Sh) :
    ι(U,p) (algebraMap Sh (coefficient U) s) = algebraMap Sh PC(U,p) s :=
  (IsScalarTower.algebraMap_apply Sh (coefficient U)
    (AdicCompletion (primeIdeal p (coefficient U)) (coefficient U)) s).symm

private theorem factor_scalar (s : S) :
    ι(U,p) (includeAt U p (algebraMap P[e] _ (algebraMap S P[e] s))) =
      algebraMap Sh PC(U,p) (algebraMap S Sh s) := by
  rw [includeAt_scalar, unit_scalar]

/-- The projection onto the quotient at joint precision n. -/
@[expose] public def toricResidue (n : ℕ) :
    PC(U,p) →+* (coefficient U ⧸ primeIdeal p (coefficient U) ^ n) :=
  (AdicCompletion.evalₐ (primeIdeal p (coefficient U)) n).toRingHom

private theorem nil_residue_toric (n : ℕ) :
    IsNilpotent (p.val : coefficient U ⧸ primeIdeal p (coefficient U) ^ n) ∧
      IsNilpotent (toricResidue U p n (parameter PC(U,p))) := by
  let I := primeIdeal p (coefficient U)
  have hn (x : coefficient U) (hx : x ∈ I) : IsNilpotent (Ideal.Quotient.mk (I ^ n) x) := by
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)
  have hp := hn p.val (Ideal.subset_span (Set.mem_insert _ _))
  rw [map_natCast] at hp
  refine ⟨hp, ?_⟩
  rw [parameter, ← unit_scalar]
  exact hn (parameter (coefficient U)) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem parameter_sub (B : CommAlgCat.{0} Sh) : parameter B = q(B) - 1 := by
  have hs : algebraMap S Sh h = algebraMap S Sh Polynomial.X - algebraMap S Sh 1 :=
    map_sub _ _ _
  rw [parameter, hs, map_one, map_sub, map_one]

private theorem nil_q_pow {B : CommAlgCat.{0} Sh} (f : B →+* T)
    (hh : IsNilpotent (f (parameter B))) :
    IsNilpotent (f q(B) ^ p.val - 1) := by
  rw [parameter_sub, map_sub, map_one] at hh
  obtain ⟨a, ha⟩ := sub_one_dvd_pow_sub_one (f q(B)) p.val
  rw [ha]
  exact (Commute.all _ _).isNilpotent_mul_right hh

private theorem finite_toric (f : PC(U,p) →+* T) (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (f (parameter PC(U,p)))) :
    ∃ g : PC(U,p) →+* T, IsNilpotent (g (parameter PC(U,p))) ∧
      ∀ x, g (ι(U,p) (includeAt U p x)) =
        f (ι(U,p) (includeAt U p (action U.toAmbient U.J p x))) := by
  let s := (algebraMap P[e] (U.Ef U.J p)).comp (algebraMap S P[e])
  let m := (f.comp ι(U,p)).comp ((includeAt U p).comp (action U.toAmbient U.J p))
  have hm : IsNilpotent (m (s h)) := by
    have he : m (s Polynomial.X) = f q(PC(U,p)) ^ p.val := by
      have hq : action U.toAmbient U.J p (s Polynomial.X) = s Polynomial.X ^ p.val :=
        action_q _ _ _
      change f (ι(U,p) (includeAt U p (action U.toAmbient U.J p (s Polynomial.X)))) = _
      rw [hq, map_pow, map_pow, show ι(U,p) (includeAt U p (s Polynomial.X)) = _
        from factor_scalar U p _, map_pow]
    rw [show s h = s Polynomial.X - s 1 from map_sub _ _ _, map_one, map_sub, map_one, he]
    exact nil_q_pow p f hh
  obtain ⟨g, hg⟩ := extendAt U p m hp hm
  have hn : IsNilpotent (g (parameter (coefficient U))) := by
    rw [parameter, ← includeAt_scalar U p h, hg]
    exact hm
  obtain ⟨n, hkill⟩ := kills_power p _ _ hp hn
  obtain ⟨k, hk⟩ := extend_quotient (primeIdeal p (coefficient U)) g hkill
  refine ⟨k, ?_, fun x => (hk _).trans (hg x)⟩
  have ht : k (parameter PC(U,p)) = g (parameter (coefficient U)) := by
    rw [parameter, ← unit_scalar]
    exact hk _
  exact ht.symm ▸ hn

/-- At finite precision the actual fractional p-component determines any
ring map sending h to a nilpotent element. -/
public theorem toric_ext_at {f g : PC(U,p) →+* T} (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (f (parameter PC(U,p))))
    (he : ∀ x, f (ι(U,p) (includeAt U p x)) = g (ι(U,p) (includeAt U p x))) :
    f = g := by
  have hh' : IsNilpotent ((f.comp ι(U,p)) (parameter (coefficient U))) := by
    rw [RingHom.comp_apply, parameter, unit_scalar]
    exact hh
  obtain ⟨n, hn⟩ := kills_power p _ _ hp hh'
  exact ext_quotient (primeIdeal p (coefficient U)) (Submodule.fg_span (Set.toFinite _))
    f g hn (RingHom.congr_fun (ext_at U p (g := g.comp ι(U,p)) hp hh' he))

private theorem exists_toricOperation :
    ∃ φ : PC(U,p) →+* PC(U,p), ∀ x, φ (ι(U,p) (includeAt U p x)) =
      ι(U,p) (includeAt U p (action U.toAmbient U.J p x)) := by
  let I := primeIdeal p (coefficient U)
  choose g hn hg using fun n => finite_toric U p (toricResidue U p n)
    (nil_residue_toric U p n).1 (nil_residue_toric U p n).2
  have hc {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (g n) = g m := by
    refine toric_ext_at U p (nil_residue_toric U p m).1
      ((hn n).map (Ideal.Quotient.factorPow I h)) (fun x => ?_)
    rw [RingHom.comp_apply, hg, hg]
    exact AdicCompletion.factor_evalₐTC h _
  refine ⟨AdicCompletion.liftRingHom I g hc, fun x => AdicCompletion.ext_evalₐ fun n => ?_⟩
  exact (AdicCompletion.evalₐ_liftRingHom I g hc n _).trans (hg n x)

/-- Paper: Proposition I.3.5.2.2, p. 101. The toric Frobenius of one presentation,
on the joint completion of its h-complete coefficient algebra. -/
public def toricOperation : PC(U,p) →+* PC(U,p) :=
  (exists_toricOperation U p).choose

/-- Paper: Proposition I.3.5.2.2, p. 101. Frobenius restricts to the actual
δ-Frobenius on the image of the fractional p-component. -/
public theorem toricOperation_includeAt (x : U.Ef U.J p) :
    toricOperation U p (ι(U,p) (includeAt U p x)) =
      ι(U,p) (includeAt U p (action U.toAmbient U.J p x)) :=
  (exists_toricOperation U p).choose_spec x

/-- Paper: Proposition I.3.5.2.2, p. 101. The parameter q goes to its p-th power. -/
public theorem toricOperation_q :
    toricOperation U p q(PC(U,p)) = q(PC(U,p)) ^ p.val := by
  rw [← factor_scalar U p Polynomial.X, toricOperation_includeAt]
  have hq := action_q U.toAmbient U.J p
  dsimp only at hq
  rw [hq, map_pow, map_pow]

private theorem toric_nil (n : ℕ) :
    IsNilpotent (((toricResidue U p n).comp (toricOperation U p)) (parameter PC(U,p))) := by
  rw [parameter_sub, RingHom.comp_apply, map_sub, map_one, toricOperation_q,
    map_sub, map_one, map_pow]
  exact nil_q_pow p _ (nil_residue_toric U p n).2

end Finite

section Naturality

/-- The completed presentation map takes the image of the p-component
to the image of its localized substitution. -/
public theorem toricMap_includeAt (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : U.Ef U.J p) :
    primeCompletionMap p (toricMap U V g) (ι(U,p) (includeAt U p x)) =
      ι(V,p) (includeAt V p ⟨g.localized p x, g.maps_fraction p x⟩) := by
  have he (b : coefficient U) :
      primeCompletionMap p (toricMap U V g) (ι(U,p) b) = ι(V,p) (toricMap U V g b) :=
    AdicCompletion.mapₐ_of _ _ b
  rw [he, toricMap_apply, includeAt_map]

/-- Paper: Proposition I.3.5.2.2, p. 101. Every map of presentations intertwines
the two toric Frobenius operations, with no condition on the coordinate lists. -/
public theorem toricOperation_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : PC(U,p)) :
    toricOperation V p (primeCompletionMap p (toricMap U V g) x) =
      primeCompletionMap p (toricMap U V g) (toricOperation U p x) := by
  let F := primeCompletionMap p (toricMap U V g)
  have he (y) : toricOperation V p (F (ι(U,p) (includeAt U p y))) =
      F (toricOperation U p (ι(U,p) (includeAt U p y))) := by
    dsimp only [F]
    rw [toricMap_includeAt, toricOperation_includeAt, toricOperation_includeAt,
      toricMap_includeAt, action_map]
  apply AdicCompletion.ext_evalₐ
  intro n
  let π := toricResidue V p n
  have hh : IsNilpotent (((π.comp (toricOperation V p)).comp F.toRingHom) (parameter PC(U,p))) := by
    change IsNilpotent ((π.comp (toricOperation V p)) (F (algebraMap Sh _ (algebraMap S Sh h))))
    rw [F.commutes]
    exact toric_nil V p n
  have hv : (π.comp (toricOperation V p)).comp F.toRingHom =
      (π.comp F.toRingHom).comp (toricOperation U p) :=
    toric_ext_at U p (nil_residue_toric V p n).1 hh (fun y => congrArg π (he y))
  exact RingHom.congr_fun hv x

/-- The restriction to the p-component characterizes toric Frobenius
among all ring endomorphisms, without assuming continuity. -/
public theorem toricOperation_unique (f : PC(U,p) →+* PC(U,p))
    (hf : ∀ x, f (ι(U,p) (includeAt U p x)) =
      ι(U,p) (includeAt U p (action U.toAmbient U.J p x))) :
    f = toricOperation U p := by
  symm
  refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
  exact RingHom.congr_fun (toric_ext_at U p (g := (toricResidue U p n).comp f)
    (nil_residue_toric U p n).1 (toric_nil U p n)
    (fun y => congrArg (toricResidue U p n) ((toricOperation_includeAt U p y).trans (hf y).symm))) x

end Naturality

section Scalars

private theorem scalar_unique {T : Type} [CommRing T] {f g : Sh →+* T}
    (hn : IsNilpotent (f (algebraMap S Sh h)))
    (he : f (algebraMap S Sh Polynomial.X) = g (algebraMap S Sh Polynomial.X)) : f = g := by
  obtain ⟨n, hn⟩ := hn
  have hk : Ideal.span {h} ^ n ≤ RingHom.ker (f.comp (algebraMap S Sh)) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      RingHom.comp_apply, map_pow, map_pow, hn]
  refine ext_quotient _ (Submodule.fg_span_singleton _) _ _ hk (fun s => ?_)
  have e : f.comp (algebraMap S Sh) = g.comp (algebraMap S Sh) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · exact he
  exact RingHom.congr_fun e s

/-- Paper: Proposition I.3.5.2.2, p. 101. Semilinearity on the entire completed
base, for any substitution sending q to its p-th power. -/
public theorem toricOperation_base (σ : Sh →+* Sh)
    (hσ : σ (algebraMap S Sh Polynomial.X) = (algebraMap S Sh Polynomial.X) ^ p.val)
    (s : Sh) : toricOperation U p (algebraMap Sh _ s) = algebraMap Sh _ (σ s) := by
  let i := algebraMap Sh PC(U,p)
  apply AdicCompletion.ext_evalₐ
  intro n
  let π := toricResidue U p n
  let f := (π.comp (toricOperation U p)).comp i
  let g := π.comp (i.comp σ)
  have he : f (algebraMap S Sh Polynomial.X) = g (algebraMap S Sh Polynomial.X) := by
    change π (toricOperation U p (i (algebraMap S Sh Polynomial.X))) =
      π (i (σ (algebraMap S Sh Polynomial.X)))
    rw [toricOperation_q, hσ, map_pow i]
  exact RingHom.congr_fun (scalar_unique (f := f) (g := g) (toric_nil U p n) he) s

private theorem exists_toricBase (p : Nat.Primes) :
    ∃ σ : Sh →+* Sh, σ (algebraMap S Sh Polynomial.X) = (algebraMap S Sh Polynomial.X) ^ p.val := by
  let F : S →+* S := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ p.val)
  have hq : F Polynomial.X = Polynomial.X ^ p.val := Polynomial.eval₂_X _ _
  have hf : Ideal.span {h} ≤ (Ideal.span {h}).comap F.toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.toIntAlgHom_apply,
      Ideal.mem_span_singleton, h, map_sub, map_one, hq]
    exact sub_one_dvd_pow_sub_one _ _
  refine ⟨(AdicCompletion.mapₐ F.toIntAlgHom hf).toRingHom, ?_⟩
  exact (AdicCompletion.mapₐ_of F.toIntAlgHom hf Polynomial.X).trans
    ((congrArg (algebraMap S Sh) hq).trans (map_pow _ _ _))

/-- The substitution q ↦ qᵖ on the h-adically completed base. -/
public def toricBase (p : Nat.Primes) : Sh →+* Sh := (exists_toricBase p).choose

/-- The image of q under the completed substitution. -/
public theorem toricBase_q :
    toricBase p (algebraMap S Sh Polynomial.X) = (algebraMap S Sh Polynomial.X) ^ p.val :=
  (exists_toricBase p).choose_spec

/-- Paper: Proposition I.3.5.2.2, p. 101. The scalar multiplication law for
the toric Frobenius on completed coefficients. -/
public theorem toricOperation_smul (s : Sh) (x : PC(U,p)) :
    toricOperation U p (s • x) = toricBase p s • toricOperation U p x := by
  rw [Algebra.smul_def, map_mul, toricOperation_base U p _ (toricBase_q p), Algebra.smul_def]

end Scalars

section Quotients

local notation "J(" U "," p ")" => primeIdeal p PC(U,p)
local notation "Q(" U "," p "," n ")" => (coefficient U ⧸ primeIdeal p (coefficient U) ^ n)

/-- The joint ideal on the completion is the extension of the original one. -/
public theorem toricUnit_primeIdeal :
    (primeIdeal p (coefficient U)).map (toricUnit U p) = J(U,p) := by
  rw [primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
  have he : toricUnit U p (parameter (coefficient U)) = parameter PC(U,p) :=
    unit_scalar U p _
  rw [he]
  rfl

/-- Frobenius preserves every power of the joint ideal. -/
public theorem toricOperation_mem (n : ℕ) {x : PC(U,p)} (hx : x ∈ J(U,p) ^ n) :
    toricOperation U p x ∈ J(U,p) ^ n := by
  refine Ideal.map_mem_pow_of_le_comap _ (I := J(U,p)) ?_ hx
  apply Ideal.map_le_iff_le_comap.mp
  rw [primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
    Ideal.span_insert, Ideal.span_insert, parameter_sub, map_sub, map_one, toricOperation_q]
  exact sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
    (sub_one_dvd_pow_sub_one _ _)) _

/-- Reduction detects membership in the power of the extended ideal. -/
public theorem toricResidue_ker (n : ℕ) :
    RingHom.ker (toricResidue U p n) = J(U,p) ^ n := by
  rw [← toricUnit_primeIdeal, ← Ideal.map_pow]
  exact AdicCompletion.ker_evalₐ_eq_map_powTC
    (I := primeIdeal p (coefficient U)) (Submodule.fg_span (Set.toFinite _)) n

/-- The powers of the extended joint ideal separate points. -/
public theorem toric_separated (y : PC(U,p)) (hy : ∀ n, y ∈ J(U,p) ^ n) : y = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  exact (RingHom.mem_ker.mp ((toricResidue_ker U p n).ge (hy n))).trans
    (map_zero (toricResidue U p n)).symm

private theorem exists_mod (n : ℕ) :
    ∃ F : Q(U,p,n) →+* Q(U,p,n), ∀ x, F (toricResidue U p n x) =
      toricResidue U p n (toricOperation U p x) := by
  let π := toricResidue U p n
  let φ := toricOperation U p
  have hk (x : PC(U,p)) (hx : π x = 0) : π (φ x) = 0 :=
    RingHom.mem_ker.mp ((toricResidue_ker U p n).ge
      (toricOperation_mem U p n ((toricResidue_ker U p n).le (RingHom.mem_ker.mpr hx))))
  have he (b : coefficient U) : π (toricUnit U p b) =
      Ideal.Quotient.mk (primeIdeal p (coefficient U) ^ n) b := rfl
  let F := Ideal.Quotient.lift (primeIdeal p (coefficient U) ^ n)
    ((π.comp φ).comp (toricUnit U p))
    (fun b hb => hk _ ((he b).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hb)))
  refine ⟨F, fun x => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (π x)
  have h₁ : π (toricUnit U p b - x) = 0 := by rw [map_sub, he, hb, sub_self]
  have h₂ := hk _ h₁
  rw [map_sub, map_sub, sub_eq_zero] at h₂
  exact (congrArg F hb.symm).trans h₂

/-- Paper: Complete Lemma I.3.5.2.1(i), pp. 99–100. The induced toric
endomorphism modulo (p,h)ⁿ of a single coefficient ring. -/
public def toricOperationMod (n : ℕ) : Q(U,p,n) →+* Q(U,p,n) :=
  (exists_mod U p n).choose

/-- The completed action induces the specified action at each precision. -/
public theorem toricOperationMod_eval (n : ℕ) (x : PC(U,p)) :
    toricOperationMod U p n (toricResidue U p n x) =
      toricResidue U p n (toricOperation U p x) :=
  (exists_mod U p n).choose_spec x

/-- Paper: Complete Lemma I.3.5.2.1(i), pp. 99–100. The actions commute with
every transition to lower precision. -/
public theorem toricOperationMod_factor {m n : ℕ} (hmn : m ≤ n) (x : Q(U,p,n)) :
    let r := Ideal.Quotient.factorPow (primeIdeal p (coefficient U)) hmn
    r (toricOperationMod U p n x) = toricOperationMod U p m (r x) := by
  intro r
  have hr (z : PC(U,p)) : r (toricResidue U p n z) = toricResidue U p m z :=
    AdicCompletion.factor_evalₐTC hmn _
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  change r (toricOperationMod U p n (toricResidue U p n (toricUnit U p b))) =
    toricOperationMod U p m (r (toricResidue U p n (toricUnit U p b)))
  rw [toricOperationMod_eval, hr, hr, toricOperationMod_eval]

/-- The map of joint quotients induced by the local completed map. -/
@[expose] public def toricMapMod (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    Q(U,p,n) →+* Q(V,p,n) :=
  Ideal.quotientMap _ (toricMap U V g).toRingHom (by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    simp only [primeIdeal, parameter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, le_refl])

/-- Paper: Complete Lemma I.3.5.2.1(i), pp. 99–100. Naturality at
each joint precision, for every presentation map. -/
public theorem toricOperationMod_map
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) (x : Q(U,p,n)) :
    toricOperationMod V p n (toricMapMod U V p g n x) =
      toricMapMod U V p g n (toricOperationMod U p n x) := by
  let F := primeCompletionMap p (toricMap U V g)
  have he (z : PC(U,p)) :
      toricMapMod U V p g n (toricResidue U p n z) = toricResidue V p n (F z) :=
    (AdicCompletion.evalₐ_mapₐ (toricMap U V g) (I' := primeIdeal p (coefficient V))
      (I := primeIdeal p (coefficient U)) (Ideal.map_le_iff_le_comap.mp (by
        simp only [primeIdeal, parameter, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
          map_natCast, AlgHom.commutes, le_refl])) n z).symm
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  change toricOperationMod V p n (toricMapMod U V p g n (toricResidue U p n (toricUnit U p b))) =
    toricMapMod U V p g n (toricOperationMod U p n (toricResidue U p n (toricUnit U p b)))
  rw [he, toricOperationMod_eval, toricOperationMod_eval, he, toricOperation_map]

end Quotients

section Lift

/-- At any given precision an element of the joint completion is represented
by an element of the single fractional p-component. -/
public theorem toricApprox (x : PC(U,p)) (n : ℕ) :
    ∃ y, x - ι(U,p) (includeAt U p y) ∈ (primeIdeal p (coefficient U) ^ n).map ι(U,p) := by
  let I := primeIdeal p (coefficient U)
  obtain ⟨b, hb⟩ := approx I (Submodule.fg_span (Set.toFinite _)) x n
  obtain ⟨y, hy⟩ := represent_pow U p n b
  have hm := Ideal.mem_map_of_mem ι(U,p) hy
  rw [map_sub] at hm
  change x - ι(U,p) b ∈ (I ^ n).map ι(U,p) at hb
  exact ⟨y, sub_add_sub_cancel x _ _ ▸ Ideal.add_mem _ hb hm⟩

private theorem toric_finite_lift (x : PC(U,p)) (n : ℕ) :
    ∃ b : coefficient U, toricResidue U p n (toricOperation U p x - x ^ p.val) =
      Ideal.Quotient.mk _ (p.val * b) := by
  let π := toricResidue U p n
  let φ := toricOperation U p
  obtain ⟨y, hy⟩ := toricApprox U p x n
  rw [Ideal.map_pow, toricUnit_primeIdeal] at hy
  have h₁ : π x = π (ι(U,p) (includeAt U p y)) :=
    sub_eq_zero.mp ((map_sub π _ _).symm.trans
      (RingHom.mem_ker.mp ((toricResidue_ker U p n).ge hy)))
  have h₂ : π (φ x) = π (φ (ι(U,p) (includeAt U p y))) :=
    (toricOperationMod_eval U p n x).symm.trans
      ((congrArg (toricOperationMod U p n) h₁).trans (toricOperationMod_eval U p n _))
  obtain ⟨z, hz⟩ := action_sub p y
  refine ⟨includeAt U p z, ?_⟩
  change π (φ x - x ^ p.val) = _
  rw [map_sub, map_pow, h₁, h₂, ← map_pow, ← map_sub, toricOperation_includeAt,
    ← map_pow, ← map_sub, ← map_pow, ← map_sub, hz, map_mul, map_natCast,
    map_mul, map_natCast, map_mul, map_natCast, map_mul, map_natCast]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. The toric operation lifts Frobenius
modulo p on the full completion. Regularity of h and cancellation modulo h
make the ideal of multiples of p closed in the joint topology. -/
public theorem toricOperation_lift (x : PC(U,p)) :
    toricOperation U p x - x ^ p.val ∈ Ideal.span {(p.val : PC(U,p))} := by
  rw [Ideal.mem_span_singleton, ← map_natCast ι(U,p)]
  exact closed_multiple _ _ (toric_regular U) (cancel_mod U p) _ rfl _
    (toric_finite_lift U p x)

end Lift

end Masullo.ADII.Scholze.PrimeAction
