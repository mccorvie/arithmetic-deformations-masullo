module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
public import Masullo.PartIV.Chapter2.FixedDiscFamilies
public import Masullo.PartIV.Chapter2.ModuliLocalConditions
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartIV.Chapter2.ModuliSpecialization_Imports

/-! Complete §IV.2.8.2. Use a basis of T on charts and let the changes
of basis descend. Both integral lattices are scalar extensions of the
same global module along the indicated, generally different, maps. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Opposite

variable {p n : ℕ} [Fact p.Prime]
open Matrix.GeneralLinearGroup (map)
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {P : DeRhamPeriods p} {C : PeriodPoint P}
variable {Y : LegCurve p} {D : ShtukaDatum p n} {K : TateLevel p n}
variable {Z W : LegTest p}
variable {x : PunctureIndex F H}

/-- Paper: Complete IV.2.8.2, p. 435. Fixed division points and embeddings
at x. The coefficient map is the common restriction of the ε maps to A. -/
structure FixedLeg (G : IntegralModel c) (x : PunctureIndex F H) (C : PeriodPoint P) where
  tower : DivisionTower G x.v x.w p
  J : PeriodEvaluation P tower
  d : DiscPeriods J
  coeff : 𝓞 F →+* P.B
  onA (j) : ((d.ε j).comp (toDivisionDisc G x.v x.w (𝓞 F) j)).comp
    (algebraMap (𝓞 F) (LocalDisc F H x.w (𝓞 F))) = coeff

local notation "P⁺[" R "," j "]" => FixedDivisionDisc G x.v x.w R j
local notation "P'[" R "]" => FixedPuncturedDisc G x.v x.w R (x.level + 1)
local notation "S[" R "]" => FixedGlobalDisc F H R
local notation "j₊" => PunctureIndex.level x + 1
local notation "s[" R "]" => RingHom.comp
  (fixedDivisionDiscFrob G x.v x.w R (canonicalLocalGround g x.liesOver) x.level)
  (fixedGlobalToDivisionDisc G x.v x.w R x.level)
local notation "i[" R "]" => fixedGlobalToDivisionDisc G x.v x.w R (j₊)
local notation "q[" Z "]" => algebraMap (LegTest.R Z) (LegTest.K Z)
local notation "D[" R "]" => fixedShtukaDiagram G R

/-- Paper: Complete IV.2.8.2, p. 436. Relative substitution including every
truncation, the adjacent source substitution and the punctured comparison.
The two commutative squares specify scalar extension of both ends. -/
structure DiscSubstitution (L : FixedLeg G x C) (b : LegMap Z C.test)
    [Algebra (𝓞 F) Z.R] where
  coeff : algebraMap (𝓞 F) Z.R = b.dR.comp (C.plus.toRingHom.comp L.coeff)
  eps (j : ℕ) : P⁺[Z.R,j] →+* Z.R
  arithmetic (j) : (eps j).comp (FixedDivisionDisc.fromBase G x.v x.w Z.R j) =
    b.dR.comp (C.plus.toRingHom.comp (L.d.ε j))
  param (j) : (eps j).comp (FixedDivisionDisc.fromParam G x.v x.w Z.R j) = RingHom.id _
  trunc (j m : ℕ) :
    let red := Ideal.Quotient.mk ((Ideal.span {Z.inc Z.ξ}) ^ m)
    ∃ e : (FixedDivisionQuot G x.v x.w j m ⊗[𝓞 F] Z.R) →+* _,
      red.comp (eps j) = e.comp (FixedDivisionDisc.π G x.v x.w Z.R j m) ∧
      ∀ a r, e (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r) =
        red (b.dR (C.plus (L.d.ε j a)) * r)
  compatible (j) : (eps (j + 1)).comp
    (fixedDivisionDiscFrob G x.v x.w Z.R (canonicalLocalGround g x.liesOver) j) = eps j
  away : P'[Z.R] →+* Z.K
  extend : away.comp (algebraMap P⁺[Z.R,j₊] P'[Z.R]) = q[Z].comp (eps (j₊))
  src : away.comp (D[Z.R].sMap x) = q[Z].comp ((eps (j₊)).comp s[Z.R])
  tgt : away.comp (D[Z.R].iMap x) = q[Z].comp ((eps (j₊)).comp i[Z.R])

variable {L : FixedLeg G x C} {b : LegMap Z C.test}

section

local notation "J[" Z "]" => Ideal.span {LegTest.inc Z (LegTest.ξ Z)}
private theorem map_leg_ideal (f : LegMap W Z) : (J[Z]).map f.dR = J[W] := by
  have hk := WittVector.ker_fontaineTheta_eq_span_map f.plus Z.kernel
  rw [W.kernel] at hk
  have he : f.dR (Z.inc Z.ξ) = W.inc (WittVector.map (PreTilt.map p f.plus) Z.ξ) :=
    RingHom.congr_fun f.witt Z.ξ
  simpa only [Ideal.map_span, Set.image_singleton, he] using
    congrArg (Ideal.map W.inc) hk.symm

private theorem division_trunc_ext {R T : Type} [CommRing R] [Algebra (𝓞 F) R] [CommRing T]
    {j m : ℕ} {f g : (FixedDivisionQuot G x.v x.w j m ⊗[𝓞 F] R) →+* T}
    (h : ∀ a r, f (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r) =
      g (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r)) : f = g := by
  apply RingHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a r =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact h a r
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']

section

private theorem periodPoint_leg_ideal (C : PeriodPoint P) :
    (Ideal.span {P.inc P.ξ}).map C.plus.toRingHom = Ideal.span {C.test.inc C.test.ξ} := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let := P.complete
  have hθ : (WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp P.witt.toRingHom = P.θ :=
    RingHom.ext fun a => (P.theta_spec a).symm
  have hP : RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) =
      Ideal.span {P.witt P.ξ} := by
    have h := Ideal.map_comap_of_surjective P.witt.toRingHom P.witt.surjective
      (RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p))
    rw [RingHom.comap_ker, hθ, P.ker_theta, Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  have hk := WittVector.map_mapEquiv_ker_fontaineTheta (p := p) C.integers
  rw [hP, C.test.kernel, Ideal.map_span, Set.image_singleton] at hk
  have hw := C.witt P.ξ
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hw, Ideal.map_span,
    Set.image_singleton]
  have hm : (PreTilt.mapEquiv p C.integers).toRingHom = PreTilt.map p C.integers.toRingHom :=
    RingHom.ext (PreTilt.mapEquiv_apply C.integers)
  simp only [RingEquiv.toRingHom_eq_coe] at hm
  simpa only [Ideal.map_span, Set.image_singleton, WittVector.mapEquiv_apply, hm] using
    congrArg (Ideal.map C.test.inc) hk

-- Identify the fixed-disc tower with the adic completion of the ordinary tensor product.
-- This allows us to test Frobenius compatibility just on the two tensor factors.
private theorem tower_completion {A R : Type} [CommRing A] [CommRing R]
    {T : ℕ → Type} [∀ m, CommRing (T m)] {τ : ∀ m, T (m + 1) →+* T m}
    {π : ∀ m, R →+* T m} (ht : TauCeti.IsRingTowerLimit τ π)
    (I : Ideal A) (e : ∀ m, T m ≃+* A ⧸ I ^ m)
    (he : ∀ m t, Ideal.Quotient.factorPow I m.le_succ (e (m + 1) t) = e m (τ m t)) :
    ∃ d : R ≃+* AdicCompletion I A, ∀ m r, AdicCompletion.evalₐ I m (d r) = e m (π m r) := by
  let f (m : ℕ) := (e m).toRingHom.comp (π m)
  have hs {m : ℕ} : (Ideal.Quotient.factorPow I m.le_succ).comp (f (m + 1)) = f m := by
    apply RingHom.ext
    intro r
    exact (he m _).trans (congrArg (e m) (ht.τ_π m r))
  have hf {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (f n) = f m :=
    IsAdicComplete.StrictMono.factorPow_comp_eq_of_factorPow_comp_succ_eq' strictMono_id f hs h
  let d := AdicCompletion.liftRingHom I f hf
  have hd (m : ℕ) (r : R) : AdicCompletion.evalₐ I m (d r) = e m (π m r) :=
    AdicCompletion.evalₐ_liftRingHom I f hf m r
  refine ⟨RingEquiv.ofBijective d ⟨?_, ?_⟩, hd⟩
  · intro a b h
    apply ht.ext
    intro m
    apply (e m).injective
    rw [← hd, ← hd, h]
  · intro x
    let y (m : ℕ) := (e m).symm (AdicCompletion.evalₐ I m x)
    have hy (m : ℕ) : τ m (y (m + 1)) = y m := by
      apply (e m).injective
      rw [← he]
      simp only [y, RingEquiv.apply_symm_apply]
      exact AdicCompletion.factor_evalₐTC m.le_succ x
    refine ⟨ht.lift y hy, AdicCompletion.ext_evalₐ fun m => ?_⟩
    rw [hd, ht.π_lift]
    exact (e m).apply_symm_apply _

private theorem division_tensor_quot {R : Type} [CommRing R] [Algebra (𝓞 F) R] (j : ℕ) :
    let A := DivisionDisc G x.v x.w (𝓞 F) j
    let _alg : Algebra (𝓞 F) A := ((toDivisionDisc G x.v x.w (𝓞 F) j).comp
      (algebraMap (𝓞 F) (LocalDisc F H x.w (𝓞 F)))).toAlgebra
    let z := divisionFactorDisc G x.v x.w (𝓞 F) j
    let I := Ideal.span {z ⊗ₜ[𝓞 F] (1 : R)}
    ∀ m, ∃ e : (FixedDivisionQuot G x.v x.w j m ⊗[𝓞 F] R) ≃+* (A ⊗[𝓞 F] R) ⧸ I ^ m,
      ∀ a r, e (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r) =
        Ideal.Quotient.mk (I ^ m) (a ⊗ₜ[𝓞 F] r) := by
  intro A alg z I m
  have h : ((Ideal.span {z}) ^ m).map (algebraMap A (A ⊗[𝓞 F] R)) = I ^ m := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    rfl
  let e := (Algebra.TensorProduct.quotientTensorEquiv (R := 𝓞 F) (𝓞 F) R A
    ((Ideal.span {z}) ^ m)).trans (Ideal.quotientEquivAlgOfEq (𝓞 F) h)
  refine ⟨e.toRingEquiv, fun a r => ?_⟩
  exact Ideal.quotientEquivAlgOfEq_mk (𝓞 F) h (a ⊗ₜ[𝓞 F] r)

private theorem completion_extension {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {I : Ideal A} (fg : I.FG) {J : Ideal B} [IsAdicComplete J B]
    (d : R ≃+* AdicCompletion I A) (f : A →+* B) (hf : I.map f ≤ J) :
    ∃ g : R →+* B,
      (∀ m t, Ideal.Quotient.mk (J ^ m) (g t) =
        Ideal.quotientMap (J ^ m) f (show I ^ m ≤ _ from fun _ ha =>
          Ideal.map_mem_pow_of_le_comap f (Ideal.map_le_iff_le_comap.mp hf) ha)
          (AdicCompletion.evalₐ I m (d t))) ∧
      (∀ a, g (d.symm (algebraMap A _ a)) = f a) ∧
      ∀ k : R →+* B, (∀ a, k (d.symm (algebraMap A _ a)) = f a) → k = g := by
  let l := AdicCompletion.liftOfComplete f hf
  refine ⟨l.comp d.toRingHom, ?_, ?_, ?_⟩
  · intro m t
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I m (d t))
    rw [← ha, Ideal.quotientMap_mk, Ideal.Quotient.eq, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← AdicCompletion.liftOfComplete_algebraMap f hf a]
    rw [← map_sub (AdicCompletion.liftOfComplete f hf)]
    apply Ideal.map_mem_pow_of_le_comap l (AdicCompletion.map_le_comap_liftOfComplete f hf)
    rw [← Ideal.map_pow, ← AdicCompletion.ker_evalₐ_eq_map_powTC fg, RingHom.mem_ker,
      map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, ha, sub_self]
  · intro a
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    exact AdicCompletion.liftOfComplete_algebraMap f hf a
  · intro k hk
    have h : k.comp d.symm.toRingHom = l := by
      apply AdicCompletion.liftOfComplete_unique fg f hf _ (RingHom.ext hk)
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, hk]
      exact hf (Ideal.mem_map_of_mem f ha)
    exact RingHom.ext fun r => by
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply] using RingHom.congr_fun h (d r)

private theorem division_completion {R : Type} [CommRing R] [Algebra (𝓞 F) R] (j : ℕ) :
    let A := DivisionDisc G x.v x.w (𝓞 F) j
    let _alg : Algebra (𝓞 F) A := ((toDivisionDisc G x.v x.w (𝓞 F) j).comp
      (algebraMap (𝓞 F) (LocalDisc F H x.w (𝓞 F)))).toAlgebra
    let z := divisionFactorDisc G x.v x.w (𝓞 F) j
    let I := Ideal.span {z ⊗ₜ[𝓞 F] (1 : R)}
    ∃ (d : P⁺[R,j] ≃+* AdicCompletion I (A ⊗[𝓞 F] R))
      (e : ∀ m, (FixedDivisionQuot G x.v x.w j m ⊗[𝓞 F] R) ≃+* (A ⊗[𝓞 F] R) ⧸ I ^ m),
      (∀ m t, AdicCompletion.evalₐ I m (d t) = e m (FixedDivisionDisc.π G x.v x.w R j m t)) ∧
      (∀ m a r, e m (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r) =
        Ideal.Quotient.mk (I ^ m) (a ⊗ₜ[𝓞 F] r)) ∧
      ∀ a r, d.symm (algebraMap _ _ (a ⊗ₜ[𝓞 F] r)) =
        FixedDivisionDisc.fromBase G x.v x.w R j a * FixedDivisionDisc.fromParam G x.v x.w R j r := by
  intro A alg z I
  choose e he using division_tensor_quot (G := G) (x := x) (R := R) j
  have h (m : ℕ) : (Ideal.Quotient.factorPow I m.le_succ).comp (e (m + 1)).toRingHom =
      (e m).toRingHom.comp (fixedDivisionTowerStep G x.v x.w R j m) := by
    apply division_trunc_ext (x := x)
    intro a r
    have ht : fixedDivisionTowerStep G x.v x.w R j m
        (FixedDivisionQuot.mk G x.v x.w j (m + 1) a ⊗ₜ[𝓞 F] r) =
        (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r) := rfl
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ht, he]
    rfl
  obtain ⟨d, hd⟩ := tower_completion (FixedDivisionDisc.isRingTowerLimit G x.v x.w R j)
    I e (fun m => RingHom.congr_fun (h m))
  refine ⟨d, e, hd, he, fun a r => ?_⟩
  apply d.injective
  rw [RingEquiv.apply_symm_apply]
  apply AdicCompletion.ext_evalₐ
  intro m
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of, hd, map_mul, FixedDivisionDisc.π_fromBase,
    FixedDivisionDisc.π_fromParam, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, he]

private theorem division_eval [Algebra (𝓞 F) Z.R] (j : ℕ)
    (u : DivisionDisc G x.v x.w (𝓞 F) j →+* Z.R)
    (hu : ∀ a, u (toDivisionDisc G x.v x.w (𝓞 F) j
      (algebraMap (𝓞 F) (LocalDisc F H x.w (𝓞 F)) a)) = algebraMap (𝓞 F) Z.R a)
    (hz : Ideal.span {u (divisionFactorDisc G x.v x.w (𝓞 F) j)} = J[Z]) :
    ∃ ε : P⁺[Z.R,j] →+* Z.R,
      (∀ a r, ε (FixedDivisionDisc.fromBase G x.v x.w Z.R j a *
        FixedDivisionDisc.fromParam G x.v x.w Z.R j r) = u a * r) ∧
      (∀ m, ∃ e : (FixedDivisionQuot G x.v x.w j m ⊗[𝓞 F] Z.R) →+* Z.R ⧸ J[Z] ^ m,
        (Ideal.Quotient.mk (J[Z] ^ m)).comp ε = e.comp (FixedDivisionDisc.π G x.v x.w Z.R j m) ∧
        ∀ a r, e (FixedDivisionQuot.mk G x.v x.w j m a ⊗ₜ[𝓞 F] r) =
          Ideal.Quotient.mk (J[Z] ^ m) (u a * r)) ∧
      ∀ k : P⁺[Z.R,j] →+* Z.R, (∀ a r, k (FixedDivisionDisc.fromBase G x.v x.w Z.R j a *
        FixedDivisionDisc.fromParam G x.v x.w Z.R j r) = u a * r) → k = ε := by
  let := Z.separated
  let A := DivisionDisc G x.v x.w (𝓞 F) j
  let : Algebra (𝓞 F) A := ((toDivisionDisc G x.v x.w (𝓞 F) j).comp
    (algebraMap (𝓞 F) (LocalDisc F H x.w (𝓞 F)))).toAlgebra
  let z := divisionFactorDisc G x.v x.w (𝓞 F) j
  let I := Ideal.span {z ⊗ₜ[𝓞 F] (1 : Z.R)}
  let v : A →ₐ[𝓞 F] Z.R := { toRingHom := u, commutes' := hu }
  let f := (Algebra.TensorProduct.lift v (AlgHom.id (𝓞 F) Z.R) (fun _ _ => mul_comm _ _)).toRingHom
  have hf (a : A) (r : Z.R) : f (a ⊗ₜ[𝓞 F] r) = u a * r := rfl
  have hI : I.map f ≤ J[Z] := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton, hf, mul_one, hz]
  obtain ⟨d, e, hd, he, ht⟩ := division_completion (x := x) (G := G) (R := Z.R) j
  obtain ⟨ε, hm, ha, hk⟩ := completion_extension (Submodule.fg_span_singleton _) d f hI
  refine ⟨ε, fun a r => by rw [← ht, ha, hf], ?_, ?_⟩
  · intro m
    let q := Ideal.quotientMap (J[Z] ^ m) f (show I ^ m ≤ _ from fun _ h =>
      Ideal.map_mem_pow_of_le_comap f (Ideal.map_le_iff_le_comap.mp hI) h)
    refine ⟨q.comp (e m).toRingHom, RingHom.ext fun t => (hm m t).trans (congrArg q (hd m t)), ?_⟩
    intro a r
    exact congrArg q (he m a r)
  · intro k h
    apply hk
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a r => rw [ht, h, hf]
    | add t t' h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

private theorem substitution_ext [Algebra (𝓞 F) Z.R] (d e : DiscSubstitution L b)
    (h : d.eps = e.eps) : d = e := by
  have ha : d.away = e.away := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (fixedDivisionFactor G x.v x.w Z.R (j₊)))
    rw [d.extend, e.extend, h]
  cases d
  cases e
  congr

private theorem substitution_squares [Algebra (𝓞 F) Z.R]
    {ε : P⁺[Z.R,j₊] →+* Z.R} {k : P'[Z.R] →+* Z.K}
    (hk : k.comp (algebraMap P⁺[Z.R,j₊] P'[Z.R]) = q[Z].comp ε) :
    k.comp (D[Z.R].sMap x) = q[Z].comp (ε.comp s[Z.R]) ∧
    k.comp (D[Z.R].iMap x) = q[Z].comp (ε.comp i[Z.R]) := by
  have hs : (algebraMap P⁺[Z.R,j₊] P'[Z.R]).comp s[Z.R] = (D[Z.R]).sMap x :=
    RingHom.ext fun a => (fixedPuncturedDiscFrob_algebraMap G x.v x.w Z.R
      (canonicalLocalGround g x.liesOver) x.level
      (fixedGlobalToDivisionDisc G x.v x.w Z.R x.level a)).symm
  have hi : (algebraMap P⁺[Z.R,j₊] P'[Z.R]).comp i[Z.R] = (D[Z.R]).iMap x := rfl
  constructor
  · rw [← hs, ← RingHom.comp_assoc, hk, RingHom.comp_assoc]
  · rw [← hi, ← RingHom.comp_assoc, hk, RingHom.comp_assoc]

end

/-- Paper: Complete IV.2.8.2, p. 436. The inverse limit gives a unique substitution. -/
theorem discSubstitution_exists (L : FixedLeg G x C) (b : LegMap Z C.test)
    [Algebra (𝓞 F) Z.R] (h : algebraMap (𝓞 F) Z.R = b.dR.comp (C.plus.toRingHom.comp L.coeff)) :
    Nonempty (DiscSubstitution L b) ∧ Subsingleton (DiscSubstitution L b) := by
  let u (j : ℕ) := b.dR.comp (C.plus.toRingHom.comp (L.d.ε j))
  have hu (j : ℕ) (a : 𝓞 F) : u j (toDivisionDisc G x.v x.w (𝓞 F) j
      (algebraMap (𝓞 F) (LocalDisc F H x.w (𝓞 F)) a)) = algebraMap (𝓞 F) Z.R a := by
    rw [h, ← L.onA j]
    rfl
  have hz (j : ℕ) : Ideal.span {u j (divisionFactorDisc G x.v x.w (𝓞 F) j)} = J[Z] := by
    have he := congrArg (fun J => (J.map C.plus.toRingHom).map b.dR) (L.d.parameter j)
    rw [periodPoint_leg_ideal, map_leg_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton] at he
    exact he
  choose ε he ht hk using fun j => division_eval (G := G) (x := x) (Z := Z) j (u j) (hu j) (hz j)
  have hb (j) : (ε j).comp (FixedDivisionDisc.fromBase G x.v x.w Z.R j) = u j :=
    RingHom.ext fun a => by
      simpa only [RingHom.comp_apply, map_one, mul_one] using he j a 1
  have hp (j) : (ε j).comp (FixedDivisionDisc.fromParam G x.v x.w Z.R j) = RingHom.id _ :=
    RingHom.ext fun r => by
      simpa only [RingHom.comp_apply, RingHom.id_apply, map_one, one_mul] using he j 1 r
  let z := fixedDivisionFactor G x.v x.w Z.R (j₊)
  have hd : Ideal.span {ε (j₊) z} = J[Z] := by
    exact (congrArg (fun a => Ideal.span {a}) (RingHom.congr_fun (hb (j₊))
      (divisionFactorDisc G x.v x.w (𝓞 F) (j₊)))).trans (hz (j₊))
  have hv : IsUnit ((q[Z].comp (ε (j₊))) z) := by
    have hdiv : ε (j₊) z ∣ Z.inc Z.ξ :=
      Ideal.mem_span_singleton.mp (hd.symm ▸ Ideal.mem_span_singleton_self (Z.inc Z.ξ))
    exact isUnit_of_dvd_unit (map_dvd q[Z] hdiv)
      (IsLocalization.Away.algebraMap_isUnit (S := Z.K) (Z.inc Z.ξ))
  let k : P'[Z.R] →+* Z.K := IsLocalization.Away.lift z hv
  have hke : k.comp (algebraMap P⁺[Z.R,j₊] P'[Z.R]) = q[Z].comp (ε (j₊)) :=
    RingHom.ext (IsLocalization.Away.lift_eq z hv)
  obtain ⟨hs, hi⟩ := substitution_squares hke
  refine ⟨⟨⟨h, ε, hb, hp, ht, ?_, k, hke, hs, hi⟩⟩, ?_⟩
  · intro j
    apply hk
    intro a r
    obtain ⟨ha, hr⟩ := fixedDivisionDiscFrob_characterize G x.v x.w Z.R
      (canonicalLocalGround g x.liesOver) j a r
    rw [RingHom.comp_apply, map_mul, ha, hr, he]
    exact congrArg (fun t => b.dR (C.plus t) * r) (RingHom.congr_fun (L.d.compatible j) a)
  · have eq (d : DiscSubstitution L b) : d.eps = ε := by
      funext j
      apply hk
      intro a r
      rw [map_mul, ← RingHom.comp_apply, d.arithmetic, ← RingHom.comp_apply (d.eps j),
        d.param, RingHom.id_apply]
    exact ⟨fun d e => substitution_ext d e ((eq d).trans (eq e).symm)⟩

/-- Paper: Complete IV.2.8.2, p. 436. Compatibility under pullback, at every level. -/
theorem DiscSubstitution.natural [Algebra (𝓞 F) Z.R] [Algebra (𝓞 F) W.R]
    {a : LegMap W C.test} (e : DiscSubstitution L b) (d : DiscSubstitution L a)
    (f : LegMap W Z) (h : a.arrow = f.arrow ≫ b.arrow) (u : Z.R →ₐ[𝓞 F] W.R)
    (hu : u.toRingHom = f.dR) (j : ℕ) :
    (d.eps j).comp (FixedDivisionDisc.baseChange G x.v x.w Z.R j u) = f.dR.comp (e.eps j) := by
  let := W.separated
  have ha : a.dR = f.dR.comp b.dR :=
    congrArg (fun k : LegMap W C.test => k.dR) h
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' (J[W])
  intro m t
  obtain ⟨em, he, heval⟩ := e.trunc j m
  obtain ⟨dm, hd, hdval⟩ := d.trunc j m
  let fm : Z.R ⧸ J[Z] ^ m →+* W.R ⧸ J[W] ^ m :=
    Ideal.quotientMap _ f.dR (Ideal.map_le_iff_le_comap.mp (by
      rw [Ideal.map_pow, map_leg_ideal]))
  let um := (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (FixedDivisionQuot G x.v x.w j m))
    u).toRingHom
  have hm : dm.comp um = fm.comp em := by
    apply division_trunc_ext
    intro s r
    simp only [um, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hdval, heval, fm, Ideal.quotientMap_mk]
    have hur : u r = f.dR r := RingHom.congr_fun hu r
    rw [hur, ha, RingHom.comp_apply, map_mul f.dR]
  have hd' := RingHom.congr_fun hd (FixedDivisionDisc.baseChange G x.v x.w Z.R j u t)
  have he' := congrArg fm (RingHom.congr_fun he t)
  simp only [RingHom.comp_apply, FixedDivisionDisc.π_baseChange] at hd' he'
  exact hd'.trans ((RingHom.congr_fun hm _).trans he'.symm)

end

/-- Paper: Complete IV.2.8.2.1 (sht:evalalpha), p. 436. L₁, L₂ and a,
using the entire comparison of the fixed-disc object at x. -/
@[expose] def DiscSubstitution.lattices [Algebra (𝓞 F) Z.R] (e : DiscSubstitution L b)
    (X : FixedShtuka.{0,0,0,0} G Z.R n) : LocalLatticeGroupoid.{0,0,0} Z.R Z.K q[Z] n where
  srcLat := (Vect.pullback ((e.eps (j₊)).comp s[Z.R]) n).obj X.obj
  tgtLat := (Vect.pullback ((e.eps (j₊)).comp i[Z.R]) n).obj X.obj
  comp := ((puncturedPullbackEquiv _ _ e.src).trans
    (PullbackModule.mapEquiv e.away (X.iso.eval x))).trans
      (puncturedPullbackEquiv _ _ e.tgt).symm

/-- Paper: Complete IV.2.8.2.2 (sht:triv), p. 436. On a chart trivializing
T, τ is the inverse of the printed identification. The two pieces of ρ
are β off the divisor and ρ₊ on L₂. The square says precisely that they
glue for the replacement lattice a⁻¹L₂. -/
structure FixedFrame (L : FixedLeg G x C) (Y : LegCurve p) (D : ShtukaDatum p n)
    (Z : LegTest p) where
  b : LegMap Z C.test
  [alg : Algebra (𝓞 F) Z.R]
  e : DiscSubstitution L b
  X : FixedShtuka.{0,0,0,0} G Z.R n
  τ : (e.lattices X).srcLat.carrier ≃ₗ[Z.R] (Fin n → Z.R)
  ρ : (e.lattices X).tgtLat.carrier ≃ₗ[Z.R] (Fin n → Z.R)
  chart : LocalShtukaChart Y D Z
  glue (m : PullbackModule q[Z] (e.lattices X).srcLat.carrier) :
    (GeneralLinearGroup.toLin (map (Y.expand Z) chart.β)).toLinearEquiv
      (PullbackModule.piEquiv q[Z] n (PullbackModule.mapEquiv q[Z] τ m)) =
    PullbackModule.piEquiv q[Z] n
      (PullbackModule.mapEquiv q[Z] ρ (LinearEquiv.toLinearMap (e.lattices X).comp m))

/-- Paper: Complete IV.2.8.2, p. 436. Isomorphisms of charts over f.
The fixed shtuka is pulled back by the parameter map. Its isomorphism
transports the two frames on generators, allowing a K-change of T. -/
@[expose] def FixedFrame.Relates (K : TateLevel p n) (f : LegMap W Z)
    (u : FixedFrame L Y D W) (v : FixedFrame L Y D Z) : Prop :=
  letI := u.alg
  letI := v.alg
  u.b.arrow = f.arrow ≫ v.b.arrow ∧
  ∃ (a : Z.R →ₐ[𝓞 F] W.R) (_ : a.toRingHom = f.dR)
    (h : (FixedShtuka.pullback G a n).obj v.X ⟶ u.X) (k : GL (Fin n) W.R),
    (∀ (V : LegTest p) (_ : V.Geometric) (l : LegMap V W),
      ∃ t : K.K, map l.dR k = map V.zp t.val) ∧
    map (Y.expand W) u.chart.β * map q[W] k =
      map (f.punct.comp (Y.expand Z)) v.chart.β ∧
    ∀ m : v.X.obj.carrier,
      let m' := LinearEquiv.toLinearMap h.hom (PullbackModule.tmul (FixedGlobalDisc.baseChange F H a) 1 m)
      u.τ (PullbackModule.tmul ((u.e.eps (j₊)).comp s[W.R]) 1 m') =
        (GeneralLinearGroup.toLin k).toLinearEquiv
          (fun i => f.dR (v.τ (PullbackModule.tmul ((v.e.eps (j₊)).comp s[Z.R]) 1 m) i)) ∧
      u.ρ (PullbackModule.tmul ((u.e.eps (j₊)).comp i[W.R]) 1 m') =
        fun i => f.dR (v.ρ (PullbackModule.tmul ((v.e.eps (j₊)).comp i[Z.R]) 1 m) i)

/-- Paper: Complete IV.2.8.2, p. 436. T_{x,b,μ} with v-descent. At maximal
level the basis is forgotten. At infinite level it is retained. -/
@[expose] def fixedLegFunctor (L : FixedLeg G x C) (Y : LegCurve p) (D : ShtukaDatum p n)
    (K : TateLevel p n) : LegCharts C.test where
  obj := FixedFrame L Y D
  base u := u.b.arrow
  relates := FixedFrame.Relates K
  over h := h.1

section

private theorem mapMap {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (a : GL (Fin n) A) :
    map g (map f a) = map (g.comp f) a := rfl

private theorem pull_chart (f : LegMap W Z) (z : LocalShtukaChart Y D Z) :
    ∃ w : LocalShtukaChart Y D W, w.β = map (Y.pull f) z.β := by
  refine ⟨⟨map (Y.pull f) z.β, ?_, ?_⟩, rfl⟩
  · have h := congrArg (map (Y.pull f)) z.descent
    rw [map_mul, mapMap, Y.pull_coeff, mapMap, Y.pull_φ] at h
    exact h
  · intro V h l
    rw [mapMap (Y.pull f) (Y.expand W), Y.pull_expand]
    exact z.bound V h (l.arrow ≫ f.arrow)

private theorem specialize_pull (S : LocalShtukaSpace Y D K) (f : LegMap W Z)
    (u : FixedFrame L Y D W) (v : FixedFrame L Y D Z) (h : FixedFrame.Relates K f u v) :
    S.sht.obj.map f.arrow.op (S.point v.chart) = S.point u.chart := by
  obtain ⟨w, hw⟩ := pull_chart f v.chart
  rw [S.natural f w v.chart hw, S.orbit]
  obtain ⟨_, _, _, _, k, hk, hβ, _⟩ := h
  intro V hV l
  obtain ⟨t, ht⟩ := hk V hV l
  refine ⟨t, ?_⟩
  have eq := congrArg (map l.punct) hβ
  rw [map_mul, mapMap (algebraMap W.R W.K), l.square, ← mapMap, ht] at eq
  rw [Y.pull_expand, hw, ← mapMap, mapMap (Y.pull f), Y.pull_expand]
  exact eq.symm

end

/-- Paper: Complete Theorem IV.2.8.2.1 (sht:spacemap), p. 436. Gluing
and then framing defines a natural map to the space pulled back to Spd C.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem specializes (L : FixedLeg G x C) (S : LocalShtukaSpace Y D K) :
    ∃ sp : LegMapOver (fixedLegFunctor L Y D K) S.sht, ∀ (Z) (u : FixedFrame L Y D Z),
      sp.app u = S.point u.chart :=
  ⟨⟨fun {Z} (u : FixedFrame L Y D Z) => S.point u.chart,
     fun {_ _} f u v h => specialize_pull S f u v h⟩, fun _ _ => rfl⟩

/-- Paper: Complete IV.2.8.2.3, p. 436. The specialization with its given value on charts. -/
def fixedLegSpecialization (L : FixedLeg G x C) (S : LocalShtukaSpace Y D K) :
    LegMapOver (fixedLegFunctor L Y D K) S.sht := (specializes L S).choose

/-- Paper: Complete IV.2.8.2.3, p. 436. The map on a representative preserves T. -/
theorem fixedLegSpecialization_apply (S : LocalShtukaSpace Y D K) (u : FixedFrame L Y D Z) :
    (fixedLegSpecialization L S).app u = S.point u.chart := (specializes L S).choose_spec Z u

/-- Paper: Complete Theorem IV.2.8.2.1, p. 436. Forgetting level commutes with sp.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem specializes_level {K' : TateLevel p n} (S : LocalShtukaSpace Y D K)
    (S' : LocalShtukaSpace Y D K') (h : K.K ≤ K'.K) (u : FixedFrame L Y D Z) :
    (forgetTateLevel S S' h).choose.hom.app (op Z) ((fixedLegSpecialization L S).app u) =
      (fixedLegSpecialization L S').app u := by
  rw [fixedLegSpecialization_apply, fixedLegSpecialization_apply]
  exact (forgetTateLevel S S' h).choose_spec.1 Z u.chart


/-- Paper: Complete IV.2.8.2.5 (sht:liftmatrix), p. 436. The matrix on
the fixed punctured disc, with both invertible factors in the parameter ring. -/
@[expose] def liftedComparison (G : IntegralModel c) (x : PunctureIndex F H)
    {R : Type} [CommRing R] [Algebra (𝓞 F) R] (U V : GL (Fin n) R) (a : Fin n → ℤ) :
    GL (Fin n) (FixedPuncturedDisc G x.v x.w R (x.level + 1)) :=
  let ι := algebraMap (FixedDivisionDisc G x.v x.w R (x.level + 1))
    (FixedPuncturedDisc G x.v x.w R (x.level + 1))
  let k := ι.comp (FixedDivisionDisc.fromParam G x.v x.w R (x.level + 1))
  let z := (IsLocalization.Away.algebraMap_isUnit
    (S := FixedPuncturedDisc G x.v x.w R (x.level + 1))
    (fixedDivisionFactor G x.v x.w R (x.level + 1))).unit
  map k U * legDiagonal z a * map k V

/-- Paper: Complete IV.2.8.2.4, p. 436. δ is the image of z_j in R′. -/
@[expose] def DiscSubstitution.delta [Algebra (𝓞 F) Z.R] (e : DiscSubstitution L b) : Z.Kˣ :=
  Units.map e.away.toMonoidHom (IsLocalization.Away.algebraMap_isUnit (S := P'[Z.R])
    (fixedDivisionFactor G x.v x.w Z.R (j₊))).unit

/-- Paper: Complete IV.2.8.2.4, p. 436. The image of z_j generates the leg ideal. -/
theorem DiscSubstitution.parameter [Algebra (𝓞 F) Z.R] (e : DiscSubstitution L b) :
    ∃ d : Z.R, q[Z] d = e.delta.val ∧
      d = b.dR (C.plus (L.d.ε (j₊) (divisionFactorDisc G x.v x.w (𝓞 F) (j₊)))) ∧
      Ideal.span {d} = Ideal.span {Z.inc Z.ξ} := by
  let z := divisionFactorDisc G x.v x.w (𝓞 F) (j₊)
  let d := b.dR (C.plus (L.d.ε (j₊) z))
  have he : e.eps (j₊) (fixedDivisionFactor G x.v x.w Z.R (j₊)) = d :=
    RingHom.congr_fun (e.arithmetic (j₊)) z
  refine ⟨d, ?_, rfl, ?_⟩
  · rw [← he]
    rw [DiscSubstitution.delta, Units.coe_map, IsUnit.unit_spec]
    exact (RingHom.congr_fun e.extend (fixedDivisionFactor G x.v x.w Z.R (j₊))).symm
  · have h := congrArg (fun J => (J.map C.plus.toRingHom).map b.dR) (L.d.parameter (j₊))
    rw [periodPoint_leg_ideal, map_leg_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact h

section
private theorem diagonal_baseChange {R T : Type} [CommRing R] [CommRing T] (u : R →+* T)
    (z : Rˣ) (a : Fin n → ℤ) :
    map u (legDiagonal z a) = legDiagonal (Units.map u.toMonoidHom z) a := by
  apply Units.ext
  change (Matrix.diagonal fun i => (z ^ a i).val).map u =
    Matrix.diagonal fun i => ((Units.map u.toMonoidHom z) ^ a i).val
  rw [Matrix.diagonal_map (map_zero u)]
  congr 1
  funext i
  exact congrArg Units.val (map_zpow (Units.map u.toMonoidHom) z (a i))
end

/-- Paper: Complete IV.2.8.2.5, p. 436. Specialization recovers (IV.2.8.2.4)
for arbitrary integral exponents, even before passage to geometric points. -/
theorem liftmatrix [Algebra (𝓞 F) Z.R] (e : DiscSubstitution L b)
    (U V : GL (Fin n) Z.R) (a : Fin n → ℤ) :
    map e.away (liftedComparison G x U V a) =
      map q[Z] U * legDiagonal e.delta a * map q[Z] V := by
  let k := (algebraMap P⁺[Z.R,j₊] P'[Z.R]).comp (FixedDivisionDisc.fromParam G x.v x.w Z.R (j₊))
  have h : e.away.comp k = q[Z] := by
    dsimp only [k]
    rw [← RingHom.comp_assoc, e.extend, RingHom.comp_assoc, e.param, RingHom.comp_id]
  have hm (A : GL (Fin n) Z.R) : map e.away (map k A) = map q[Z] A := by
    exact congrArg (fun f => map f A) h
  dsimp only [liftedComparison]
  rw [map_mul, map_mul, diagonal_baseChange, hm, hm]
  rfl

/-- Paper: Complete IV.2.8.2.5, p. 436. One free global module with all
its comparison matrices given at once. -/
@[expose] def fixedMatrixFamily (G : IntegralModel c) {R : Type} [CommRing R]
    [Algebra (𝓞 F) R] (A : (fixedShtukaDiagram G R).GLProd n) : FixedShtuka.{0,0,0,0} G R n :=
  ((fixedShtukaDiagram G R).actionToModuli n).obj ⟨A⟩

/-- Paper: Complete IV.2.8.2.4–5, p. 436. One factorization and a lift
with identity at *every* other puncture. -/
@[expose] def FixedFrame.SingleLift (u : FixedFrame L Y D Z) : Prop :=
  letI := u.alg
  ∃ (a : Fin n → ℤ) (U V : GL (Fin n) Z.R) (A : D[Z.R].GLProd n),
    LegBound a D.μ ∧ map (Y.expand Z) u.chart.β =
      map q[Z] U * legDiagonal u.e.delta a * map q[Z] V ∧
    A x = liftedComparison G x U V a ∧ (∀ y, y ≠ x → A y = 1) ∧
    Nonempty (fixedMatrixFamily G A ⟶ u.X)

section

private theorem substitution_delta_associated [Algebra (𝓞 F) Z.R] (e : DiscSubstitution L b) :
    ∃ v : Z.Rˣ, Z.uniformizer = e.delta * Units.map q[Z].toMonoidHom v := by
  obtain ⟨d, hd, _, hi⟩ := e.parameter
  have hr : Z.inc Z.ξ ∣ d := Ideal.mem_span_singleton.mp (hi ▸ Ideal.mem_span_singleton_self d)
  have hs : d ∣ Z.inc Z.ξ :=
    Ideal.mem_span_singleton.mp (hi.symm ▸ Ideal.mem_span_singleton_self (Z.inc Z.ξ))
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  have hrs : r * s = 1 := Z.parameter.left (by
    calc
      Z.inc Z.ξ * (r * s) = d * s := by rw [← mul_assoc, ← hr]
      _ = Z.inc Z.ξ * 1 := by rw [← hs, mul_one])
  let v : Z.Rˣ := ⟨s, r, (mul_comm s r).trans hrs, hrs⟩
  refine ⟨v, Units.ext ?_⟩
  simp only [LegTest.uniformizer, IsUnit.unit_spec, Units.val_mul, Units.coe_map, ← hd]
  exact (congrArg q[Z] hs).trans (map_mul q[Z] d s)

private theorem diagonal_units_mul {T : Type} [CommRing T] (u v : Tˣ) (a : Fin n → ℤ) :
    legDiagonal (u * v) a = legDiagonal u a * legDiagonal v a := by
  apply Units.ext
  simp only [legDiagonal, Units.val_mul, mul_zpow, Matrix.diagonal_mul_diagonal]

private theorem matrix_map_pi {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (a : GL (Fin n) A) :
    (PullbackModule.mapEquiv f (GeneralLinearGroup.toLin a).toLinearEquiv).trans
        (PullbackModule.piEquiv f n) =
      (PullbackModule.piEquiv f n).trans (GeneralLinearGroup.toLin (map f a)).toLinearEquiv := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    PullbackModule.piEquiv_tmul, one_mul]
  funext i
  change f ((a.val *ᵥ m) i) = ((map f a).val *ᵥ fun j => f (m j)) i
  simp only [Matrix.mulVec, dotProduct, GeneralLinearGroup.map_apply, map_sum, map_mul]

private theorem punctured_frame_pi {A R T Q : Type} [CommRing A] [CommRing R] [CommRing T]
    [CommRing Q] (f : A →+* R) (k : T →+* Q) {i : A →+* T} {q : R →+* Q}
    (h : k.comp i = q.comp f) :
    ((puncturedPullbackEquiv f k h).trans (PullbackModule.mapEquiv k (PullbackModule.piEquiv i n))).trans
        (PullbackModule.piEquiv k n) =
      (PullbackModule.mapEquiv q (PullbackModule.piEquiv f n)).trans (PullbackModule.piEquiv q n) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  induction m using PullbackModule.inductionOn with
  | tmul r m =>
    funext j
    simp only [puncturedPullbackEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul,
      PullbackModule.mapEquiv_tmul, PullbackModule.piEquiv_tmul, one_mul, map_mul]
    rw [← RingHom.comp_apply k i, h, RingHom.comp_apply]
  | add m m' hm hm' =>
    rw [PullbackModule.tmul_add, map_add, map_add, hm, hm']

private theorem pull_matrix_trans {T Q M N U : Type} [CommRing T] [CommRing Q]
    [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] [AddCommGroup U] [Module T U]
    (k : T →+* Q) (e : M ≃ₗ[T] N) (d : N ≃ₗ[T] U) :
    PullbackModule.mapEquiv k (e.trans d) =
      (PullbackModule.mapEquiv k e).trans (PullbackModule.mapEquiv k d) := by
  apply LinearEquiv.toLinearMap_injective
  simp only [LinearEquiv.coe_trans, PullbackModule.mapEquiv_toLinearMap, PullbackModule.map_comp]

private theorem pull_matrix_symm {T Q M N : Type} [CommRing T] [CommRing Q]
    [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (k : T →+* Q) (e : M ≃ₗ[T] N) :
    PullbackModule.mapEquiv k e.symm = (PullbackModule.mapEquiv k e).symm := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  simp only [LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_tmul,
    PullbackModule.mapEquiv_symm_tmul]

private theorem matrix_frame_glue {A R T Q : Type} [CommRing A] [CommRing R] [CommRing T]
    [CommRing Q] (s t : A →+* R) (k : T →+* Q) {i j : A →+* T} {q : R →+* Q}
    (hs : k.comp i = q.comp s) (ht : k.comp j = q.comp t) (a : GL (Fin n) T)
    (m : PullbackModule q (PullbackModule s (Fin n → A))) :
    let cmp := ((puncturedPullbackEquiv s k hs).trans
      (PullbackModule.mapEquiv k (((PullbackModule.piEquiv i n).trans
        (GeneralLinearGroup.toLin a).toLinearEquiv).trans (PullbackModule.piEquiv j n).symm))).trans
      (puncturedPullbackEquiv t k ht).symm
    (GeneralLinearGroup.toLin (map k a)).toLinearEquiv
        (PullbackModule.piEquiv q n (PullbackModule.mapEquiv q (PullbackModule.piEquiv s n) m)) =
      PullbackModule.piEquiv q n (PullbackModule.mapEquiv q (PullbackModule.piEquiv t n) (cmp m)) := by
  intro cmp
  have hsrc := congrArg (fun f : _ ≃ₗ[Q] _ => f m) (punctured_frame_pi (n := n) s k hs)
  have htgt := congrArg (fun f : _ ≃ₗ[Q] _ => f (cmp m)) (punctured_frame_pi (n := n) t k ht)
  simp only [LinearEquiv.trans_apply] at hsrc htgt
  rw [← hsrc, ← htgt]
  simp only [cmp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    pull_matrix_trans, pull_matrix_symm]
  have h := congrArg (fun f : _ ≃ₗ[Q] _ =>
    f (PullbackModule.mapEquiv k (PullbackModule.piEquiv i n) (puncturedPullbackEquiv s k hs m)))
    (matrix_map_pi k a)
  simpa only [LinearEquiv.trans_apply] using h.symm

private theorem fixed_frame_of_factorization (b : LegMap Z C.test) [Algebra (𝓞 F) Z.R]
    (e : DiscSubstitution L b) (chart : LocalShtukaChart Y D Z) (a : Fin n → ℤ)
    (U V : GL (Fin n) Z.R) (ha : LegBound a D.μ)
    (hβ : map (Y.expand Z) chart.β = map q[Z] U * legDiagonal e.delta a * map q[Z] V) :
    ∃ u : FixedFrame L Y D Z, u.b = b ∧ u.SingleLift ∧ u.chart = chart := by
  classical
  let A : D[Z.R].GLProd n := fun y =>
    if h : y = x then h.symm ▸ liftedComparison G x U V a else 1
  have hx : A x = liftedComparison G x U V a := dite_eq_left rfl
  refine ⟨⟨b, e, fixedMatrixFamily G A, PullbackModule.piEquiv _ n,
    PullbackModule.piEquiv _ n, chart, ?_⟩, rfl, ?_, rfl⟩
  · have eq : map e.away (A x) = map (Y.expand Z) chart.β := by rw [hx, liftmatrix, hβ]
    intro m
    rw [← eq]
    exact matrix_frame_glue _ _ e.away e.src e.tgt (A x) m
  · exact ⟨a, U, V, A, ha, hβ, hx, fun y hy => dite_eq_right hy, ⟨𝟙 _⟩⟩

end

/-- Paper: Complete Theorem IV.2.8.2.1, p. 436. Without extra conditions
at x, with trivial comparisons allowed elsewhere, every geometric point
including its lattice is attained by a single-divisor lift.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem specializes_geometric (L : FixedLeg G x C) (S : LocalShtukaSpace Y D K)
    (full : K.K = ⊤) (b : LegMap Z C.test) (h : Z.Geometric) (z : S.sht.obj.obj (op Z)) :
    ∃ u : FixedFrame L Y D Z, u.b = b ∧ u.SingleLift ∧
      (fixedLegSpecialization L S).app u = z := by
  obtain ⟨chart, hchart⟩ := S.geometric h z
  let := (b.dR.comp (C.plus.toRingHom.comp L.coeff)).toAlgebra
  obtain ⟨⟨e⟩, _⟩ := discSubstitution_exists L b rfl
  obtain ⟨a, U, V, ha, hβ⟩ := chart.bound Z h (𝟙 Z)
  rw [show LegMap.punct (𝟙 Z) = RingHom.id Z.K from rfl,
    GeneralLinearGroup.map_id, MonoidHom.id_apply] at hβ
  obtain ⟨v, hv⟩ := substitution_delta_associated e
  rw [hv, diagonal_units_mul, ← diagonal_baseChange] at hβ
  obtain ⟨u, hu, hlift, hc⟩ := fixed_frame_of_factorization b e chart a U
    (legDiagonal v a * V) ha (by simpa only [map_mul, mul_assoc] using hβ)
  exact ⟨u, hu, hlift, by rw [fixedLegSpecialization_apply, hc, hchart]⟩

section

private theorem minuscule_chart_factorization (chart : LocalShtukaChart Y D Z) (c : ℤ)
    (h : ∀ i, D.μ i = c ∨ D.μ i = c + 1) :
    ∃ V : Sieve Z, V ∈ Y.v Z ∧ ∀ (W : LegTest p) (f : LegMap W Z), V f.arrow →
      ∃ U V : GL (Fin n) W.R, map (f.punct.comp (Y.expand Z)) chart.β =
        map q[W] U * legDiagonal W.uniformizer D.μ * map q[W] V := by
  obtain ⟨V, hV, hf⟩ := boundedModification_minuscule_factorization Y.toLegSite
    (map (Y.expand Z) chart.β) D.μ D.dominant c h chart.bound
  exact ⟨V, hV, fun W f hf' => by simpa only [mapMap] using hf W f hf'⟩

end

/-- Paper: Complete Theorem IV.2.8.2.1, p. 437. After removing the common
shift c, the image is locally the preimage of a direct summand modulo ξ
(Caraiani–Scholze, in Scholze–Weinstein, Proposition 19.4.2). -/
theorem minuscule_flag (z : LocalShtukaChart Y D Z)
    (c : ℤ) (h : ∀ i, D.μ i = c ∨ D.μ i = c + 1) :
    ∃ V : Sieve Z, V ∈ Y.v Z ∧ ∀ (W : LegTest p) (f : LegMap W Z), V f.arrow →
      let Q := W.R ⧸ Ideal.span {W.inc W.ξ}
      let red := Ideal.Quotient.mk (Ideal.span {W.inc W.ξ})
      let B := (GeneralLinearGroup.toLin (map (f.punct.comp (Y.expand Z)) z.β)).toLinearEquiv
      ∃ N : Submodule Q (Fin n → Q), IsComplemented N ∧
        ∀ y : Fin n → W.K, (∃ x : Fin n → W.R, y = (W.uniformizer ^ (-c)).val • B (q[W] ∘ x)) ↔
          ∃ x : Fin n → W.R, y = q[W] ∘ x ∧ red ∘ x ∈ N := by
  obtain ⟨V, hV, hf⟩ := boundedModification_minuscule_flag Y.toLegSite
    (map (Y.expand Z) z.β) D.μ D.dominant c h z.bound
  refine ⟨V, hV, fun W f hf' => ?_⟩
  obtain ⟨N, hN, hmem⟩ := hf W f hf'
  have hlin (v : Fin n → W.K) :
      (GeneralLinearGroup.toLin (map (f.punct.comp (Y.expand Z)) z.β)).toLinearEquiv v =
        (map (f.punct.comp (Y.expand Z)) z.β).val *ᵥ v := rfl
  exact ⟨N, hN, fun y => by simpa only [mapMap, hlin] using hmem y⟩

/-- Paper: Complete Theorem IV.2.8.2.1, p. 437. Lifting an adapted basis
in the ξ-complete period ring yields the local single-divisor factorization.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem minuscule_lift (L : FixedLeg G x C) (S : LocalShtukaSpace Y D K)
    (full : K.K = ⊤) (h : LegMinuscule D.μ) (b : LegMap Z C.test) (z : S.sht.obj.obj (op Z)) :
    ∃ V : Sieve Z, V ∈ Y.v Z ∧ ∀ (W : LegTest p) (f : LegMap W Z), V f.arrow →
      ∃ u : FixedFrame L Y D W, u.b.arrow = f.arrow ≫ b.arrow ∧ u.SingleLift ∧
        (fixedLegSpecialization L S).app u = S.sht.obj.map f.arrow.op z := by
  obtain ⟨c, hc⟩ := h.2
  obtain ⟨V, hV, hchart⟩ := S.localCharts z
  let chart {W : LegTest p} (f : W ⟶ Z) (hf : V f) := (hchart f hf).choose
  have hpoint {W : LegTest p} (f : W ⟶ Z) (hf : V f) :
      S.point (chart f hf) = S.sht.obj.map f.op z := (hchart f hf).choose_spec
  let R {W : LegTest p} {f : W ⟶ Z} (hf : V f) :=
    (minuscule_chart_factorization (chart f hf) c hc).choose
  have hR {W : LegTest p} {f : W ⟶ Z} (hf : V f) : R hf ∈ Y.v W :=
    (minuscule_chart_factorization (chart f hf) c hc).choose_spec.1
  refine ⟨Sieve.bind V (@R), Y.v.bind_covering (R := @R) hV (fun _ _ H => hR H), ?_⟩
  intro W f hf
  obtain ⟨T, k, g, hg, hk, hcomp⟩ := hf
  obtain ⟨U, V, hβ⟩ := (minuscule_chart_factorization (chart g hg) c hc).choose_spec.2 W k hk
  obtain ⟨w, hw⟩ := pull_chart k (chart g hg)
  have he : map (Y.expand W) w.β =
      map q[W] U * legDiagonal W.uniformizer D.μ * map q[W] V := by
    rw [hw, mapMap, Y.pull_expand]
    exact hβ
  let b' : LegMap W C.test := f.arrow ≫ b.arrow
  let := (b'.dR.comp (C.plus.toRingHom.comp L.coeff)).toAlgebra
  obtain ⟨⟨e⟩, _⟩ := discSubstitution_exists L b' rfl
  obtain ⟨v, hv⟩ := substitution_delta_associated e
  rw [hv, diagonal_units_mul, ← diagonal_baseChange] at he
  obtain ⟨u, hu, hlift, hchart'⟩ := fixed_frame_of_factorization b' e w D.μ U
    (legDiagonal v D.μ * V) (LegBound.refl D.dominant)
    (by simpa only [map_mul, mul_assoc] using he)
  refine ⟨u, hu ▸ rfl, hlift, ?_⟩
  rw [fixedLegSpecialization_apply, hchart', ← S.natural k w (chart g hg) hw,
    hpoint g hg]
  change (S.sht.obj.map g.op ≫ S.sht.obj.map k.op) z = _
  rw [← Functor.map_comp, ← op_comp, hcomp]

/-- Paper: Complete Theorem IV.2.8.2.1, p. 436. Local surjectivity for
the v-topology over Spd C for every minuscule bound.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem specializes_minuscule (L : FixedLeg G x C) (S : LocalShtukaSpace Y D K)
    (full : K.K = ⊤) (h : LegMinuscule D.μ) :
    (fixedLegSpecialization L S).LocallySurjective := by
  intro Z b z
  obtain ⟨V, hv, lift⟩ := minuscule_lift L S full h b z
  refine ⟨V, hv, fun W f hf => ?_⟩
  obtain ⟨u, hu, _, he⟩ := lift W f hf
  exact ⟨u, hu, he⟩


section Simultaneous

variable {I : Type} [Fintype I]

/-- Paper: Complete Corollary IV.2.8.2.2 (sht:simultaneous), p. 437.
The affine product of pairs of GL_n, specified by its coordinate algebra's
universal property. The fibre condition tests every field over A. -/
structure MatrixParameters (A I : Type) [CommRing A] [Fintype I] (n : ℕ) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra A R]
  U : I → GL (Fin n) R
  V : I → GL (Fin n) R
  universal {B : Type} [CommRing B] [Algebra A B] (u v : I → GL (Fin n) B) :
    ∃! f : R →ₐ[A] B, ∀ i, map f.toRingHom (U i) = u i ∧ map f.toRingHom (V i) = v i
  smooth : Algebra.Smooth A R
  finiteType : Algebra.FiniteType A R
  fibres (k : Type) [Field k] [Algebra A k] : IsDomain (k ⊗[A] R)

attribute [instance] MatrixParameters.ring MatrixParameters.alg

/-- Paper: Complete Corollary IV.2.8.2.2, p. 437. Evaluate one pair at
the given matrices and every other pair at the identity. -/
theorem MatrixParameters.evaluate {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (M : MatrixParameters A I n) (i : I) (U V : GL (Fin n) B) :
    ∃ f : M.R →ₐ[A] B, map f.toRingHom (M.U i) = U ∧ map f.toRingHom (M.V i) = V ∧
      ∀ j, j ≠ i → map f.toRingHom (M.U j) = 1 ∧ map f.toRingHom (M.V j) = 1 := by
  classical
  obtain ⟨f, h, _⟩ := M.universal (fun j => if j = i then U else 1)
    (fun j => if j = i then V else 1)
  exact ⟨f, by simpa only [ite_true, eq_self] using (h i).1, by simpa only [ite_true, eq_self] using (h i).2,
    fun j hj => by simpa only [ite_eq_right hj] using h j⟩

/-- Paper: Complete Corollary IV.2.8.2.2, p. 437. One prescribed geometric
point. Only the global data and rank are common to the entire collection. -/
structure PrescribedLeg (G : IntegralModel c) (n : ℕ) (x : PunctureIndex F H) where
  p : ℕ
  [prime : Fact p.Prime]
  periods : DeRhamPeriods p
  base : PeriodPoint periods
  leg : FixedLeg G x base
  curve : LegCurve p
  datum : ShtukaDatum p n
  level : TateLevel p n
  full : level.K = ⊤
  space : LocalShtukaSpace curve datum level
  test : LegTest p
  geometric : test.Geometric
  b : LegMap test base.test
  z : space.sht.obj.obj (op test)

attribute [instance] PrescribedLeg.prime

/-- Paper: Complete Corollary IV.2.8.2.2, p. 437. Recovery by actual
parameter change from one fixed-disc family, including frames, exponents,
the chosen pair and the identity values of all remaining pairs. -/
@[expose] def PrescribedLeg.Realized (z : PrescribedLeg G n x)
    (M : MatrixParameters (𝓞 F) I n) (A : D[M.R].GLProd n) (i : I) (a : Fin n → ℤ) : Prop :=
  ∃ u : FixedFrame z.leg z.curve z.datum z.test,
    letI := u.alg
    u.b = z.b ∧ (fixedLegSpecialization z.leg z.space).app u = z.z ∧ LegBound a z.datum.μ ∧
    ∃ f : M.R →ₐ[𝓞 F] z.test.R,
      Nonempty ((FixedShtuka.pullback G f n).obj (fixedMatrixFamily G A) ⟶ u.X) ∧
      (∀ j, j ≠ i → map f.toRingHom (M.U j) = 1 ∧ map f.toRingHom (M.V j) = 1) ∧
      map (z.curve.expand z.test) u.chart.β =
        map ((algebraMap z.test.R z.test.K).comp f.toRingHom) (M.U i) *
        legDiagonal u.e.delta a * map ((algebraMap z.test.R z.test.K).comp f.toRingHom) (M.V i)

section

-- The identity tuple gives a point on each fibre, so the product of determinants
-- stays nonzero after base change to the field.
private theorem parameter_fibre {A σ : Type} [CommRing A] (d : MvPolynomial σ A)
    (k : Type) [Field k] [Algebra A k] (f : Localization.Away d →ₐ[A] k) :
    IsDomain (k ⊗[A] Localization.Away d) := by
  let P := MvPolynomial σ A
  have : IsDomain (k ⊗[A] P) :=
    (MvPolynomial.scalarRTensorAlgEquiv (R := A) (N := k) (σ := σ)).toRingEquiv.isDomain_iff.mpr
      inferInstance
  let g := f.comp (IsScalarTower.toAlgHom A P (Localization.Away d))
  have hd : g d ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map f).ne_zero
  have hn : (1 : k) ⊗ₜ[A] d ≠ 0 := by
    intro h
    have he := congrArg (Algebra.TensorProduct.lift (AlgHom.id A k) g
      (fun _ _ => mul_comm _ _)) h
    rw [map_zero] at he
    exact hd ((one_mul (g d)).symm.trans he)
  exact (IsLocalization.Away.tensorProductEquivTMulRight A k d
    (Localization.Away d)).toRingEquiv.isDomain_iff.mpr (Localization.Away.isDomain hn)

private theorem parameter_evaluate {A B J : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype J] (u : J → GL (Fin n) B)
    (X : J → Matrix (Fin n) (Fin n) (MvPolynomial (J × Fin n × Fin n) A))
    (hx : ∀ j a b, X j a b = MvPolynomial.X (j, a, b))
    (d : MvPolynomial (J × Fin n × Fin n) A) (hd : d = ∏ j, (X j).det)
    (U : J → GL (Fin n) (Localization.Away d))
    (hU : ∀ j a b, (U j).val a b = algebraMap _ _ (X j a b)) :
    ∃! f : Localization.Away d →ₐ[A] B, ∀ j, map f.toRingHom (U j) = u j := by
  let P := MvPolynomial (J × Fin n × Fin n) A
  let g : P →ₐ[A] B := MvPolynomial.aeval (fun t => (u t.1).val t.2.1 t.2.2)
  have hg (j a b) : g (X j a b) = (u j).val a b := by
    rw [hx]
    exact MvPolynomial.aeval_X _ _
  have hdet (j : J) : g (X j).det = (GeneralLinearGroup.det (u j)).val := by
    have he : g.toRingHom.mapMatrix (X j) = (u j).val := Matrix.ext (hg j)
    exact (g.toRingHom.map_det (X j)).trans (congrArg Matrix.det he)
  have hu : IsUnit (g d) := by
    rw [hd, map_prod]
    refine ⟨∏ j, GeneralLinearGroup.det (u j), ?_⟩
    rw [Units.coe_prod]
    exact Finset.prod_congr rfl fun j _ => (hdet j).symm
  let f : Localization.Away d →ₐ[A] B := IsLocalization.Away.liftAlgHom d hu
  have hf (a : P) : f (algebraMap P _ a) = g a :=
    IsLocalization.Away.lift_eq d (g := g.toRingHom) hu a
  refine ⟨f, ?_, ?_⟩
  · intro j
    apply Units.ext
    ext a b
    rw [GeneralLinearGroup.map_apply, hU]
    exact (hf _).trans (hg j a b)
  · intro l hl
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    apply MvPolynomial.algHom_ext
    rintro ⟨j, a, b⟩
    rw [← hx]
    have he := congrArg (fun v : GL (Fin n) B => v.val a b) (hl j)
    simp only [GeneralLinearGroup.map_apply, hU] at he
    exact he.trans ((hg j a b).symm.trans (hf _).symm)

-- Index the two independent matrices at each puncture by the two values of Bool.
private theorem matrix_parameters (A : Type) [CommRing A] (I : Type) [Fintype I] (n : ℕ) :
    Nonempty (MatrixParameters A I n) := by
  let P := MvPolynomial ((I × Bool) × Fin n × Fin n) A
  let X (j : I × Bool) : Matrix (Fin n) (Fin n) P :=
    Matrix.of fun a b => MvPolynomial.X (j, a, b)
  let d := ∏ j, (X j).det
  let R := Localization.Away d
  let ι := algebraMap P R
  have h (j) : IsUnit (ι.mapMatrix (X j)).det := by
    rw [← RingHom.map_det]
    exact IsLocalization.Away.isUnit_of_dvd d
      (Finset.dvd_prod_of_mem (fun j => (X j).det) (Finset.mem_univ j))
  let U (j) := GeneralLinearGroup.mk'' (ι.mapMatrix (X j)) (h j)
  have univ {B : Type} [CommRing B] [Algebra A B] (u : I × Bool → GL (Fin n) B) :
      ∃! f : R →ₐ[A] B, ∀ j, map f.toRingHom (U j) = u j :=
    parameter_evaluate u X (fun _ _ _ => rfl) d rfl U (fun _ _ _ => rfl)
  have : Algebra.Smooth A P := {}
  have : Algebra.Smooth P R := Algebra.Smooth.of_isLocalization_Away d
  have hs : Algebra.Smooth A R := Algebra.Smooth.comp A P R
  refine ⟨⟨R, fun i => U (i, false), fun i => U (i, true), ?_, hs, inferInstance, ?_⟩⟩
  · intro B _ _ u v
    obtain ⟨f, hf, huniq⟩ := univ (fun j => if j.2 then v j.1 else u j.1)
    refine ⟨f, fun i => ⟨hf (i, false), hf (i, true)⟩, fun l hl => huniq l ?_⟩
    rintro ⟨i, _ | _⟩
    · exact (hl i).1
    · exact (hl i).2
  · intro k _ _
    exact parameter_fibre d k (univ (fun _ => (1 : GL (Fin n) k))).choose

end

section

private theorem comparison_change {A R T Q : Type} [CommRing A] [CommRing R] [CommRing T]
    [CommRing Q] (f : A →+* R) (k : T →+* Q) {i j : A →+* T} {s t : R →+* Q}
    (hi : k.comp i = t.comp f) (hj : k.comp j = s.comp f) (a : GL (Fin n) T) :
    (PullbackModule.mapEquiv s (PullbackModule.piEquiv f n)).trans
        (((PullbackModule.piEquiv s n).trans (GeneralLinearGroup.toLin (map k a)).toLinearEquiv).trans
          (PullbackModule.piEquiv t n).symm) =
      (pushforwardComp f k hi hj (((PullbackModule.piEquiv j n).trans
        (GeneralLinearGroup.toLin a).toLinearEquiv).trans (PullbackModule.piEquiv i n).symm)).trans
          (PullbackModule.mapEquiv t (PullbackModule.piEquiv f n)) := by
  let α := ((PullbackModule.piEquiv j n).trans (GeneralLinearGroup.toLin a).toLinearEquiv).trans
    (PullbackModule.piEquiv i n).symm
  let cmp := ((puncturedPullbackEquiv f k hj).trans (PullbackModule.mapEquiv k α)).trans
    (puncturedPullbackEquiv f k hi).symm
  have he : pushforwardComp f k hi hj α = cmp := by
    simp only [cmp, pushforwardComp, puncturedPullbackEquiv, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, PullbackModule.congr_symm]
    rfl
  apply LinearEquiv.ext
  intro m
  apply (PullbackModule.piEquiv t n).injective
  have hsrc := congrArg (fun e : _ ≃ₗ[Q] _ => e m) (punctured_frame_pi (n := n) f k hj)
  have htgt := congrArg (fun e : _ ≃ₗ[Q] _ => e (cmp m)) (punctured_frame_pi (n := n) f k hi)
  simp only [LinearEquiv.trans_apply] at hsrc htgt
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [he, ← hsrc, ← htgt]
  simp only [cmp, α, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    pull_matrix_trans, pull_matrix_symm]
  have h := congrArg (fun e : _ ≃ₗ[Q] _ =>
    e (PullbackModule.mapEquiv k (PullbackModule.piEquiv j n) (puncturedPullbackEquiv f k hj m)))
    (matrix_map_pi k a)
  simpa only [LinearEquiv.trans_apply] using h.symm

private theorem family_change {R T : Type} [CommRing R] [CommRing T]
    [Algebra (𝓞 F) R] [Algebra (𝓞 F) T] (f : R →ₐ[𝓞 F] T) (A : D[R].GLProd n) :
    Nonempty ((FixedShtuka.pullback G f n).obj (fixedMatrixFamily G A) ⟶
      fixedMatrixFamily G (fun y =>
        map (FixedPuncturedDisc.baseChange G y.v y.w R (y.level + 1) f) (A y))) := by
  refine ⟨⟨PullbackModule.piEquiv (FixedGlobalDisc.baseChange F H f) n, ?_⟩⟩
  apply PiGroupoid.Hom.ext
  intro y
  exact comparison_change (FixedGlobalDisc.baseChange F H f)
    (FixedPuncturedDisc.baseChange G y.v y.w R (y.level + 1) f)
    (fixedPuncturedDisc_baseChange_comm_i G f y)
    (fixedPuncturedDisc_baseChange_comm_s G f y) (A y)

private theorem lifted_change {R T : Type} [CommRing R] [CommRing T]
    [Algebra (𝓞 F) R] [Algebra (𝓞 F) T] (f : R →ₐ[𝓞 F] T) (U V : GL (Fin n) R)
    (a : Fin n → ℤ) :
    map (FixedPuncturedDisc.baseChange G x.v x.w R (j₊) f) (liftedComparison G x U V a) =
      liftedComparison G x (map f.toRingHom U) (map f.toRingHom V) a := by
  let k := FixedPuncturedDisc.baseChange G x.v x.w R (j₊) f
  let r := (algebraMap P⁺[R,j₊] P'[R]).comp (FixedDivisionDisc.fromParam G x.v x.w R (j₊))
  let t := (algebraMap P⁺[T,j₊] P'[T]).comp (FixedDivisionDisc.fromParam G x.v x.w T (j₊))
  have hp : k.comp r = t.comp f.toRingHom := by
    apply RingHom.ext
    intro b
    dsimp only [k, r, t, RingHom.comp_apply]
    rw [FixedPuncturedDisc.baseChange_algebraMap]
    apply congrArg (algebraMap P⁺[T,j₊] P'[T])
    apply (FixedDivisionDisc.isRingTowerLimit G x.v x.w T (j₊)).ext
    intro m
    rw [FixedDivisionDisc.π_baseChange, FixedDivisionDisc.π_fromParam,
      FixedDivisionDisc.π_fromParam, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hz : FixedDivisionDisc.baseChange G x.v x.w R (j₊) f
      (fixedDivisionFactor G x.v x.w R (j₊)) = fixedDivisionFactor G x.v x.w T (j₊) := by
    apply (FixedDivisionDisc.isRingTowerLimit G x.v x.w T (j₊)).ext
    intro m
    rw [FixedDivisionDisc.π_baseChange, fixedDivisionFactor, fixedDivisionFactor,
      FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromBase,
      Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hm (B : GL (Fin n) R) : map k (map r B) = map t (map f.toRingHom B) :=
    congrArg (fun l => map l B) hp
  dsimp only [liftedComparison]
  rw [map_mul, map_mul, diagonal_baseChange, hm, hm]
  congr 3
  apply Units.ext
  rw [Units.coe_map, IsUnit.unit_spec, IsUnit.unit_spec]
  exact (FixedPuncturedDisc.baseChange_algebraMap G x.v x.w R (j₊) f _).trans
    (congrArg (algebraMap P⁺[T,j₊] P'[T]) hz)

private theorem prescribed_exponent (z : PrescribedLeg G n x) (M : MatrixParameters (𝓞 F) I n)
    (i : I) : ∃ a : Fin n → ℤ, ∀ A : D[M.R].GLProd n,
      A x = liftedComparison G x (M.U i) (M.V i) a → z.Realized M A i a := by
  obtain ⟨u, hb, hlift, hu⟩ := specializes_geometric z.leg z.space z.full z.b z.geometric z.z
  let := u.alg
  obtain ⟨a, U, V, _, ha, hβ, _⟩ := hlift
  obtain ⟨f, hU, hV, hrest⟩ := M.evaluate i U V
  refine ⟨a, fun A hA => ?_⟩
  -- Keep the entire specialized family. At the other prescribed punctures the
  -- two parameter matrices become identities, but the diagonal powers remain.
  let B : D[z.test.R].GLProd n := fun y =>
    map (FixedPuncturedDisc.baseChange G y.v y.w M.R (y.level + 1) f) (A y)
  have hB : B x = liftedComparison G x U V a := by
    dsimp only [B]
    rw [hA, lifted_change, hU, hV]
  let w : FixedFrame z.leg z.curve z.datum z.test :=
    ⟨u.b, u.e, fixedMatrixFamily G B, PullbackModule.piEquiv _ n, PullbackModule.piEquiv _ n,
      u.chart, by
        have heq : map u.e.away (B x) = map (z.curve.expand z.test) u.chart.β := by
          rw [hB, liftmatrix, hβ]
        intro m
        rw [← heq]
        exact matrix_frame_glue _ _ u.e.away u.e.src u.e.tgt (B x) m⟩
  refine ⟨w, hb, ?_, ha, f, family_change f A, hrest, ?_⟩
  · rw [fixedLegSpecialization_apply] at hu ⊢
    exact hu
  · rw [← mapMap, ← mapMap f.toRingHom, hU, hV]
    exact hβ

end

/-- Paper: Complete Corollary IV.2.8.2.2 (sht:simultaneous), p. 437.
A single smooth affine family realizes all the points, even over different
rational primes. The comparison is the identity outside the prescribed set.
Deviation: Uses the accepted stand-in `LocalShtukaSpace` (`Masullo.PartIV.Shtukas.LocalShtukaSpace`, Ruling C) axiomatizing Scholze–Weinstein local shtuka spaces `Sht_{G,b,μ,K}` via the `LegCurve`/`LegSite` interface rather than constructing them as v-sheaves/diamonds natively. -/
theorem simultaneous_specialization (xs : I → PunctureIndex F H) (distinct : Function.Injective xs)
    (z : ∀ i, PrescribedLeg G n (xs i)) :
    ∃ (M : MatrixParameters (𝓞 F) I n) (A : D[M.R].GLProd n) (a : I → Fin n → ℤ),
      (∀ i, A (xs i) = liftedComparison G (xs i) (M.U i) (M.V i) (a i)) ∧
      (∀ y, y ∉ Set.range xs → A y = 1) ∧ ∀ i, (z i).Realized M A i (a i) := by
  classical
  obtain ⟨M⟩ := matrix_parameters (𝓞 F) I n
  choose a ha using fun i => prescribed_exponent (z i) M i
  let A : D[M.R].GLProd n := fun y =>
    if h : y ∈ Set.range xs then
      liftedComparison G y (M.U h.choose) (M.V h.choose) (a h.choose)
    else 1
  have hx (i : I) : A (xs i) = liftedComparison G (xs i) (M.U i) (M.V i) (a i) := by
    have hi : xs i ∈ Set.range xs := ⟨i, rfl⟩
    dsimp only [A]
    rw [dite_eq_left hi, distinct hi.choose_spec]
  exact ⟨M, A, a, hx, fun y hy => dite_eq_right hy, fun i => ha i A (hx i)⟩

end Simultaneous

end Masullo.PartIV.Shtukas
