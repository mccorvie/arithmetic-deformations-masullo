module

public import Masullo.PartIV.Chapter2.ModuliGroupoid
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Masullo.PartIV.Chapter2.ModuliDescent_Imports

/-! Complete Part IV, Chapter 2, §IV.2.2.2, Proposition IV.2.2.2.2 ("Descent of the moduli functor",
`sht:descent`, pp. 414–415) and equation (IV.2.2.2.2) (`sht:equal`):
* Faithfully flat descent pair `R' ⊗_R R'` and triple `R' ⊗_R R' ⊗_R R'` with the canonical
  projection maps `p₁, p₂` and `p₁₂, p₁₃, p₂₃`.
* The equalizer exact sequence (IV.2.2.2.2) `0 → C(R) → C(R') → C(R' ⊗_R R')` for `S_R`, `V_{w,R}`,
  `D_{w,R}`, `U_{w,R}`, the quotients `D_{w,R} / (d_{v,j}^n)` (together with their explicit freeness
  over `V_{w,R}` on `{1, h, ..., h^{n Q_v^{j-1}(Q_v - 1) - 1}}`, pp. 414–415), `P^+_{w,j,R}`, and
  `P_{w,j,R}`.
* Descent data with cocycle condition over `R' ⊗_R R' ⊗_R R'` and the fpqc stack property on affine
  `A`-schemes (zero ring, finite products, and faithfully flat descent of isomorphisms and objects)
  for both `Sht_{G,r}` and `Sht^{ad}_{G,r}`. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Faithfully flat descent pair and triple (`R' ⊗_R R'` and `R' ⊗_R R' ⊗_R R'`) -/

section DescentRings

variable {F : Type*} [Field F] [NumberField F]

/-- The fibre-product ring `R' ⊗_R R'` for a morphism `R → R'` of `A = 𝓞 F`-algebras, wrapped
as a `def` so its `A`-algebra structure is diamond-free. -/
@[expose] def DescentPair (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] : Type _ :=
  R' ⊗[R] R'

instance instCommRingDescentPair (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] :
    CommRing (DescentPair R R') :=
  inferInstanceAs (CommRing (R' ⊗[R] R'))

instance instAlgebraDescentPair (R R' : Type*) [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [Algebra R R'] [IsScalarTower (𝓞 F) R R'] :
    Algebra (𝓞 F) (DescentPair R R') :=
  ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')).toRingHom.comp
    (algebraMap (𝓞 F) R')).toAlgebra

/-- The triple fibre-product ring `R' ⊗_R (R' ⊗_R R')` for the descent cocycle condition. -/
@[expose] def DescentTriple (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] : Type _ :=
  R' ⊗[R] (R' ⊗[R] R')

instance instCommRingDescentTriple (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] :
    CommRing (DescentTriple R R') :=
  inferInstanceAs (CommRing (R' ⊗[R] (R' ⊗[R] R')))

instance instAlgebraDescentTriple (R R' : Type*) [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [Algebra R R'] [IsScalarTower (𝓞 F) R R'] :
    Algebra (𝓞 F) (DescentTriple R R') :=
  ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R' ⊗[R] R')).toRingHom.comp
    (algebraMap (𝓞 F) R')).toAlgebra

section DescentMaps
variable (F) (R R' : Type*) [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
variable [Algebra R R'] [IsScalarTower (𝓞 F) R R']

/-- The structural `A`-algebra homomorphism `R →ₐ[A] R'`. -/
@[expose] def descentMap : R →ₐ[𝓞 F] R' :=
  IsScalarTower.toAlgHom (𝓞 F) R R'

/-- First projection `p₁ : R' →ₐ[A] R' ⊗_R R'`, `x ↦ x ⊗ 1`. -/
@[expose] def descentP1 : R' →ₐ[𝓞 F] DescentPair R R' where
  toRingHom := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')).toRingHom
  commutes' _ := rfl

/-- Second projection `p₂ : R' →ₐ[A] R' ⊗_R R'`, `x ↦ 1 ⊗ x`. -/
@[expose] def descentP2 : R' →ₐ[𝓞 F] DescentPair R R' where
  toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')).toRingHom
  commutes' a := by
    change (1 : R') ⊗ₜ[R] (algebraMap (𝓞 F) R' a) = (algebraMap (𝓞 F) R' a) ⊗ₜ[R] (1 : R')
    rw [IsScalarTower.algebraMap_apply (𝓞 F) R R' a, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Projection `p₁₂ : R' ⊗_R R' →ₐ[A] R' ⊗_R (R' ⊗_R R')`, `x ⊗ y ↦ x ⊗ (y ⊗ 1)`. -/
@[expose] def descentP12 : DescentPair R R' →ₐ[𝓞 F] DescentTriple R R' where
  toRingHom :=
    (Algebra.TensorProduct.map (AlgHom.id R R')
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R'))).toRingHom
  commutes' _ := rfl

/-- Projection `p₁₃ : R' ⊗_R R' →ₐ[A] R' ⊗_R (R' ⊗_R R')`, `x ⊗ y ↦ x ⊗ (1 ⊗ y)`. -/
@[expose] def descentP13 : DescentPair R R' →ₐ[𝓞 F] DescentTriple R R' where
  toRingHom :=
    (Algebra.TensorProduct.map (AlgHom.id R R')
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R'))).toRingHom
  commutes' _ := rfl

/-- Projection `p₂₃ : R' ⊗_R R' →ₐ[A] R' ⊗_R (R' ⊗_R R')`, `x ⊗ y ↦ 1 ⊗ (x ⊗ y)`. -/
@[expose] def descentP23 : DescentPair R R' →ₐ[𝓞 F] DescentTriple R R' where
  toRingHom :=
    (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R' ⊗[R] R')).toRingHom
  commutes' a := by
    change (1 : R') ⊗ₜ[R] ((algebraMap (𝓞 F) R' a) ⊗ₜ[R] (1 : R')) =
      (algebraMap (𝓞 F) R' a) ⊗ₜ[R] ((1 : R') ⊗ₜ[R] (1 : R'))
    rw [IsScalarTower.algebraMap_apply (𝓞 F) R R' a, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem descentP1_comp_descentMap :
    (descentP1 F R R').comp (descentMap F R R') = (descentP2 F R R').comp (descentMap F R R') := by
  ext r
  change (algebraMap R R' r) ⊗ₜ[R] (1 : R') = (1 : R') ⊗ₜ[R] (algebraMap R R' r)
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem descentP12_comp_descentP1 :
    (descentP12 F R R').comp (descentP1 F R R') = (descentP13 F R R').comp (descentP1 F R R') := by
  ext x; rfl

theorem descentP12_comp_descentP2 :
    (descentP12 F R R').comp (descentP2 F R R') = (descentP23 F R R').comp (descentP1 F R R') := by
  ext x; rfl

theorem descentP13_comp_descentP2 :
    (descentP13 F R R').comp (descentP2 F R R') = (descentP23 F R R').comp (descentP2 F R R') := by
  ext x; rfl

end DescentMaps

end DescentRings

/-! ### Exact equalizer sequence (IV.2.2.2.2) (`sht:equal`) and quotient freeness -/

section EqualizerSequences

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 414. Exactness of the equalizer
sequence `0 → C₀ --d₀--> C₁ --(p₁ - p₂)--> C₂`: `d₀` is injective and its image equals the
equalizer `{x ∈ C₁ | p₁ x = p₂ x}`. -/
@[expose] def IsEqualizerRingSeq {C₀ C₁ C₂ : Type*} [CommRing C₀] [CommRing C₁] [CommRing C₂]
    (d₀ : C₀ →+* C₁) (p₁ p₂ : C₁ →+* C₂) : Prop :=
  Function.Injective d₀ ∧ ∀ x : C₁, p₁ x = p₂ x ↔ ∃ y : C₀, d₀ y = x

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section CompleteTower

-- Solve the telescope equation levelwise. Nilpotence gives uniqueness, so the solutions
-- automatically commute with the transition maps.
private theorem complete_ringTower {A : ℕ → Type*} [∀ n, CommRing (A n)]
    {L : Type*} [CommRing L] {t : ∀ n, A (n + 1) →+* A n} {π : ∀ n, L →+* A n}
    (l : TauCeti.IsRingTowerLimit t π) {I : Ideal L} (hI : I.FG)
    (h : ∀ n, I ^ n ≤ RingHom.ker (π n)) : IsAdicComplete I L := by
  have sep : IsHausdorff I L := by
    refine ⟨fun x hx => l.ext fun n => ?_⟩
    have hn := hx n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hn
    rw [map_zero]
    exact h n hn
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff hI).mpr
    ⟨TauCeti.isDerivedComplete_iff.mpr ?_, sep⟩
  intro a ha
  have hd (n : ℕ) : Function.Bijective (TauCeti.telescope (A n) (π n a)) := by
    apply TauCeti.isDerivedComplete_span_singleton_iff.mp
    apply TauCeti.IsDerivedComplete.of_pow_smul_eq_bot (k := n)
    have hz : π n a ^ n = 0 := (map_pow _ _ _).symm.trans (h n (Ideal.pow_mem_pow ha n))
    rw [Ideal.span_singleton_pow, hz, Ideal.span_singleton_zero, Submodule.bot_smul]
  have natural (x : ℕ → L) (n : ℕ) :
      TauCeti.telescope (A n) (π n a) (fun k => π n (x k)) =
        fun k => π n (TauCeti.telescope L a x k) := by
    funext k
    simp only [TauCeti.telescope_apply, smul_eq_mul, map_sub, map_mul]
  constructor
  · intro x y e
    exact funext fun k => l.ext fun n => congrFun ((hd n).1
      ((natural x n).trans (by rw [e, natural]))) k
  · intro y
    choose z hz using fun n => (hd n).2 (fun k => π n (y k))
    have compat (n : ℕ) : (fun k => t n (z (n + 1) k)) = z n := by
      apply (hd n).1
      rw [hz]
      funext k
      have e := congrArg (t n) (congrFun (hz (n + 1)) k)
      simp only [TauCeti.telescope_apply, smul_eq_mul, map_sub, map_mul, l.τ_π] at e ⊢
      exact e
    refine ⟨fun k => l.lift (fun n => z n k) (fun n => congrFun (compat n) k),
      funext fun k => l.ext fun n => ?_⟩
    simpa only [TauCeti.telescope_apply, smul_eq_mul, map_sub, map_mul, l.π_lift]
      using congrFun (hz n) k

private theorem localCoeffRing_complete {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (R : Type*)
    [CommRing R] [Algebra (𝓞 F) R] :
    IsAdicComplete ((IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)).map
      (LocalCoeffRing.fromInt F H w R)) (LocalCoeffRing F H w R) := by
  have fg : (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)).FG := by
    rw [← localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)]
    exact Submodule.fg_span_singleton _
  refine complete_ringTower (LocalCoeffRing.isRingTowerLimit F H w R) (fg.map _) fun n => ?_
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker, LocalCoeffRing.π_fromInt]
  have he : algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w n) x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [he, TensorProduct.zero_tmul]

end CompleteTower

section WeierstrassBasis

-- Transport the monic polynomial's power basis through Weierstrass division. This
-- identifies the basis vectors themselves, as needed for naturality under base change.
private theorem weierstrass_basis {A : Type*} [CommRing A] {I : Ideal A}
    [IsAdicComplete I A] {P : Polynomial A} {g u : PowerSeries A}
    (h : g.IsWeierstrassFactorizationAt P u I) {d : ℕ} (hd : P.natDegree = d) :
    ∃ b : Module.Basis (Fin d) A (PowerSeries A ⧸ Ideal.span {g}),
      ∀ k, b k = Ideal.Quotient.mk _ (PowerSeries.X ^ (k : ℕ)) := by
  subst d
  let e : AdjoinRoot P ≃ₐ[A] PowerSeries A ⧸ Ideal.span {g} := h.algEquivQuotient
  have he : e (AdjoinRoot.root P) = Ideal.Quotient.mk _ PowerSeries.X :=
    congrArg (Ideal.Quotient.mk (Ideal.span {g})) Polynomial.coe_X
  let B := AdjoinRoot.powerBasis' h.isDistinguishedAt.monic
  suffices ∀ k : Fin B.dim, B.basis.map e.toLinearEquiv k =
      Ideal.Quotient.mk _ (PowerSeries.X ^ (k : ℕ)) from ⟨_, this⟩
  intro k
  rw [Module.Basis.map_apply, B.basis_eq_pow, AlgEquiv.toLinearEquiv_apply, map_pow, map_pow]
  exact congrArg (fun x => x ^ (k : ℕ)) he

private theorem mapped_factor_basis {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (f : A →+* B) {I : Ideal A} [IsAdicComplete (I.map f) B]
    {P : Polynomial A} {g u : PowerSeries A} (h : g.IsWeierstrassFactorizationAt P u I)
    (n : ℕ) :
    ∃ b : Module.Basis (Fin (n * P.natDegree)) B
      (PowerSeries B ⧸ Ideal.span {PowerSeries.map f g ^ n}),
      ∀ k, b k = Ideal.Quotient.mk _ (PowerSeries.X ^ (k : ℕ)) := by
  cases subsingleton_or_nontrivial B with
  | inl hs =>
    refine ⟨Module.Basis.ofRepr (Module.subsingletonEquiv B _ _), fun k => ?_⟩
    exact (Module.subsingleton B _).elim _ _
  | inr hn =>
    have hp : (P ^ n).IsDistinguishedAt I := by
      induction n with
      | zero =>
        rw [pow_zero]
        refine ⟨⟨fun hlt => ?_⟩, Polynomial.monic_one⟩
        rw [Polynomial.natDegree_one] at hlt
        exact False.elim (Nat.not_lt_zero _ hlt)
      | succ n ih => rw [pow_succ]; exact ih.mul h.isDistinguishedAt
    have hf : (PowerSeries.map f g ^ n).IsWeierstrassFactorizationAt
        ((P ^ n).map f) (PowerSeries.map f u ^ n) (I.map f) := by
      refine ⟨⟨hp.toIsWeaklyEisensteinAt.map f, hp.monic.map f⟩, (h.isUnit.map _).pow n, ?_⟩
      rw [h.eq_mul, map_mul, mul_pow, Polynomial.polynomial_map_coe, Polynomial.coe_pow, map_pow]
    exact weierstrass_basis hf ((hp.monic.natDegree_map f).trans (Polynomial.natDegree_pow P n))

end WeierstrassBasis

section QuotientFree
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j n : ℕ)

/-- Paper: Complete IV.2.2.2, proof of Proposition IV.2.2.2.2, pp. 414–415. The quotient
`D_{w,R} / (d_{v, j + 1}^n)` (for paper index `j + 1 ≥ 1`). -/
@[expose] def LocalDiscQuot : Type _ :=
  LocalDisc F H w R ⧸ Ideal.span {(familyDivisionFactor G v w R (j + 1)) ^ n}

instance instCommRingLocalDiscQuot : CommRing (LocalDiscQuot G v w R j n) :=
  inferInstanceAs (CommRing (LocalDisc F H w R ⧸
    Ideal.span {(familyDivisionFactor G v w R (j + 1)) ^ n}))

instance instAlgebraCoeffLocalDiscQuot :
    Algebra (LocalCoeffRing F H w R) (LocalDiscQuot G v w R j n) :=
  inferInstanceAs (Algebra (LocalCoeffRing F H w R) (LocalDisc F H w R ⧸
    Ideal.span {(familyDivisionFactor G v w R (j + 1)) ^ n}))

/-- Base-change ring homomorphism `D_{w,R}/(d_{v,j+1}^n) →+* D_{w,R'}/(d_{v,j+1}^n)` induced by
`f : R →ₐ[A] R'`. -/
def LocalDiscQuot.baseChange {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalDiscQuot G v w R j n →+* LocalDiscQuot G v w R' j n :=
  Ideal.quotientMap _ (LocalDisc.baseChange F H w f) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow]
    have h : LocalDisc.baseChange F H w f (familyDivisionFactor G v w R (j + 1)) =
        familyDivisionFactor G v w R' (j + 1) := by
      change ((PowerSeries.map (LocalCoeffRing.baseChange F H w f)).comp
          (PowerSeries.map (LocalCoeffRing.fromInt F H w R))) (G.localDivisionFactor v w (j + 1)) =
        PowerSeries.map (LocalCoeffRing.fromInt F H w R') (G.localDivisionFactor v w (j + 1))
      rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Characterizing equation for `LocalDiscQuot.baseChange` on quotient classes. -/
@[simp] theorem LocalDiscQuot.baseChange_mk {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : LocalDisc F H w R) :
    LocalDiscQuot.baseChange G v w R j n f
        (Ideal.Quotient.mk (Ideal.span {(familyDivisionFactor G v w R (j + 1)) ^ n}) x) =
      Ideal.Quotient.mk (Ideal.span {(familyDivisionFactor G v w R' (j + 1)) ^ n})
        (LocalDisc.baseChange F H w f x) := by
  rfl

/-- Paper: Complete IV.2.2.2, proof of Proposition IV.2.2.2.2, pp. 414–415. The quotient
`D_{w,R} / (d_{v, j + 1}^n)` is a free `V_{w,R}`-module on the powers `1, h, ..., h^{d - 1}`
of degree strictly less than `d = n * Q_v^j * (Q_v - 1)`. -/
theorem localDiscQuot_free_basis (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ b : Module.Basis (Fin (n * (v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1))))
        (LocalCoeffRing F H w R) (LocalDiscQuot G v w R j n),
      ∀ k, b k =
        (Ideal.Quotient.mk (Ideal.span {(familyDivisionFactor G v w R (j + 1)) ^ n})
          ((PowerSeries.X : LocalDisc F H w R) ^ (k : ℕ)) : LocalDiscQuot G v w R j n) := by
  obtain ⟨P, u, hm, he, hd, hf⟩ := G.localDivisionFactor_exists_eisenstein hw j
  have h : (G.localDivisionFactor v w (j + 1)).IsWeierstrassFactorizationAt P u
      (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)) :=
    ⟨⟨⟨he.mem⟩, hm⟩, u.isUnit, hf.trans (mul_comm _ _)⟩
  have := localCoeffRing_complete (canonicalLocalGround g hw) R
  rw [← hd]
  exact mapped_factor_basis (LocalCoeffRing.fromInt F H w R) h n

end QuotientFree

section TensorEqualizer

open Algebra.TensorProduct (includeLeft includeRight)

private theorem tensorUnit_injective {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S] :
    Function.Injective (TensorProduct.mk R S M 1) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R M (A := S) (x - y)).mp
  exact ((TensorProduct.mk R S M 1).map_sub x y).trans (sub_eq_zero.mpr h)

private theorem tensorUnit_equalizer {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]
    (x : S ⊗[R] M) :
    (includeLeft (R := R) (S := R)).toLinearMap.rTensor M x =
      (includeRight (R := R)).toLinearMap.rTensor M x ↔
      ∃ y : M, (1 : S) ⊗ₜ[R] y = x := by
  let i : M →ₗ[R] S ⊗[R] M := TensorProduct.mk R S M 1
  let Q := (S ⊗[R] M) ⧸ LinearMap.range i
  let q : S ⊗[R] M →ₗ[R] Q := (LinearMap.range i).mkQ
  let a := (TensorProduct.assoc R S S M).toLinearMap
  let l : S →ₗ[R] S ⊗[R] S := (includeLeft (R := R) (S := R)).toLinearMap
  let r : S →ₗ[R] S ⊗[R] S := (includeRight (R := R)).toLinearMap
  have hl : (q.lTensor S).comp (a.comp (l.rTensor M)) = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      l, a, Algebra.TensorProduct.includeLeft_apply, AlgHom.toLinearMap_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.zero_apply]
    have hq : q (1 ⊗ₜ[R] m) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self i m)
    rw [hq, TensorProduct.tmul_zero]
  have hr : (q.lTensor S).comp (a.comp (r.rTensor M)) = (TensorProduct.mk R S Q 1).comp q := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      r, a, Algebra.TensorProduct.includeRight_apply, AlgHom.toLinearMap_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.mk_apply]
  constructor
  · intro h
    have h' : (1 : S) ⊗ₜ[R] q x = 0 := by
      have hlx := LinearMap.congr_fun hl x
      have hrx := LinearMap.congr_fun hr x
      exact hrx.symm.trans ((congrArg (fun z => q.lTensor S (a z)) h.symm).trans hlx)
    exact (Submodule.Quotient.mk_eq_zero _).mp
      ((Module.FaithfullyFlat.one_tmul_eq_zero_iff R Q (A := S) (q x)).mp h')
  · rintro ⟨y, rfl⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    simp only [AlgHom.toLinearMap_apply, map_one]

private def tensorReassoc (A R S K : Type*) [CommRing A] [CommRing R] [CommRing S]
    [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A K] : (S ⊗[R] (R ⊗[A] K)) ≃+* (K ⊗[A] S) :=
  (Algebra.TensorProduct.cancelBaseChange A R R S K).toRingEquiv.trans
    (Algebra.TensorProduct.comm A S K).toRingEquiv

private theorem tensorReassoc_tmul {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A K] (s : S) (r : R) (k : K) :
    tensorReassoc A R S K (s ⊗ₜ[R] (r ⊗ₜ[A] k)) = k ⊗ₜ[A] (r • s) :=
  rfl

private theorem tensorReassoc_natural {A R S T K : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing T] [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A T] [Algebra R T] [IsScalarTower A R T] [Algebra A K] (f : S →ₐ[R] T)
    (x : S ⊗[R] (R ⊗[A] K)) :
    (Algebra.TensorProduct.map (AlgHom.id A K) (f.restrictScalars A))
        (tensorReassoc A R S K x) =
      tensorReassoc A R T K (f.toLinearMap.rTensor (R ⊗[A] K) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul r k =>
      rw [tensorReassoc_tmul, Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        tensorReassoc_tmul]
      exact congrArg (fun u => k ⊗ₜ[A] u) (f.toLinearMap.map_smul r s)

private theorem tensorRing_equalizer {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A K] [Module.FaithfullyFlat R S] :
    IsEqualizerRingSeq
      (Algebra.TensorProduct.map (AlgHom.id A K) (IsScalarTower.toAlgHom A R S)).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id A K)
        ((includeLeft (R := R) (S := R) (A := S) (B := S)).restrictScalars A)).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id A K)
        ((includeRight (R := R) (A := S) (B := S)).restrictScalars A)).toRingHom := by
  let m := Algebra.TensorProduct.map (AlgHom.id A K) (IsScalarTower.toAlgHom A R S)
  let p₁ := includeLeft (R := R) (S := R) (A := S) (B := S)
  let p₂ := includeRight (R := R) (A := S) (B := S)
  let e := tensorReassoc A R S K
  let a := Algebra.TensorProduct.comm A K R
  have hm (x : K ⊗[A] R) : m x = e (1 ⊗ₜ[R] a x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul k r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, tensorReassoc_tmul]
      exact congrArg (fun u => k ⊗ₜ[A] u) (Algebra.algebraMap_eq_smul_one _)
  refine ⟨fun x y h => a.injective (tensorUnit_injective (S := S) (e.injective
    ((hm x).symm.trans (h.trans (hm y))))), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective x
  change (Algebra.TensorProduct.map (AlgHom.id A K) (p₁.restrictScalars A)) (e z) =
    (Algebra.TensorProduct.map (AlgHom.id A K) (p₂.restrictScalars A)) (e z) ↔ ∃ y, m y = e z
  rw [tensorReassoc_natural, tensorReassoc_natural,
    (tensorReassoc A R (S ⊗[R] S) K).injective.eq_iff, tensorUnit_equalizer]
  simp only [hm, e.injective.eq_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨a.symm y, by rw [a.apply_symm_apply, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨a y, hy⟩

private theorem powerSeries_equalizer {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g h : B →+* C} (heq : IsEqualizerRingSeq f g h) :
    IsEqualizerRingSeq (PowerSeries.map f) (PowerSeries.map g) (PowerSeries.map h) := by
  classical
  refine ⟨PowerSeries.map_injective _ heq.1, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hcoeff (n : ℕ) := (heq.2 (PowerSeries.coeff n x)).mp (by
      simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hx)
    choose c hc using hcoeff
    exact ⟨PowerSeries.mk c, PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hc]⟩
  · rintro ⟨y, rfl⟩
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map]
    exact (heq.2 _).mpr ⟨_, rfl⟩

end TensorEqualizer

section TowerEqualizer

private theorem ringTower_equalizer {A₀ A₁ A₂ : ℕ → Type*}
    [∀ n, CommRing (A₀ n)] [∀ n, CommRing (A₁ n)] [∀ n, CommRing (A₂ n)]
    {L₀ L₁ L₂ : Type*} [CommRing L₀] [CommRing L₁] [CommRing L₂]
    {t₀ : ∀ n, A₀ (n + 1) →+* A₀ n} {t₁ : ∀ n, A₁ (n + 1) →+* A₁ n}
    {t₂ : ∀ n, A₂ (n + 1) →+* A₂ n}
    {π₀ : ∀ n, L₀ →+* A₀ n} {π₁ : ∀ n, L₁ →+* A₁ n} {π₂ : ∀ n, L₂ →+* A₂ n}
    (l₀ : TauCeti.IsRingTowerLimit t₀ π₀) (l₁ : TauCeti.IsRingTowerLimit t₁ π₁)
    (l₂ : TauCeti.IsRingTowerLimit t₂ π₂)
    {f : L₀ →+* L₁} {g h : L₁ →+* L₂}
    {fₙ : ∀ n, A₀ n →+* A₁ n} {gₙ hₙ : ∀ n, A₁ n →+* A₂ n}
    (hf : ∀ n x, π₁ n (f x) = fₙ n (π₀ n x))
    (hg : ∀ n x, π₂ n (g x) = gₙ n (π₁ n x))
    (hh : ∀ n x, π₂ n (h x) = hₙ n (π₁ n x))
    (ht : ∀ n x, fₙ n (t₀ n x) = t₁ n (fₙ (n + 1) x))
    (he : ∀ n, IsEqualizerRingSeq (fₙ n) (gₙ n) (hₙ n)) :
    IsEqualizerRingSeq f g h := by
  classical
  refine ⟨fun x y hxy => l₀.ext fun n => (he n).1 ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [← hf, ← hf, hxy]
  · intro hx
    have hex n := (he n).2 (π₁ n x) |>.mp (by rw [← hg, ← hh, hx])
    choose y hy using hex
    have hty n : t₀ n (y (n + 1)) = y n :=
      (he n).1 (by rw [ht, hy, l₁.τ_π, hy])
    refine ⟨l₀.lift y hty, l₁.ext fun n => ?_⟩
    rw [hf, l₀.π_lift, hy]
  · rintro ⟨y, rfl⟩
    exact l₂.ext fun n => by rw [hg, hh]; exact ((he n).2 _).mpr ⟨_, (hf n y).symm⟩

end TowerEqualizer

section LocalizationEqualizer

private theorem away_equalizer {A B C A' B' C' : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing A'] [CommRing B'] [CommRing C']
    [Algebra A A'] [Algebra B B'] [Algebra C C']
    {s : A} {t : B} {u : C} [IsLocalization.Away s A'] [IsLocalization.Away t B']
    [IsLocalization.Away u C']
    {f : A →+* B} {g h : B →+* C} {f' : A' →+* B'} {g' h' : B' →+* C'}
    (hf : f s = t) (hg : g t = u) (hh : h t = u)
    (hf' : ∀ a, f' (algebraMap A A' a) = algebraMap B B' (f a))
    (hg' : ∀ b, g' (algebraMap B B' b) = algebraMap C C' (g b))
    (hh' : ∀ b, h' (algebraMap B B' b) = algebraMap C C' (h b))
    (heq : IsEqualizerRingSeq f g h) : IsEqualizerRingSeq f' g' h' := by
  have hfp (n : ℕ) : f' (algebraMap A A' s ^ n) = algebraMap B B' t ^ n := by
    rw [map_pow, hf', hf]
  have hgp (n : ℕ) : g' (algebraMap B B' t ^ n) = algebraMap C C' u ^ n := by
    rw [map_pow, hg', hg]
  have hhp (n : ℕ) : h' (algebraMap B B' t ^ n) = algebraMap C C' u ^ n := by
    rw [map_pow, hh', hh]
  have hinj (x : A') (hx : f' x = 0) : x = 0 := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s x
    have hfa : algebraMap B B' (f a) = algebraMap B B' 0 := by
      rw [← hf', ← ha, map_mul, hx, zero_mul, map_zero]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq t hfa
    have hsa : s ^ k * a = 0 := heq.1 (by rw [map_mul, map_pow, hf, hk, mul_zero, map_zero])
    have hz : x * algebraMap A A' s ^ (n + k) = 0 := by
      rw [pow_add, ← mul_assoc, ha, ← map_pow, ← map_mul, mul_comm a, hsa, map_zero]
    exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + k)).mul_left_inj).mp
      (hz.trans (zero_mul _).symm)
  refine ⟨fun x y hxy => sub_eq_zero.mp (hinj (x - y) (by rw [map_sub, hxy, sub_self])),
    fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj t x
    have hbc : algebraMap C C' (g b) = algebraMap C C' (h b) := by
      rw [← hg', ← hh', ← hb, map_mul, map_mul, hx, hgp, hhp]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq u hbc
    have hgb : g (t ^ k * b) = h (t ^ k * b) := by
      rw [map_mul, map_mul, map_pow, map_pow, hg, hh, hk]
    obtain ⟨a, ha⟩ := (heq.2 _).mp hgb
    let b' := (IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + k)).unit
    let y := algebraMap A A' a * ↑b'⁻¹
    have hy : y * algebraMap A A' s ^ (n + k) = algebraMap A A' a := by
      have hb' : (b' : A') = algebraMap A A' s ^ (n + k) :=
        (IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + k)).unit_spec
      rw [← hb']
      exact Units.inv_mul_cancel_right _ _
    refine ⟨y, ((IsLocalization.Away.algebraMap_pow_isUnit (S := B') t (n + k)).mul_left_inj).mp ?_⟩
    have hm := congrArg f' hy
    have hmy : f' y * algebraMap B B' t ^ (n + k) = algebraMap B B' (t ^ k * b) := by
      simpa only [map_mul, hfp, hf', ha] using hm
    exact hmy.trans (by rw [map_mul, map_pow, pow_add, ← mul_assoc, hb, mul_comm])
  · rintro ⟨y, rfl⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s y
    have hga : g (f a) = h (f a) := (heq.2 _).mpr ⟨a, rfl⟩
    have hm := congrArg f' ha
    rw [map_mul, hfp, hf'] at hm
    have hgmap := congrArg g' hm
    have hhmap := congrArg h' hm
    rw [map_mul, hgp, hg'] at hgmap
    rw [map_mul, hhp, hh'] at hhmap
    exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := C') u n).mul_left_inj).mp
      (hgmap.trans ((congrArg (algebraMap C C') hga).trans hhmap.symm))

end LocalizationEqualizer

section CompletionEqualizer

open AdicCompletion

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

-- Quantifying over the ideal inclusions lets us change presentations of the ideals
-- before supplying the proofs needed to construct the three quotient maps.
private def QuotientEqualizer (f : A →+* B) (g h : B →+* C)
    (I : Ideal A) (J : Ideal B) (K : Ideal C) : Prop :=
  ∀ (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) (hh : J ≤ K.comap h),
    IsEqualizerRingSeq (Ideal.quotientMap J f hf) (Ideal.quotientMap K g hg)
      (Ideal.quotientMap K h hh)

private theorem completionTower (I : Ideal A) :
    TauCeti.IsRingTowerLimit (A := fun n => A ⧸ I ^ n)
      (fun n => Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)))
      (fun n => (evalₐ I n).toRingHom) := by
  refine ⟨fun n => RingHom.ext fun x => factor_evalₐTC (Nat.le_succ n) x, fun x hx => ?_⟩
  choose a ha using fun n => Ideal.Quotient.mk_surjective (x n)
  have hc : IsAdicCauchy I A a := by
    apply (isAdicCauchy_iff I A a).mpr
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, ha,
      ← hx n, ← ha (n + 1), Ideal.Quotient.factor_mk]
  have he (n : ℕ) : evalₐ I n (mk I A ⟨a, hc⟩) = x n :=
    (evalₐ_mk I n _).trans (ha n)
  exact ⟨_, he, fun y hy => ext_evalₐ fun n => (hy n).trans (he n).symm⟩

-- Only the action on the original ring is needed to identify the map on each quotient.
private theorem completion_eval_natural {I : Ideal A} {J : Ideal B} (fg : I.FG)
    {f : A →+* B} {F : AdicCompletion I A →+* AdicCompletion J B}
    (hf : ∀ x, F (algebraMap A _ x) = algebraMap B _ (f x))
    (n : ℕ) (hle : I ^ n ≤ (J ^ n).comap f) (x : AdicCompletion I A) :
    evalₐ J n (F x) = Ideal.quotientMap _ f hle (evalₐ I n x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  have hx : x - algebraMap A (AdicCompletion I A) a ∈
      (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
    rw [← ker_evalₐ_eq_map_powTC fg, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ha.symm.trans (evalₐ_of I n a).symm
  have hker : (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤
      RingHom.ker ((evalₐ J n).toRingHom.comp F) := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hf]
    exact (evalₐ_of J n (f b)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (hle hb))
  have e := RingHom.mem_ker.mp (hker hx)
  rw [map_sub, sub_eq_zero, RingHom.comp_apply, RingHom.comp_apply, hf] at e
  rw [← ha, Ideal.quotientMap_mk]
  exact e.trans (evalₐ_of J n (f a))

private theorem completion_equalizer {I : Ideal A} {J : Ideal B} {K : Ideal C}
    (fi : I.FG) (fj : J.FG)
    {f : A →+* B} {g h : B →+* C} (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) (hh : J ≤ K.comap h)
    {F : AdicCompletion I A →+* AdicCompletion J B}
    {G H : AdicCompletion J B →+* AdicCompletion K C}
    (ef : ∀ x, F (algebraMap A _ x) = algebraMap B _ (f x))
    (eg : ∀ x, G (algebraMap B _ x) = algebraMap C _ (g x))
    (eh : ∀ x, H (algebraMap B _ x) = algebraMap C _ (h x))
    (he : ∀ n : ℕ, QuotientEqualizer f g h (I ^ n) (J ^ n) (K ^ n)) :
    IsEqualizerRingSeq F G H := by
  refine ringTower_equalizer (completionTower I) (completionTower J) (completionTower K)
    (fun n => completion_eval_natural fi ef n ((Ideal.pow_right_mono hf n).trans
      (Ideal.le_comap_pow f n)))
    (fun n => completion_eval_natural fj eg n ((Ideal.pow_right_mono hg n).trans
      (Ideal.le_comap_pow g n)))
    (fun n => completion_eval_natural fj eh n ((Ideal.pow_right_mono hh n).trans
      (Ideal.le_comap_pow h n))) ?_ (fun n => he n _ _ _)
  intro n x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem quotient_isAway (I : Ideal A) (s : A) [Algebra A B] [IsLocalization.Away s B] :
    IsLocalization.Away (Ideal.Quotient.mk I s) (B ⧸ I.map (algebraMap A B)) := by
  have hl : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) (Submonoid.powers s))
      (B ⧸ I.map (algebraMap A B)) := inferInstance
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hl
  exact hl

variable {A' B' C' : Type*} [CommRing A'] [CommRing B'] [CommRing C']
  [Algebra A A'] [Algebra B B'] [Algebra C C']

private theorem quotient_square {I : Ideal A} {J : Ideal B} {f : A →+* B} {f' : A' →+* B'}
    (hf : I ≤ J.comap f)
    (hf' : I.map (algebraMap A A') ≤ (J.map (algebraMap B B')).comap f')
    (e : ∀ x, f' (algebraMap A A' x) = algebraMap B B' (f x)) (x : A ⧸ I) :
    Ideal.quotientMap _ f' hf' (algebraMap (A ⧸ I) _ x) =
      algebraMap (B ⧸ J) _ (Ideal.quotientMap _ f hf x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.Quotient.algebraMap_quotient_map_quotient, e]

private theorem QuotientEqualizer.away {s : A} {t : B} {u : C}
    [IsLocalization.Away s A'] [IsLocalization.Away t B'] [IsLocalization.Away u C']
    {I : Ideal A} {J : Ideal B} {K : Ideal C}
    {f : A →+* B} {g h : B →+* C} {f' : A' →+* B'} {g' h' : B' →+* C'}
    (he : QuotientEqualizer f g h I J K)
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) (hh : J ≤ K.comap h)
    (es : f s = t) (et : g t = u) (eu : h t = u)
    (ef : ∀ x, f' (algebraMap A A' x) = algebraMap B B' (f x))
    (eg : ∀ x, g' (algebraMap B B' x) = algebraMap C C' (g x))
    (eh : ∀ x, h' (algebraMap B B' x) = algebraMap C C' (h x)) :
    QuotientEqualizer f' g' h' (I.map (algebraMap A A')) (J.map (algebraMap B B'))
      (K.map (algebraMap C C')) := by
  intro hf' hg' hh'
  have := quotient_isAway (B := A') I s
  have := quotient_isAway (B := B') J t
  have := quotient_isAway (B := C') K u
  exact away_equalizer (s := Ideal.Quotient.mk I s) (t := Ideal.Quotient.mk J t)
    (u := Ideal.Quotient.mk K u) (congrArg (Ideal.Quotient.mk J) es)
    (congrArg (Ideal.Quotient.mk K) et) (congrArg (Ideal.Quotient.mk K) eu)
    (quotient_square hf hf' ef) (quotient_square hg hg' eg) (quotient_square hh hh' eh)
    (he hf hg hh)

private theorem truncated_eq (n : ℕ) {T : Type*} [CommRing T] (x y : PowerSeries T) :
    Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ n}) x = Ideal.Quotient.mk _ y ↔
      ∀ i < n, PowerSeries.coeff i x = PowerSeries.coeff i y := by
  simp only [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff,
    map_sub, sub_eq_zero]

private theorem truncated_equalizer {f : A →+* B} {g h : B →+* C}
    (he : IsEqualizerRingSeq f g h) (n : ℕ) :
    QuotientEqualizer (PowerSeries.map f) (PowerSeries.map g) (PowerSeries.map h)
      (Ideal.span {PowerSeries.X ^ n}) (Ideal.span {PowerSeries.X ^ n})
      (Ideal.span {PowerSeries.X ^ n}) := by
  classical
  intro hf hg hh
  constructor
  · intro x y e
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.quotientMap_mk, truncated_eq, PowerSeries.coeff_map] at e ⊢
    exact fun i hi => he.1 (e i hi)
  · intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Ideal.quotientMap_mk, truncated_eq, PowerSeries.coeff_map]
    constructor
    · intro e
      choose a ha using fun i : Fin n => (he.2 _).mp (e i i.isLt)
      refine ⟨Ideal.Quotient.mk _ (PowerSeries.mk fun i => if hi : i < n then a ⟨i, hi⟩ else 0), ?_⟩
      rw [Ideal.quotientMap_mk, truncated_eq]
      intro i hi
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, dite_eq_left hi]
      exact ha ⟨i, hi⟩
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      intro i hi
      simp only [Ideal.quotientMap_mk, truncated_eq, PowerSeries.coeff_map] at hy
      rw [← hy i hi]
      exact (he.2 _).mpr ⟨_, rfl⟩

end CompletionEqualizer

section QuotientCoordinates

private theorem basis_map_coordinates {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra A C] [Algebra B D]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι A C) (b' : Module.Basis ι B D)
    (f : A →+* B) (g : C →+* D)
    (halg : ∀ a, g (algebraMap A C a) = algebraMap B D (f a))
    (hpow : ∀ i, g (b i) = b' i) (x : C) :
    b'.equivFun (g x) = fun i => f (b.equivFun x i) := by
  apply b'.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
  calc
    g x = g (∑ i, b.equivFun x i • b i) := congrArg g
      ((b.equivFun.symm_apply_apply x).symm.trans (b.equivFun_symm_apply _))
    _ = _ := by simp only [map_sum, Algebra.smul_def, map_mul, halg, hpow]

private theorem basis_ring_equalizer {A B C D E L : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E] [CommRing L]
    [Algebra A D] [Algebra B E] [Algebra C L] {ι : Type*} [Fintype ι]
    (b₀ : Module.Basis ι A D) (b₁ : Module.Basis ι B E) (b₂ : Module.Basis ι C L)
    {f : A →+* B} {g h : B →+* C} {f' : D →+* E} {g' h' : E →+* L}
    (hf : ∀ x, b₁.equivFun (f' x) = fun i => f (b₀.equivFun x i))
    (hg : ∀ x, b₂.equivFun (g' x) = fun i => g (b₁.equivFun x i))
    (hh : ∀ x, b₂.equivFun (h' x) = fun i => h (b₁.equivFun x i))
    (he : IsEqualizerRingSeq f g h) : IsEqualizerRingSeq f' g' h' := by
  classical
  refine ⟨fun x y hxy => b₀.equivFun.injective (funext fun i => he.1 ?_), fun x => ⟨?_, ?_⟩⟩
  · exact congrFun ((hf x).symm.trans ((congrArg b₁.equivFun hxy).trans (hf y))) i
  · intro hx
    have hc i := (he.2 (b₁.equivFun x i)).mp
      (congrFun ((hg x).symm.trans ((congrArg b₂.equivFun hx).trans (hh x))) i)
    choose y hy using hc
    refine ⟨b₀.equivFun.symm y, b₁.equivFun.injective (funext fun i => ?_)⟩
    rw [hf, b₀.equivFun.apply_symm_apply]
    exact hy i
  · rintro ⟨y, rfl⟩
    apply b₂.equivFun.injective
    rw [hg, hh, hf]
    exact funext fun i => (he.2 _).mpr ⟨_, rfl⟩

end QuotientCoordinates

section EqualizerTheorems
variable {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
variable [Algebra R R'] [IsScalarTower (𝓞 F) R R']

private theorem descentTensorEqualizer (K : Type*) [CommRing K] [Algebra (𝓞 F) K]
    (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentMap F R R')).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP1 F R R')).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP2 F R R')).toRingHom := by
  let e : (R' ⊗[R] R') ≃ₐ[𝓞 F] DescentPair R R' :=
    { RingEquiv.refl _ with
      map_smul' := fun a x => by
        simp only [Algebra.smul_def]
        rfl }
  let E := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[𝓞 F] K) e
  let p₁ := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')).restrictScalars (𝓞 F)
  let p₂ := (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')).restrictScalars (𝓞 F)
  have bridge (p : R' →ₐ[𝓞 F] R' ⊗[R] R') (q : R' →ₐ[𝓞 F] DescentPair R R')
      (hq : ∀ x, e (p x) = q x) (x : K ⊗[𝓞 F] R') :
      E (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) p x) =
        Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) q x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      change k ⊗ₜ[𝓞 F] e (p r) = k ⊗ₜ[𝓞 F] q r
      rw [hq]
  have h₁ := bridge p₁ (descentP1 F R R') (fun _ => rfl)
  have h₂ := bridge p₂ (descentP2 F R R') (fun _ => rfl)
  have h := tensorRing_equalizer (A := 𝓞 F) (K := K) (R := R) (S := R')
  refine ⟨h.1, fun x => ?_⟩
  change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP1 F R R') x =
    Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP2 F R R') x ↔ _
  rw [← h₁, ← h₂, E.injective.eq_iff]
  exact h.2 x

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 414. Exactness of
`0 → S_R → S_{R'} → S_{R' ⊗_R R'}` for faithfully flat `R → R'`. -/
theorem globalDisc_equalizer (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (GlobalDisc.baseChange F H (descentMap F R R'))
      (GlobalDisc.baseChange F H (descentP1 F R R'))
      (GlobalDisc.baseChange F H (descentP2 F R R')) := by
  exact powerSeries_equalizer (descentTensorEqualizer (𝓞 H) hff)

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 414. Exactness of
`0 → V_{w,R} → V_{w,R'} → V_{w, R' ⊗_R R'}` for faithfully flat `R → R'`. -/
theorem localCoeffRing_equalizer (w : HeightOneSpectrum (𝓞 H)) (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (LocalCoeffRing.baseChange F H w (descentMap F R R'))
      (LocalCoeffRing.baseChange F H w (descentP1 F R R'))
      (LocalCoeffRing.baseChange F H w (descentP2 F R R')) := by
  refine ringTower_equalizer (LocalCoeffRing.isRingTowerLimit F H w R)
    (LocalCoeffRing.isRingTowerLimit F H w R')
    (LocalCoeffRing.isRingTowerLimit F H w (DescentPair R R'))
    (LocalCoeffRing.π_baseChange _ _ _ _) (LocalCoeffRing.π_baseChange _ _ _ _)
    (LocalCoeffRing.π_baseChange _ _ _ _) ?_ (fun n => descentTensorEqualizer (LocalCoeffQuot H w n) hff)
  intro n x
  induction x using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 414. Exactness of
`0 → D_{w,R} → D_{w,R'} → D_{w, R' ⊗_R R'}` for faithfully flat `R → R'`. -/
theorem localDisc_equalizer (w : HeightOneSpectrum (𝓞 H)) (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (LocalDisc.baseChange F H w (descentMap F R R'))
      (LocalDisc.baseChange F H w (descentP1 F R R'))
      (LocalDisc.baseChange F H w (descentP2 F R R')) := by
  exact powerSeries_equalizer (localCoeffRing_equalizer w hff)

variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

private theorem familyDivisionFactor_baseChange {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁]
    [Algebra (𝓞 F) R₀] [Algebra (𝓞 F) R₁] (f : R₀ →ₐ[𝓞 F] R₁)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    LocalDisc.baseChange F H w f (familyDivisionFactor G v w R₀ j) =
      familyDivisionFactor G v w R₁ j := by
  change ((PowerSeries.map (LocalCoeffRing.baseChange F H w f)).comp
      (PowerSeries.map (LocalCoeffRing.fromInt F H w R₀))) (G.localDivisionFactor v w j) =
    PowerSeries.map (LocalCoeffRing.fromInt F H w R₁) (G.localDivisionFactor v w j)
  rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 414. Exactness of
`0 → U_{w,R} → U_{w,R'} → U_{w, R' ⊗_R R'}` (inverting `t_v` via filtered colimit). -/
theorem adicLocalRing_equalizer (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (AdicLocalRing.baseChange G v w (descentMap F R R'))
      (AdicLocalRing.baseChange G v w (descentP1 F R R'))
      (AdicLocalRing.baseChange G v w (descentP2 F R R')) := by
  exact away_equalizer (familyDivisionFactor_baseChange G (descentMap F R R') v w 1)
    (familyDivisionFactor_baseChange G (descentP1 F R R') v w 1)
    (familyDivisionFactor_baseChange G (descentP2 F R R') v w 1)
    (AdicLocalRing.baseChange_algebraMap _ _ _ _) (AdicLocalRing.baseChange_algebraMap _ _ _ _)
    (AdicLocalRing.baseChange_algebraMap _ _ _ _) (localDisc_equalizer w hff)

private theorem localDiscQuot_basis_baseChange (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j n : ℕ) {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁]
    [Algebra (𝓞 F) R₀] [Algebra (𝓞 F) R₁] (f : R₀ →ₐ[𝓞 F] R₁)
    (b₀ : Module.Basis (Fin (n * (v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1))))
      (LocalCoeffRing F H w R₀) (LocalDiscQuot G v w R₀ j n))
    (b₁ : Module.Basis (Fin (n * (v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1))))
      (LocalCoeffRing F H w R₁) (LocalDiscQuot G v w R₁ j n))
    (h₀ : ∀ k, b₀ k =
      (Ideal.Quotient.mk (Ideal.span {(familyDivisionFactor G v w R₀ (j + 1)) ^ n})
        ((PowerSeries.X : LocalDisc F H w R₀) ^ (k : ℕ)) : LocalDiscQuot G v w R₀ j n))
    (h₁ : ∀ k, b₁ k =
      (Ideal.Quotient.mk (Ideal.span {(familyDivisionFactor G v w R₁ (j + 1)) ^ n})
        ((PowerSeries.X : LocalDisc F H w R₁) ^ (k : ℕ)) : LocalDiscQuot G v w R₁ j n))
    (x : LocalDiscQuot G v w R₀ j n) :
    b₁.equivFun (LocalDiscQuot.baseChange G v w R₀ j n f x) =
      fun k => LocalCoeffRing.baseChange F H w f (b₀.equivFun x k) := by
  refine basis_map_coordinates b₀ b₁ _ _ (fun a => ?_) (fun k => ?_) x
  · change LocalDiscQuot.baseChange G v w R₀ j n f
      (Ideal.Quotient.mk _ (PowerSeries.C a : LocalDisc F H w R₀)) =
      (Ideal.Quotient.mk _ (PowerSeries.C (LocalCoeffRing.baseChange F H w f a) :
        LocalDisc F H w R₁) : LocalDiscQuot G v w R₁ j n)
    exact (LocalDiscQuot.baseChange_mk G v w R₀ j n f
      (PowerSeries.C a : LocalDisc F H w R₀)).trans
        (congrArg (Ideal.Quotient.mk _) (PowerSeries.map_C _ a))
  · rw [h₀, h₁]
    exact (LocalDiscQuot.baseChange_mk G v w R₀ j n f
      ((PowerSeries.X : LocalDisc F H w R₀) ^ (k : ℕ))).trans
        (congrArg (Ideal.Quotient.mk (Ideal.span {(familyDivisionFactor G v w R₁ (j + 1)) ^ n}))
          (((LocalDisc.baseChange F H w f).map_pow _ _).trans
            (congrArg (fun x : LocalDisc F H w R₁ => x ^ (k : ℕ)) (PowerSeries.map_X _))))

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), pp. 414–415. Exactness of
`0 → D_{w,R}/(d_{v,j+1}^n) → D_{w,R'}/(d_{v,j+1}^n) → D_{w, R' ⊗_R R'}/(d_{v,j+1}^n)`. -/
theorem localDiscQuot_equalizer (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j n : ℕ) (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (LocalDiscQuot.baseChange G v w R j n (descentMap F R R'))
      (LocalDiscQuot.baseChange G v w R' j n (descentP1 F R R'))
      (LocalDiscQuot.baseChange G v w R' j n (descentP2 F R R')) := by
  obtain ⟨b₀, hb₀⟩ := localDiscQuot_free_basis G v w R j n hw
  obtain ⟨b₁, hb₁⟩ := localDiscQuot_free_basis G v w R' j n hw
  obtain ⟨b₂, hb₂⟩ := localDiscQuot_free_basis G v w (DescentPair R R') j n hw
  exact basis_ring_equalizer b₀ b₁ b₂
    (localDiscQuot_basis_baseChange G v w j n (descentMap F R R') b₀ b₁ hb₀ hb₁)
    (localDiscQuot_basis_baseChange G v w j n (descentP1 F R R') b₁ b₂ hb₁ hb₂)
    (localDiscQuot_basis_baseChange G v w j n (descentP2 F R R') b₁ b₂ hb₁ hb₂)
    (localCoeffRing_equalizer w hff)

section DivisionLevels

private theorem span_comap_of_eq {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} {a : A} {b : B} (e : f a = b) :
    Ideal.span {a} ≤ (Ideal.span {b}).comap f := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, e]
  exact Ideal.mem_span_singleton_self _

private theorem divisionFactorInv_span {A : Type*} [CommRing A] [Algebra (𝓞 F) A]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j n : ℕ) :
    Ideal.span {divisionFactorInv G v w A j} ^ n =
      (Ideal.span {familyDivisionFactor G v w A j ^ n}).map
        (algebraMap (LocalDisc F H w A) (LocalDiscInv F H v w A)) := by
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
  rfl

private theorem divisionFactorInv_natural {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (𝓞 F) A] [Algebra (𝓞 F) B] (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (f : A →ₐ[𝓞 F] B) :
    LocalDiscInv.baseChange F H v w f (divisionFactorInv G v w A j) =
      divisionFactorInv G v w B j := by
  rw [divisionFactorInv, LocalDiscInv.baseChange_algebraMap, familyDivisionFactor_baseChange]
  rfl

private theorem uniformizer_natural {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (𝓞 F) A] [Algebra (𝓞 F) B] (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (f : A →ₐ[𝓞 F] B) :
    LocalDisc.baseChange F H w f (localDiscUniformizer F H v w A) =
      localDiscUniformizer F H v w B := by
  have e : (PowerSeries.map (LocalCoeffRing.baseChange F H w f)).comp
      (PowerSeries.map (LocalCoeffRing.fromInt F H w A)) =
      PowerSeries.map (LocalCoeffRing.fromInt F H w B) := by
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  exact RingHom.congr_fun e
    (PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))))

private theorem familyFactor_zero (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (A : Type*) [CommRing A] [Algebra (𝓞 F) A] :
    familyDivisionFactor G v w A 0 = PowerSeries.X := by
  rw [familyDivisionFactor, IntegralModel.localDivisionFactor, IntegralModel.divisionFactor,
    localDiscMap, PowerSeries.map_X]
  exact PowerSeries.map_X (LocalCoeffRing.fromInt F H w A)

private theorem quotientMap_eq_baseChange (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j n : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (𝓞 F) A] [Algebra (𝓞 F) B]
    (f : A →ₐ[𝓞 F] B) (h : Ideal.span {familyDivisionFactor G v w A (j + 1) ^ n} ≤
      (Ideal.span {familyDivisionFactor G v w B (j + 1) ^ n}).comap (LocalDisc.baseChange F H w f)) :
    Ideal.quotientMap _ _ h = LocalDiscQuot.baseChange G v w A j n f := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (LocalDiscQuot.baseChange_mk G v w A j n f a).symm

-- At index zero the factor is X. Higher indices use the monomial basis above.
private theorem divisionLevel_equalizer (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j n : ℕ) (hff : Module.FaithfullyFlat R R') :
    QuotientEqualizer (LocalDisc.baseChange F H w (descentMap F R R'))
      (LocalDisc.baseChange F H w (descentP1 F R R'))
      (LocalDisc.baseChange F H w (descentP2 F R R'))
      (Ideal.span {familyDivisionFactor G v w R j ^ n})
      (Ideal.span {familyDivisionFactor G v w R' j ^ n})
      (Ideal.span {familyDivisionFactor G v w (DescentPair R R') j ^ n}) := by
  cases j with
  | zero =>
    simp only [familyFactor_zero]
    exact truncated_equalizer (localCoeffRing_equalizer w hff) n
  | succ j =>
    intro hf hg hh
    rw [quotientMap_eq_baseChange _ _ _ _ _ _ hf, quotientMap_eq_baseChange _ _ _ _ _ _ hg,
      quotientMap_eq_baseChange _ _ _ _ _ _ hh]
    exact localDiscQuot_equalizer G v w hw j n hff

end DivisionLevels

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 415. Exactness of
`0 → P^+_{w,j,R} → P^+_{w,j,R'} → P^+_{w,j, R' ⊗_R R'}` (inverting `ϖ` and taking the limit). -/
theorem divisionDisc_equalizer (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (DivisionDisc.baseChange G v w j (descentMap F R R'))
      (DivisionDisc.baseChange G v w j (descentP1 F R R'))
      (DivisionDisc.baseChange G v w j (descentP2 F R R')) := by
  refine completion_equalizer (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)
    (span_comap_of_eq (divisionFactorInv_natural G v w j (descentMap F R R')))
    (span_comap_of_eq (divisionFactorInv_natural G v w j (descentP1 F R R')))
    (span_comap_of_eq (divisionFactorInv_natural G v w j (descentP2 F R R')))
    (DivisionDisc.baseChange_algebraMap G v w j (descentMap F R R'))
    (DivisionDisc.baseChange_algebraMap G v w j (descentP1 F R R'))
    (DivisionDisc.baseChange_algebraMap G v w j (descentP2 F R R')) fun n => ?_
  rw [divisionFactorInv_span, divisionFactorInv_span, divisionFactorInv_span]
  refine (divisionLevel_equalizer G v w hw j n hff).away ?_ ?_ ?_
    (uniformizer_natural v w (descentMap F R R'))
    (uniformizer_natural v w (descentP1 F R R'))
    (uniformizer_natural v w (descentP2 F R R'))
    (LocalDiscInv.baseChange_algebraMap v w (descentMap F R R'))
    (LocalDiscInv.baseChange_algebraMap v w (descentP1 F R R'))
    (LocalDiscInv.baseChange_algebraMap v w (descentP2 F R R'))
  all_goals
    apply span_comap_of_eq
    rw [map_pow, familyDivisionFactor_baseChange]

private theorem divisionFactorDisc_baseChange (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁]
    [Algebra (𝓞 F) R₀] [Algebra (𝓞 F) R₁] (f : R₀ →ₐ[𝓞 F] R₁) :
    DivisionDisc.baseChange G v w j f (divisionFactorDisc G v w R₀ j) =
      divisionFactorDisc G v w R₁ j := by
  have h := RingHom.congr_fun (DivisionDisc.baseChange_comp_toDivisionDisc G v w j f)
    (familyDivisionFactor G v w R₀ j)
  exact h.trans (congrArg (toDivisionDisc G v w R₁ j) (familyDivisionFactor_baseChange G f v w j))

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.2) (`sht:equal`), p. 415. Exactness of
`0 → P_{w,j,R} → P_{w,j,R'} → P_{w,j, R' ⊗_R R'}` (inverting `d_{v,j}`). -/
theorem puncturedDivisionDisc_equalizer (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (PuncturedDivisionDisc.baseChange G v w j (descentMap F R R'))
      (PuncturedDivisionDisc.baseChange G v w j (descentP1 F R R'))
      (PuncturedDivisionDisc.baseChange G v w j (descentP2 F R R')) := by
  exact away_equalizer (divisionFactorDisc_baseChange G v w j (descentMap F R R'))
    (divisionFactorDisc_baseChange G v w j (descentP1 F R R'))
    (divisionFactorDisc_baseChange G v w j (descentP2 F R R'))
    (PuncturedDivisionDisc.baseChange_algebraMap _ _ _ _ _)
    (PuncturedDivisionDisc.baseChange_algebraMap _ _ _ _ _)
    (PuncturedDivisionDisc.baseChange_algebraMap _ _ _ _ _) (divisionDisc_equalizer G v w hw j hff)

end EqualizerTheorems

end EqualizerSequences

/-! ### Descent data and Proposition IV.2.2.2.2 (`sht:descent`) -/

section StackDescent

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section PullbackCoherence
variable {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
variable [Algebra R R'] [IsScalarTower (𝓞 F) R R']

/-- Canonical `S_{R' ⊗_R R'}`-linear isomorphism `p₁^* (f^* M) ≃ₗ p₂^* (f^* M)` arising from
`p₁ ∘ f = p₂ ∘ f`. -/
@[expose] def canonicalPairEquiv (M : Type*) [AddCommGroup M] [Module (GlobalDisc F H R) M] :
    PullbackModule (GlobalDisc.baseChange F H (descentP1 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentMap F R R')) M)
      ≃ₗ[GlobalDisc F H (DescentPair R R')]
      PullbackModule (GlobalDisc.baseChange F H (descentP2 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentMap F R R')) M) :=
  let h : (GlobalDisc.baseChange F H (descentP1 F R R')).comp
        (GlobalDisc.baseChange F H (descentMap F R R')) =
      (GlobalDisc.baseChange F H (descentP2 F R R')).comp
        (GlobalDisc.baseChange F H (descentMap F R R')) := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  ((PullbackModule.compEquiv _ _ M).trans (PullbackModule.congr h M)).trans
    (PullbackModule.compEquiv _ _ M).symm

/-- Canonical `S_{R' ⊗_R R' ⊗_R R'}`-linear coherence isomorphism `p₁₂^* p₁^* M' ≃ₗ p₁₃^* p₁^* M'`. -/
@[expose] def tripleCoh1 (M' : Type*) [AddCommGroup M'] [Module (GlobalDisc F H R') M'] :
    PullbackModule (GlobalDisc.baseChange F H (descentP12 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentP1 F R R')) M')
      ≃ₗ[GlobalDisc F H (DescentTriple R R')]
      PullbackModule (GlobalDisc.baseChange F H (descentP13 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentP1 F R R')) M') :=
  let h : (GlobalDisc.baseChange F H (descentP12 F R R')).comp
        (GlobalDisc.baseChange F H (descentP1 F R R')) =
      (GlobalDisc.baseChange F H (descentP13 F R R')).comp
        (GlobalDisc.baseChange F H (descentP1 F R R')) := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP12_comp_descentP1]
  ((PullbackModule.compEquiv _ _ M').trans (PullbackModule.congr h M')).trans
    (PullbackModule.compEquiv _ _ M').symm

/-- Canonical `S_{R' ⊗_R R' ⊗_R R'}`-linear coherence isomorphism `p₁₂^* p₂^* M' ≃ₗ p₂₃^* p₁^* M'`. -/
@[expose] def tripleCoh2 (M' : Type*) [AddCommGroup M'] [Module (GlobalDisc F H R') M'] :
    PullbackModule (GlobalDisc.baseChange F H (descentP12 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentP2 F R R')) M')
      ≃ₗ[GlobalDisc F H (DescentTriple R R')]
      PullbackModule (GlobalDisc.baseChange F H (descentP23 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentP1 F R R')) M') :=
  let h : (GlobalDisc.baseChange F H (descentP12 F R R')).comp
        (GlobalDisc.baseChange F H (descentP2 F R R')) =
      (GlobalDisc.baseChange F H (descentP23 F R R')).comp
        (GlobalDisc.baseChange F H (descentP1 F R R')) := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP12_comp_descentP2]
  ((PullbackModule.compEquiv _ _ M').trans (PullbackModule.congr h M')).trans
    (PullbackModule.compEquiv _ _ M').symm

/-- Canonical `S_{R' ⊗_R R' ⊗_R R'}`-linear coherence isomorphism `p₁₃^* p₂^* M' ≃ₗ p₂₃^* p₂^* M'`. -/
@[expose] def tripleCoh3 (M' : Type*) [AddCommGroup M'] [Module (GlobalDisc F H R') M'] :
    PullbackModule (GlobalDisc.baseChange F H (descentP13 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentP2 F R R')) M')
      ≃ₗ[GlobalDisc F H (DescentTriple R R')]
      PullbackModule (GlobalDisc.baseChange F H (descentP23 F R R'))
        (PullbackModule (GlobalDisc.baseChange F H (descentP2 F R R')) M') :=
  let h : (GlobalDisc.baseChange F H (descentP13 F R R')).comp
        (GlobalDisc.baseChange F H (descentP2 F R R')) =
      (GlobalDisc.baseChange F H (descentP23 F R R')).comp
        (GlobalDisc.baseChange F H (descentP2 F R R')) := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP13_comp_descentP2]
  ((PullbackModule.compEquiv _ _ M').trans (PullbackModule.congr h M')).trans
    (PullbackModule.compEquiv _ _ M').symm

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), pp. 414–415. A descent
datum for `Sht_{G,r}` along `R → R'`: an object `obj : Shtuka G R' r` together with an
isomorphism `descentIso : p₁^* obj ≃ p₂^* obj` over `R' ⊗_R R'` satisfying the cocycle condition
`p₂₃^* φ ∘ e₂ ∘ p₁₂^* φ = e₃ ∘ p₁₃^* φ ∘ e₁` over `R' ⊗_R R' ⊗_R R'`. -/
structure ShtukaDescentDatum.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) (R' : Type uR') [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) where
  obj : Shtuka.{uF, uH, uR', uM} G R' r
  descentIso :
    ShtukaEquiv ((Shtuka.pullback G (descentP1 F R R') r).obj obj)
      ((Shtuka.pullback G (descentP2 F R R') r).obj obj)
  cocycle :
    ((PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP12 F R R'))
        descentIso.toLinearEquiv).trans (tripleCoh2 (F := F) (H := H) (R := R) (R' := R') obj.carrier)).trans
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP23 F R R'))
        descentIso.toLinearEquiv) =
    ((tripleCoh1 (F := F) (H := H) (R := R) (R' := R') obj.carrier).trans
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP13 F R R'))
        descentIso.toLinearEquiv)).trans
      (tripleCoh3 (F := F) (H := H) (R := R) (R' := R') obj.carrier)

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), pp. 414–415. A descent
datum for `Sht^{ad}_{G,r}` along `R → R'`, with the same cocycle condition over
`R' ⊗_R R' ⊗_R R'`. -/
structure AdicShtukaDescentDatum.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) (R' : Type uR') [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) where
  obj : AdicShtuka.{uF, uH, uR', uM} G R' r
  descentIso :
    AdicShtukaEquiv ((AdicShtuka.pullback G (descentP1 F R R') r).obj obj)
      ((AdicShtuka.pullback G (descentP2 F R R') r).obj obj)
  cocycle :
    ((PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP12 F R R'))
        descentIso.toLinearEquiv).trans (tripleCoh2 (F := F) (H := H) (R := R) (R' := R') obj.carrier)).trans
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP23 F R R'))
        descentIso.toLinearEquiv) =
    ((tripleCoh1 (F := F) (H := H) (R := R) (R' := R') obj.carrier).trans
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP13 F R R'))
        descentIso.toLinearEquiv)).trans
      (tripleCoh3 (F := F) (H := H) (R := R) (R' := R') obj.carrier)

end PullbackCoherence

variable {g : Ground F H} {c : CoherentGenerators g}

section ZeroRing

private theorem subsingleton_ring_target {A B : Type*} [CommRing A] [CommRing B]
    [Subsingleton A] (f : A →+* B) : Subsingleton B :=
  subsingleton_of_zero_eq_one
    ((f.map_zero).symm.trans ((congrArg f (Subsingleton.elim (0 : A) 1)).trans f.map_one))

private theorem globalDisc_subsingleton {F H : Type*} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    [Subsingleton R] : Subsingleton (GlobalDisc F H R) := by
  have : Subsingleton ((𝓞 H) ⊗[𝓞 F] R) :=
    subsingleton_ring_target (Algebra.TensorProduct.includeRight (R := 𝓞 F)
      (A := 𝓞 H) (B := R)).toRingHom
  refine ⟨fun x y => (GlobalDisc.ringEquiv F H R).injective (PowerSeries.ext fun n => ?_)⟩
  exact Subsingleton.elim _ _

private def linearEquiv_over_zero {A M N : Type*} [CommRing A] [Subsingleton A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] : M ≃ₗ[A] N := by
  have : Subsingleton M := Module.subsingleton A M
  have : Subsingleton N := Module.subsingleton A N
  exact LinearEquiv.ofSubsingleton M N

private theorem linearMap_eq_over_zero {A M N : Type*} [CommRing A] [Subsingleton A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f g : M →ₗ[A] N) : f = g := by
  have : Subsingleton N := Module.subsingleton A N
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

end ZeroRing

/-- Paper: Complete IV.2.2.1, p. 413; Proposition IV.2.2.2.2, p. 414. For the zero ring
(`Subsingleton R`), `Sht_{G,r}(R)` is a point. -/
theorem shtuka_zero_ring_isPoint.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) [CommRing R] [Algebra (𝓞 F) R] [Subsingleton R] (r : ℕ) :
    Nonempty (Shtuka.{uF, uH, uR, uM} G R r) ∧
      ∀ X Y : Shtuka.{uF, uH, uR, uM} G R r, Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  have : Subsingleton (GlobalDisc F H R) := globalDisc_subsingleton R
  obtain ⟨⟨V⟩, _⟩ := vect_zero_ring_isPoint.{max uH uR, uM} (GlobalDisc F H R) r
  refine ⟨⟨?_⟩, fun X Y => ⟨⟨?_⟩, ⟨?_⟩⟩⟩
  · refine { carrier := V.carrier, rank_eq := V.rank_eq, edge := fun v w _ j => ?_ }
    have := subsingleton_ring_target (globalToPuncturedDisc G v w R (j + 1))
    exact linearEquiv_over_zero
  · exact ({ toLinearEquiv := linearEquiv_over_zero
             comm := fun v w _ j => by
               have := subsingleton_ring_target (globalToPuncturedDisc G v w R (j + 1))
               exact linearMap_eq_over_zero _ _ } : ShtukaEquiv X Y)
  · intro (e₁ : ShtukaEquiv X Y) (e₂ : ShtukaEquiv X Y)
    have := Module.subsingleton (GlobalDisc F H R) Y.carrier
    exact ShtukaEquiv.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)

/-- Paper: Complete IV.2.2.1, p. 413; Proposition IV.2.2.2.2, p. 414. For the zero ring
(`Subsingleton R`), `Sht^{ad}_{G,r}(R)` is a point. -/
theorem adicShtuka_zero_ring_isPoint.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) [CommRing R] [Algebra (𝓞 F) R] [Subsingleton R] (r : ℕ) :
    Nonempty (AdicShtuka.{uF, uH, uR, uM} G R r) ∧
      ∀ X Y : AdicShtuka.{uF, uH, uR, uM} G R r, Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  have : Subsingleton (GlobalDisc F H R) := globalDisc_subsingleton R
  obtain ⟨⟨V⟩, _⟩ := vect_zero_ring_isPoint.{max uH uR, uM} (GlobalDisc F H R) r
  refine ⟨⟨?_⟩, fun X Y => ⟨⟨?_⟩, ⟨?_⟩⟩⟩
  · refine { carrier := V.carrier, rank_eq := V.rank_eq, adicComp := fun v w hw => ?_ }
    have := subsingleton_ring_target (legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)
    exact linearEquiv_over_zero
  · exact ({ toLinearEquiv := linearEquiv_over_zero
             comm := fun v w hw => by
               have := subsingleton_ring_target (legMap G (canonicalLocalGround g hw) R
                 (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)
               exact linearMap_eq_over_zero _ _ } : AdicShtukaEquiv X Y)
  · intro (e₁ : AdicShtukaEquiv X Y) (e₂ : AdicShtukaEquiv X Y)
    have := Module.subsingleton (GlobalDisc F H R) Y.carrier
    exact AdicShtukaEquiv.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)

-- For finite products we need the splittings induced by the actual two projections
-- at each stage of the construction, including localization and completion.
section ProductRings

variable (R S : Type*) [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]

-- Split the tensor product at each truncation and check the inverse respects the tower.
private theorem localCoeff_product (w : HeightOneSpectrum (𝓞 H)) :
    Function.Bijective ((LocalCoeffRing.baseChange F H w (AlgHom.fst (𝓞 F) R S)).prod
      (LocalCoeffRing.baseChange F H w (AlgHom.snd (𝓞 F) R S))) := by
  let fst := AlgHom.fst (𝓞 F) R S
  let snd := AlgHom.snd (𝓞 F) R S
  let E (n : ℕ) := TensorProduct.prodRight (𝓞 F) (𝓞 F) (LocalCoeffQuot H w n) R S
  have hproj (n : ℕ) (z : LocalCoeffQuot H w n ⊗[𝓞 F] (R × S)) :
      ((Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w n)) fst) z,
       (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w n)) snd) z) = E n z := by
    induction z using TensorProduct.inductionOn with
    | tmul a t => rfl
    | add a b ha hb =>
      simpa only [map_add, Prod.mk_add_mk] using congrArg₂ (· + ·) ha hb
  have hstep (n : ℕ) (z : LocalCoeffQuot H w (n + 1) ⊗[𝓞 F] (R × S)) :
      E n (localCoeffTowerStep F H w (R × S) n z) =
        (localCoeffTowerStep F H w R n (E (n + 1) z).1,
         localCoeffTowerStep F H w S n (E (n + 1) z).2) := by
    induction z using TensorProduct.inductionOn with
    | tmul a t => rfl
    | add a b ha hb =>
      simpa only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] using congrArg₂ (· + ·) ha hb
  have hπ (n : ℕ) (z : LocalCoeffRing F H w (R × S)) :
      (LocalCoeffRing.π F H w R n (LocalCoeffRing.baseChange F H w fst z),
       LocalCoeffRing.π F H w S n (LocalCoeffRing.baseChange F H w snd z)) =
        E n (LocalCoeffRing.π F H w (R × S) n z) := by
    simpa only [LocalCoeffRing.π_baseChange] using hproj n (LocalCoeffRing.π F H w (R × S) n z)
  refine ⟨fun z z' he => (LocalCoeffRing.isRingTowerLimit F H w (R × S)).ext fun n => ?_, ?_⟩
  · apply (E n).injective
    rw [← hπ, ← hπ]
    exact Prod.ext (congrArg (LocalCoeffRing.π F H w R n ∘ Prod.fst) he)
      (congrArg (LocalCoeffRing.π F H w S n ∘ Prod.snd) he)
  · rintro ⟨a, b⟩
    let coords (n : ℕ) := (E n).symm (LocalCoeffRing.π F H w R n a, LocalCoeffRing.π F H w S n b)
    have recover (n : ℕ) : E n (coords n) =
        (LocalCoeffRing.π F H w R n a, LocalCoeffRing.π F H w S n b) :=
      (E n).apply_symm_apply _
    have hcoords (n : ℕ) : localCoeffTowerStep F H w (R × S) n (coords (n + 1)) = coords n := by
      apply (E n).injective
      rw [hstep, recover, recover]
      exact Prod.ext ((LocalCoeffRing.isRingTowerLimit F H w R).τ_π n a)
        ((LocalCoeffRing.isRingTowerLimit F H w S).τ_π n b)
    let lim := LocalCoeffRing.isRingTowerLimit F H w (R × S)
    let z := lim.lift coords hcoords
    have hpair (n : ℕ) := hπ n z
    simp only [z, lim.π_lift, recover] at hpair
    refine ⟨z, Prod.ext ?_ ?_⟩
    · exact (LocalCoeffRing.isRingTowerLimit F H w R).ext fun n => congrArg Prod.fst (hpair n)
    · exact (LocalCoeffRing.isRingTowerLimit F H w S).ext fun n => congrArg Prod.snd (hpair n)

private theorem powerSeries_product {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} (h : Function.Bijective (f.prod g)) :
    Function.Bijective ((PowerSeries.map f).prod (PowerSeries.map g)) := by
  constructor
  · intro a b hab
    apply PowerSeries.ext
    intro n
    apply h.injective
    have he := congrArg (fun z => (PowerSeries.coeff n z.1, PowerSeries.coeff n z.2)) hab
    simpa only [RingHom.prod_apply, PowerSeries.coeff_map] using he
  · rintro ⟨a, b⟩
    have hc (n : ℕ) := h.surjective (PowerSeries.coeff n a, PowerSeries.coeff n b)
    choose c hc using hc
    refine ⟨PowerSeries.mk c, Prod.ext ?_ ?_⟩
    · apply PowerSeries.ext
      intro n
      simp only [RingHom.prod_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact congrArg Prod.fst (hc n)
    · apply PowerSeries.ext
      intro n
      simp only [RingHom.prod_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact congrArg Prod.snd (hc n)

private theorem localDisc_product (w : HeightOneSpectrum (𝓞 H)) :
    Function.Bijective ((LocalDisc.baseChange F H w (AlgHom.fst (𝓞 F) R S)).prod
      (LocalDisc.baseChange F H w (AlgHom.snd (𝓞 F) R S))) :=
  powerSeries_product (localCoeff_product (F := F) R S w)

private theorem globalDisc_product :
    Function.Bijective ((GlobalDisc.baseChange F H (AlgHom.fst (𝓞 F) R S)).prod
      (GlobalDisc.baseChange F H (AlgHom.snd (𝓞 F) R S))) := by
  apply powerSeries_product
  let E := TensorProduct.prodRight (𝓞 F) (𝓞 F) (𝓞 H) R S
  have e : ⇑(((Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H))
      (AlgHom.fst (𝓞 F) R S)).toRingHom).prod
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H))
        (AlgHom.snd (𝓞 F) R S)).toRingHom) = ⇑E := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [e]
  exact E.bijective

private theorem away_product {A B C A' B' C' : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing A'] [CommRing B'] [CommRing C']
    [Algebra A A'] [Algebra B B'] [Algebra C C']
    {s : A} {t : B} {u : C} [IsLocalization.Away s A'] [IsLocalization.Away t B']
    [IsLocalization.Away u C']
    {f : A →+* B} {g : A →+* C} {f' : A' →+* B'} {g' : A' →+* C'}
    (hf : f s = t) (hg : g s = u)
    (ef : ∀ x, f' (algebraMap A A' x) = algebraMap B B' (f x))
    (eg : ∀ x, g' (algebraMap A A' x) = algebraMap C C' (g x))
    (e : Function.Bijective (f.prod g)) : Function.Bijective (f'.prod g') := by
  have inj (x : A') (hx : (f'.prod g') x = 0) : x = 0 := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s x
    have h₁ : algebraMap B B' (f a) = algebraMap B B' 0 := by
      rw [← ef, ← ha, map_mul, show f' x = 0 from congrArg Prod.fst hx, zero_mul, map_zero]
    have h₂ : algebraMap C C' (g a) = algebraMap C C' 0 := by
      rw [← eg, ← ha, map_mul, show g' x = 0 from congrArg Prod.snd hx, zero_mul, map_zero]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq t h₁
    obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq u h₂
    have hz : s ^ (k + l) * a = 0 := by
      apply e.1
      rw [map_zero]
      refine Prod.ext ?_ ?_
      · change f _ = 0
        rw [map_mul, map_pow, hf, add_comm, pow_add, mul_assoc, hk, mul_zero, mul_zero]
      · change g _ = 0
        rw [map_mul, map_pow, hg, pow_add, mul_assoc, hl, mul_zero, mul_zero]
    apply ((IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + (k + l))).mul_left_inj).mp
    rw [zero_mul, pow_add, ← mul_assoc, ha, ← map_pow, ← map_mul, mul_comm, hz, map_zero]
  refine ⟨fun x y hxy => sub_eq_zero.mp (inj (x - y) (by rw [map_sub, hxy, sub_self])), ?_⟩
  rintro ⟨b, c⟩
  obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj t b
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj u c
  obtain ⟨a, ha⟩ := e.2 (x * t ^ n, y * u ^ m)
  let d := (IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (m+n)).unit
  let z := algebraMap A A' a * ↑d⁻¹
  have hz : z * algebraMap A A' s ^ (m+n) = algebraMap A A' a :=
    Units.inv_mul_cancel_right _ d
  refine ⟨z, Prod.ext ?_ ?_⟩
  · apply ((IsLocalization.Away.algebraMap_pow_isUnit (S := B') t (m+n)).mul_left_inj).mp
    have he := congrArg f' hz
    rw [map_mul, map_pow, ef, ef, hf, show f a = x * t ^ n from congrArg Prod.fst ha,
      map_mul (algebraMap B B'), map_pow, ← hx, mul_assoc b, ← pow_add] at he
    exact he
  · apply ((IsLocalization.Away.algebraMap_pow_isUnit (S := C') u (m+n)).mul_left_inj).mp
    have he := congrArg g' hz
    rw [map_mul, map_pow, eg, eg, hg, show g a = y * u ^ m from congrArg Prod.snd ha,
      map_mul (algebraMap C C'), map_pow, ← hy, mul_assoc c, ← pow_add, add_comm n m] at he
    exact he

private theorem adicRing_product (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) :
    Function.Bijective ((AdicLocalRing.baseChange G v w (AlgHom.fst (𝓞 F) R S)).prod
      (AdicLocalRing.baseChange G v w (AlgHom.snd (𝓞 F) R S))) :=
  away_product (familyDivisionFactor_baseChange G (AlgHom.fst (𝓞 F) R S) v w 1)
    (familyDivisionFactor_baseChange G (AlgHom.snd (𝓞 F) R S) v w 1)
    (AdicLocalRing.baseChange_algebraMap _ _ _ _) (AdicLocalRing.baseChange_algebraMap _ _ _ _)
    (localDisc_product R S w)

end ProductRings

section ProductModules

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  {f : A →+* B} {g : A →+* C}

private theorem prod_bijective {X Y Z W : Type*} [Nonempty X] [Nonempty Y]
    {a : X → Z} {b : Y → W} :
    Function.Bijective (Prod.map a b) ↔ Function.Bijective a ∧ Function.Bijective b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  constructor
  · intro h
    refine ⟨⟨fun u v e => congrArg Prod.fst (h.1 (a₁ := (u,y)) (a₂ := (v,y))
      (Prod.ext e rfl)), fun z => ?_⟩, ⟨fun u v e => congrArg Prod.snd
        (h.1 (a₁ := (x,u)) (a₂ := (x,v)) (Prod.ext rfl e)), fun w => ?_⟩⟩
    · obtain ⟨p, hp⟩ := h.2 (z, b y)
      exact ⟨p.1, congrArg Prod.fst hp⟩
    · obtain ⟨p, hp⟩ := h.2 (a x, w)
      exact ⟨p.2, congrArg Prod.snd hp⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun _ _ e => Prod.ext (ha.1 (congrArg Prod.fst e)) (hb.1 (congrArg Prod.snd e)), ?_⟩
    rintro ⟨z,w⟩
    obtain ⟨u, rfl⟩ := ha.2 z
    obtain ⟨v, rfl⟩ := hb.2 w
    exact ⟨(u,v), rfl⟩

private def scalarSplit (h : Function.Bijective (f.prod g)) :
    A ≃ₗ[A] ScalarTarget f × ScalarTarget g :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap A (ScalarTarget f)).prod (Algebra.linearMap A (ScalarTarget g))) h

private theorem pullback_pair_bijective (h : Function.Bijective (f.prod g))
    (M : Type*) [AddCommGroup M] [Module A M] :
    Function.Bijective (fun m : M => (PullbackModule.toBase f M m, PullbackModule.toBase g M m)) := by
  let e := ((TensorProduct.lid A M).symm.trans
    (TensorProduct.congr (scalarSplit h) (LinearEquiv.refl A M))).trans
      (TensorProduct.prodLeft A A (ScalarTarget f) (ScalarTarget g) M)
  have he : (fun m : M => (PullbackModule.toBase f M m, PullbackModule.toBase g M m)) = ⇑e := by
    funext m
    have h1 : scalarSplit h 1 = (1, 1) := Prod.ext f.map_one g.map_one
    simp only [e, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
      h1, LinearEquiv.refl_apply, TensorProduct.prodLeft_tmul, PullbackModule.toBase_apply]
    rfl
  rw [he]
  exact e.bijective

private theorem pullback_pair_equiv (h : Function.Bijective (f.prod g))
    (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] :
    Function.Bijective (fun e : M ≃ₗ[A] N =>
      (PullbackModule.mapEquiv f e, PullbackModule.mapEquiv g e)) := by
  let p := Equiv.ofBijective _ (pullback_pair_bijective h M)
  let q := Equiv.ofBijective _ (pullback_pair_bijective h N)
  have eq (m : N) : q m = (PullbackModule.tmul f 1 m, PullbackModule.tmul g 1 m) :=
    Prod.ext (PullbackModule.toBase_apply f m) (PullbackModule.toBase_apply g m)
  constructor
  · intro a b e
    apply LinearEquiv.ext
    intro m
    apply q.injective
    rw [eq, eq, ← PullbackModule.mapEquiv_tmul, ← PullbackModule.mapEquiv_tmul,
      ← PullbackModule.mapEquiv_tmul, ← PullbackModule.mapEquiv_tmul]
    exact congrArg (fun z => (z.1 (PullbackModule.tmul f 1 m), z.2 (PullbackModule.tmul g 1 m))) e
  · rintro ⟨a,b⟩
    let k := (p.trans (Equiv.prodCongr a.toEquiv b.toEquiv)).trans q.symm
    have hk (m : M) : q (k m) = (a (PullbackModule.tmul f 1 m), b (PullbackModule.tmul g 1 m)) :=
      (q.apply_symm_apply _).trans
        (Prod.ext (congrArg a (PullbackModule.toBase_apply f m))
          (congrArg b (PullbackModule.toBase_apply g m)))
    let e : M ≃ₗ[A] N := { k with
      toFun := fun x => k x
      map_add' := fun x y => q.injective (by
        refine (hk (x + y)).trans ?_
        simpa only [eq, PullbackModule.tmul_add, map_add, Prod.mk_add_mk] using
          (congrArg₂ (· + ·) (hk x) (hk y)).symm)
      map_smul' := fun r x => q.injective (by
        refine (hk (r • x)).trans ?_
        have hx := congrArg (fun z : PullbackModule f N × PullbackModule g N =>
          (f r • z.1, g r • z.2)) (hk x)
        simpa only [eq, RingHom.id_apply, ← map_smul, PullbackModule.smul_tmul, mul_one,
          PullbackModule.tmul_smul, one_mul] using hx.symm) }
    refine ⟨e, Prod.ext ?_ ?_⟩
    · apply LinearEquiv.toLinearMap_injective
      apply PullbackModule.semilinear_ext
      intro x
      have ex := hk x
      rw [eq] at ex
      simp only [LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_tmul]
      exact congrArg Prod.fst ex
    · apply LinearEquiv.toLinearMap_injective
      apply PullbackModule.semilinear_ext
      intro x
      have ex := hk x
      rw [eq] at ex
      simp only [LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_tmul]
      exact congrArg Prod.snd ex

private theorem product_rank {M N : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] [AddCommGroup N] [Module B N] {r : ℕ}
    (e : PullbackModule f M ≃ₗ[B] N) (hr : ∀ p, Module.rankAtStalk (R := B) N p = r)
    (hf : Function.Surjective f) (p : PrimeSpectrum A) (hp : RingHom.ker f ≤ p.asIdeal) :
    Module.rankAtStalk (R := A) M p = r := by
  have h : p ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [range_comap_of_surjective _ f hf, PrimeSpectrum.mem_zeroLocus]
    exact hp
  obtain ⟨q,rfl⟩ := h
  let := f.toAlgebra
  exact (Module.rankAtStalk_baseChange (R := A) (M := M) (S := B) q).symm.trans
    ((congrFun (Module.rankAtStalk_eq_of_equiv e) q).trans (hr q))

-- Restrict both modules to A and form their product. Every prime contains the kernel
-- of at least one projection, so it suffices to check the rank on each factor.
private theorem glue_vect.{a,b,c',m,n} {A : Type a} {B : Type b} {C : Type c'}
    [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : A →+* C}
    (h : Function.Bijective (f.prod g)) {r : ℕ} (X : Vect.{b,m} B r) (Y : Vect.{c',n} C r) :
    ∃ Z : Vect.{a,max a m n} A r, Nonempty (PullbackModule f Z.carrier ≃ₗ[B] X.carrier) ∧
      Nonempty (PullbackModule g Z.carrier ≃ₗ[C] Y.carrier) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := Module.compHom X.carrier f
  let := Module.compHom Y.carrier g
  have : IsScalarTower A B X.carrier := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A C Y.carrier := .of_algebraMap_smul fun _ _ => rfl
  let E : A ≃ₗ[A] B × C := scalarSplit h
  have hf : Function.Surjective f := fun b => let ⟨x,hx⟩ := h.2 (b,0); ⟨x, congrArg Prod.fst hx⟩
  have hg : Function.Surjective g := fun c => let ⟨x,hx⟩ := h.2 (0,c); ⟨x, congrArg Prod.snd hx⟩
  have : Module.Finite A B := .of_surjective (Algebra.linearMap A B) hf
  have : Module.Finite A C := .of_surjective (Algebra.linearMap A C) hg
  have : Module.Projective A (B × C) := .of_equiv' E
  have : Module.Projective A B := .of_split (LinearMap.inl A B C) (LinearMap.fst A B C) rfl
  have : Module.Projective A C := .of_split (LinearMap.inr A B C) (LinearMap.snd A B C) rfl
  have : Module.Finite A X.carrier := .trans B _
  have : Module.Finite A Y.carrier := .trans C _
  have : Module.Projective A X.carrier := .trans A B _
  have : Module.Projective A Y.carrier := .trans A C _
  let M := ULift.{a} (X.carrier × Y.carrier)
  let p : M →ₛₗ[f] X.carrier := ⟨⟨fun x => x.down.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let q : M →ₛₗ[g] Y.carrier := ⟨⟨fun x => x.down.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let u := PullbackModule.liftSemi f (RingHom.id B) p
  let v := PullbackModule.liftSemi g (RingHom.id C) q
  have bij : Function.Bijective (Prod.map u v) := by
    rw [← Function.Bijective.of_comp_iff _ (pullback_pair_bijective h M)]
    have he : (Prod.map u v) ∘ (fun x : M =>
        (PullbackModule.toBase f M x, PullbackModule.toBase g M x)) = ULift.down := by
      funext x
      simp only [Function.comp_apply, Prod.map_apply, PullbackModule.toBase_apply, u, v,
        PullbackModule.liftSemi_tmul, RingHom.id_apply, one_smul]
      rfl
    rw [he]
    exact Equiv.ulift.bijective
  obtain ⟨hu,hv⟩ := prod_bijective.mp bij
  let e := LinearEquiv.ofBijective u hu
  let d := LinearEquiv.ofBijective v hv
  refine ⟨{ carrier := M, rank_eq := fun p => ?_ }, ⟨e⟩, ⟨d⟩⟩
  by_cases hp : RingHom.ker f ≤ p.asIdeal
  · exact product_rank e X.rank_eq hf p hp
  · apply product_rank d Y.rank_eq hg p
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hp
    intro y hy
    have hxy : x * y = 0 := h.1 (by
      rw [map_zero]
      exact Prod.ext (by rw [RingHom.prod_apply, map_mul, RingHom.mem_ker.mp hx, zero_mul]; rfl)
        (by rw [RingHom.prod_apply, map_mul g, RingHom.mem_ker.mp hy, mul_zero]; rfl))
    exact (p.isPrime.mem_or_mem (hxy.symm ▸ p.asIdeal.zero_mem)).resolve_left hx'

end ProductModules

-- A comparison has two legs from the global ring to a local ring. Transport along
-- the base change squares for both legs works for products and for descent.
section ProductComparison

variable {A A' L L' : Type*} [CommRing A] [CommRing A'] [CommRing L] [CommRing L']
variable {a : A →+* A'} {b : L →+* L'} {l : A →+* L} {l' : A' →+* L'}
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private def productLeg (h : l'.comp a = b.comp l) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule l' (PullbackModule a M) ≃ₗ[L'] PullbackModule b (PullbackModule l M) :=
  ((PullbackModule.compEquiv a l' M).trans (PullbackModule.congr h M)).trans
    (PullbackModule.compEquiv l b M).symm

private theorem productLeg_tmul (h : l'.comp a = b.comp l) (t : L') (s : A') (m : M) :
    productLeg h M (PullbackModule.tmul l' t (PullbackModule.tmul a s m)) =
      PullbackModule.tmul b (t * l' s) (PullbackModule.tmul l 1 m) := by
  simp only [productLeg, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem productLeg_natural (h : l'.comp a = b.comp l) (e : M ≃ₗ[A] N) :
    (PullbackModule.mapEquiv l' (PullbackModule.mapEquiv a e)).trans (productLeg h N) =
      (productLeg h M).trans (PullbackModule.mapEquiv b (PullbackModule.mapEquiv l e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul s m =>
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      productLeg_tmul]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem productMap_trans (b : L →+* L') {U V W : Type*}
    [AddCommGroup U] [Module L U] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (x : U ≃ₗ[L] V) (y : V ≃ₗ[L] W) :
    PullbackModule.mapEquiv b (x.trans y) =
      (PullbackModule.mapEquiv b x).trans (PullbackModule.mapEquiv b y) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul]

variable {s : A →+* L} {s' : A' →+* L'}

private def productPull (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule l M) :
    PullbackModule s' (PullbackModule a M) ≃ₗ[L'] PullbackModule l' (PullbackModule a M) :=
  ((productLeg hs M).trans (PullbackModule.mapEquiv b α)).trans (productLeg hi M).symm

private theorem product_reflect (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : M ≃ₗ[A] N) (α : PullbackModule s M ≃ₗ[L] PullbackModule l M)
    (β : PullbackModule s N ≃ₗ[L] PullbackModule l N)
    (hc : (PullbackModule.mapEquiv s' (PullbackModule.mapEquiv a e)).trans
      (productPull hs hi β) =
      (productPull hs hi α).trans (PullbackModule.mapEquiv l' (PullbackModule.mapEquiv a e))) :
    PullbackModule.mapEquiv b ((PullbackModule.mapEquiv s e).trans β) =
      PullbackModule.mapEquiv b (α.trans (PullbackModule.mapEquiv l e)) := by
  rw [productMap_trans, productMap_trans]
  apply LinearEquiv.ext
  intro z
  let x := (productLeg hs M).symm z
  have hl := DFunLike.congr_fun (productLeg_natural hs e) x
  have hr := DFunLike.congr_fun (productLeg_natural hi e)
    ((productLeg hi M).symm (PullbackModule.mapEquiv b α z))
  have hh := congrArg (fun k => productLeg hi N (k x)) hc
  simp only [productPull, LinearEquiv.trans_apply, x, LinearEquiv.apply_symm_apply] at hl hr hh
  rw [hl, hr] at hh
  exact hh

variable {P : Type*} [AddCommGroup P] [Module A' P]

private def productTarget (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : PullbackModule a M ≃ₗ[A'] P) (β : PullbackModule s' P ≃ₗ[L'] PullbackModule l' P) :
    PullbackModule b (PullbackModule s M) ≃ₗ[L'] PullbackModule b (PullbackModule l M) :=
  (((productLeg hs M).symm.trans (PullbackModule.mapEquiv s' e)).trans β).trans
    ((PullbackModule.mapEquiv l' e).symm.trans (productLeg hi M))

private theorem product_glue_comm (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : PullbackModule a M ≃ₗ[A'] P) (β : PullbackModule s' P ≃ₗ[L'] PullbackModule l' P)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule l M)
    (he : PullbackModule.mapEquiv b α = productTarget hs hi e β) :
    (PullbackModule.mapEquiv s' e).trans β =
      (productPull hs hi α).trans (PullbackModule.mapEquiv l' e) := by
  apply LinearEquiv.ext
  intro x
  simp only [productPull, he, productTarget, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end ProductComparison

section AdicProducts
variable (G : IntegralModel c) {R S : Type*} [CommRing R] [Algebra (𝓞 F) R]
  [CommRing S] [Algebra (𝓞 F) S] {r : ℕ}

private theorem adicProductPull (f : R →ₐ[𝓞 F] S) {M : Type*} [AddCommGroup M]
    [Module (GlobalDisc F H R) M] {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (α : PullbackModule (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) M
        ≃ₗ[AdicLocalRing G v w R]
        PullbackModule (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) M) :
    AdicShtuka.pullbackComp G f hw α =
      productPull (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 1).symm
        (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0).symm α := by
  apply LinearEquiv.ext
  intro z
  simp only [AdicShtuka.pullbackComp, productPull, productLeg, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, PullbackModule.congr_symm]

end AdicProducts

section ProductCompletion

open AdicCompletion

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} {a : A} {b : B} {c : C}

private theorem quotient_product (h : Function.Bijective (f.prod g)) (hf : f a = b)
    (hg : g a = c) (n : ℕ)
    (hf' : Ideal.span {a} ^ n ≤ (Ideal.span {b} ^ n).comap f)
    (hg' : Ideal.span {a} ^ n ≤ (Ideal.span {c} ^ n).comap g) :
    Function.Bijective ((Ideal.quotientMap _ _ hf').prod (Ideal.quotientMap _ _ hg')) := by
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have e₁ := congrArg Prod.fst hxy
    have e₂ := congrArg Prod.snd hxy
    simp only [RingHom.prod_apply, Ideal.quotientMap_mk, Ideal.Quotient.eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at e₁ e₂ ⊢
    obtain ⟨r, hr⟩ := e₁
    obtain ⟨s, hs⟩ := e₂
    obtain ⟨z, hz⟩ := h.2 (r,s)
    refine ⟨z, h.1 ?_⟩
    rw [map_mul, hz]
    refine Prod.ext ?_ ?_
    · change f (x - y) = f (a ^ n) * r
      rw [map_sub, map_pow, hf, hr]
    · change g (x - y) = g (a ^ n) * s
      rw [map_sub, map_pow, hg, hs]
  · rintro ⟨x,y⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z,hz⟩ := h.2 (x,y)
    exact ⟨Ideal.Quotient.mk _ z, Prod.ext (congrArg (Ideal.Quotient.mk _) (congrArg Prod.fst hz))
      (congrArg (Ideal.Quotient.mk _) (congrArg Prod.snd hz))⟩

private theorem completion_product (h : Function.Bijective (f.prod g)) (hf : f a = b)
    (hg : g a = c)
    {F : AdicCompletion (Ideal.span {a}) A →+* AdicCompletion (Ideal.span {b}) B}
    {G : AdicCompletion (Ideal.span {a}) A →+* AdicCompletion (Ideal.span {c}) C}
    (ef : ∀ x, F (algebraMap A _ x) = algebraMap B _ (f x))
    (eg : ∀ x, G (algebraMap A _ x) = algebraMap C _ (g x)) :
    Function.Bijective (F.prod G) := by
  let I := Ideal.span {a}
  let J := Ideal.span {b}
  let K := Ideal.span {c}
  have fi : I.FG := Submodule.fg_span_singleton _
  have hf' (n : ℕ) : I ^ n ≤ (J ^ n).comap f :=
    (Ideal.pow_right_mono (span_comap_of_eq hf) n).trans (Ideal.le_comap_pow f n)
  have hg' (n : ℕ) : I ^ n ≤ (K ^ n).comap g :=
    (Ideal.pow_right_mono (span_comap_of_eq hg) n).trans (Ideal.le_comap_pow g n)
  let p n := (Ideal.quotientMap _ _ (hf' n)).prod (Ideal.quotientMap _ _ (hg' n))
  have bij n : Function.Bijective (p n) := quotient_product h hf hg n (hf' n) (hg' n)
  have ep n (x : AdicCompletion I A) :
      p n (evalₐ I n x) = (evalₐ J n (F x), evalₐ K n (G x)) :=
    Prod.ext (completion_eval_natural fi ef n (hf' n) x).symm
      (completion_eval_natural fi eg n (hg' n) x).symm
  constructor
  · intro x y e
    apply ext_evalₐ
    intro n
    apply (bij n).1
    rw [ep, ep]
    exact congrArg (fun z => (evalₐ J n z.1, evalₐ K n z.2)) e
  · rintro ⟨x,y⟩
    choose z hz using fun n => (bij n).2 (evalₐ J n x, evalₐ K n y)
    have compat (n : ℕ) : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
        (z (n+1)) = z n := by
      apply (bij n).1
      rw [hz, ← factor_evalₐTC (Nat.le_succ n) x, ← factor_evalₐTC (Nat.le_succ n) y,
        ← show (p (n+1) (z (n+1))).1 = evalₐ J (n+1) x from congrArg Prod.fst (hz (n+1)),
        ← show (p (n+1) (z (n+1))).2 = evalₐ K (n+1) y from congrArg Prod.snd (hz (n+1))]
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (z (n+1))
      rw [← hu]
      rfl
    obtain ⟨w,hw,_⟩ := (completionTower I).existsUnique z compat
    have hw' n := (ep n w).symm.trans ((congrArg (p n) (hw n)).trans (hz n))
    exact ⟨w, Prod.ext (ext_evalₐ fun n => congrArg Prod.fst (hw' n))
      (ext_evalₐ fun n => congrArg Prod.snd (hw' n))⟩

end ProductCompletion

section PunctureProducts
variable (G : IntegralModel c) {R S : Type*} [CommRing R] [Algebra (𝓞 F) R]
  [CommRing S] [Algebra (𝓞 F) S] {r : ℕ}

private theorem punctured_product (R S : Type*) [CommRing R] [Algebra (𝓞 F) R]
    [CommRing S] [Algebra (𝓞 F) S] (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    Function.Bijective ((PuncturedDivisionDisc.baseChange G v w j (AlgHom.fst (𝓞 F) R S)).prod
      (PuncturedDivisionDisc.baseChange G v w j (AlgHom.snd (𝓞 F) R S))) := by
  let p := AlgHom.fst (𝓞 F) R S
  let q := AlgHom.snd (𝓞 F) R S
  have h := away_product (uniformizer_natural v w p) (uniformizer_natural v w q)
    (LocalDiscInv.baseChange_algebraMap v w p) (LocalDiscInv.baseChange_algebraMap v w q)
    (localDisc_product R S w)
  have k := completion_product h (divisionFactorInv_natural G v w j p)
    (divisionFactorInv_natural G v w j q) (DivisionDisc.baseChange_algebraMap G v w j p)
    (DivisionDisc.baseChange_algebraMap G v w j q)
  exact away_product (divisionFactorDisc_baseChange G v w j p)
    (divisionFactorDisc_baseChange G v w j q)
    (PuncturedDivisionDisc.baseChange_algebraMap G v w j p)
    (PuncturedDivisionDisc.baseChange_algebraMap G v w j q) k

section
-- Recover the square for the original two-step source from the square for the composite leg.
private theorem edge_comm_of_comparison {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (d : A →+* B) (q : B →+* C) (i : A →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N)
    (α : PullbackModule q (PullbackModule d M) ≃ₗ[C] PullbackModule i M)
    (β : PullbackModule q (PullbackModule d N) ≃ₗ[C] PullbackModule i N)
    (h : (PullbackModule.mapEquiv (q.comp d) e).trans
        ((PullbackModule.compEquiv d q N).symm.trans β) =
      ((PullbackModule.compEquiv d q M).symm.trans α).trans (PullbackModule.mapEquiv i e)) :
    β.toLinearMap.comp (PullbackModule.map q (PullbackModule.map d e.toLinearMap)) =
      (PullbackModule.map i e.toLinearMap).comp α.toLinearMap := by
  simpa only [LinearEquiv.trans_symm_cancel_left] using compEquiv_comm_aux d q i e _ _ h

variable {R' : Type*}
  [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
  (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)

private theorem puncturedFrobLeg_baseChange :
    ((puncturedDiscFrob G R' (canonicalLocalGround g hw) j).comp
      (globalToPuncturedDisc G v w R' j)).comp (GlobalDisc.baseChange F H f) =
    (PuncturedDivisionDisc.baseChange G v w (j + 1) f).comp
      ((puncturedDiscFrob G R (canonicalLocalGround g hw) j).comp
        (globalToPuncturedDisc G v w R j)) := by
  rw [RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w j f,
    ← RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob G
      (canonicalLocalGround g hw) j f, RingHom.comp_assoc]

private theorem pullbackEdge_asComparison {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    (α : PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R j) M)
        ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w R (j + 1)) M) :
    (PullbackModule.compEquiv (globalToPuncturedDisc G v w R' j)
      (puncturedDiscFrob G R' (canonicalLocalGround g hw) j)
      (PullbackModule (GlobalDisc.baseChange F H f) M)).symm.trans
        (Shtuka.pullbackEdge G f hw j α) =
      productPull (puncturedFrobLeg_baseChange G f hw j)
        (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f).symm
        ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
          (puncturedDiscFrob G R (canonicalLocalGround g hw) j) M).symm.trans α) := by
  apply LinearEquiv.ext
  intro z
  simp only [Shtuka.pullbackEdge, productPull, productLeg, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    PullbackModule.congr_symm]

end

section ModuliEquivHelpers
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

private theorem mapEquiv_apply_eq_map (h : A →+* C) {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (z : PullbackModule h M) :
    PullbackModule.mapEquiv h e z = PullbackModule.map h e.toLinearMap z := by
  rw [← PullbackModule.mapEquiv_toLinearMap]
  rfl

private theorem compEquiv_symm_comm_aux (f : A →+* B) (g : B →+* C) (h : A →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N)
    (α : PullbackModule g (PullbackModule f M) ≃ₗ[C] PullbackModule h M)
    (β : PullbackModule g (PullbackModule f N) ≃ₗ[C] PullbackModule h N)
    (hcomm : β.toLinearMap.comp (PullbackModule.map g (PullbackModule.map f e.toLinearMap)) =
      (PullbackModule.map h e.toLinearMap).comp α.toLinearMap) :
    (PullbackModule.mapEquiv (g.comp f) e).trans ((PullbackModule.compEquiv f g N).symm.trans β) =
      ((PullbackModule.compEquiv f g M).symm.trans α).trans (PullbackModule.mapEquiv h e) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  have hc := LinearMap.congr_fun hcomm (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 m))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul] at hc
  change β ((PullbackModule.compEquiv f g N).symm
      (PullbackModule.mapEquiv (g.comp f) e (PullbackModule.tmul (g.comp f) 1 m))) =
    PullbackModule.mapEquiv h e (α ((PullbackModule.compEquiv f g M).symm
      (PullbackModule.tmul (g.comp f) 1 m)))
  rw [PullbackModule.mapEquiv_tmul, PullbackModule.compEquiv_symm_tmul,
    PullbackModule.compEquiv_symm_tmul, mapEquiv_apply_eq_map]
  exact hc

end ModuliEquivHelpers

private theorem punctured_glue (Z : Vect (GlobalDisc F H (R × S)) r)
    (X : Shtuka G R r) (Y : Shtuka G S r)
    (e : PullbackModule (GlobalDisc.baseChange F H (AlgHom.fst (𝓞 F) R S)) Z.carrier
      ≃ₗ[GlobalDisc F H R] X.carrier)
    (d : PullbackModule (GlobalDisc.baseChange F H (AlgHom.snd (𝓞 F) R S)) Z.carrier
      ≃ₗ[GlobalDisc F H S] Y.carrier)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    let t := globalToPuncturedDisc G v w (R × S) j
    let q := puncturedDiscFrob G (R × S) (canonicalLocalGround g hw) j
    let t₁ := globalToPuncturedDisc G v w R j
    let q₁ := puncturedDiscFrob G R (canonicalLocalGround g hw) j
    let t₂ := globalToPuncturedDisc G v w S j
    let q₂ := puncturedDiscFrob G S (canonicalLocalGround g hw) j
    ∃ α : PullbackModule q (PullbackModule t Z.carrier)
        ≃ₗ[PuncturedDivisionDisc G v w (R × S) (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w (R × S) (j + 1)) Z.carrier,
      (X.edge v w hw j).toLinearMap.comp
          (PullbackModule.map q₁ (PullbackModule.map t₁ e.toLinearMap)) =
        (PullbackModule.map (globalToPuncturedDisc G v w R (j+1)) e.toLinearMap).comp
          (Shtuka.pullbackEdge G (AlgHom.fst (𝓞 F) R S) hw j α).toLinearMap ∧
      (Y.edge v w hw j).toLinearMap.comp
          (PullbackModule.map q₂ (PullbackModule.map t₂ d.toLinearMap)) =
        (PullbackModule.map (globalToPuncturedDisc G v w S (j+1)) d.toLinearMap).comp
          (Shtuka.pullbackEdge G (AlgHom.snd (𝓞 F) R S) hw j α).toLinearMap := by
  intro t q t₁ q₁ t₂ q₂
  let p₁ := AlgHom.fst (𝓞 F) R S
  let p₂ := AlgHom.snd (𝓞 F) R S
  let x := productTarget (puncturedFrobLeg_baseChange G p₁ hw j)
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j+1) p₁).symm e
    ((PullbackModule.compEquiv t₁ q₁ X.carrier).symm.trans (X.edge v w hw j))
  let y := productTarget (puncturedFrobLeg_baseChange G p₂ hw j)
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j+1) p₂).symm d
    ((PullbackModule.compEquiv t₂ q₂ Y.carrier).symm.trans (Y.edge v w hw j))
  obtain ⟨α,hα⟩ := (pullback_pair_equiv (punctured_product G R S v w (j+1)) _ _).2 (x,y)
  refine ⟨(PullbackModule.compEquiv t q Z.carrier).trans α, ?_, ?_⟩
  · apply edge_comm_of_comparison
    rw [pullbackEdge_asComparison, LinearEquiv.symm_trans_cancel_left]
    exact product_glue_comm _ _ _ _ _ (congrArg Prod.fst hα)
  · apply edge_comm_of_comparison
    rw [pullbackEdge_asComparison, LinearEquiv.symm_trans_cancel_left]
    exact product_glue_comm _ _ _ _ _ (congrArg Prod.snd hα)

end PunctureProducts

section

-- Test the edge square after pulling back along a single projection.
private theorem punctured_reflect (G : IntegralModel c) {R S : Type*}
    [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
    (f : R →ₐ[𝓞 F] S) {r : ℕ} (X Y : Shtuka G R r)
    (e : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier)
    (d : ShtukaEquiv ((Shtuka.pullback G f r).obj X) ((Shtuka.pullback G f r).obj Y))
    (he : PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e = d.toLinearEquiv)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    let t := globalToPuncturedDisc G v w R j
    let q := puncturedDiscFrob G R (canonicalLocalGround g hw) j
    let i := globalToPuncturedDisc G v w R (j + 1)
    let b := PuncturedDivisionDisc.baseChange G v w (j + 1) f
    PullbackModule.mapEquiv b ((PullbackModule.mapEquiv (q.comp t) e).trans
      ((PullbackModule.compEquiv t q Y.carrier).symm.trans (Y.edge v w hw j))) =
    PullbackModule.mapEquiv b (((PullbackModule.compEquiv t q X.carrier).symm.trans
      (X.edge v w hw j)).trans (PullbackModule.mapEquiv i e)) := by
  intro t q i b
  refine product_reflect (puncturedFrobLeg_baseChange G f hw j)
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f).symm e
    ((PullbackModule.compEquiv t q X.carrier).symm.trans (X.edge v w hw j))
    ((PullbackModule.compEquiv t q Y.carrier).symm.trans (Y.edge v w hw j)) ?_
  rw [← pullbackEdge_asComparison, ← pullbackEdge_asComparison, he]
  exact compEquiv_symm_comm_aux _ _ _ _ _ _ (d.comm v w hw j)

end

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), p. 414. Finite-product
compatibility (Zariski disjoint union axiom for stacks on affine `A`-schemes): for `Sht_{G,r}`,
pullback along the two projections `R₁ × R₂ → R₁, R₂` is fully faithful and essentially
surjective onto `Sht_{G,r}(R₁) × Sht_{G,r}(R₂)`. -/
theorem shtuka_prod_stack_equiv.{uF, uH, uR, uS, uM, uN}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R₁ : Type uR) (R₂ : Type uS) [CommRing R₁]
    [Algebra (𝓞 F) R₁] [CommRing R₂] [Algebra (𝓞 F) R₂] (r : ℕ) :
    (∀ X Y : Shtuka.{uF, uH, max uR uS, max uH uR uS uM uN} G (R₁ × R₂) r,
      Function.Bijective (fun e : ShtukaEquiv X Y =>
        ((Shtuka.pullback G (AlgHom.fst (𝓞 F) R₁ R₂) r).map e,
         (Shtuka.pullback G (AlgHom.snd (𝓞 F) R₁ R₂) r).map e))) ∧
    (∀ (X₁ : Shtuka.{uF, uH, uR, uM} G R₁ r)
      (X₂ : Shtuka.{uF, uH, uS, uN} G R₂ r),
      ∃ X : Shtuka.{uF, uH, max uR uS, max uH uR uS uM uN} G (R₁ × R₂) r,
        Nonempty (ShtukaEquiv ((Shtuka.pullback G (AlgHom.fst (𝓞 F) R₁ R₂) r).obj X) X₁) ∧
        Nonempty (ShtukaEquiv ((Shtuka.pullback G (AlgHom.snd (𝓞 F) R₁ R₂) r).obj X) X₂)) := by
  have h := globalDisc_product (F := F) (H := H) R₁ R₂
  constructor
  · intro X Y
    have bij := pullback_pair_equiv h X.carrier Y.carrier
    constructor
    · intro e d he
      apply ShtukaEquiv.ext
      exact bij.1 (Prod.ext (congrArg ShtukaEquiv.toLinearEquiv (congrArg Prod.fst he))
        (congrArg ShtukaEquiv.toLinearEquiv (congrArg Prod.snd he)))
    · rintro ⟨a, b⟩
      obtain ⟨e, he⟩ := bij.2 (a.toLinearEquiv, b.toLinearEquiv)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      refine ⟨{ toLinearEquiv := e, comm := fun v w hw j => ?_ },
        Prod.ext (ShtukaEquiv.ext ha) (ShtukaEquiv.ext hb)⟩
      apply edge_comm_of_comparison
      apply (pullback_pair_equiv (punctured_product G R₁ R₂ v w (j + 1)) _ _).1
      exact Prod.ext
        (punctured_reflect G (AlgHom.fst (𝓞 F) R₁ R₂) X Y e a ha v w hw j)
        (punctured_reflect G (AlgHom.snd (𝓞 F) R₁ R₂) X Y e b hb v w hw j)
  · intro X Y
    obtain ⟨Z, ⟨e⟩, ⟨d⟩⟩ := glue_vect h (r := r) ⟨X.carrier, X.rank_eq⟩ ⟨Y.carrier, Y.rank_eq⟩
    choose α hα using punctured_glue G Z X Y e d
    exact ⟨{ carrier := Z.carrier, rank_eq := Z.rank_eq, edge := α },
      ⟨{ toLinearEquiv := e, comm := fun v w hw j => (hα v w hw j).1 }⟩,
      ⟨{ toLinearEquiv := d, comm := fun v w hw j => (hα v w hw j).2 }⟩⟩

section

private theorem adic_reflect (G : IntegralModel c) {R S : Type*}
    [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
    (f : R →ₐ[𝓞 F] S) {r : ℕ} (X Y : AdicShtuka G R r)
    (e : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier)
    (d : AdicShtukaEquiv ((AdicShtuka.pullback G f r).obj X) ((AdicShtuka.pullback G f r).obj Y))
    (he : PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e = d.toLinearEquiv)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    let l := legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R))
    let b := AdicLocalRing.baseChange G v w f
    PullbackModule.mapEquiv b ((PullbackModule.mapEquiv (l 1) e).trans (Y.adicComp v w hw)) =
    PullbackModule.mapEquiv b ((X.adicComp v w hw).trans (PullbackModule.mapEquiv (l 0) e)) := by
  intro l b
  refine product_reflect (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 1).symm
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0).symm e
    (X.adicComp v w hw) (Y.adicComp v w hw) ?_
  rw [← adicProductPull, ← adicProductPull, he]
  exact (equiv_comm_iff _ _ _ _ _).mpr (d.comm v w hw)

end

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), p. 414. Finite-product
compatibility for `Sht^{ad}_{G,r}`. -/
theorem adicShtuka_prod_stack_equiv.{uF, uH, uR, uS, uM, uN}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R₁ : Type uR) (R₂ : Type uS) [CommRing R₁]
    [Algebra (𝓞 F) R₁] [CommRing R₂] [Algebra (𝓞 F) R₂] (r : ℕ) :
    (∀ X Y : AdicShtuka.{uF, uH, max uR uS, max uH uR uS uM uN} G (R₁ × R₂) r,
      Function.Bijective (fun e : AdicShtukaEquiv X Y =>
        ((AdicShtuka.pullback G (AlgHom.fst (𝓞 F) R₁ R₂) r).map e,
         (AdicShtuka.pullback G (AlgHom.snd (𝓞 F) R₁ R₂) r).map e))) ∧
    (∀ (X₁ : AdicShtuka.{uF, uH, uR, uM} G R₁ r)
      (X₂ : AdicShtuka.{uF, uH, uS, uN} G R₂ r),
      ∃ X : AdicShtuka.{uF, uH, max uR uS, max uH uR uS uM uN} G (R₁ × R₂) r,
        Nonempty (AdicShtukaEquiv ((AdicShtuka.pullback G (AlgHom.fst (𝓞 F) R₁ R₂) r).obj X) X₁) ∧
        Nonempty (AdicShtukaEquiv ((AdicShtuka.pullback G (AlgHom.snd (𝓞 F) R₁ R₂) r).obj X) X₂)) := by
  have h := globalDisc_product (F := F) (H := H) R₁ R₂
  let p := AlgHom.fst (𝓞 F) R₁ R₂
  let q := AlgHom.snd (𝓞 F) R₁ R₂
  constructor
  · intro X Y
    have bij := pullback_pair_equiv h X.carrier Y.carrier
    constructor
    · intro e d he
      apply AdicShtukaEquiv.ext
      exact bij.1 (Prod.ext (congrArg AdicShtukaEquiv.toLinearEquiv (congrArg Prod.fst he))
        (congrArg AdicShtukaEquiv.toLinearEquiv (congrArg Prod.snd he)))
    · rintro ⟨a, b⟩
      obtain ⟨e, he⟩ := bij.2 (a.toLinearEquiv, b.toLinearEquiv)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      refine ⟨{ toLinearEquiv := e, comm := fun v w hw => ?_ },
        Prod.ext (AdicShtukaEquiv.ext ha) (AdicShtukaEquiv.ext hb)⟩
      apply (equiv_comm_iff _ _ e (X.adicComp v w hw) (Y.adicComp v w hw)).mp
      apply (pullback_pair_equiv (adicRing_product R₁ R₂ G v w) _ _).1
      exact Prod.ext (adic_reflect G p X Y e a ha v w hw) (adic_reflect G q X Y e b hb v w hw)
  · intro X Y
    obtain ⟨Z, ⟨e⟩, ⟨d⟩⟩ := glue_vect h (r := r) ⟨X.carrier, X.rank_eq⟩ ⟨Y.carrier, Y.rank_eq⟩
    have comparisons (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
        (hw : w.asIdeal.LiesOver v.asIdeal) :=
      (pullback_pair_equiv (adicRing_product R₁ R₂ G v w) _ _).2
        (productTarget (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) p 1).symm
          (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) p 0).symm e
          (X.adicComp v w hw),
        productTarget (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) q 1).symm
          (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) q 0).symm d
          (Y.adicComp v w hw))
    choose α hα using comparisons
    refine ⟨{ carrier := Z.carrier, rank_eq := Z.rank_eq, adicComp := α },
      ⟨{ toLinearEquiv := e, comm := fun v w hw => ?_ }⟩,
      ⟨{ toLinearEquiv := d, comm := fun v w hw => ?_ }⟩⟩
    · apply (equiv_comm_iff _ _ e (AdicShtuka.pullbackComp G p hw (α v w hw))
        (X.adicComp v w hw)).mp
      rw [adicProductPull]
      exact product_glue_comm _ _ _ _ _ (congrArg Prod.fst (hα v w hw))
    · apply (equiv_comm_iff _ _ d (AdicShtuka.pullbackComp G q hw (α v w hw))
        (Y.adicComp v w hw)).mp
      rw [adicProductPull]
      exact product_glue_comm _ _ _ _ _ (congrArg Prod.snd (hα v w hw))

section PullbackFaithfulness

private theorem pullback_toBase_injective {A B N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] [Module.Flat A N] (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (PullbackModule.toBase f N) := by
  let l : A →ₗ[A] ScalarTarget f := Algebra.linearMap A (ScalarTarget f)
  have hl : Function.Injective l := hf
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := N) l hl
  intro x y hxy
  apply (TensorProduct.lid A N).symm.injective
  apply ht
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show l 1 = 1 from f.map_one]
  rw [PullbackModule.toBase_apply, PullbackModule.toBase_apply] at hxy
  change (ScalarTarget.ringEquiv f).symm (1 : B) ⊗ₜ[A] x =
    (ScalarTarget.ringEquiv f).symm (1 : B) ⊗ₜ[A] y at hxy
  rw [map_one] at hxy
  exact hxy

private theorem pullback_linearMap_injective {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Flat A N]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (fun l : M →ₗ[A] N => PullbackModule.map f l) := by
  intro l₁ l₂ h
  exact LinearMap.ext fun x => pullback_toBase_injective f hf (by
    simpa only [PullbackModule.toBase_apply, PullbackModule.map_tmul] using
      LinearMap.congr_fun h (PullbackModule.tmul f 1 x))

private theorem pullback_linearEquiv_injective {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Flat A N]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (fun e : M ≃ₗ[A] N => PullbackModule.mapEquiv f e) := by
  intro e₁ e₂ h
  apply LinearEquiv.toLinearMap_injective
  apply pullback_linearMap_injective f hf
  simpa only [PullbackModule.mapEquiv_toLinearMap] using congrArg LinearEquiv.toLinearMap h

end PullbackFaithfulness

section PullbackFullness

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

private def pairMap (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule f M →ₛₗ[p] PullbackModule k M :=
  PullbackModule.liftSemi f p (hk.symm ▸ PullbackModule.toBase k M)

private theorem pairMap_tmul (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    {M : Type*} [AddCommGroup M] [Module A M] (b : B) (m : M) :
    pairMap f p hk M (PullbackModule.tmul f b m) = PullbackModule.tmul k (p b) m := by
  subst k
  rw [pairMap, PullbackModule.liftSemi_tmul, PullbackModule.toBase_apply,
    PullbackModule.smul_tmul, mul_one]

private theorem pairMap_natural (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (l : M →ₗ[A] N) (z : PullbackModule f M) :
    pairMap f p hk N (PullbackModule.map f l z) =
      PullbackModule.map k l (pairMap f p hk M z) := by
  induction z using PullbackModule.inductionOn with
  | tmul b m => rw [PullbackModule.map_tmul, pairMap_tmul, pairMap_tmul, PullbackModule.map_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem pairMap_coordinates (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    (n : ℕ) (z : PullbackModule f (Fin n → A)) (i : Fin n) :
    PullbackModule.piEquiv k n (pairMap f p hk (Fin n → A) z) i =
      p (PullbackModule.piEquiv f n z i) := by
  subst k
  induction z using PullbackModule.inductionOn with
  | tmul b m => simp only [pairMap_tmul, PullbackModule.piEquiv_tmul, map_mul, RingHom.comp_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem pullback_element_descends {f : A →+* B} {p q : B →+* C}
    (he : IsEqualizerRingSeq f p q) (hcomp : p.comp f = q.comp f) {N : Type*}
    [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Projective A N]
    (z : PullbackModule f N)
    (hz : pairMap f p hcomp N z = pairMap f q rfl N z) :
    ∃ a : N, PullbackModule.toBase f N a = z := by
  obtain ⟨n, σ, hσ⟩ := Module.Finite.exists_fin' A N
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property σ LinearMap.id hσ
  let w := PullbackModule.map f ι z
  have hw : pairMap f p hcomp (Fin n → A) w = pairMap f q rfl (Fin n → A) w :=
    (pairMap_natural f p hcomp ι z).trans
      ((congrArg (PullbackModule.map (q.comp f) ι) hz).trans
        (pairMap_natural f q rfl ι z).symm)
  have hc (j : Fin n) : ∃ a : A, f a = PullbackModule.piEquiv f n w j :=
    (he.2 _).mp (by
      simpa only [pairMap_coordinates] using congrArg
        (fun u => PullbackModule.piEquiv (q.comp f) n u j) hw)
  choose a ha using hc
  have ha' : PullbackModule.tmul f 1 a = w := by
    apply (PullbackModule.piEquiv f n).injective
    funext j
    simp only [PullbackModule.piEquiv_tmul, one_mul, ha]
  refine ⟨σ a, ?_⟩
  rw [PullbackModule.toBase_apply, ← PullbackModule.map_tmul, ha']
  change PullbackModule.map f σ (PullbackModule.map f ι z) = _
  rw [← LinearMap.comp_apply, ← PullbackModule.map_comp, hι, PullbackModule.map_id, LinearMap.id_apply]

private theorem pullback_linearMap_descends {f : A →+* B} {p q : B →+* C}
    (he : IsEqualizerRingSeq f p q) (hcomp : p.comp f = q.comp f) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] [Module.Projective A N]
    (l : PullbackModule f M →ₗ[B] PullbackModule f N)
    (hl : ∀ a : M, pairMap f p hcomp N (l (PullbackModule.toBase f M a)) =
      pairMap f q rfl N (l (PullbackModule.toBase f M a))) :
    ∃ k : M →ₗ[A] N, PullbackModule.map f k = l := by
  classical
  choose k hk using fun a => pullback_element_descends he hcomp _ (hl a)
  let k' : M →ₗ[A] N :=
    { toFun := k
      map_add' := fun x y => pullback_toBase_injective f he.1 (by
        rw [map_add, hk, hk, hk, map_add, map_add])
      map_smul' := fun r x => pullback_toBase_injective f he.1 (by
        rw [(PullbackModule.toBase f N).map_smulₛₗ, RingHom.id_apply, hk, hk,
          (PullbackModule.toBase f M).map_smulₛₗ, map_smul]) }
  refine ⟨k', PullbackModule.semilinear_ext fun a => ?_⟩
  rw [PullbackModule.map_tmul]
  change PullbackModule.tmul f 1 (k a) = l (PullbackModule.tmul f 1 a)
  simpa only [PullbackModule.toBase_apply] using hk a

private theorem pairMap_compEquiv (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    {M : Type*} [AddCommGroup M] [Module A M] (z : PullbackModule f M) :
    PullbackModule.congr hk M (PullbackModule.compEquiv f p M (PullbackModule.tmul p 1 z)) =
      pairMap f p hk M z := by
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    simp only [PullbackModule.compEquiv_tmul, one_mul, PullbackModule.congr_tmul, pairMap_tmul]
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem pairMap_self (f : A →+* B) (q : B →+* C)
    {M : Type*} [AddCommGroup M] [Module A M] (z : PullbackModule f M) :
    pairMap f q rfl M z = PullbackModule.compEquiv f q M (PullbackModule.tmul q 1 z) := by
  induction z using PullbackModule.inductionOn with
  | tmul b m => simp only [pairMap_tmul, PullbackModule.compEquiv_tmul, one_mul]
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem pullback_equiv_descends {f : A →+* B} {p q : B →+* C}
    (he : IsEqualizerRingSeq f p q) (hcomp : p.comp f = q.comp f) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A N] [Module.Projective A N]
    (e : PullbackModule f M ≃ₗ[B] PullbackModule f N)
    (h : (PullbackModule.mapEquiv p e).trans
      (((PullbackModule.compEquiv f p N).trans (PullbackModule.congr hcomp N)).trans
        (PullbackModule.compEquiv f q N).symm) =
      (((PullbackModule.compEquiv f p M).trans (PullbackModule.congr hcomp M)).trans
        (PullbackModule.compEquiv f q M).symm).trans (PullbackModule.mapEquiv q e)) :
    ∃ k : M ≃ₗ[A] N, PullbackModule.mapEquiv f k = e := by
  have hpoint (z : PullbackModule f M) :
      pairMap f p hcomp N (e z) = pairMap f q rfl N (e z) ↔
        pairMap f p hcomp M z = pairMap f q rfl M z := by
    have hh := congrArg (fun k => PullbackModule.compEquiv f q N
      (k (PullbackModule.tmul p 1 z))) h
    simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      LinearEquiv.apply_symm_apply, pairMap_compEquiv] at hh
    have hrefl : pairMap f q rfl N (e z) =
        PullbackModule.compEquiv f q N (PullbackModule.mapEquiv q e
          ((PullbackModule.compEquiv f q M).symm (pairMap f q rfl M z))) := by
      rw [pairMap_self, pairMap_self, LinearEquiv.symm_apply_apply, PullbackModule.mapEquiv_tmul]
    rw [hh, hrefl, (PullbackModule.compEquiv f q N).injective.eq_iff,
      (PullbackModule.mapEquiv q e).injective.eq_iff, (PullbackModule.compEquiv f q M).symm.injective.eq_iff]
  obtain ⟨u, hu⟩ := pullback_linearMap_descends he hcomp e.toLinearMap
    (fun x => (hpoint _).mpr (by simp only [PullbackModule.toBase_apply, pairMap_tmul, map_one]))
  obtain ⟨v, hv⟩ := pullback_linearMap_descends he hcomp e.symm.toLinearMap
    (fun y => (hpoint (e.symm (PullbackModule.toBase f N y))).mp (by
      rw [LinearEquiv.apply_symm_apply]
      simp only [PullbackModule.toBase_apply, pairMap_tmul, map_one]))
  have hvu : v.comp u = LinearMap.id := by
    apply pullback_linearMap_injective f he.1
    change PullbackModule.map f (v.comp u) = PullbackModule.map f LinearMap.id
    rw [PullbackModule.map_comp, PullbackModule.map_id, hu, hv]
    exact LinearMap.ext fun x => e.symm_apply_apply x
  have huv : u.comp v = LinearMap.id := by
    apply pullback_linearMap_injective f he.1
    change PullbackModule.map f (u.comp v) = PullbackModule.map f LinearMap.id
    rw [PullbackModule.map_comp, PullbackModule.map_id, hu, hv]
    exact LinearMap.ext fun x => e.apply_symm_apply x
  refine ⟨LinearEquiv.ofLinearMap u v huv hvu, LinearEquiv.toLinearMap_injective ?_⟩
  rw [PullbackModule.mapEquiv_toLinearMap]
  exact hu

end PullbackFullness

-- The rows A → A' ⇉ A'' and L → L' ⇉ L'' describe global and local base change.
-- After identifying the global module via e, the local comparison is an equivalence
-- between pullbacks. Its compatibility with δ gives the equalizer condition.
section ComparisonDescent

variable {A A' A'' L L' L'' : Type*}
    [CommRing A] [CommRing A'] [CommRing A''] [CommRing L] [CommRing L'] [CommRing L'']
    {a : A →+* A'} {p q : A' →+* A''} {b : L →+* L'} {u v : L' →+* L''}
    {s i : A →+* L} {s' i' : A' →+* L'} {s'' i'' : A'' →+* L''}
    {M : Type*} [AddCommGroup M] [Module A M] {N : Type*} [AddCommGroup N] [Module A' N]

private def pairEquiv (ha : p.comp a = q.comp a) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule p (PullbackModule a M) ≃ₗ[A''] PullbackModule q (PullbackModule a M) :=
  ((PullbackModule.compEquiv a p M).trans (PullbackModule.congr ha M)).trans
    (PullbackModule.compEquiv a q M).symm

private theorem pairEquiv_tmul (ha : p.comp a = q.comp a) (x : A'') (y : A') (m : M) :
    pairEquiv ha M (PullbackModule.tmul p x (PullbackModule.tmul a y m)) =
      PullbackModule.tmul q (x * p y) (PullbackModule.tmul a 1 m) := by
  simp only [pairEquiv, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem leg_symm_tmul (hs : s'.comp a = b.comp s) (x : L') (y : L) (m : M) :
    (productLeg hs M).symm (PullbackModule.tmul b x (PullbackModule.tmul s y m)) =
      PullbackModule.tmul s' (x * b y) (PullbackModule.tmul a 1 m) := by
  simp only [productLeg, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    PullbackModule.compEquiv_tmul, PullbackModule.congr_symm, PullbackModule.congr_tmul,
    PullbackModule.compEquiv_symm_tmul]

private def identifyLeg (hs : s'.comp a = b.comp s) (e : PullbackModule a M ≃ₗ[A'] N) :
    PullbackModule b (PullbackModule s M) ≃ₗ[L'] PullbackModule s' N :=
  (productLeg hs M).symm.trans (PullbackModule.mapEquiv s' e)

private def identifyPair (hs : s'.comp a = b.comp s) (hp : s''.comp p = u.comp s')
    (e : PullbackModule a M ≃ₗ[A'] N) :
    PullbackModule u (PullbackModule b (PullbackModule s M)) ≃ₗ[L'']
      PullbackModule s'' (PullbackModule p N) :=
  (PullbackModule.mapEquiv u (identifyLeg hs e)).trans (productLeg hp N).symm

private theorem identifyPair_tmul (hs : s'.comp a = b.comp s) (hp : s''.comp p = u.comp s')
    (e : PullbackModule a M ≃ₗ[A'] N) (x : L'') (y : L') (z : L) (m : M) :
    identifyPair hs hp e (PullbackModule.tmul u x
      (PullbackModule.tmul b y (PullbackModule.tmul s z m))) =
    PullbackModule.tmul s'' (x * u (y * b z))
      (PullbackModule.tmul p 1 (e (PullbackModule.tmul a 1 m))) := by
  simp only [identifyPair, identifyLeg, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    leg_symm_tmul]

private theorem identifyPair_comm (ha : p.comp a = q.comp a) (hb : u.comp b = v.comp b)
    (hs : s'.comp a = b.comp s) (hp : s''.comp p = u.comp s') (hq : s''.comp q = v.comp s')
    (e : PullbackModule a M ≃ₗ[A'] N) (δ : PullbackModule p N ≃ₗ[A''] PullbackModule q N)
    (he : (PullbackModule.mapEquiv p e).trans δ = (pairEquiv ha M).trans (PullbackModule.mapEquiv q e)) :
    (identifyPair hs hp e).trans (PullbackModule.mapEquiv s'' δ) =
      (pairEquiv hb (PullbackModule s M)).trans (identifyPair hs hq e) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro x
  induction x using PullbackModule.inductionOn with
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul y z =>
    induction z using PullbackModule.inductionOn with
    | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]
    | tmul z m =>
      have hm := DFunLike.congr_fun he (PullbackModule.tmul p 1 (PullbackModule.tmul a 1 m))
      have hzb : u (b z) = v (b z) := RingHom.congr_fun hb z
      simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, pairEquiv_tmul,
        map_one, mul_one] at hm
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, pairEquiv_tmul,
        identifyPair_tmul, PullbackModule.mapEquiv_tmul, hm, map_mul, one_mul, hzb]

-- Pull the comparison back along either projection of the pair and cancel the
-- change of scalars used to identify its source and target.
private theorem identifyPair_target (hs : s'.comp a = b.comp s) (hi : i'.comp a = b.comp i)
    (hp : s''.comp p = u.comp s') (hp' : i''.comp p = u.comp i')
    (e : PullbackModule a M ≃ₗ[A'] N) (β : PullbackModule s' N ≃ₗ[L'] PullbackModule i' N)
    (x : PullbackModule u (PullbackModule b (PullbackModule s M))) :
    identifyPair hi hp' e (PullbackModule.mapEquiv u (productTarget hs hi e β) x) =
      productPull hp hp' β (identifyPair hs hp e x) := by
  have ht : productTarget hs hi e β =
      ((identifyLeg hs e).trans β).trans (identifyLeg hi e).symm := rfl
  rw [ht, productMap_trans, productMap_trans]
  simp only [identifyPair, LinearEquiv.trans_apply, productPull, LinearEquiv.apply_symm_apply]
  have h (k : PullbackModule i' N) :
      PullbackModule.mapEquiv u (identifyLeg hi e)
        (PullbackModule.mapEquiv u (identifyLeg hi e).symm (PullbackModule.tmul u 1 k)) =
      PullbackModule.tmul u 1 k := by
    rw [PullbackModule.mapEquiv_tmul, PullbackModule.mapEquiv_tmul, LinearEquiv.apply_symm_apply]
  have hid : (PullbackModule.mapEquiv u (identifyLeg hi e).symm).trans
      (PullbackModule.mapEquiv u (identifyLeg hi e)) =
      LinearEquiv.refl L'' (PullbackModule u (PullbackModule i' N)) := by
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    exact h
  exact congrArg (productLeg hp' N).symm (DFunLike.congr_fun hid _)

private theorem comparison_descends (ha : p.comp a = q.comp a) (hb : u.comp b = v.comp b)
    (hbij : IsEqualizerRingSeq b u v)
    (hs : s'.comp a = b.comp s) (hi : i'.comp a = b.comp i)
    (hp : s''.comp p = u.comp s') (hp' : i''.comp p = u.comp i')
    (hq : s''.comp q = v.comp s') (hq' : i''.comp q = v.comp i')
    [Module.Finite A M] [Module.Projective A M]
    (e : PullbackModule a M ≃ₗ[A'] N) (δ : PullbackModule p N ≃ₗ[A''] PullbackModule q N)
    (he : (PullbackModule.mapEquiv p e).trans δ = (pairEquiv ha M).trans (PullbackModule.mapEquiv q e))
    (β : PullbackModule s' N ≃ₗ[L'] PullbackModule i' N)
    (hc : (PullbackModule.mapEquiv s'' δ).trans (productPull hq hq' β) =
      (productPull hp hp' β).trans (PullbackModule.mapEquiv i'' δ)) :
    ∃ α : PullbackModule s M ≃ₗ[L] PullbackModule i M,
      (PullbackModule.mapEquiv s' e).trans β =
        (productPull hs hi α).trans (PullbackModule.mapEquiv i' e) := by
  have : Module.Finite L (PullbackModule s M) :=
    inferInstanceAs (Module.Finite (ScalarTarget s) (ScalarTarget s ⊗[A] M))
  have : Module.Projective L (PullbackModule s M) :=
    inferInstanceAs (Module.Projective (ScalarTarget s) (ScalarTarget s ⊗[A] M))
  have : Module.Finite L (PullbackModule i M) :=
    inferInstanceAs (Module.Finite (ScalarTarget i) (ScalarTarget i ⊗[A] M))
  have : Module.Projective L (PullbackModule i M) :=
    inferInstanceAs (Module.Projective (ScalarTarget i) (ScalarTarget i ⊗[A] M))
  let T := productTarget hs hi e β
  suffices hT : (PullbackModule.mapEquiv u T).trans (pairEquiv hb (PullbackModule i M)) =
      (pairEquiv hb (PullbackModule s M)).trans (PullbackModule.mapEquiv v T) by
    obtain ⟨α,hα⟩ := pullback_equiv_descends hbij hb T hT
    exact ⟨α, product_glue_comm hs hi e β α hα⟩
  apply LinearEquiv.ext
  intro z
  apply (identifyPair hi hq' e).injective
  have hr := DFunLike.congr_fun (identifyPair_comm ha hb hi hp' hq' e δ he)
    (PullbackModule.mapEquiv u T z)
  have hl := DFunLike.congr_fun (identifyPair_comm ha hb hs hp hq e δ he) z
  have hh := DFunLike.congr_fun hc (identifyPair hs hp e z)
  simp only [LinearEquiv.trans_apply] at hr hl hh ⊢
  rw [← hr, identifyPair_target hs hi hp hp' e β z, identifyPair_target hs hi hq hq' e β,
    ← hl, ← hh]

end ComparisonDescent

section ComparisonReflection

variable {A A' B B' : Type*} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']

private def legBaseChange (f : A →+* A') (p : A →+* B) (p' : A' →+* B') (g : B →+* B')
    (h : p'.comp f = g.comp p) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule p' (PullbackModule f M) ≃ₗ[B'] PullbackModule g (PullbackModule p M) :=
  ((PullbackModule.compEquiv f p' M).trans (PullbackModule.congr h M)).trans
    (PullbackModule.compEquiv p g M).symm

private theorem legBaseChange_tmul (f : A →+* A') (p : A →+* B) (p' : A' →+* B')
    (g : B →+* B') (h : p'.comp f = g.comp p) {M : Type*} [AddCommGroup M] [Module A M]
    (b : B') (a : A') (m : M) :
    legBaseChange f p p' g h M (PullbackModule.tmul p' b (PullbackModule.tmul f a m)) =
      PullbackModule.tmul g (b * p' a) (PullbackModule.tmul p 1 m) := by
  simp only [legBaseChange, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem legBaseChange_natural (f : A →+* A') (p : A →+* B) (p' : A' →+* B')
    (g : B →+* B') (h : p'.comp f = g.comp p) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    (PullbackModule.mapEquiv p' (PullbackModule.mapEquiv f e)).trans (legBaseChange f p p' g h N) =
      (legBaseChange f p p' g h M).trans (PullbackModule.mapEquiv g (PullbackModule.mapEquiv p e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  change legBaseChange f p p' g h N
    ((PullbackModule.mapEquiv p' (PullbackModule.mapEquiv f e)) (PullbackModule.tmul p' 1 z)) =
    PullbackModule.mapEquiv g (PullbackModule.mapEquiv p e)
      (legBaseChange f p p' g h M (PullbackModule.tmul p' 1 z))
  induction z using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [PullbackModule.mapEquiv_tmul, legBaseChange_tmul]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem pullback_mapEquiv_trans {A B : Type*} [CommRing A] [CommRing B]
    {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] (g : A →+* B) (e : M ≃ₗ[A] N) (e' : N ≃ₗ[A] P) :
    PullbackModule.mapEquiv g (e.trans e') =
      (PullbackModule.mapEquiv g e).trans (PullbackModule.mapEquiv g e') := by
  apply LinearEquiv.toLinearMap_injective
  change (PullbackModule.mapEquiv g (e.trans e')).toLinearMap =
    (PullbackModule.mapEquiv g e').toLinearMap.comp (PullbackModule.mapEquiv g e).toLinearMap
  simp only [PullbackModule.mapEquiv_toLinearMap]
  exact PullbackModule.map_comp g e'.toLinearMap e.toLinearMap

private theorem comparison_reflects (f : A →+* A') (g : B →+* B') (hg : Function.Injective g)
    (p q : A →+* B) (p' q' : A' →+* B') (hp : p'.comp f = g.comp p) (hq : q'.comp f = g.comp q)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Projective A N] (e : M ≃ₗ[A] N)
    (α : PullbackModule p M ≃ₗ[B] PullbackModule q M)
    (β : PullbackModule p N ≃ₗ[B] PullbackModule q N)
    (hcomm : (PullbackModule.mapEquiv p' (PullbackModule.mapEquiv f e)).trans
      (((legBaseChange f p p' g hp N).trans (PullbackModule.mapEquiv g β)).trans
        (legBaseChange f q q' g hq N).symm) =
      (((legBaseChange f p p' g hp M).trans (PullbackModule.mapEquiv g α)).trans
        (legBaseChange f q q' g hq M).symm).trans (PullbackModule.mapEquiv q' (PullbackModule.mapEquiv f e))) :
    (PullbackModule.mapEquiv p e).trans β = α.trans (PullbackModule.mapEquiv q e) := by
  have : Module.Projective B (PullbackModule q N) :=
    inferInstanceAs (Module.Projective (ScalarTarget q) (ScalarTarget q ⊗[A] N))
  apply pullback_linearEquiv_injective g hg
  change PullbackModule.mapEquiv g ((PullbackModule.mapEquiv p e).trans β) =
    PullbackModule.mapEquiv g (α.trans (PullbackModule.mapEquiv q e))
  rw [pullback_mapEquiv_trans, pullback_mapEquiv_trans]
  apply LinearEquiv.ext
  intro z
  let x := (legBaseChange f p p' g hp M).symm z
  have hl := congrArg (fun k => k x) (legBaseChange_natural f p p' g hp e)
  have hr := congrArg (fun k => k ((legBaseChange f q q' g hq M).symm
    (PullbackModule.mapEquiv g α z))) (legBaseChange_natural f q q' g hq e)
  have hc := congrArg (fun k => legBaseChange f q q' g hq N (k x)) hcomm
  simp only [LinearEquiv.trans_apply, x, LinearEquiv.apply_symm_apply] at hl hr hc
  rw [hl, hr] at hc
  exact hc

end ComparisonReflection

section CompletedGlobalDescent

open CompletedDescent
open Algebra

section GlobalDiscLifting

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

private theorem globalDisc_X_regular (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    IsRegular (PowerSeries.X : GlobalDisc F H R) := by
  have hr : IsRightRegular (PowerSeries.X : GlobalDisc F H R) := by
    intro x y h
    apply PowerSeries.mul_X_pow_injective (k := 1)
    rw [pow_one]
    exact h
  exact ⟨fun x y he => hr ((mul_comm _ _).trans (he.trans (mul_comm _ _))), hr⟩

-- Only the special fibre is needed. H⁰ gives a rank-r bundle generating the
-- reduction, and H¹ gives corrections modulo h on the double overlap.
private theorem globalDisc_vect_of_cech_fibre.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {R : Type uR} [CommRing R] [Algebra (𝓞 F) R] {R' : Type uR'} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] {r : ℕ}
    {M : Type uM} [AddCommGroup M] [Module (GlobalDisc F H R') M]
    [Module.Finite (GlobalDisc F H R') M] [Module.Projective (GlobalDisc F H R') M]
    (hr : ∀ x, Module.rankAtStalk (R := GlobalDisc F H R') M x = r)
    (δ : PullbackModule (GlobalDisc.baseChange F H (descentP1 F R R')) M
      ≃ₗ[GlobalDisc F H (DescentPair R R')]
      PullbackModule (GlobalDisc.baseChange F H (descentP2 F R R')) M)
    (cocycle :
      ((PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP12 F R R')) δ).trans
        (tripleCoh2 (F := F) (H := H) (R := R) (R' := R') M)).trans
        (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP23 F R R')) δ) =
      ((tripleCoh1 (F := F) (H := H) (R := R) (R' := R') M).trans
        (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP13 F R R')) δ)).trans
        (tripleCoh3 (F := F) (H := H) (R := R) (R' := R') M)) :
    let i : ((𝓞 H) ⊗[𝓞 F] R) →+* GlobalDisc F H R := PowerSeries.C
    let f := GlobalDisc.baseChange F H (descentMap F R R')
    let p := GlobalDisc.baseChange F H (descentP1 F R R')
    let q := GlobalDisc.baseChange F H (descentP2 F R R')
    let a := GlobalDisc.baseChange F H (descentP12 F R R')
    let b := GlobalDisc.baseChange F H (descentP13 F R R')
    let d := GlobalDisc.baseChange F H (descentP23 F R R')
    let t : GlobalDisc F H R' := PowerSeries.X
    let s : GlobalDisc F H (DescentPair R R') := PowerSeries.X
    let N := Ideal.span {t} • (⊤ : Submodule (GlobalDisc F H R') M)
    (∃ (P : Vect.{max uH uR, max uH uR uR' uM} ((𝓞 H) ⊗[𝓞 F] R) r)
      (v : P.carrier →ₛₗ[f.comp i] M ⧸ N), Submodule.span (GlobalDisc F H R') (Set.range v) = ⊤ ∧
        ∀ x, ∃ y z, N.mkQ y = v x ∧ overlapDiff δ y = s • z) →
    (∀ (h₂ : a.comp q = d.comp p) (h₃ : b.comp q = d.comp q) z,
      tripleDiff δ h₂ h₃ z = 0 → ∃ u v, z = overlapDiff δ u + s • v) →
    ∃ (Z : Vect.{max uH uR, max uH uR uR' uM} (GlobalDisc F H R) r)
      (e : PullbackModule f Z.carrier ≃ₗ[GlobalDisc F H R'] M),
      (PullbackModule.mapEquiv p e).trans δ =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Z.carrier).trans
          (PullbackModule.mapEquiv q e) := by
  intro i f p q a b d t s N hH0 hH1
  have h : p.comp f = q.comp f := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  have h₁ : a.comp p = b.comp p := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP12_comp_descentP1]
  have h₂ : a.comp q = d.comp p := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP12_comp_descentP2]
  have h₃ : b.comp q = d.comp q := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP13_comp_descentP2]
  have : IsAdicComplete (Ideal.span {t}) (GlobalDisc F H R') :=
    PowerSeries.instIsAdicCompleteSpanSingletonSetX
  have : IsAdicComplete (Ideal.span {s}) (GlobalDisc F H (DescentPair R R')) :=
    PowerSeries.instIsAdicCompleteSpanSingletonSetX
  obtain ⟨P, v, hs, hv⟩ := hH0
  suffices ∀ x, ∃ y, N.mkQ y = v x ∧ δ (PullbackModule.toBase p M y) =
      PullbackModule.toBase q M y by
    obtain ⟨e, he⟩ := vect_of_invariant_lifts hr i h δ (Ideal.span {t})
      (IsAdicComplete.le_jacobson _) P v hs this
    exact ⟨(Vect.pullback i r).obj P, e, he⟩
  intro x
  obtain ⟨y, z, hy, hz⟩ := hv x
  rw [← hy]
  exact lift_of_cech_fibre δ h₂ h₃ (t := t) (s := s)
    (PowerSeries.map_X _) (PowerSeries.map_X _) (PowerSeries.map_X _)
    (PowerSeries.map_X _) (PowerSeries.map_X _) h₁ cocycle
    (globalDisc_X_regular (F := F) (H := H) (DescentTriple R R')) (hH1 h₂ h₃) y ⟨z, hz⟩

end GlobalDiscLifting

section GlobalComparison
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {R : Type*} [CommRing R] [Algebra (𝓞 F) R] {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R']
local notation "Coeff[" T "]" => (𝓞 H) ⊗[𝓞 F] T
local notation "Disc[" T "]" => GlobalDisc F H T
local notation "Pair" => DescentPair R R'
local notation "Triple" => DescentTriple R R'
local notation:max "cmap" f:arg => coeffMap (K := 𝓞 H) f
local notation:max "gmap" f:arg => GlobalDisc.baseChange F H f
private def globalConstantCoeff (T : Type*) [CommRing T] [Algebra (𝓞 F) T] :
    Disc[T] →+* Coeff[T] := PowerSeries.constantCoeff
local notation "cc[" T "]" => globalConstantCoeff (F := F) (H := H) T
local notation "f₀" => cmap (descentMap F R R')
local notation "p₀" => cmap (descentP1 F R R')
local notation "q₀" => cmap (descentP2 F R R')
local notation "a₀" => cmap (descentP12 F R R')
local notation "b₀" => cmap (descentP13 F R R')
local notation "c₀" => cmap (descentP23 F R R')
local notation "f" => gmap (descentMap F R R')
local notation "p" => gmap (descentP1 F R R')
local notation "q" => gmap (descentP2 F R R')
local notation "a" => gmap (descentP12 F R R')
local notation "b" => gmap (descentP13 F R R')
local notation "c'" => gmap (descentP23 F R R')

private theorem global_pair_fibre_tensor (M : Type*) [AddCommGroup M] [Module Disc[R'] M] :
    letI : Algebra Coeff[R] Coeff[R'] := (f₀).toAlgebra
    letI : Module Coeff[R] (PullbackModule cc[R'] M) := Module.compHom _ f₀
    ∃ U : Coeff[R'] ⊗[Coeff[R]] PullbackModule cc[R'] M ≃+ PullbackModule cc[Pair] (PullbackModule q M),
      ∀ r x, U (r ⊗ₜ[Coeff[R]] PullbackModule.toBase cc[R'] M x) =
        p₀ r • PullbackModule.toBase cc[Pair] _ (PullbackModule.toBase q M x) := by
  have h : (q₀).comp cc[R'] = (cc[Pair]).comp q := (constantCoeff_map q₀).symm
  exact reduced_tensor_comparison (A := 𝓞 F) (R := R) (S := R') (T := R') (K := 𝓞 H)
    cc[R'] cc[Pair] q h M

private theorem global_triple_fibre_tensor (N : Type*) [AddCommGroup N] [Module Disc[Pair] N] :
    letI : Algebra Coeff[R] Coeff[R'] := (f₀).toAlgebra
    letI : Module Coeff[R] (PullbackModule cc[Pair] N) := Module.compHom _ ((p₀).comp f₀)
    ∃ V : Coeff[R'] ⊗[Coeff[R]] PullbackModule cc[Pair] N ≃+ PullbackModule cc[Triple] (PullbackModule c' N),
      ∀ r x, V (r ⊗ₜ[Coeff[R]] PullbackModule.toBase cc[Pair] N x) =
        a₀ (p₀ r) • PullbackModule.toBase cc[Triple] _ (PullbackModule.toBase c' N x) := by
  let : Algebra R Pair := inferInstanceAs (Algebra R (R' ⊗[R] R'))
  have : IsScalarTower (𝓞 F) R Pair := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (𝓞 F) R' x ⊗ₜ[R] (1 : R') =
      algebraMap R R' (algebraMap (𝓞 F) R x) ⊗ₜ[R] (1 : R')
    rw [← IsScalarTower.algebraMap_apply]
  have h : (c₀).comp cc[Pair] = (cc[Triple]).comp c' := (constantCoeff_map c₀).symm
  have he : cmap (IsScalarTower.toAlgHom (𝓞 F) R Pair) = (p₀).comp f₀ := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k r => rfl
  have hleft (r : Coeff[R']) : cmap (coeffTensorLeft (A := 𝓞 F) (R := R) (S := R') (T := Pair)) r =
      a₀ (p₀ r) := by
    induction r using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      rfl
    | tmul k r => rfl
  have hV := reduced_tensor_comparison (A := 𝓞 F) (R := R) (S := R') (T := Pair) (K := 𝓞 H)
    cc[Pair] cc[Triple] c' h N
  rw [he] at hV
  obtain ⟨V, hV⟩ := hV
  exact ⟨V, fun r x => (hV r x).trans (by rw [hleft]; rfl)⟩


private def descentMultiplication : Pair →ₐ[𝓞 F] R' where
  toRingHom := (Algebra.TensorProduct.lmul' (S := R') R).toRingHom
  commutes' x := by
    change Algebra.TensorProduct.lmul' R (algebraMap (𝓞 F) R' x ⊗ₜ[R] (1 : R')) = algebraMap (𝓞 F) R' x
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

private theorem descentMultiplication_comp : (gmap (descentMultiplication (F := F) (R := R) (R' := R'))).comp p =
    RingHom.id Disc[R'] := by
  rw [← GlobalDisc.baseChange_comp]
  have he : (descentMultiplication (F := F)).comp (descentP1 F R R') = AlgHom.id (𝓞 F) R' := by
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.lmul' R (x ⊗ₜ[R] (1 : R')) = x
    rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
  rw [he, GlobalDisc.baseChange_id]

private theorem globalDisc_baseChange_constant {T T' : Type*} [CommRing T] [CommRing T']
    [Algebra (𝓞 F) T] [Algebra (𝓞 F) T'] (g : T →ₐ[𝓞 F] T') (x : Disc[T]) :
    cc[T'] (gmap g x) = cmap g (cc[T] x) :=
  RingHom.congr_fun (constantCoeff_map (cmap g)) x

end GlobalComparison

section GlobalEffective
universe uF uH uR uR' uM
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {R : Type uR} [CommRing R] [Algebra (𝓞 F) R] {R' : Type uR'} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R']
local notation "Coeff[" T "]" => (𝓞 H) ⊗[𝓞 F] T
local notation "Disc[" T "]" => GlobalDisc F H T
local notation "Pair" => DescentPair R R'
local notation "Triple" => DescentTriple R R'
local notation:max "cmap" g:arg => coeffMap (K := 𝓞 H) g
local notation:max "gmap" g:arg => GlobalDisc.baseChange F H g
local notation "cc[" T "]" => globalConstantCoeff (F := F) (H := H) T
local notation "f₀" => cmap (descentMap F R R')
local notation "p₀" => cmap (descentP1 F R R')
local notation "q₀" => cmap (descentP2 F R R')
local notation "a₀" => cmap (descentP12 F R R')
local notation "f" => gmap (descentMap F R R')
local notation "p" => gmap (descentP1 F R R')
local notation "q" => gmap (descentP2 F R R')
local notation "a" => gmap (descentP12 F R R')
local notation "b" => gmap (descentP13 F R R')
local notation "c'" => gmap (descentP23 F R R')

private theorem globalDisc_vect_effective {r : ℕ} (hff : Module.FaithfullyFlat R R')
    {M : Type uM} [AddCommGroup M] [Module Disc[R'] M] [Module.Finite Disc[R'] M] [Module.Projective Disc[R'] M]
    (hr : ∀ x, Module.rankAtStalk (R := Disc[R']) M x = r)
    (δ : PullbackModule p M ≃ₗ[Disc[Pair]] PullbackModule q M)
    (cocycle :
      ((PullbackModule.mapEquiv a δ).trans (tripleCoh2 (F := F) (H := H) (R := R) (R' := R') M)).trans
        (PullbackModule.mapEquiv c' δ) =
      ((tripleCoh1 (F := F) (H := H) (R := R) (R' := R') M).trans (PullbackModule.mapEquiv b δ)).trans
        (tripleCoh3 (F := F) (H := H) (R := R) (R' := R') M)) :
    ∃ (Z : Vect.{max uH uR, max uH uR uR' uM} Disc[R] r)
      (e : PullbackModule f Z.carrier ≃ₗ[Disc[R']] M),
      (PullbackModule.mapEquiv p e).trans δ =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Z.carrier).trans
          (PullbackModule.mapEquiv q e) := by
  let i : Coeff[R] →+* Disc[R] := PowerSeries.C
  let j := (f).comp i
  let k : Coeff[R'] →+* Disc[R'] := PowerSeries.C
  let t : Disc[R'] := PowerSeries.X
  let s : Disc[Pair] := PowerSeries.X
  let w : Disc[Triple] := PowerSeries.X
  let : Algebra Coeff[R] Coeff[R'] := (f₀).toAlgebra
  let : Module Coeff[R] (PullbackModule cc[R'] M) := Module.compHom _ f₀
  let : Module Coeff[R] (PullbackModule cc[Pair] (PullbackModule q M)) :=
    Module.compHom _ ((p₀).comp f₀)
  have : IsScalarTower Coeff[R] Coeff[R'] (PullbackModule cc[R'] M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat Coeff[R] Coeff[R'] := coeff_faithfullyFlat (A := 𝓞 F) (K := 𝓞 H) (R := R) (S := R')
  have hπ : Function.Surjective cc[R'] := PowerSeries.constantCoeff_surj
  have hρ : Function.Surjective cc[Pair] := PowerSeries.constantCoeff_surj
  have ht : RingHom.ker cc[R'] = Ideal.span {t} := constantCoeff_ker
  have hs : RingHom.ker cc[Pair] = Ideal.span {s} := constantCoeff_ker
  have hp : p t = s := PowerSeries.map_X _
  have hq : q t = s := PowerSeries.map_X _
  have ha : a s = w := PowerSeries.map_X _
  have hb : b s = w := PowerSeries.map_X _
  have hw : cc[Triple] w = 0 := PowerSeries.constantCoeff_X
  have hk (x : Coeff[R']) : cc[R'] (k x) = x := PowerSeries.constantCoeff_C x
  have hj : (cc[R']).comp j = f₀ := by
    apply RingHom.ext
    intro x
    change PowerSeries.constantCoeff (PowerSeries.map f₀ (PowerSeries.C x)) = f₀ x
    rw [PowerSeries.map_C, PowerSeries.constantCoeff_C]
  have h : (p).comp f = (q).comp f := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  have hj' : (p).comp j = (q).comp j := by
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc]
  have h₁ : (a).comp p = (b).comp p := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP12_comp_descentP1]
  have h₂ : (a).comp q = (c').comp p := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP12_comp_descentP2]
  have h₃ : (b).comp q = (c').comp q := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP13_comp_descentP2]
  have hpc (x : Disc[R']) : cc[Pair] (p x) = p₀ (cc[R'] x) := globalDisc_baseChange_constant (descentP1 F R R') x
  have hac (x : Disc[Pair]) : cc[Triple] (a x) = a₀ (cc[Pair] x) := globalDisc_baseChange_constant (descentP12 F R R') x
  obtain ⟨d, hd⟩ := fibre_difference δ hπ ht hρ hs hp hq j hj'
    (fun r x => by
      change f₀ r • PullbackModule.toBase cc[R'] M x = _
      rw [map_smulₛₗ, show cc[R'] (j r) = f₀ r from RingHom.congr_fun hj r])
    (fun r z => by
      change p₀ (f₀ r) • PullbackModule.toBase cc[Pair] _ z = _
      rw [map_smulₛₗ, hpc, show cc[R'] (j r) = f₀ r from RingHom.congr_fun hj r])
  obtain ⟨γ, hγ⟩ := fibre_faces δ h₂ h₃ hρ hs ha hb hw
  obtain ⟨U, hU⟩ := global_pair_fibre_tensor (F := F) (H := H) (R := R) (R' := R') M
  obtain ⟨V, hV⟩ := global_triple_fibre_tensor (F := F) (H := H) (R := R) (R' := R') (PullbackModule q M)
  have hU' (r : Coeff[R']) (x : M) : U (r ⊗ₜ[Coeff[R]] PullbackModule.toBase cc[R'] M x) =
      PullbackModule.toBase cc[Pair] _ (p (k r) • PullbackModule.toBase q M x) := by
    rw [hU, map_smulₛₗ, hpc, hk]
  have hV' (r : Coeff[R']) (z : PullbackModule q M) : V (r ⊗ₜ[Coeff[R]] PullbackModule.toBase cc[Pair] _ z) =
      PullbackModule.toBase cc[Triple] _ (a (p (k r)) • PullbackModule.toBase c' _ z) := by
    rw [hV, map_smulₛₗ, hac, hpc, hk]
  have hcocycle : ((PullbackModule.mapEquiv a δ).trans (overlapTransport h₂ M)).trans
        (PullbackModule.mapEquiv c' δ) =
      ((overlapTransport h₁ M).trans (PullbackModule.mapEquiv b δ)).trans (overlapTransport h₃ M) := cocycle
  obtain ⟨hbase, hlift⟩ := fibre_exact δ h₂ h₃ d U V k hπ ht hρ hs hp _
    (descentMultiplication_comp (F := F) (H := H) (R := R) (R' := R')) hk h₁ hcocycle hd hU' hV' γ hγ
  have hbundle := fibre_bundle hr j hj δ hπ ht hρ hs d hd hbase
  exact globalDisc_vect_of_cech_fibre (R := R) (R' := R') hr δ cocycle hbundle (fun _ _ z hz => hlift z hz)

end GlobalEffective

end CompletedGlobalDescent

section FaithfullyFlatDescent
variable {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
variable [Algebra R R'] [IsScalarTower (𝓞 F) R R']

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), p. 414. Faithfully flat
descent of morphisms (uniqueness / faithfulness) for `Sht_{G,r}`: an isomorphism of shtukas over
`R` is uniquely determined by its pullback to a faithfully flat `R`-algebra `R'`. -/
theorem shtuka_descent_hom_injective (G : IntegralModel c) (r : ℕ) (hff : Module.FaithfullyFlat R R')
    (X Y : Shtuka G R r) :
    Function.Injective (fun e : ShtukaEquiv X Y =>
      (Shtuka.pullback G (descentMap F R R') r).map e) := by
  intro e₁ e₂ h
  apply ShtukaEquiv.ext
  exact pullback_linearEquiv_injective _ (globalDisc_equalizer (H := H) hff).1
    (congrArg ShtukaEquiv.toLinearEquiv h)

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), p. 414. Faithfully flat
descent of morphisms (effectiveness / fullness) for `Sht_{G,r}`: every isomorphism
`e' : f^* X ≃ f^* Y` over `R'` compatible with the canonical descent data on `R' ⊗_R R'`
descends to an isomorphism `X ≃ Y` over `R`. -/
theorem shtuka_descent_hom_surjective (G : IntegralModel c) (r : ℕ) (hff : Module.FaithfullyFlat R R')
    (X Y : Shtuka G R r)
    (e' : ShtukaEquiv ((Shtuka.pullback G (descentMap F R R') r).obj X)
      ((Shtuka.pullback G (descentMap F R R') r).obj Y))
    (hcompat :
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          e'.toLinearEquiv).trans (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Y.carrier) =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R'))
            e'.toLinearEquiv)) :
    ∃ e : ShtukaEquiv X Y,
      (Shtuka.pullback G (descentMap F R R') r).map e = e' := by
  let f := GlobalDisc.baseChange F H (descentMap F R R')
  let p := GlobalDisc.baseChange F H (descentP1 F R R')
  let q := GlobalDisc.baseChange F H (descentP2 F R R')
  have hpq : p.comp f = q.comp f := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  obtain ⟨e, he⟩ := pullback_equiv_descends (globalDisc_equalizer (H := H) hff)
    hpq e'.toLinearEquiv hcompat
  have hcomm (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
      (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
      (Y.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j) e.toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1)) e.toLinearMap).comp
        (X.edge v w hw j).toLinearMap := by
    let x : PunctureIndex F H := ⟨v, w, hw, j⟩
    let bc := PuncturedDivisionDisc.baseChange G v w (j + 1) (descentMap F R R')
    let t := globalToPuncturedDisc G v w R j
    let t' := globalToPuncturedDisc G v w R' j
    let d := puncturedDiscFrob G R (canonicalLocalGround g hw) j
    let d' := puncturedDiscFrob G R' (canonicalLocalGround g hw) j
    let i := globalToPuncturedDisc G v w R (j + 1)
    let i' := globalToPuncturedDisc G v w R' (j + 1)
    have hi : i'.comp f = bc.comp i :=
      (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1)
        (descentMap F R R')).symm
    have hs : (d'.comp t').comp f = bc.comp (d.comp t) := by
      rw [RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w j
        (descentMap F R R'), ← RingHom.comp_assoc,
        ← PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob G (canonicalLocalGround g hw) j
          (descentMap F R R'), RingHom.comp_assoc]
    let a := (PullbackModule.compEquiv t d X.carrier).symm.trans (X.edge v w hw j)
    let b := (PullbackModule.compEquiv t d Y.carrier).symm.trans (Y.edge v w hw j)
    let k := (shtukaToModuliFunctor G R' r).map e'
    have hc := congrArg (fun z : PiGroupoid.Hom _ _ => z.eval x) k.comm
    change (PullbackModule.mapEquiv (d'.comp t') e'.toLinearEquiv).trans
        ((PullbackModule.compEquiv t' d' (PullbackModule f Y.carrier)).symm.trans
          (Shtuka.pullbackEdge G (descentMap F R R') hw j (Y.edge v w hw j))) =
      ((PullbackModule.compEquiv t' d' (PullbackModule f X.carrier)).symm.trans
        (Shtuka.pullbackEdge G (descentMap F R R') hw j (X.edge v w hw j))).trans
          (PullbackModule.mapEquiv i' e'.toLinearEquiv) at hc
    rw [← he] at hc
    have hpullback (M : Type _) [AddCommGroup M] [Module (GlobalDisc F H R) M]
        (α : PullbackModule d (PullbackModule t M) ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
          PullbackModule i M) :
        ((PullbackModule.compEquiv t' d' (PullbackModule f M)).symm.trans
          (Shtuka.pullbackEdge G (descentMap F R R') hw j α)) =
        (((legBaseChange f (d.comp t) (d'.comp t') bc hs M).trans
          (PullbackModule.mapEquiv bc ((PullbackModule.compEquiv t d M).symm.trans α))).trans
          (legBaseChange f i i' bc hi M).symm) := by
      apply LinearEquiv.ext
      intro z
      simp only [legBaseChange, Shtuka.pullbackEdge, f, t, t', d, d', i, i', bc,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_trans_apply,
        LinearEquiv.symm_symm, PullbackModule.congr_symm]
    rw [hpullback Y.carrier, hpullback X.carrier] at hc
    have hbc : (PullbackModule.mapEquiv (d.comp t) e).trans b =
        a.trans (PullbackModule.mapEquiv i e) :=
      comparison_reflects f bc (puncturedDivisionDisc_equalizer G v w hw (j + 1) hff).1
        (d.comp t) i (d'.comp t') i' hs hi e a b hc
    simpa only [a, b, LinearEquiv.trans_symm_cancel_left] using compEquiv_comm_aux t d i e a b hbc
  refine ⟨⟨e, hcomm⟩, ShtukaEquiv.ext ?_⟩
  exact he

section

-- Given effective descent of the underlying vector bundle, descend each edge by
-- first replacing its iterated pullback by pullback along the composite.
private theorem shtuka_descent_obj_effective_of_vect.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    {R : Type uR} [CommRing R] [Algebra (𝓞 F) R] {R' : Type uR'} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) (hff : Module.FaithfullyFlat R R')
    (D : ShtukaDescentDatum.{uF, uH, uR, uR', uM} G R R' r)
    (Z : Vect.{max uH uR, max uH uR uR' uM} (GlobalDisc F H R) r)
    (e : PullbackModule (GlobalDisc.baseChange F H (descentMap F R R')) Z.carrier
      ≃ₗ[GlobalDisc F H R'] D.obj.carrier)
    (he : (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          e).trans D.descentIso.toLinearEquiv =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Z.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R')) e)) :
    ∃ (X : Shtuka.{uF, uH, uR, max uH uR uR' uM} G R r)
      (ψ : ShtukaEquiv ((Shtuka.pullback G (descentMap F R R') r).obj X) D.obj),
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          ψ.toLinearEquiv).trans D.descentIso.toLinearEquiv =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R'))
            ψ.toLinearEquiv) := by
  let f := descentMap F R R'
  let p := descentP1 F R R'
  let q := descentP2 F R R'
  have ha : (GlobalDisc.baseChange F H p).comp (GlobalDisc.baseChange F H f) =
      (GlobalDisc.baseChange F H q).comp (GlobalDisc.baseChange F H f) := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  have hb (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
      (PuncturedDivisionDisc.baseChange G v w j p).comp (PuncturedDivisionDisc.baseChange G v w j f) =
      (PuncturedDivisionDisc.baseChange G v w j q).comp (PuncturedDivisionDisc.baseChange G v w j f) := by
    rw [← PuncturedDivisionDisc.baseChange_comp, ← PuncturedDivisionDisc.baseChange_comp,
      descentP1_comp_descentMap]
  have comparisons (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
      (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :=
    comparison_descends ha (hb v w (j+1)) (puncturedDivisionDisc_equalizer G v w hw (j+1) hff)
      (puncturedFrobLeg_baseChange G f hw j)
      (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j+1) f).symm
      (puncturedFrobLeg_baseChange G p hw j)
      (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j+1) p).symm
      (puncturedFrobLeg_baseChange G q hw j)
      (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j+1) q).symm
      e D.descentIso.toLinearEquiv he
      ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R' j)
        (puncturedDiscFrob G R' (canonicalLocalGround g hw) j) D.obj.carrier).symm.trans
        (D.obj.edge v w hw j)) (by
          rw [← pullbackEdge_asComparison, ← pullbackEdge_asComparison]
          exact compEquiv_symm_comm_aux _ _ _ _ _ _ (D.descentIso.comm v w hw j))
  choose α hα using comparisons
  refine ⟨{ carrier := Z.carrier, rank_eq := Z.rank_eq, edge := fun v w hw j =>
      (PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
        (puncturedDiscFrob G R (canonicalLocalGround g hw) j) Z.carrier).trans (α v w hw j) },
    { toLinearEquiv := e, comm := fun v w hw j => ?_ }, he⟩
  refine edge_comm_of_comparison _ _ _ e (Shtuka.pullbackEdge G f hw j
    ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
      (puncturedDiscFrob G R (canonicalLocalGround g hw) j) Z.carrier).trans (α v w hw j)))
    (D.obj.edge v w hw j) ?_
  rw [pullbackEdge_asComparison, LinearEquiv.symm_trans_cancel_left]
  exact hα v w hw j

end

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), pp. 414–415. Faithfully
flat descent of objects (effectiveness of descent data) for `Sht_{G,r}`: every descent datum
`D` over a faithfully flat `R`-algebra `R'` arises from an object `X : Shtuka G R r` over `R`
via an isomorphism `ψ : f^* X ≃ D.obj` intertwining the canonical descent isomorphism with
`D.descentIso`. -/
theorem shtuka_descent_obj_effective.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    {R : Type uR} [CommRing R] [Algebra (𝓞 F) R] {R' : Type uR'} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) (hff : Module.FaithfullyFlat R R')
    (D : ShtukaDescentDatum.{uF, uH, uR, uR', uM} G R R' r) :
    ∃ (X : Shtuka.{uF, uH, uR, max uH uR uR' uM} G R r)
      (ψ : ShtukaEquiv ((Shtuka.pullback G (descentMap F R R') r).obj X) D.obj),
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          ψ.toLinearEquiv).trans D.descentIso.toLinearEquiv =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R'))
            ψ.toLinearEquiv) := by
  obtain ⟨Z, e, he⟩ := globalDisc_vect_effective (R := R) (R' := R') hff
    D.obj.rank_eq D.descentIso.toLinearEquiv D.cocycle
  exact shtuka_descent_obj_effective_of_vect G r hff D Z e he

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), p. 414. Faithfully flat
descent of morphisms (uniqueness / faithfulness) for `Sht^{ad}_{G,r}`. -/
theorem adicShtuka_descent_hom_injective (G : IntegralModel c) (r : ℕ)
    (hff : Module.FaithfullyFlat R R') (X Y : AdicShtuka G R r) :
    Function.Injective (fun e : AdicShtukaEquiv X Y =>
      (AdicShtuka.pullback G (descentMap F R R') r).map e) := by
  intro e₁ e₂ h
  apply AdicShtukaEquiv.ext
  exact pullback_linearEquiv_injective _ (globalDisc_equalizer (H := H) hff).1
    (congrArg AdicShtukaEquiv.toLinearEquiv h)

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), p. 414. Faithfully flat
descent of morphisms (effectiveness / fullness) for `Sht^{ad}_{G,r}`. -/
theorem adicShtuka_descent_hom_surjective (G : IntegralModel c) (r : ℕ)
    (hff : Module.FaithfullyFlat R R') (X Y : AdicShtuka G R r)
    (e' : AdicShtukaEquiv ((AdicShtuka.pullback G (descentMap F R R') r).obj X)
      ((AdicShtuka.pullback G (descentMap F R R') r).obj Y))
    (hcompat :
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          e'.toLinearEquiv).trans (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Y.carrier) =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R'))
            e'.toLinearEquiv)) :
    ∃ e : AdicShtukaEquiv X Y,
      (AdicShtuka.pullback G (descentMap F R R') r).map e = e' := by
  let f := GlobalDisc.baseChange F H (descentMap F R R')
  let p := GlobalDisc.baseChange F H (descentP1 F R R')
  let q := GlobalDisc.baseChange F H (descentP2 F R R')
  have hpq : p.comp f = q.comp f := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  obtain ⟨e, he⟩ := pullback_equiv_descends (globalDisc_equalizer (H := H) hff)
    hpq e'.toLinearEquiv hcompat
  refine ⟨{ toLinearEquiv := e, comm := fun v w hw => ?_ }, AdicShtukaEquiv.ext he⟩
  let s := legMap G (canonicalLocalGround g hw) R
    (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1
  let i := legMap G (canonicalLocalGround g hw) R
    (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0
  let s' := legMap G (canonicalLocalGround g hw) R'
    (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 1
  let i' := legMap G (canonicalLocalGround g hw) R'
    (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 0
  let bc := AdicLocalRing.baseChange G v w (descentMap F R R')
  have hs : s'.comp f = bc.comp s :=
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) (descentMap F R R') 1).symm
  have hi : i'.comp f = bc.comp i :=
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) (descentMap F R R') 0).symm
  apply (equiv_comm_iff s i e (X.adicComp v w hw) (Y.adicComp v w hw)).mp
  refine comparison_reflects f bc (adicLocalRing_equalizer G v w hff).1
    s i s' i' hs hi e (X.adicComp v w hw) (Y.adicComp v w hw) ?_
  have hcomp (M : Type _) [AddCommGroup M] [Module (GlobalDisc F H R) M]
      (α : PullbackModule s M ≃ₗ[AdicLocalRing G v w R] PullbackModule i M) :
      (((legBaseChange f s s' bc hs M).trans (PullbackModule.mapEquiv bc α)).trans
        (legBaseChange f i i' bc hi M).symm) =
        AdicShtuka.pullbackComp G (descentMap F R R') hw α := by
    apply LinearEquiv.ext
    intro z
    simp only [legBaseChange, AdicShtuka.pullbackComp, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, PullbackModule.congr_symm,
      f, s, i, s', i', bc]
  rw [hcomp, hcomp, he]
  exact (equiv_comm_iff s' i' e'.toLinearEquiv
    (AdicShtuka.pullbackComp G (descentMap F R R') hw (X.adicComp v w hw))
    (AdicShtuka.pullbackComp G (descentMap F R R') hw (Y.adicComp v w hw))).mpr (e'.comm v w hw)


section

-- The same reduction for the adic comparisons uses the two leg maps directly.
private theorem adicShtuka_descent_obj_effective_of_vect.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    {R : Type uR} [CommRing R] [Algebra (𝓞 F) R] {R' : Type uR'} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) (hff : Module.FaithfullyFlat R R')
    (D : AdicShtukaDescentDatum.{uF, uH, uR, uR', uM} G R R' r)
    (Z : Vect.{max uH uR, max uH uR uR' uM} (GlobalDisc F H R) r)
    (e : PullbackModule (GlobalDisc.baseChange F H (descentMap F R R')) Z.carrier
      ≃ₗ[GlobalDisc F H R'] D.obj.carrier)
    (he : (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          e).trans D.descentIso.toLinearEquiv =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Z.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R')) e)) :
    ∃ (X : AdicShtuka.{uF, uH, uR, max uH uR uR' uM} G R r)
      (ψ : AdicShtukaEquiv ((AdicShtuka.pullback G (descentMap F R R') r).obj X) D.obj),
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          ψ.toLinearEquiv).trans D.descentIso.toLinearEquiv =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R'))
            ψ.toLinearEquiv) := by
  let f := descentMap F R R'
  let p := descentP1 F R R'
  let q := descentP2 F R R'
  have ha : (GlobalDisc.baseChange F H p).comp (GlobalDisc.baseChange F H f) =
      (GlobalDisc.baseChange F H q).comp (GlobalDisc.baseChange F H f) := by
    rw [← GlobalDisc.baseChange_comp, ← GlobalDisc.baseChange_comp, descentP1_comp_descentMap]
  have hb (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
      (AdicLocalRing.baseChange G v w p).comp (AdicLocalRing.baseChange G v w f) =
      (AdicLocalRing.baseChange G v w q).comp (AdicLocalRing.baseChange G v w f) := by
    rw [← AdicLocalRing.baseChange_comp, ← AdicLocalRing.baseChange_comp, descentP1_comp_descentMap]
  have comparisons (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
      (hw : w.asIdeal.LiesOver v.asIdeal) :=
    comparison_descends ha (hb v w) (adicLocalRing_equalizer G v w hff)
      (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 1).symm
      (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0).symm
      (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) p 1).symm
      (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) p 0).symm
      (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) q 1).symm
      (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) q 0).symm
      e D.descentIso.toLinearEquiv he (D.obj.adicComp v w hw) (by
        rw [← adicProductPull, ← adicProductPull]
        exact (equiv_comm_iff _ _ _ _ _).mpr (D.descentIso.comm v w hw))
  choose α hα using comparisons
  refine ⟨{ carrier := Z.carrier, rank_eq := Z.rank_eq, adicComp := α },
    { toLinearEquiv := e, comm := fun v w hw => ?_ }, he⟩
  have hc := hα v w hw
  rw [← adicProductPull] at hc
  exact (equiv_comm_iff _ _ _ _ _).mp hc

end

/-- Paper: Complete IV.2.2.2, Proposition IV.2.2.2.2 (`sht:descent`), pp. 414–415. Faithfully
flat descent of objects (effectiveness of descent data) for `Sht^{ad}_{G,r}`. -/
theorem adicShtuka_descent_obj_effective.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    {R : Type uR} [CommRing R] [Algebra (𝓞 F) R] {R' : Type uR'} [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) (hff : Module.FaithfullyFlat R R')
    (D : AdicShtukaDescentDatum.{uF, uH, uR, uR', uM} G R R' r) :
    ∃ (X : AdicShtuka.{uF, uH, uR, max uH uR uR' uM} G R r)
      (ψ : AdicShtukaEquiv ((AdicShtuka.pullback G (descentMap F R R') r).obj X) D.obj),
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP1 F R R'))
          ψ.toLinearEquiv).trans D.descentIso.toLinearEquiv =
        (canonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.carrier).trans
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H (descentP2 F R R'))
            ψ.toLinearEquiv) := by
  obtain ⟨Z, e, he⟩ := globalDisc_vect_effective (R := R) (R' := R') hff
    D.obj.rank_eq D.descentIso.toLinearEquiv D.cocycle
  exact adicShtuka_descent_obj_effective_of_vect G r hff D Z e he

end FaithfullyFlatDescent

end StackDescent

end Masullo.PartIV.Shtukas
