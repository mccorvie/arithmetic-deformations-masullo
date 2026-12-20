module

public import Masullo.AppendixA.CanonicalFunctor.ConstantPresentations
import Masullo.AppendixA.CanonicalFunctor.ArithmeticFibreMaps_Imports

/-! Complete, Appendix A.

ADI v1, §7.1, pp. 85–86 (TeX lines 5994–6032): display (7.1.3) `eq:i7-arithmetic-presentation`
of Definition 7.1.2 and Lemma 7.1.3 (`lem:i7-graph-arrows`) with its proof. Conventions are in the
header of `Sec7a`.

The arithmetic fiber `F_m(R, P) = F_m(P, I_P)` of (4.2.14) at a presentation is the mapping fiber
of `diag − e` on `(D_m(R) ⊗ ℚ) ⊕ ∏_p J_{p,m}(P, I_P) → W_m(R)`, where `e` is §4's inverse Taylor
operator followed by augmentation (`presEvalP`), taken prime by prime and then on the product before
rationalization (`presEvalProd`), exactly as `evalProd_spec` and `fiberMap` in `I/Sec4k` do on
strings. `presFibreFunctor` is the functor `F_m : 𝒫 → Ch(S_m)` of Lemma 7.1.3. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open scoped TensorProduct Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "𝒫" => ObjectProperty.FullSubcategory (C := ZPres) ZPres.Generated

/-! ### Display (7.1.3) and Lemma 7.1.3: the primewise entries on `𝒫` -/

section Primewise

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Definition A.7.1.2, p. 569. The augmentation `P = P^{(0)} ⊗_ℤ S ↠ R_S` of a presentation,
`xᵢ ↦ 1 ⊗ ε(xᵢ)`. -/
@[expose] def ZPres.augS (P : ZPres) : P[P.n] →ₐ[S] S ⊗[ℤ] P.R.ring :=
  MvPolynomial.aeval fun i ↦ (1 : S) ⊗ₜ[ℤ] P.ε (MvPolynomial.X i)

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.3). `I_P = ker(P → R_S)`. -/
@[expose] def ZPres.ideal (P : ZPres) : Ideal P[P.n] := RingHom.ker P.augS.toRingHom

/-- Paper: Complete Definition A.7.1.2, p. 569, with §4.1 (p. 40). The augmentation after extension of scalars to
`S_(p)`, `S_(p)[x] → S_(p) ⊗_S R_S`, as in `AffineDiagram.augAt`. -/
@[expose] def ZPres.augAt (P : ZPres) : Pₚ[P.n] →ₐ[Sp p] Sp p ⊗[S] (S ⊗[ℤ] P.R.ring) :=
  MvPolynomial.aeval fun i ↦ (1 : Sp p) ⊗ₜ[S] P.augS (MvPolynomial.X i)

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.3), with §4.1. The ideal `I_P` after extension of
scalars to `S_(p)`, from which `E_{p,m}(P, I_P)` is formed. -/
@[expose] def ZPres.idealAt (P : ZPres) : Ideal Pₚ[P.n] := RingHom.ker (P.augAt p).toRingHom

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.3), and Definition 4.1.7. The primewise entry
`J_{p,m}(P, I_P)` of the arithmetic fiber `F_m(R, P) = F_m(P, I_P)` of (4.2.14) at a presentation:
the Aomoto–Jackson complex of the envelope `E_{p,m}(P, I_P)`. -/
@[expose] def primeEntry (m : ℕ) (P : ZPres) : CochainComplex (ModuleCat.{0} S) ℕ :=
  hPrecComplex p (P.idealAt p) m

section Sec7a2IdealAt

private theorem sec7a2_augS_comp {P P' : ZPres} (f : P ⟶ P') :
    P'.augS.comp (MvPolynomial.rename f.vars) =
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (show P.R.ring ⟶ P'.R.ring from f.base).hom.toIntAlgHom).comp P.augS := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  have hc := congrArg (fun φ ↦ φ (MvPolynomial.X i)) f.comm
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at hc
  simp only [ZPres.augS, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact congrArg ((1 : S) ⊗ₜ[ℤ] ·) hc

end Sec7a2IdealAt

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569 ("functoriality of the embedded rings `E_{p,m}(P, I)` under
injections of variables taking the first ideal into the second"). An arrow of presentations carries
`I_P` into `I_{P'}`. -/
theorem idealAt_le_comap {P P' : ZPres} (f : P ⟶ P') :
    P.idealAt p ≤ (P'.idealAt p).comap (MvPolynomial.rename f.vars) := by
  let g : S ⊗[ℤ] P.R.ring →ₐ[S] S ⊗[ℤ] P'.R.ring :=
    Algebra.TensorProduct.map (AlgHom.id S S)
      (show P.R.ring ⟶ P'.R.ring from f.base).hom.toIntAlgHom
  let ψ₀ : Sp p ⊗[S] (S ⊗[ℤ] P.R.ring) →ₐ[S] Sp p ⊗[S] (S ⊗[ℤ] P'.R.ring) :=
    Algebra.TensorProduct.map (AlgHom.id S (Sp p)) g
  let ψ : Sp p ⊗[S] (S ⊗[ℤ] P.R.ring) →ₐ[Sp p] Sp p ⊗[S] (S ⊗[ℤ] P'.R.ring) :=
    { toRingHom := ψ₀.toRingHom
      commutes' := fun r ↦ by
        change Algebra.TensorProduct.map (AlgHom.id S (Sp p)) g (r ⊗ₜ[S] 1) = r ⊗ₜ[S] 1
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] }
  have hcomp : (P'.augAt p).comp (MvPolynomial.rename f.vars) = ψ.comp (P.augAt p) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    have hs := congrArg (fun φ ↦ φ (MvPolynomial.X i)) (sec7a2_augS_comp f)
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X] at hs
    simp only [ZPres.augAt, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    change (1 : Sp p) ⊗ₜ[S] P'.augS (MvPolynomial.X (f.vars i)) =
      Algebra.TensorProduct.map (AlgHom.id S (Sp p)) g ((1 : Sp p) ⊗ₜ[S] P.augS (MvPolynomial.X i))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg ((1 : Sp p) ⊗ₜ[S] ·) hs
  intro x hx
  rw [ZPres.idealAt, RingHom.mem_ker] at hx
  rw [Ideal.mem_comap, ZPres.idealAt, RingHom.mem_ker]
  have h := congrArg (fun φ ↦ φ x) hcomp
  simp only [AlgHom.comp_apply] at h
  change P'.augAt p (MvPolynomial.rename f.vars x) = 0
  rw [h, show P.augAt p x = 0 from hx, map_zero]

section Sec7a2WedgeDet

private def sec7a2_wedgeDet {r n : ℕ} (I K : Fin r → Fin n) : S :=
  (Matrix.of fun i j : Fin r ↦ if I i = K j then (1 : S) else 0).det

private theorem sec7a2_wedgeDet_perm {r n : ℕ} (I K : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    sec7a2_wedgeDet I (K ∘ σ) = Equiv.Perm.sign σ * sec7a2_wedgeDet I K := by
  rw [sec7a2_wedgeDet, sec7a2_wedgeDet, ← Matrix.det_permute']
  rfl

private theorem sec7a2_wedgeDet_self {r n : ℕ} {K : Fin r → Fin n} (hK : Function.Injective K) :
    sec7a2_wedgeDet K K = 1 := by
  have hM : (Matrix.of fun i j : Fin r ↦ if K i = K j then (1 : S) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hK.eq_iff]
  rw [sec7a2_wedgeDet, hM, Matrix.det_one]

private theorem sec7a2_wedgeDet_eq_zero {r n : ℕ} {I K : Fin r → Fin n} (t : Fin r)
    (ht : ∀ s, I s ≠ K t) : sec7a2_wedgeDet I K = 0 := by
  rw [sec7a2_wedgeDet]
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
  simp only [Matrix.of_apply, ht s, ite_false]

private theorem sec7a2_wedgeDet_orderEmb {r n : ℕ} (K K' : Fin r ↪o Fin n) :
    sec7a2_wedgeDet K K' = if K = K' then 1 else 0 := by
  split_ifs with hKK
  · subst hKK; exact sec7a2_wedgeDet_self K.injective
  by_contra hne
  have hsub : Finset.univ.image K' ⊆ Finset.univ.image K := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    by_contra hnot
    refine hne (sec7a2_wedgeDet_eq_zero t fun s hs ↦ hnot ?_)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩
  have hcard : (Finset.univ.image K).card ≤ (Finset.univ.image K').card := by
    rw [Finset.card_image_of_injective _ K.injective, Finset.card_image_of_injective _ K'.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  apply hKK
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
  have := congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) heq
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  exact this.symm

private theorem sec7a2_exists_sort {r n : ℕ} {v : Fin r → Fin n} (hv : Function.Injective v) :
    ∃ (K : Fin r ↪o Fin n) (σ : Equiv.Perm (Fin r)), v = K ∘ σ := by
  have hcard : (Finset.univ.image v).card = r := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e := (Finset.univ.image v).orderIsoOfFin hcard
  let π : Fin r → Fin r := fun t ↦ e.symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩
  have hπ : Function.Injective π := by
    intro a b hab
    exact hv (congrArg Subtype.val (e.symm.injective hab))
  refine ⟨(Finset.univ.image v).orderEmbOfFin hcard,
    Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ), ?_⟩
  funext t
  simp only [Function.comp_apply, Equiv.ofBijective_apply, π, ← Finset.coe_orderIsoOfFin_apply,
    e, OrderIso.apply_symm_apply]

private theorem sec7a2_sum_wedgeDet {r n : ℕ} (G : (Fin r → Fin n) → S)
    (hG : ∀ K (σ : Equiv.Perm (Fin r)), G (K ∘ σ) = Equiv.Perm.sign σ * G K) {v : Fin r → Fin n}
    (hv : Function.Injective v) :
    ∑ K : Fin r ↪o Fin n, G K * sec7a2_wedgeDet K v = G v := by
  obtain ⟨K₀, σ, rfl⟩ := sec7a2_exists_sort hv
  simp only [sec7a2_wedgeDet_perm, sec7a2_wedgeDet_orderEmb, hG, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ K₀, ite_eq_left (Finset.mem_univ _), mul_comm]

private theorem sec7a2_mem_range_succAbove_iff {r n : ℕ} (J : Fin (r + 1) ↪o Fin n)
    (i : Fin (r + 1)) (x : Fin n) :
    x ∈ Set.range J ↔ x = J i ∨ x ∈ Set.range (i.succAboveOrderEmb.trans J) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · exact Or.inl (congrArg J ha)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      exact Or.inr ⟨b, rfl⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩

private theorem sec7a2_not_mem_range_succAbove {r n : ℕ} (J : Fin (r + 1) ↪o Fin n)
    (i : Fin (r + 1)) : J i ∉ Set.range (i.succAboveOrderEmb.trans J) := by
  rintro ⟨a, ha⟩
  exact Fin.succAbove_ne i a (J.injective ha)

private theorem sec7a2_sum_insert_remove {M : Type*} [AddCommMonoid M] {r n : ℕ} (t : Fin n)
    (G : (Fin r ↪o Fin n) → M) :
    ∑ J : Fin (r + 1) ↪o Fin n, ∑ i, (if J i = t then G (i.succAboveOrderEmb.trans J) else 0) =
      ∑ K : Fin r ↪o Fin n, (if t ∉ Set.range K then G K else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2.succAboveOrderEmb.trans p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨J, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp ⊢
    rw [← hp]
    exact sec7a2_not_mem_range_succAbove J i
  · rintro ⟨J₁, i₁⟩ h₁ ⟨J₂, i₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at h₁ h₂
    simp only at heq
    have hJ : J₁ = J₂ := by
      rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      rw [sec7a2_mem_range_succAbove_iff J₁ i₁, sec7a2_mem_range_succAbove_iff J₂ i₂, h₁, h₂, heq]
    subst hJ
    exact Prod.ext rfl (J₁.injective (h₁.trans h₂.symm))
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have htK : t ∉ Finset.univ.image K := fun h ↦ hK (by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      exact ⟨a, ha⟩)
    let s := Finset.cons t (Finset.univ.image K) htK
    have hs : s.card = r + 1 := by
      rw [Finset.card_cons, Finset.card_image_of_injective _ K.injective, Finset.card_univ,
        Fintype.card_fin]
    let i := (s.orderIsoOfFin hs).symm ⟨t, Finset.mem_cons_self _ _⟩
    have hi : s.orderEmbOfFin hs i = t := by
      simp only [i, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨(s.orderEmbOfFin hs, i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact hi
    · rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
      ext x
      have h1 := sec7a2_mem_range_succAbove_iff (s.orderEmbOfFin hs) i x
      rw [Finset.range_orderEmbOfFin, hi] at h1
      have h2 := sec7a2_not_mem_range_succAbove (s.orderEmbOfFin hs) i
      rw [hi] at h2
      simp only [s, Finset.coe_cons, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff] at h1
      by_cases hx : x = t
      · subst hx
        exact iff_of_false h2 hK
      · simpa only [hx, false_or] using h1.symm

private theorem sec7a2_wedgeDet_succ_column {r n : ℕ} (I : Fin (r + 1) ↪o Fin n)
    (K : Fin (r + 1) → Fin n) (i : Fin (r + 1)) :
    sec7a2_wedgeDet I K = ∑ j : Fin (r + 1), (-1 : S) ^ (j + i : ℕ) *
      (if I j = K i then 1 else 0) *
      sec7a2_wedgeDet (j.succAboveOrderEmb.trans I) (K ∘ i.succAbove) := by
  rw [sec7a2_wedgeDet, Matrix.det_succ_column _ i]
  rfl

private theorem sec7a2_sign_cancel (i j : ℕ) : (-1 : S) ^ (j + i) * (-1) ^ i = (-1) ^ j := by
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem sec7a2_pullback_comm_core {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {nT nU r : ℕ} (v : Fin nT ↪ Fin nU) (E : Fin nU → M →ₗ[S] N)
    (hE : ∀ u, u ∉ Set.range v → E u = 0) (y : (Fin r ↪o Fin nT) → M)
    (I' : Fin (r + 1) ↪o Fin nU) :
    ∑ j : Fin (r + 1), (-1 : S) ^ (j : ℕ) •
        ∑ K : Fin r ↪o Fin nT, sec7a2_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K) =
      ∑ J' : Fin (r + 1) ↪o Fin nT, sec7a2_wedgeDet I' (v ∘ J') •
        ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
  have hR : ∀ J' : Fin (r + 1) ↪o Fin nT, sec7a2_wedgeDet I' (v ∘ J') •
      ∑ i : Fin (r + 1), (-1 : S) ^ (i : ℕ) • E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
      ∑ j : Fin (r + 1), ∑ i : Fin (r + 1), ((-1 : S) ^ (j : ℕ) *
        ((if I' j = v (J' i) then 1 else 0) *
          sec7a2_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')))) •
        E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) := by
    intro J'
    rw [Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sec7a2_wedgeDet_succ_column I' _ i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (v ∘ J') ∘ i.succAbove = v ∘ (i.succAboveOrderEmb.trans J') := rfl
    have hs (a b : S) : (-1) ^ (j + i : ℕ) * a * b * (-1) ^ (i : ℕ) = (-1) ^ (j : ℕ) * (a * b) := by
      rw [← sec7a2_sign_cancel i j]
      ring
    rw [hc, Function.comp_apply, smul_smul, hs]
  rw [Finset.sum_congr rfl fun J' _ ↦ hR J', Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  have hIu : ∀ s, (j.succAboveOrderEmb.trans I') s ≠ I' j := fun s hs ↦
    Fin.succAbove_ne j s (I'.injective hs)
  by_cases hu : I' j ∈ Set.range v
  · obtain ⟨t, ht⟩ := hu
    have hterm : ∀ (J' : Fin (r + 1) ↪o Fin nT) (i : Fin (r + 1)),
        (if I' j = v (J' i) then (1 : S) else 0) •
          sec7a2_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ (i.succAboveOrderEmb.trans J')) •
            E (v (J' i)) (y (i.succAboveOrderEmb.trans J')) =
        if J' i = t then sec7a2_wedgeDet (j.succAboveOrderEmb.trans I')
            (v ∘ (i.succAboveOrderEmb.trans J')) • E (I' j) (y (i.succAboveOrderEmb.trans J')) else 0 := by
      intro J' i
      by_cases hJ : J' i = t
      · rw [ite_eq_left hJ, ← ht, hJ, ite_eq_left rfl, one_smul]
      · rw [ite_eq_right hJ, ← ht, ite_eq_right (fun h ↦ hJ (v.injective h).symm), zero_smul]
    simp only [hterm]
    rw [sec7a2_sum_insert_remove t
      (fun K ↦ sec7a2_wedgeDet (j.succAboveOrderEmb.trans I') (v ∘ K) • E (I' j) (y K))]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : t ∈ Set.range K
    · obtain ⟨a, ha⟩ := hK
      rw [ite_eq_right (fun h ↦ h ⟨a, ha⟩), sec7a2_wedgeDet_eq_zero a (fun s hs ↦ hIu s (by
        rw [hs, Function.comp_apply, ha, ht])), zero_smul]
    · rw [ite_eq_left hK]
  · have hE0 := hE _ hu
    rw [hE0]
    simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun J' _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [ite_eq_right (fun h ↦ hu ⟨_, h.symm⟩), zero_smul]

private theorem sec7a2_jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (b : ℕ) (y : (Fin b ↪o Fin k) → A) (I : Fin (b + 1) ↪o Fin k) :
    ADII.jacksonDifferential D b y I =
      ∑ j : Fin (b + 1), (-1 : S) ^ (j : ℕ) • D (I j) (y (j.succAboveOrderEmb.trans I)) := by
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul S]
  push_cast
  rfl

private theorem sec7a2_pi_linear_apply {ι κ A B : Type*} [Fintype ι] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (φ : (ι → A) →ₗ[S] (κ → B)) (y : ι → A) (t : κ) :
    φ y t = ∑ J, φ (fun K ↦ if K = J then y J else 0) t := by
  have hy : y = ∑ J, (fun K ↦ if K = J then y J else 0) := by
    funext K
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
  conv_lhs => rw [hy]
  rw [map_sum, Finset.sum_apply]

end Sec7a2WedgeDet

section Sec7a2EnvelopeMap

private theorem sec7a2_algebraMap_of_h {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) (s : S) :
    f (algebraMap S A s) = algebraMap S B s := by
  have key : f.comp (algebraMap S A) = algebraMap S B := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((f.comp (algebraMap S A)).comp Polynomial.C)
        ((algebraMap S B).comp Polynomial.C)) a
    · have hX : (Polynomial.X : S) = h + 1 := by rw [h, sub_add_cancel]
      rw [RingHom.comp_apply, hX, map_add, map_one, map_add, map_one, hf, map_add, map_one]
  exact RingHom.congr_fun key s

private def sec7a2_lin {A B : Type*} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) : A →ₗ[S] B where
  toFun := f
  map_add' := map_add f
  map_smul' s x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, sec7a2_algebraMap_of_h f hf, RingHom.id_apply]

private theorem sec7a2_envelopeHPrecMap_val (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ)
    (y : envelopeAlg p I) (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

private theorem sec7a2_envelopeHPrecMap_h (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) :
    envelopeHPrecMap p I ι I' hI m (algebraMap S (envelopeHPrec p I m) h) =
      algebraMap S (envelopeHPrec p I' m) h := by
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [sec7a2_envelopeHPrecMap_val p I ι I' hI m _ a (algebraMap S _ h) rfl, envelopeAlgMap_h]
  rfl

private theorem sec7a2_envelopeHPrecMap_jackson (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) (i : Fin e) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (jacksonHPrec p I m i x) =
      jacksonHPrec p I' m (ι i) (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec7a2_envelopeHPrecMap_val p I ι I' hI m _ a _ (jacksonHPrec_spec p I m i x a y hy.symm),
    jacksonHPrec_spec p I' m (ι i) _ a _ (sec7a2_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson]

private theorem sec7a2_envelopeHPrecMap_jackson_new (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeHPrec p I m) :
    jacksonHPrec p I' m j (envelopeHPrecMap p I ι I' hI m x) = 0 := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [jacksonHPrec_spec p I' m j _ a _ (sec7a2_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson_new p I ι I' hI j hj, map_zero]
  rfl

private theorem sec7a2_hPrecComplex_d (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (m r : ℕ) :
    (hPrecComplex p I m).d r (r + 1) =
      ModuleCat.ofHom (ADII.jacksonDifferential (jacksonHPrec p I m) r) :=
  CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin e) → envelopeHPrec p I m))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential (jacksonHPrec p I m) b)) r

end Sec7a2EnvelopeMap

/-- Paper: Complete Lemma A.7.1.3, p. 569, with its proof ("functoriality of the embedded rings ... A permutation
of the variables acts on exterior symbols with the usual sign"). An arrow of presentations induces
a cochain map `J_{p,m}(P, I_P) → J_{p,m}(P', I_{P'})` which renames coefficients along the
injection of variables (`envelopeHPrecMap`) and sends the ordered symbol `dx_J` to
`∑_K det(δ_{K i, f(J j)}) dx_K`: on a single symbol `b dx_J` its `K`-coefficient is the signed minor
of the injection times the renamed coefficient (as in `ParameterLift.map_apply`, ADII). For a
transposition of two variables over the identity this sends `dx ∧ dy` to `−dx ∧ dy`. -/
theorem signedPrimeMap (m : ℕ) {P P' : ZPres} (f : P ⟶ P') :
    ∃ G : primeEntry p m P ⟶ primeEntry p m P',
      ∀ r (J : Fin r ↪o Fin P.n) (K : Fin r ↪o Fin P'.n) (b : envelopeHPrec p (P.idealAt p) m),
        ((G.f r).hom (fun I ↦ if I = J then b else 0) : (Fin r ↪o Fin P'.n) → _) K =
          (Matrix.of fun i j : Fin r ↦ if K i = f.vars (J j) then (1 : S) else 0).det •
            envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m b := by
  let φ : envelopeHPrec p (P.idealAt p) m →ₗ[S] envelopeHPrec p (P'.idealAt p) m :=
    sec7a2_lin (envelopeHPrecMap p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f) m)
      (sec7a2_envelopeHPrecMap_h p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f) m)
  let formMap (r : ℕ) :
      ((Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) →ₗ[S]
        ((Fin r ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) :=
    LinearMap.pi fun K ↦ ∑ J : Fin r ↪o Fin P.n,
      sec7a2_wedgeDet K (f.vars ∘ J) • (φ ∘ₗ LinearMap.proj J)
  have happly (r : ℕ) (y : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
      (K : Fin r ↪o Fin P'.n) :
      formMap r y K = ∑ J : Fin r ↪o Fin P.n, sec7a2_wedgeDet K (f.vars ∘ J) • φ (y J) := by
    simp only [formMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
  have hcomm (r : ℕ) (y : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) :
      ADII.jacksonDifferential (jacksonHPrec p (P'.idealAt p) m) r (formMap r y) =
        formMap (r + 1) (ADII.jacksonDifferential (jacksonHPrec p (P.idealAt p) m) r y) := by
    funext K'
    rw [sec7a2_jd_apply, happly]
    simp only [happly, sec7a2_jd_apply, map_sum, map_smul]
    have hΦ (i : Fin P.n) (x : envelopeHPrec p (P.idealAt p) m) :
        φ (jacksonHPrec p (P.idealAt p) m i x) =
          (jacksonHPrec p (P'.idealAt p) m (f.vars i) ∘ₗ φ) x :=
      sec7a2_envelopeHPrecMap_jackson p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f) m i x
    have hzero (j : Fin P'.n) (hj : j ∉ Set.range f.vars) :
        jacksonHPrec p (P'.idealAt p) m j ∘ₗ φ = 0 :=
      LinearMap.ext fun x ↦
        sec7a2_envelopeHPrecMap_jackson_new p (P.idealAt p) f.vars (P'.idealAt p)
          (idealAt_le_comap p f) m j hj x
    simp only [hΦ]
    exact sec7a2_pullback_comm_core f.vars
      (fun u ↦ jacksonHPrec p (P'.idealAt p) m u ∘ₗ φ) hzero y K'
  refine ⟨CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (formMap r)) (fun r ↦ ?_),
    fun r J K b ↦ ?_⟩
  · change (hPrecComplex p (P.idealAt p) m).d r (r + 1) ≫ ModuleCat.ofHom (formMap (r + 1)) =
      ModuleCat.ofHom (formMap r) ≫ (hPrecComplex p (P'.idealAt p) m).d r (r + 1)
    rw [sec7a2_hPrecComplex_d, sec7a2_hPrecComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (hcomm r y).symm)
  · refine (happly r _ K).trans ?_
    refine (Finset.sum_eq_single_of_mem J (Finset.mem_univ _) fun I _ hI ↦ ?_).trans ?_
    · rw [ite_eq_right hI, map_zero, smul_zero]
    · rw [ite_eq_left rfl]
      rfl

/-- Paper: Complete Lemma A.7.1.3, p. 569. The map `J_{p,m}(P, I_P) → J_{p,m}(P', I_{P'})` induced by an arrow
of presentations (renaming on coefficients, signed minors on exterior symbols). -/
def primeMap (m : ℕ) {P P' : ZPres} (f : P ⟶ P') : primeEntry p m P ⟶ primeEntry p m P' :=
  (signedPrimeMap p m f).choose

/-- Paper: Complete Lemma A.7.1.3, p. 569. Characterizing lemma of `primeMap` on single symbols. -/
theorem primeMap_spec (m : ℕ) {P P' : ZPres} (f : P ⟶ P') (r : ℕ) (J : Fin r ↪o Fin P.n)
    (K : Fin r ↪o Fin P'.n) (b : envelopeHPrec p (P.idealAt p) m) :
    (((primeMap p m f).f r).hom (fun I ↦ if I = J then b else 0) : (Fin r ↪o Fin P'.n) → _) K =
      (Matrix.of fun i j : Fin r ↦ if K i = f.vars (J j) then (1 : S) else 0).det •
        envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m b :=
  (signedPrimeMap p m f).choose_spec r J K b

section Sec7a2PrimeMapFunctorial

private theorem sec7a2_primeMap_apply (p : Nat.Primes) (m : ℕ) {P P' : ZPres} (f : P ⟶ P')
    (r : ℕ) (y : (primeEntry p m P).X r) (K : Fin r ↪o Fin P'.n) :
    (((primeMap p m f).f r).hom y : (Fin r ↪o Fin P'.n) → _) K =
      ∑ J : Fin r ↪o Fin P.n, sec7a2_wedgeDet K (f.vars ∘ J) •
        envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m (y J) := by
  refine (sec7a2_pi_linear_apply ((primeMap p m f).f r).hom y K).trans ?_
  exact Finset.sum_congr rfl fun J _ ↦ primeMap_spec p m f r J K (y J)

private theorem sec7a2_envelopeHPrecMap_smul (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p))) (m : ℕ) (s : S) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (s • x) = s • envelopeHPrecMap p I ι I' hI m x :=
  (sec7a2_lin (envelopeHPrecMap p I ι I' hI m) (sec7a2_envelopeHPrecMap_h p I ι I' hI m)).map_smul s x

private theorem sec7a2_envelopeHPrecMap_comp (p : Nat.Primes) {e e' e'' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e') (Sp p)))
    (κ : Fin e' ↪ Fin e'') (I'' : Ideal (MvPolynomial (Fin e'') (Sp p)))
    (hI' : I' ≤ I''.comap (MvPolynomial.rename κ : MvPolynomial (Fin e') (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e'') (Sp p)))
    (hII : I ≤ I''.comap (MvPolynomial.rename (ι.trans κ) : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e'') (Sp p))) (m : ℕ) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I (ι.trans κ) I'' hII m x =
      envelopeHPrecMap p I' κ I'' hI' m (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec7a2_envelopeHPrecMap_val p I _ I'' hII m x a y hy.symm,
    sec7a2_envelopeHPrecMap_val p I' κ I'' hI' m _ a _
      (sec7a2_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_comp p I ι I' hI κ I'' hI' hII]
  rfl

private theorem sec7a2_envelopeHPrecMap_refl (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e) (hι : ∀ i, ι i = i)
    (hI : I ≤ I.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p]
      MvPolynomial (Fin e) (Sp p))) (m : ℕ) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I hI m x = x := by
  have hloc : locRename p ι = RingHom.id _ := by
    apply IsLocalization.ringHom_ext ((toricAmbient p e).denoms p)
    refine RingHom.ext fun z ↦ ?_
    have hren : MvPolynomial.rename ι z = z := by
      have hfun : (ι : Fin e → Fin e) = id := funext hι
      rw [hfun, MvPolynomial.rename_id_apply]
    have hmap : locRename p ι (algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p)) z) =
        algebraMap (MvPolynomial (Fin e) (Sp p)) (Localization ((toricAmbient p e).denoms p))
          (MvPolynomial.rename ι z) :=
      IsLocalization.map_eq (denoms_le_comap_rename p ι) z
    exact hmap.trans (congrArg _ hren)
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec7a2_envelopeHPrecMap_val p I ι I hI m x a y hy.symm,
    show envelopeAlgMap p I ι I hI y = y from Subtype.ext (RingHom.congr_fun hloc y.val), hy]

private theorem sec7a2_primeEntry_hom_ext (p : Nat.Primes) (m : ℕ) {P P' : ZPres}
    (F G : primeEntry p m P ⟶ primeEntry p m P')
    (h : ∀ (r : ℕ) (y : (primeEntry p m P).X r) (K : Fin r ↪o Fin P'.n),
      ((F.f r).hom y : (Fin r ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) K =
        ((G.f r).hom y : (Fin r ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) K) : F = G :=
  HomologicalComplex.hom_ext F G fun r ↦
    ModuleCat.hom_ext (LinearMap.ext fun y ↦ funext fun K ↦ h r y K)

end Sec7a2PrimeMapFunctorial

/-- Paper: Complete Lemma A.7.1.3, p. 569 ("The arithmetic fiber `F_m` ... is functorial on `𝒫`"), primewise
entries. Identities induce identities and the induced maps compose (the signed minors multiply by
the Cauchy–Binet formula). -/
theorem primeMap_functorial (m : ℕ) :
    (∀ P : ZPres, primeMap p m (𝟙 P) = 𝟙 _) ∧
    ∀ {P P' P'' : ZPres} (f : P ⟶ P') (g : P' ⟶ P''),
      primeMap p m (f ≫ g) = primeMap p m f ≫ primeMap p m g := by
  constructor
  · intro P
    refine sec7a2_primeEntry_hom_ext p m _ _ fun r y K ↦ ?_
    rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, sec7a2_primeMap_apply]
    have hΦ (b : envelopeHPrec p (P.idealAt p) m) :
        envelopeHPrecMap p _ (𝟙 P : P ⟶ P).vars _ (idealAt_le_comap p (𝟙 P)) m b = b :=
      sec7a2_envelopeHPrecMap_refl p (P.idealAt p) _ (fun _ ↦ rfl) _ m b
    have hw (J : Fin r ↪o Fin P.n) :
        sec7a2_wedgeDet K ((𝟙 P : P ⟶ P).vars ∘ J) = if K = J then 1 else 0 :=
      sec7a2_wedgeDet_orderEmb K J
    simp only [hΦ, hw, ite_smul, one_smul, zero_smul]
    exact (Finset.sum_eq_single_of_mem K (Finset.mem_univ _) fun J _ hJ ↦
      ite_eq_right (Ne.symm hJ)).trans (ite_eq_left rfl)
  · intro P P' P'' f g
    refine sec7a2_primeEntry_hom_ext p m _ _ fun r y K ↦ ?_
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      sec7a2_primeMap_apply, sec7a2_primeMap_apply]
    let φg := sec7a2_lin (envelopeHPrecMap p (P'.idealAt p) g.vars (P''.idealAt p)
        (idealAt_le_comap p g) m)
      (sec7a2_envelopeHPrecMap_h p (P'.idealAt p) g.vars (P''.idealAt p) (idealAt_le_comap p g) m)
    have hL (L : Fin r ↪o Fin P'.n) :
        (((primeMap p m f).f r).hom y : (Fin r ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) L =
          ∑ J : Fin r ↪o Fin P.n, sec7a2_wedgeDet L (f.vars ∘ J) •
            envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m ((y : (Fin r ↪o Fin P.n) → _) J) :=
      sec7a2_primeMap_apply p m f r y L
    have hstep (L : Fin r ↪o Fin P'.n) :
        envelopeHPrecMap p _ g.vars _ (idealAt_le_comap p g) m
            ((((primeMap p m f).f r).hom y : (Fin r ↪o Fin P'.n) → _) L) =
          ∑ J : Fin r ↪o Fin P.n, sec7a2_wedgeDet L (f.vars ∘ J) •
            φg (envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m ((y : (Fin r ↪o Fin P.n) → _) J)) := by
      rw [hL L]
      change φg (∑ J : Fin r ↪o Fin P.n, sec7a2_wedgeDet L (f.vars ∘ J) •
        envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m ((y : (Fin r ↪o Fin P.n) → _) J)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun J _ ↦ map_smul φg _ _
    simp only [hstep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.sum_smul,
      sec7a2_sum_wedgeDet (fun v ↦ sec7a2_wedgeDet K (g.vars ∘ v))
        (fun v σ ↦ sec7a2_wedgeDet_perm K (g.vars ∘ v) σ) (f.vars.injective.comp J.injective)]
    exact congrArg (sec7a2_wedgeDet K ((f ≫ g).vars ∘ J) • ·)
      (sec7a2_envelopeHPrecMap_comp p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f)
        g.vars (P''.idealAt p) (idealAt_le_comap p g) (idealAt_le_comap p (f ≫ g)) m
        ((y : (Fin r ↪o Fin P.n) → _) J))

/-- Paper: Complete Lemma A.7.1.3, p. 569 ("Each arrow over the identity of `R` induces an equivalence"), with its
proof ("Modulo `(p, h)` both primewise graph complexes evaluate by quasi-isomorphisms to the same
ordinary de Rham complex ... The completeness argument of §4.1 gives the primewise equivalence at
precision `hᵐ`"). For objects of `𝒫` and an arrow lying over the identity of `R`, the primewise map is
a quasi-isomorphism. -/
theorem quasiIso_primeMap (m : ℕ) {P P' : 𝒫} (f : P ⟶ P')
    (hR : P.obj.R = P'.obj.R) (_hf : f.hom.base = eqToHom hR) :
    QuasiIso (primeMap p m f.hom) := by
  sorry

section Sec7a2ZeroHelpers

private theorem sec7a2_subsingleton_constTensor (R : ZAff) (hR : Subsingleton R.ring) :
    Subsingleton (S ⊗[ℤ] R.ring) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul s r => rw [@Subsingleton.elim _ hR r 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]

end Sec7a2ZeroHelpers

/-- Paper: Complete Lemma A.4.2.4, p. 513 (zero quotient), applied to Definition 7.1.2. For a presentation of
the zero ring `I_P` is the unit ideal, `[p]_q` becomes a unit of `E_{p,m}(P, I_P)` with `p^a = 0`
modulo `(pᵃ, hᵐ)`, so the primewise entry vanishes. -/
theorem primeEntry_zero (m : ℕ) (P : ZPres) (_h : Subsingleton P.R.ring) :
    IsZero (primeEntry p m P) := by
  have hsub := sec7a2_subsingleton_constTensor P.R _h
  have hq : Subsingleton ((S ⊗[ℤ] P.R.ring) ⧸ hIdeal (S ⊗[ℤ] P.R.ring)) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact congrArg _ (@Subsingleton.elim _ hsub x y)⟩
  have hsurj : Function.Surjective P.augS := fun _ ↦ ⟨0, @Subsingleton.elim _ hsub _ _⟩
  exact isZero_hPrecComplex_of_special_eq_zero p hq P.augS hsurj m

end Primewise

/-! ### Proof of Lemma 7.1.3: ordinary evaluation and the arithmetic fiber on `𝒫` -/

section Evaluation

variable (p : Nat.Primes) (m : ℕ)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569, with Lemma 4.2.8. The polynomial form `b · dx_J` of
`J_{p,m}(P, I_P)` for `b ∈ P` over `S` and an increasing list `J` (as `polyForm` on strings). -/
@[expose] def presPolyForm (P : ZPres) {r : ℕ} (b : P[P.n]) (J : Fin r ↪o Fin P.n) :
    (primeEntry p m P).X r :=
  (fun K ↦ if K = J then
    (rectSystem p (envelopeAlg p (P.idealAt p)) m).of
      (algebraMap Pₚ[P.n] (envelopeAlg p (P.idealAt p)) (toSp p _ b)) else 0 :
    (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569 ("For ordinary evaluation it follows by (A.4.2.19) and the
commuting square of augmentations"), with Lemma 4.2.8. Ordinary evaluation of a coefficient on the
wedge `dx_J` under the augmentation `P → R_S` at precision `hᵐ` (as `evalForm` on strings). -/
@[expose] def presEvalForm (P : ZPres) {r : ℕ} (J : Fin r ↪o Fin P.n) :
    Rm P[P.n] m →ₗ[ℤ] ((dFunctor m).obj (constFamily.obj P.R)).X r :=
  AddMonoidHom.toIntLinearMap
    (((LinearMap.toSpanSingleton (Rm (constFamily.obj P.R).ring m)
        (⋀[Rm (constFamily.obj P.R).ring m]^r (Ω[Rm (constFamily.obj P.R).ring m⁄Sm m]))
        (exteriorPower.ιMulti (Rm (constFamily.obj P.R).ring m) r fun k ↦
          KaehlerDifferential.D (Sm m) (Rm (constFamily.obj P.R).ring m)
            (rmMap (P.augS : P[P.n] →ₐ[S] (constFamily.obj P.R).ring) m
              (rmMk _ m (MvPolynomial.X (J k)))))).toAddMonoidHom.comp
      (rmMap (P.augS : P[P.n] →ₐ[S] (constFamily.obj P.R).ring) m).toRingHom.toAddMonoidHom :
      Rm P[P.n] m →+ ((dFunctor m).obj (constFamily.obj P.R)).X r))

/-- Paper: Complete proof of Lemma A.7.1.3, with Lemma A.4.2.9, pp. 514, 569. Continuity of the integral part of the
evaluation for the `p`-adic topology of the target (as `IsContinuousEval` on strings). -/
@[expose] def IsContinuousPresEval (P : ZPres)
    (e : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj (constFamily.obj P.R))) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∀ (r : ℕ) (x : (primeEntry p m P).X r),
    (∀ J, hPrecToRect p (P.idealAt p) m a (x J) = 0) →
      (e.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
        (⋀[Rm (constFamily.obj P.R).ring m]^r (Ω[Rm (constFamily.obj P.R).ring m⁄Sm m]))).val n = 0

section Sec7a2PresEvalUniqueness

private theorem sec7a2_rm_pushout (A : Type) [CommRing A] [Algebra S A] (m : ℕ)
    [Algebra A (Rm A m)] [IsScalarTower S A (Rm A m)] [IsScalarTower S (Sm m) (Rm A m)]
    (hA : algebraMap A (Rm A m) = (rmMk A m).toRingHom) :
    Algebra.IsPushout S (Sm m) A (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  let J : Ideal A := hIdeal A ^ m
  have hJ : (I • (⊤ : Submodule S A)) = J.restrictScalars S := by
    rw [Ideal.smul_top_eq_map]
    congr 1
    simp only [I, J, hIdeal, Ideal.map_span, Set.image_singleton, map_pow,
      Ideal.span_singleton_pow]
  let e : Sm m ⊗[S] A ≃ₗ[S] Rm A m :=
    (TensorProduct.quotTensorEquivQuotSMul A I).trans
      ((Submodule.quotEquivOfEq _ _ hJ).trans (Submodule.Quotient.restrictScalarsEquiv S J))
  refine ⟨IsBaseChange.of_equiv
    (e.extendScalarsOfSurjective («S» := Sm m) (algebraMap_Sm_surjective m)) (fun x ↦ ?_)⟩
  change e (1 ⊗ₜ x) = algebraMap A (Rm A m) x
  rw [hA]
  change (Submodule.Quotient.restrictScalarsEquiv S J)
    (Submodule.quotEquivOfEq _ _ hJ
      (TensorProduct.quotTensorEquivQuotSMul A I ((1 : S ⧸ I) ⊗ₜ x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

private theorem sec7a2_forms_torsionFree (A : AffObj) (m r : ℕ) :
    Module.IsTorsionFree ℤ (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m])) := by
  obtain ⟨d, ⟨g⟩⟩ := A.admits
  let P := MvPolynomial (Fin d) S
  let B := Rm A.ring m
  let : Algebra P A.ring := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P A.ring := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P A.ring := g.etale.toAlgebra
  let : Algebra A.ring B := (rmMk A.ring m).toRingHom.toAlgebra
  let : IsScalarTower S A.ring B := IsScalarTower.of_algHom (rmMk A.ring m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) A.ring B := sec7a2_rm_pushout A.ring m rfl
  let : Algebra.Smooth S A.ring := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) A.ring B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange A.ring).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P A.ring)
  let b' := (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) A.ring B)
  have : Module.Free B (⋀[B]^r (Ω[B⁄Sm m])) := Module.Free.of_basis (b'.exteriorPower r)
  have : Module.Flat ℤ (⋀[B]^r (Ω[B⁄Sm m])) := Module.Flat.trans ℤ B _
  infer_instance

private theorem sec7a2_completion_prime_eq_zero {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) (q : ℕ) (hq : q.Prime)
    (x : AdicCompletion (Ideal.span {(p.val : R)}) M) (hx : q • x = 0) : x = 0 := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hmem (n : ℕ) (x : M) : x ∈ (I ^ n • ⊤ : Submodule R M) ↔
      ∃ y : M, p.val ^ n • y = x := by
    simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  apply AdicCompletion.ext
  intro n
  have he (k : ℕ) : q • AdicCompletion.eval I M k x = 0 := by rw [← map_nsmul, hx, map_zero]
  by_cases hqp : q = p.val
  · subst q
    obtain ⟨y, hy⟩ := (I ^ (n + 1) • (⊤ : Submodule R M)).mkQ_surjective
      (AdicCompletion.eval I M (n + 1) x)
    have hy' : p.val • y ∈ (I ^ (n + 1) • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, hy]
      exact he _
    obtain ⟨z, hz⟩ := (hmem (n + 1) _).1 hy'
    have hz' : p.val ^ n • z = y := by
      have : HasUniqueDiv M := HasUniqueDiv.of_isTorsionFree ℤ M
      apply nsmul_right_injective p.prop.ne_zero
      simpa only [pow_succ', mul_smul] using hz
    have hy0 : (I ^ n • (⊤ : Submodule R M)).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨z, hz'⟩)
    have htransition := congrArg (AdicCompletion.transitionMap I M (Nat.le_succ n)) hy
    simp only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] at htransition
    exact htransition.symm.trans hy0
  · have hc : q.Coprime (p.val ^ n) :=
      p.prop.coprime_pow_of_not_dvd (fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq p.prop hq).1 hd).symm)
    obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective (AdicCompletion.eval I M n x)
    have hp0 : p.val ^ n • AdicCompletion.eval I M n x = 0 := by
      rw [← hy, ← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨y, rfl⟩)
    have hb := Nat.gcd_eq_gcd_ab q (p.val ^ n)
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    have hv := congrArg (fun a : ℤ ↦ a • AdicCompletion.eval I M n x) hb
    rw [one_smul, add_smul, mul_comm (q : ℤ), mul_smul, mul_comm ((p.val ^ n : ℕ) : ℤ),
      mul_smul, natCast_zsmul, natCast_zsmul, he, hp0, smul_zero, smul_zero, add_zero] at hv
    exact hv

private theorem sec7a2_completion_torsionFree {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(p.val : R)}) M) := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hnat (q : ℕ) : q ≠ 0 → Function.Injective (q • · : AdicCompletion I M → AdicCompletion I M) := by
    induction q using Nat.recOnMul with
    | zero => exact fun hn ↦ (hn rfl).elim
    | one => intro _ x y hxy; simpa only [one_nsmul] using hxy
    | prime q hq =>
      exact fun _ ↦ IsSMulRegular.of_right_eq_zero_of_smul (sec7a2_completion_prime_eq_zero p q hq)
    | mul a b ha hb =>
      intro hab x y hxy
      apply hb (right_ne_zero_of_mul hab)
      apply ha (left_ne_zero_of_mul hab)
      simpa only [mul_smul] using hxy
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (hnat a.natAbs (Int.natAbs_ne_zero.mpr ha) ?_)
  have hx' : a.natAbs • x = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
    · rwa [← h]
    · rwa [h, neg_smul, neg_eq_zero] at hx
  exact hx'.trans (nsmul_zero _).symm

private theorem sec7a2_rat_unit_injective (m : ℕ) (M : ModuleCat.{0} (Sm m))
    [Module.IsTorsionFree ℤ M] (x : M) (hx : (ratUnit m).app M x = 0) : x = 0 := by
  change x ⊗ₜ[ℤ] (1 : ℚ) = (0 : M ⊗[ℤ] ℚ) at hx
  have h := congrArg (TensorProduct.comm ℤ M ℚ) hx
  rw [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).1 h
  exact (smul_right_injective M (nonZeroDivisors.coe_ne_zero s)) (hs.trans (smul_zero _).symm)

private theorem sec7a2_tensor_zsmul_injective (M : Type) [AddCommGroup M] {N : ℕ} (hN : 0 < N) :
    Function.Injective ((AddCommGroup.toIntModule (M := M ⊗[ℤ] ℚ)).smul (N : ℤ)) := by
  intro y z hyz
  let c := TensorProduct.comm ℤ M ℚ
  let s : nonZeroDivisors ℤ := ⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hN.ne')⟩
  apply c.injective
  apply IsLocalizedModule.smul_injective (TensorProduct.mk ℤ ℚ M 1) s
  change (N : ℤ) • c y = (N : ℤ) • c z
  rw [← map_smul c, ← map_smul c]
  exact congrArg c ((int_smul_eq_zsmul _ _ _).trans (hyz.trans (int_smul_eq_zsmul _ _ _).symm))

private def sec7a2_ofHPrec (p : Nat.Primes) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
    (m : ℕ) (y : envelopeAlg p I) : envelopeHPrec p I m :=
  (rectSystem p (envelopeAlg p I) m).of y

private theorem sec7a2_adams_iterate {P : Type*} [CommRing P] [Algebra S P] (L : ADII.Ambient P)
    (p : Nat.Primes) (j : ℕ) (t : S) :
    (L.lambda.adams p.val)^[j] (algebraMap S P t) =
      algebraMap S P (t.comp (Polynomial.X ^ (p.val ^ j))) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← L.special.coe_adamsRingHom p.property.ne_zero]
    have hc : ((L.special.adamsRingHom p.property.ne_zero).comp (algebraMap S P)) =
        (algebraMap S P).comp (Polynomial.compRingHom (Polynomial.X ^ p.val)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp [L.special.coe_adamsRingHom, L.adams_q p.val p.property.ne_zero]
    have h2 := RingHom.congr_fun hc (t.comp (Polynomial.X ^ (p.val ^ j)))
    simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply] at h2
    rw [h2, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul, pow_succ, mul_comm]

private theorem sec7a2_denoms_le {P : Type*} [CommRing P] [Algebra S P] (L : ADII.Ambient P)
    (p : Nat.Primes) (s : P) (hs : s ∈ L.denoms p) :
    ∃ t : S, algebraMap S P t = s ∧ Polynomial.eval 1 t ≠ 0 := by
  let T : Submonoid P :=
    { carrier := {s | ∃ t : S, algebraMap S P t = s ∧ Polynomial.eval 1 t ≠ 0}
      one_mem' := ⟨1, map_one _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, map_mul _ _ _, by rw [Polynomial.eval_mul]; exact mul_ne_zero ha hb⟩ }
  have : L.denoms p ≤ T := by
    refine sup_le ?_ ?_
    · rintro _ ⟨n, hn, rfl⟩
      exact ⟨(n : S), by simp, by simp [nonZeroDivisors.ne_zero hn]⟩
    · rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨_, (sec7a2_adams_iterate L p j _).symm, ?_⟩
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow, ADII.qInt_eq_sum]
      change Polynomial.evalRingHom (1 : ℤ) (∑ i ∈ Finset.range p.val, Polynomial.X ^ i) ≠ 0
      rw [map_sum]
      simp [p.property.ne_zero]
  exact this hs

private theorem sec7a2_mvPoly_Sp_clear (p : Nat.Primes) {e : ℕ}
    (w : MvPolynomial (Fin e) (Sp p)) :
    ∃ (t : S) (b : P[e]), Polynomial.eval 1 t ≠ 0 ∧
      algebraMap S (MvPolynomial (Fin e) (Sp p)) t * w = toSp p e b := by
  induction w using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj (primeToDenoms p) c
    obtain ⟨n, hn, hnt⟩ := (mem_primeToDenoms p t.val).1 t.property
    have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ dvd_zero _)
    refine ⟨t.val, MvPolynomial.monomial d s, ?_, ?_⟩
    · rw [← hnt, Polynomial.eval_intCast]
      exact hn0
    · rw [MvPolynomial.algebraMap_apply, MvPolynomial.C_mul_monomial, mul_comm, hst]
      simp only [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_monomial]
      rfl
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨t₁, b₁, ht₁, hw₁⟩ := ih₁
    obtain ⟨t₂, b₂, ht₂, hw₂⟩ := ih₂
    refine ⟨t₁ * t₂, MvPolynomial.C t₂ * b₁ + MvPolynomial.C t₁ * b₂,
      by rw [Polynomial.eval_mul]; exact mul_ne_zero ht₁ ht₂, ?_⟩
    have hC (u : S) : toSp p e (MvPolynomial.C u) =
        algebraMap S (MvPolynomial (Fin e) (Sp p)) u := by
      simp only [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, MvPolynomial.algebraMap_apply]
      rfl
    rw [map_mul, map_add, map_mul, map_mul, hC, hC, ← hw₁, ← hw₂]
    ring

private theorem sec7a2_envelopeAlg_clear (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (y : envelopeAlg p I) :
    ∃ (t : S) (b : P[e]), Polynomial.eval 1 t ≠ 0 ∧
      algebraMap S (envelopeAlg p I) t * y =
        algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (toSp p e b) := by
  obtain ⟨⟨w, s⟩, hws⟩ := IsLocalization.surj ((toricAmbient p e).denoms p) y.val
  obtain ⟨t₁, ht₁, hev₁⟩ := sec7a2_denoms_le (toricAmbient p e) p s.val s.property
  obtain ⟨t₂, b, hev₂, hw⟩ := sec7a2_mvPoly_Sp_clear p w
  refine ⟨t₂ * t₁, b, by rw [Polynomial.eval_mul]; exact mul_ne_zero hev₂ hev₁, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul,
    IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p))
      (Localization ((toricAmbient p e).denoms p))]
  rw [ht₁, mul_assoc, mul_comm (algebraMap _ _ s.val), hws, ← map_mul, hw]

private theorem sec7a2_eval_one_smul_eq_zero (m : ℕ) {M : Type} [AddCommGroup M]
    [Module (Sm m) M] [Module.IsTorsionFree ℤ M]
    (t : S) (ht : Polynomial.eval 1 t ≠ 0) (v : M)
    (hv : algebraMap S (Sm m) t • v = 0) : v = 0 := by
  have hdvd : h ∣ t - Polynomial.C (Polynomial.eval 1 t) :=
    Polynomial.dvd_iff_isRoot.2 (by simp [Polynomial.IsRoot])
  obtain ⟨z, hz⟩ := hdvd
  have ht_eq : t = Polynomial.C (Polynomial.eval 1 t) + h * z := by linear_combination hz
  have hC : Polynomial.C (Polynomial.eval 1 t) = ((Polynomial.eval 1 t : ℤ) : S) := by simp
  have hpow : ∀ k ≤ m, algebraMap S (Sm m) (h ^ (m - k)) • v = 0 := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      have hh : algebraMap S (Sm m) (h ^ m) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hh, zero_smul]
    | succ k ih =>
      have hk1 : m - k = (m - (k + 1)) + 1 := by omega
      have h0 : algebraMap S (Sm m) (h ^ (m - (k + 1))) • (algebraMap S (Sm m) t • v) = 0 := by
        rw [hv, smul_zero]
      rw [ht_eq, hC, map_add, map_intCast, map_mul, add_smul, smul_add] at h0
      have hz0 : algebraMap S (Sm m) (h ^ (m - (k + 1))) •
          ((algebraMap S (Sm m) h * algebraMap S (Sm m) z) • v) = 0 := by
        rw [smul_smul, ← map_mul, ← map_mul,
          show h ^ (m - (k + 1)) * (h * z) = z * h ^ (m - k) by rw [hk1, pow_succ]; ring,
          map_mul, mul_smul, ih (Nat.le_of_succ_le hk), smul_zero]
      rw [hz0, add_zero, smul_comm, Int.cast_smul_eq_zsmul] at h0
      exact (smul_eq_zero.mp h0).resolve_left ht
  simpa only [Nat.sub_self, pow_zero, map_one, one_smul] using hpow m le_rfl

private theorem sec7a2_presEval_unique (p : Nat.Primes) (m : ℕ) (P : ZPres) (A : AffObj)
    (e₁ e₂ : primeEntry p m P ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj A)))
    (hpoly : ∀ (r : ℕ) (b : P[P.n]) (J : Fin r ↪o Fin P.n),
      e₁.f r (presPolyForm p m P b J) = e₂.f r (presPolyForm p m P b J))
    (h1 : ∃ k₁ : ℕ, ∃ e₁' : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj A),
      (((p.val ^ k₁ : ℕ) : ℤ) • e₁ = e₁' ≫ (resC m).map (ratUnitC m _)) ∧
      ∀ n : ℕ, ∃ a : ℕ, ∀ (r : ℕ) (x : (primeEntry p m P).X r),
        (∀ J, hPrecToRect p (P.idealAt p) m a (x J) = 0) →
          (e₁'.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
            (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m]))).val n = 0)
    (h2 : ∃ k₂ : ℕ, ∃ e₂' : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj A),
      (((p.val ^ k₂ : ℕ) : ℤ) • e₂ = e₂' ≫ (resC m).map (ratUnitC m _)) ∧
      ∀ n : ℕ, ∃ a : ℕ, ∀ (r : ℕ) (x : (primeEntry p m P).X r),
        (∀ J, hPrecToRect p (P.idealAt p) m a (x J) = 0) →
          (e₂'.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
            (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m]))).val n = 0) :
    e₁ = e₂ := by
  obtain ⟨k₁, e₁', he₁', hc₁⟩ := h1
  obtain ⟨k₂, e₂', he₂', hc₂⟩ := h2
  let k := max k₁ k₂
  let d₁ : ℕ := p.val ^ (k - k₁)
  let d₂ : ℕ := p.val ^ (k - k₂)
  let f₁ : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj A) := (d₁ : ℤ) • e₁'
  let f₂ : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj A) := (d₂ : ℤ) • e₂'
  have hf₁ : ((p.val ^ k : ℕ) : ℤ) • e₁ = f₁ ≫ (resC m).map (ratUnitC m _) := by
    have hk1 : d₁ * p.val ^ k₁ = p.val ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
    rw [← hk1, Nat.cast_mul, mul_smul, he₁', Preadditive.zsmul_comp]
  have hf₂ : ((p.val ^ k : ℕ) : ℤ) • e₂ = f₂ ≫ (resC m).map (ratUnitC m _) := by
    have hk2 : d₂ * p.val ^ k₂ = p.val ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
    rw [← hk2, Nat.cast_mul, mul_smul, he₂', Preadditive.zsmul_comp]
  have htf (r : ℕ) : Module.IsTorsionFree ℤ (((dpFunctor m p).obj A).X r) := by
    have : Module.IsTorsionFree ℤ (((dFunctor m).obj A).X r) := sec7a2_forms_torsionFree A m r
    exact sec7a2_completion_torsionFree p
  have hφ_eq : f₁ = f₂ := by
    let φ := f₁ - f₂
    suffices hφ : φ = 0 from sub_eq_zero.mp hφ
    have hφ_poly (r : ℕ) (b : P[P.n]) (J : Fin r ↪o Fin P.n) :
        φ.f r (presPolyForm p m P b J) = 0 := by
      have := htf r
      apply sec7a2_rat_unit_injective m (((dpFunctor m p).obj A).X r)
      have h1' := congrArg (fun g : primeEntry p m P ⟶ _ ↦ g.f r (presPolyForm p m P b J)) hf₁
      have h2' := congrArg (fun g : primeEntry p m P ⟶ _ ↦ g.f r (presPolyForm p m P b J)) hf₂
      let v₁ : ((dpFunctor m p).obj A).X r := f₁.f r (presPolyForm p m P b J)
      let v₂ : ((dpFunctor m p).obj A).X r := f₂.f r (presPolyForm p m P b J)
      have heq : (ratUnit m).app (((dpFunctor m p).obj A).X r) v₁ =
          (ratUnit m).app (((dpFunctor m p).obj A).X r) v₂ := by
        change (f₁ ≫ (resC m).map (ratUnitC m _)).f r (presPolyForm p m P b J) =
          (f₂ ≫ (resC m).map (ratUnitC m _)).f r (presPolyForm p m P b J)
        rw [← h1', ← h2']
        change ((p.val ^ k : ℕ) : ℤ) • e₁.f r (presPolyForm p m P b J) =
          ((p.val ^ k : ℕ) : ℤ) • e₂.f r (presPolyForm p m P b J)
        rw [hpoly r b J]
      change (ratUnit m).app (((dpFunctor m p).obj A).X r) (v₁ - v₂) = 0
      rw [map_sub, sub_eq_zero]
      exact heq
    have hφ_alg (r : ℕ) (y : envelopeAlg p (P.idealAt p)) (J : Fin r ↪o Fin P.n) :
        φ.f r (fun K ↦ if K = J then sec7a2_ofHPrec p (P.idealAt p) m y else 0 :
          (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) = 0 := by
      obtain ⟨t, b, ht, htb⟩ := sec7a2_envelopeAlg_clear p (P.idealAt p) y
      have hsmul : t • (fun K ↦ if K = J then sec7a2_ofHPrec p (P.idealAt p) m y else 0 :
          (primeEntry p m P).X r) = presPolyForm p m P b J := by
        funext K
        change t • (if K = J then sec7a2_ofHPrec p (P.idealAt p) m y else 0) =
          if K = J then sec7a2_ofHPrec p (P.idealAt p) m (algebraMap _ _ (toSp p _ b)) else 0
        split_ifs with hKJ
        · rw [Algebra.smul_def]
          exact (map_mul (rectSystem p (envelopeAlg p (P.idealAt p)) m).of _ y).symm.trans
            (congrArg (sec7a2_ofHPrec p (P.idealAt p) m) htb)
        · exact smul_zero t
      have := htf r
      let w : (primeEntry p m P).X r :=
        (fun K ↦ if K = J then sec7a2_ofHPrec p (P.idealAt p) m y else 0 :
          (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
      let v : ((dpFunctor m p).obj A).X r := φ.f r w
      refine sec7a2_eval_one_smul_eq_zero m t ht v ?_
      change t • (φ.f r).hom w = 0
      rw [← LinearMap.map_smul, show t • w = presPolyForm p m P b J from hsmul]
      exact hφ_poly r b J
    have hφ_cont (n : ℕ) : ∃ a : ℕ, ∀ (r : ℕ) (x : (primeEntry p m P).X r),
        (∀ J, hPrecToRect p (P.idealAt p) m a (x J) = 0) →
          (φ.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
            (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m]))).val n = 0 := by
      obtain ⟨a₁, ha₁⟩ := hc₁ n
      obtain ⟨a₂, ha₂⟩ := hc₂ n
      refine ⟨max a₁ a₂, fun r x hx ↦ ?_⟩
      have hle (a : ℕ) (ha : a ≤ max a₁ a₂) (J : Fin r ↪o Fin P.n) :
          hPrecToRect p (P.idealAt p) m a (x J) = 0 := by
        have hc := (rectSystem p (envelopeAlg p (P.idealAt p)) m).compat (x J) ha
        change Ideal.Quotient.factor _ (hPrecToRect p (P.idealAt p) m (max a₁ a₂) (x J)) =
          hPrecToRect p (P.idealAt p) m a (x J) at hc
        rw [← hc, hx J, map_zero]
      have h1n := ha₁ r x (hle a₁ (le_max_left _ _))
      have h2n := ha₂ r x (hle a₂ (le_max_right _ _))
      change (d₁ : ℤ) • (e₁'.f r x : AdicCompletion _ _).val n -
        (d₂ : ℤ) • (e₂'.f r x : AdicCompletion _ _).val n = 0
      rw [h1n, h2n, smul_zero, smul_zero, sub_self]
    refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine AdicCompletion.ext fun n ↦ ?_
    obtain ⟨a, ha⟩ := hφ_cont n
    choose y hy using fun J : Fin r ↪o Fin P.n ↦
      Ideal.Quotient.mk_surjective (hPrecToRect p (P.idealAt p) m a ((x : (Fin r ↪o Fin P.n) → _) J))
    let x₀ : (primeEntry p m P).X r :=
      (fun J ↦ sec7a2_ofHPrec p (P.idealAt p) m (y J) :
        (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
    have hx0 : φ.f r x₀ = 0 := by
      let term : (Fin r ↪o Fin P.n) → (primeEntry p m P).X r := fun J ↦
        (fun K ↦ if K = J then sec7a2_ofHPrec p (P.idealAt p) m (y J) else 0 :
          (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
      have hdecomp : x₀ = ∑ J : Fin r ↪o Fin P.n, term J := by
        funext K
        change sec7a2_ofHPrec p (P.idealAt p) m (y K) =
          (∑ J : Fin r ↪o Fin P.n,
            (fun L ↦ if L = J then sec7a2_ofHPrec p (P.idealAt p) m (y J) else 0 :
              (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)) K
        rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ K, ite_eq_left (Finset.mem_univ _)]
      change (φ.f r).hom x₀ = 0
      rw [hdecomp, map_sum]
      exact Finset.sum_eq_zero fun J _ ↦ hφ_alg r (y J) J
    have hdiff : ∀ J, hPrecToRect p (P.idealAt p) m a (((x - x₀ : (primeEntry p m P).X r) :
        (Fin r ↪o Fin P.n) → _) J) = 0 := fun J ↦ by
      change (hPrecToRect p (P.idealAt p) m a).toAddMonoidHom
        ((x : (Fin r ↪o Fin P.n) → _) J - sec7a2_ofHPrec p (P.idealAt p) m (y J)) = 0
      rw [AddMonoidHom.map_sub]
      change hPrecToRect p (P.idealAt p) m a ((x : (Fin r ↪o Fin P.n) → _) J) -
        Ideal.Quotient.mk _ (y J) = 0
      rw [hy J, sub_self]
    have hval := ha r (x - x₀) hdiff
    have hsub : φ.f r (x - x₀) = φ.f r x - φ.f r x₀ := map_sub (φ.f r).hom x x₀
    rw [hsub, hx0, sub_zero] at hval
    exact hval
  have hpk : 0 < p.val ^ k := Nat.pow_pos p.property.pos
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  apply sec7a2_tensor_zsmul_injective (((dpFunctor m p).obj A).X r) hpk
  have hscaled : ((p.val ^ k : ℕ) : ℤ) • e₁ = ((p.val ^ k : ℕ) : ℤ) • e₂ := by
    rw [hf₁, hf₂, hφ_eq]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hscaled r)) x

end Sec7a2PresEvalUniqueness

section Sec7a2GraphEvaluation

private def w353_23_polynomialPresentation (n : ℕ) : Presentation P[n] P[n] where
  lambda := (toric_polynomial (Fin n)).choose
  special := (toric_polynomial (Fin n)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin n)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[n])
  ε := AlgHom.id S P[n]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private def w353_23_polynomialFrame (n : ℕ) : FramedPresentation (Graph.identityChart n) where
  toPolynomialPresentation := ⟨n, w353_23_polynomialPresentation n,
    (toric_polynomial (Fin n)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ (inferInstanceAs (IsEmpty (Fin 0)))
    ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩
  extendsChart := by
    change (AlgHom.id S P[n]).comp (MvPolynomial.rename id) = (Graph.identityChart n).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[n] (List.ofFn (Fin.elim0 : Fin 0 → P[n]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil _ _
  jacobian := by
    have : IsEmpty (Fin (w353_23_polynomialPresentation n).arity) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private def w353_23_polynomialObject (n : ℕ) : AffObj :=
  ⟨CommAlgCat.of S P[n], n, ⟨Graph.identityChart n⟩⟩

private def w353_23_polynomialChoice (n : ℕ) (R : AffObj) :
    Σ (d : ℕ) (g : Chart S R.ring d), Nontrivial R.ring → FramedPresentation g :=
  if hr : R = w353_23_polynomialObject n then
    hr.symm ▸ ⟨n, Graph.identityChart n, fun _ ↦ w353_23_polynomialFrame n⟩
  else ⟨choices_nonempty.some.dim R, choices_nonempty.some.chart R, choices_nonempty.some.pres R⟩

private def w353_23_polynomialChoices (n : ℕ) : Choices where
  dim R := (w353_23_polynomialChoice n R).1
  chart R := (w353_23_polynomialChoice n R).2.1
  pres R := (w353_23_polynomialChoice n R).2.2

private theorem w353_23_polynomialChoice_self (n : ℕ) :
    w353_23_polynomialChoice n (w353_23_polynomialObject n) =
      ⟨n, Graph.identityChart n, fun _ ↦ w353_23_polynomialFrame n⟩ := by
  rw [w353_23_polynomialChoice, dite_eq_left rfl]

private def w353_23_augString (P : ZPres) : Str :=
  ofHom (show w353_23_polynomialObject P.n ⟶ constFamily.obj P.R from P.augS)

private theorem w353_23_graphBlock (P : ZPres)
    (hs : SpecialNonempty (last.obj (w353_23_augString P))) :
    ∃ (Ch : Choices) (ι : Fin P.n ↪o Fin (vars Ch (w353_23_augString P) hs)),
      ∀ j, (aug Ch (w353_23_augString P) hs) (MvPolynomial.X (ι j)) =
        P.augS (MvPolynomial.X j) := by
  let Ch := w353_23_polynomialChoices P.n
  let σ := w353_23_augString P
  have hp : posVars Ch σ hs (0 : Fin 2) = P.n := by
    change ((w353_23_polynomialChoice P.n (w353_23_polynomialObject P.n)).2.2 _).vars = P.n
    rw [w353_23_polynomialChoice_self]
    rfl
  let ι := (Fin.castOrderIso hp.symm).toOrderEmbedding.trans (blockEmb Ch σ hs 0)
  refine ⟨Ch, ι, fun j ↦ ?_⟩
  let j' : Fin (posVars Ch σ hs (0 : Fin 2)) := Fin.cast hp.symm j
  have hvar : ι j = block Ch σ hs 0 j' := blockEmb_apply Ch σ hs 0 j'
  rw [hvar]
  have haug : aug Ch σ hs (MvPolynomial.X (block Ch σ hs 0 j')) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last (0 : Fin 2))))
        ((posPres Ch σ hs 0).data.ε (MvPolynomial.X j')) :=
    (MvPolynomial.aeval_X _ _).trans
      (congrArg (fun a : (Σ i, Fin (posVars Ch σ hs i)) ↦
        toAlg (σ.arr.map (homOfLE (Fin.le_last a.1)))
          ((posPres Ch σ hs a.1).data.ε (MvPolynomial.X a.2)))
        (Equiv.symm_apply_apply finSigmaFinEquiv ⟨0, j'⟩))
  rw [haug]
  change P.augS _ = P.augS (MvPolynomial.X j)
  have hε (j₀ : Fin (posVars Ch σ hs (0 : Fin 2))) :
      (posPres Ch σ hs 0).data.ε (MvPolynomial.X j₀) = MvPolynomial.X (Fin.cast hp j₀) := by
    let hn : Nontrivial (w353_23_polynomialObject P.n).ring :=
      nontrivial_of_specialNonempty (specialNonempty_pos σ hs (0 : Fin 2))
    revert j₀
    change ∀ j₀ : Fin ((w353_23_polynomialChoice P.n (w353_23_polynomialObject P.n)).2.2 hn).vars,
      ((w353_23_polynomialChoice P.n (w353_23_polynomialObject P.n)).2.2 hn).data.ε
        (MvPolynomial.X j₀) = MvPolynomial.X (@Fin.cast _ P.n hp j₀)
    have H : ∀ (frame : Σ (d : ℕ) (g : Chart S (w353_23_polynomialObject P.n).ring d),
        Nontrivial (w353_23_polynomialObject P.n).ring → FramedPresentation g),
        frame = ⟨P.n, Graph.identityChart P.n, fun _ ↦ w353_23_polynomialFrame P.n⟩ →
        ∀ (hv : (frame.2.2 hn).vars = P.n) (j₁ : Fin (frame.2.2 hn).vars),
          (frame.2.2 hn).data.ε (MvPolynomial.X j₁) = MvPolynomial.X (Fin.cast hv j₁) := by
      rintro _ rfl hv j₁
      rfl
    exact H _ (w353_23_polynomialChoice_self P.n) hp
  exact congrArg P.augS ((hε j').trans (congrArg (MvPolynomial.X (R := S)) (Fin.ext rfl)))

private theorem w353_23_taylorInv_rename {n n' r : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ)
    (J : Fin r ↪o Fin n) (b : RmLoc P[n] m) :
    taylorSetInv (Graph.identityChart n') m (J.trans κ) (rmLocMap (MvPolynomial.rename κ) m b) =
      rmLocMap (MvPolynomial.rename κ) m (taylorSetInv (Graph.identityChart n) m J b) := by
  let F := rmLocMap (MvPolynomial.rename (R := S) κ) m
  let T := taylorChart (Graph.identityChart n) m
  let T' := taylorChart (Graph.identityChart n') m
  let U := taylorChartInv (Graph.identityChart n) m
  let U' := taylorChartInv (Graph.identityChart n') m
  have hInv (i : Fin n) (z : RmLoc P[n] m) : U' (κ i) (F z) = F (U i z) := by
    have h1 : T i (U i z) = z :=
      LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n) m i).1 z
    have h2 : ∀ w, U' (κ i) (T' (κ i) w) = w := fun w ↦
      LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n') m (κ i)).2 w
    have h3 : T' (κ i) (F (U i z)) = F z :=
      (taylorChart_rename m κ.toEmbedding i (U i z)).trans (congrArg F h1)
    rw [← h3, h2]
  have hList (L : List (Fin n)) :
      ∀ a, (L.map (fun i ↦ U' (κ i))).prod (F a) = F ((L.map U).prod a) := by
    induction L with
    | nil => intro a; rfl
    | cons i L ih =>
      intro a
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
      exact hInv i _
  change (List.ofFn fun k ↦ U' (κ (J k))).prod (F b) =
    F ((List.ofFn fun k ↦ U (J k)).prod b)
  rw [List.ofFn_comp' J U, List.ofFn_comp' J (fun i ↦ U' (κ i))]
  exact hList (List.ofFn J) b

private theorem w353_23_face_poly {n n' r : ℕ} (p : Nat.Primes) (m : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (Sp p))) (ι : Fin n ↪o Fin n')
    (I' : Ideal (MvPolynomial (Fin n') (Sp p)))
    (hi : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] _))
    (J : Fin r ↪o Fin n) (b : P[n]) :
    (faceHPrec p I ι I' m hi).f r (fun K ↦ if K = J then
      (rectSystem p (envelopeAlg p I) m).of (algebraMap _ (envelopeAlg p I) (toSp p n b)) else 0) =
      (fun K ↦ if K = J.trans ι then
        (rectSystem p (envelopeAlg p I') m).of
          (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b))) else 0) := by
  let pol : envelopeHPrec p I m := (rectSystem p (envelopeAlg p I) m).of
    (algebraMap (MvPolynomial (Fin n) (Sp p)) (envelopeAlg p I) (toSp p n b))
  have hcoeff : envelopeHPrecMap p I ι.toEmbedding I' hi m pol =
      (rectSystem p (envelopeAlg p I') m).of
        (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b))) := by
    apply Subtype.ext
    funext a
    change hPrecToRect p I' m a (envelopeHPrecMap p I ι.toEmbedding I' hi m pol) = _
    rw [envelopeHPrecMap_proj p I ι.toEmbedding I' hi m a pol]
    change envelopeRectMap p I ι.toEmbedding I' hi a m (toEnvelopeRect p I a m _) = _
    rw [envelopeRectMap_reduce, envelopeAlgMap_algebraMap]
    change toEnvelopeRect p I' a m (algebraMap _ (envelopeAlg p I')
      (MvPolynomial.rename ι (toSp p n b))) = toEnvelopeRect p I' a m
        (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b)))
    rw [toSp, toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_rename]
  let x : (hPrecComplex p I m).X r := fun K ↦ if K = J then pol else 0
  funext K
  change (faceHPrec p I ι I' m hi).f r x K = _
  by_cases hK : ∃ L : Fin r ↪o Fin n, K = L.trans ι
  · obtain ⟨L, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' m hi).1 r x L]
    change envelopeHPrecMap p I ι.toEmbedding I' hi m (if L = J then pol else 0) = _
    have hL : L.trans ι = J.trans ι ↔ L = J := by
      constructor
      · intro h
        exact RelEmbedding.ext fun k ↦ ι.injective (congrArg (fun K : Fin r ↪o Fin n' ↦ K k) h)
      · rintro rfl
        rfl
    by_cases he : L = J
    · rw [ite_eq_left he, ite_eq_left (hL.mpr he)]
      exact hcoeff
    · rw [ite_eq_right he, ite_eq_right (hL.not.mpr he), map_zero]
      rfl
  · have hz (L : Fin r ↪o Fin n) : K ≠ L.trans ι := fun h ↦ hK ⟨L, h⟩
    rw [(faceHPrec_spec p I ι I' m hi).2 r x K hz, ite_eq_right (hz J)]
    rfl

private theorem w353_23_face_rect_zero {n n' : ℕ} (p : Nat.Primes) (m a r : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (Sp p))) (ι : Fin n ↪o Fin n')
    (I' : Ideal (MvPolynomial (Fin n') (Sp p)))
    (hi : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] _))
    (x : (hPrecComplex p I m).X r) (hx : ∀ J, hPrecToRect p I m a (x J) = 0)
    (K : Fin r ↪o Fin n') :
    hPrecToRect p I' m a ((faceHPrec p I ι I' m hi).f r x K) = 0 := by
  by_cases hK : ∃ J : Fin r ↪o Fin n, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' m hi).1, envelopeHPrecMap_proj, hx, map_zero]
  · rw [(faceHPrec_spec p I ι I' m hi).2 _ _ _ (fun J h ↦ hK ⟨J, h⟩), map_zero]


private theorem w353_23_graphIdeal (P : ZPres) (p : Nat.Primes) (Ch : Choices)
    (hs : SpecialNonempty (last.obj (w353_23_augString P)))
    (ι : Fin P.n ↪o Fin (vars Ch (w353_23_augString P) hs))
    (hι : ∀ j, aug Ch (w353_23_augString P) hs (MvPolynomial.X (ι j)) =
      P.augS (MvPolynomial.X j)) :
    P.idealAt p ≤ (idealAt Ch p (w353_23_augString P) hs).comap (MvPolynomial.rename ι) := by
  let σ := w353_23_augString P
  have hc : (augAt Ch p σ hs).comp (MvPolynomial.rename ι) = P.augAt p := by
    apply MvPolynomial.algHom_ext
    intro j
    change augAt Ch p σ hs (MvPolynomial.rename ι (MvPolynomial.X j)) =
      P.augAt p (MvPolynomial.X j)
    rw [MvPolynomial.rename_X, augAt, ZPres.augAt, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hι]
    rfl
  intro x hx
  change (augAt Ch p σ hs) (MvPolynomial.rename ι x) = 0
  exact (AlgHom.congr_fun hc x).trans hx

private theorem w353_23_graphEvalForm (P : ZPres) (m : ℕ) (Ch : Choices)
    (hs : SpecialNonempty (last.obj (w353_23_augString P)))
    (ι : Fin P.n ↪o Fin (vars Ch (w353_23_augString P) hs))
    (hι : ∀ j, aug Ch (w353_23_augString P) hs (MvPolynomial.X (ι j)) =
      P.augS (MvPolynomial.X j))
    {r : ℕ} (J : Fin r ↪o Fin P.n) (y : Rm P[P.n] m) :
    evalForm Ch m (w353_23_augString P) hs (J.trans ι) (rmMap (MvPolynomial.rename ι) m y) =
      presEvalForm m P J y := by
  let σ := w353_23_augString P
  let A := (constFamily.obj P.R).ring
  have haug (b : P[P.n]) : aug Ch σ hs (MvPolynomial.rename ι b) = P.augS b := by
    have hc : (aug Ch σ hs).comp (MvPolynomial.rename ι) = P.augS := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, MvPolynomial.rename_X]
      exact hι j
    exact AlgHom.congr_fun hc b
  have hred : rmMap (aug Ch σ hs) m (rmMap (MvPolynomial.rename ι) m y) = rmMap P.augS m y := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change rmMap (aug Ch σ hs) m (rmMap (MvPolynomial.rename ι) m (rmMk _ m b)) =
      rmMap P.augS m (rmMk _ m b)
    rw [rmMap_mk, rmMap_mk, rmMap_mk, haug]
    rfl
  have hcoord (j : Fin r) :
      rmMap (aug Ch σ hs) m (rmMk _ m (MvPolynomial.X ((J.trans ι) j))) =
        rmMap P.augS m (rmMk _ m (MvPolynomial.X (J j))) := by
    rw [rmMap_mk, rmMap_mk]
    exact congrArg (rmMk A m) (hι (J j))
  let coefficient : Rm A m := rmMap (aug Ch σ hs) m (rmMap (MvPolynomial.rename ι) m y)
  let coordinate (j : Fin r) : Rm A m :=
    rmMap (aug Ch σ hs) m (rmMk _ m (MvPolynomial.X ((J.trans ι) j)))
  let coefficient' : Rm A m := rmMap P.augS m y
  let coordinate' (j : Fin r) : Rm A m := rmMap P.augS m (rmMk _ m (MvPolynomial.X (J j)))
  change coefficient • exteriorPower.ιMulti (Rm A m) r
      (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (coordinate j)) =
    coefficient' • exteriorPower.ιMulti (Rm A m) r
      (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (coordinate' j))
  exact congrArg₂ (fun (c : Rm A m) (u : Fin r → Rm A m) ↦
    c • exteriorPower.ιMulti (Rm A m) r (fun j ↦ KaehlerDifferential.D (Sm m) (Rm A m) (u j)))
    hred (funext hcoord)

private theorem w353_23_isZero_map {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {X : C}
    (hX : IsZero X) : IsZero (F.obj X) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← F.map_id, hX.eq_of_src (𝟙 X) 0, Functor.map_zero])

private theorem w353_23_eval_exists (p : Nat.Primes) (m : ℕ) (P : ZPres) :
    ∃ e : primeEntry p m P ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (constFamily.obj P.R))),
      (∀ (r : ℕ) (b : P[P.n]) (J : Fin r ↪o Fin P.n) (y : Rm P[P.n] m),
        rmLocOf _ m y = (taylorDenom m : RmLoc P[P.n] m) *
          taylorSetInv (Graph.identityChart P.n) m J (rmLocOf _ m (rmMk _ m b)) →
        e.f r (presPolyForm p m P b J) =
          (ratC m).map ((pUnitC m p ((dFunctor m).obj (constFamily.obj P.R))).f r)
            (presEvalForm m P J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
      ∃ k : ℕ, (m < p.val → k = 0) ∧
        ∃ e' : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj (constFamily.obj P.R)),
          (((p.val ^ k : ℕ) : ℤ) • e = e' ≫ (resC m).map (ratUnitC m _)) ∧
            IsContinuousPresEval p m P e' := by
  let A := constFamily.obj P.R
  by_cases hA : SpecialNonempty A
  · let σ := w353_23_augString P
    have hs : SpecialNonempty (last.obj σ) := hA
    obtain ⟨Ch, ι, hι⟩ := w353_23_graphBlock P hs
    let I := P.idealAt p
    let I' := idealAt Ch p σ hs
    let hI := w353_23_graphIdeal P p Ch hs ι hι
    let F : primeEntry p m P ⟶ primeComplex Ch p m σ hs := faceHPrec p I ι I' m hI
    obtain ⟨e, he, -⟩ := exists_evalP Ch p m σ hs
    refine ⟨F ≫ e, ?_, ?_⟩
    · intro r b J y hy
      let ρ : P[P.n] →ₐ[S] P[vars Ch σ hs] := MvPolynomial.rename ι
      have hy' : rmLocOf _ m (rmMap ρ m y) = (taylorDenom m : RmLoc P[vars Ch σ hs] m) *
          taylorSetInv (Graph.identityChart _) m (J.trans ι) (rmLocOf _ m (rmMk _ m (ρ b))) := by
        have hmap := congrArg (rmLocMap ρ m) hy
        rw [rmLocMap_of, map_mul, map_natCast, ← w353_23_taylorInv_rename ι,
          rmLocMap_of, rmMap_mk] at hmap
        exact hmap
      let x : (hPrecComplex p I m).X r := fun K ↦ if K = J then
        (rectSystem p (envelopeAlg p I) m).of (algebraMap _ (envelopeAlg p I) (toSp p P.n b)) else 0
      let x' : (hPrecComplex p I' m).X r := fun K ↦ if K = J.trans ι then
        (rectSystem p (envelopeAlg p I') m).of (algebraMap _ (envelopeAlg p I') (toSp p _ (ρ b))) else 0
      have hx : presPolyForm p m P b J = x := by
        funext K
        change (if K = J then _ else 0) = (if K = J then _ else 0)
        split_ifs <;> rfl
      have hx' : polyForm Ch p m σ hs (ρ b) (J.trans ι) = x' := by
        funext K
        change (if K = J.trans ι then _ else 0) = (if K = J.trans ι then _ else 0)
        split_ifs <;> rfl
      have hF : F.f r (presPolyForm p m P b J) = polyForm Ch p m σ hs (ρ b) (J.trans ι) :=
        (congrArg (fun z : (primeEntry p m P).X r ↦ F.f r z) hx).trans
          ((w353_23_face_poly p m I ι I' hI J b).trans hx'.symm)
      change e.f r (F.f r (presPolyForm p m P b J)) = _
      rw [hF]
      refine (he.1 r (ρ b) (J.trans ι) _ hy').trans ?_
      have hform := w353_23_graphEvalForm P m Ch hs ι hι J y
      exact congrArg (fun x ↦ (ratC m).map ((pUnitC m p ((dFunctor m).obj A)).f r)
        (x ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) hform
    · obtain ⟨k, hk, e₀, he₀, hc⟩ := he.2
      refine ⟨k, hk, F ≫ e₀, ?_, ?_⟩
      · let n : ℤ := ((p.val ^ k : ℕ) : ℤ)
        have hmul : F ≫ (n • e) = n • (F ≫ e) := Preadditive.comp_zsmul _ _ _
        exact hmul.symm.trans ((congrArg (F ≫ ·) he₀).trans (Category.assoc _ _ _).symm)
      · intro a
        obtain ⟨b, hb⟩ := hc a
        refine ⟨b, fun r x hx ↦ ?_⟩
        exact hb r (F.f r x) (w353_23_face_rect_zero p m b r I ι I' hI x hx)
  · have hd : IsZero ((dFunctor m).obj A) := isZero_dComplex_of_not_specialNonempty m A hA
    have hp : IsZero ((dpFunctor m p).obj A) :=
      w353_23_isZero_map ((pCompletion m p).mapHomologicalComplex (.up ℕ)) hd
    have hq : IsZero ((ratCC m).obj ((dpFunctor m p).obj A)) :=
      w353_23_isZero_map ((ratC m).mapHomologicalComplex (.up ℕ)) hp
    refine ⟨0, ?_, 0, fun _ ↦ rfl, 0, by rw [smul_zero, zero_comp], ?_⟩
    · intro r b J y hy
      have hz := w353_23_isZero_map (HomologicalComplex.eval _ (.up ℕ) r) hq
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    · intro a
      refine ⟨0, fun r x hx ↦ ?_⟩
      let M := ⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m])
      let D := AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)}) M
      have hz := w353_23_isZero_map (HomologicalComplex.eval _ (.up ℕ) r) hp
      have hzero : ((0 : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj A)).f r x : D) = 0 :=
        (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
      exact (congrArg (fun z : D ↦ z.val a) hzero).trans (map_zero (AdicCompletion.eval _ _ a))

end Sec7a2GraphEvaluation

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569, with Lemma 4.2.8, p. 46, display (A.4.2.9). For a presentation
and each prime `p` there is a unique continuous cochain map `e_{p,m,P} : J_{p,m}(P, I_P) →
D_{p,m}(R_S)[1/p]` which on polynomial forms applies the inverse Taylor operator `T_J⁻¹` of (4.2.19)
and then evaluates under `P → R_S`, with bounded `p`-power denominators (none for `p > m`). This is
`exists_evalP` of `I/Sec4k` for the presentation in place of the graph of a string. -/
theorem exists_presEvalP (P : ZPres) :
    ∃! e : primeEntry p m P ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (constFamily.obj P.R))),
      (∀ (r : ℕ) (b : P[P.n]) (J : Fin r ↪o Fin P.n) (y : Rm P[P.n] m),
        rmLocOf _ m y = (taylorDenom m : RmLoc P[P.n] m) *
          taylorSetInv (Graph.identityChart P.n) m J (rmLocOf _ m (rmMk _ m b)) →
        e.f r (presPolyForm p m P b J) =
          (ratC m).map ((pUnitC m p ((dFunctor m).obj (constFamily.obj P.R))).f r)
            (presEvalForm m P J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
      ∃ k : ℕ, (m < p.val → k = 0) ∧
        ∃ e' : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj (constFamily.obj P.R)),
          (((p.val ^ k : ℕ) : ℤ) • e = e' ≫ (resC m).map (ratUnitC m _)) ∧
            IsContinuousPresEval p m P e' := by
  obtain ⟨e, he⟩ := w353_23_eval_exists p m P
  refine ⟨e, he, fun e₁ he₁ ↦ ?_⟩
  refine sec7a2_presEval_unique p m P (constFamily.obj P.R) e₁ e ?_ ?_ ?_
  · intro r b J
    obtain ⟨-, y, hy⟩ := taylorDenom_clears (Graph.identityChart P.n) m J (rmMk _ m b)
    exact (he₁.1 r b J y hy.symm).trans (he.1 r b J y hy.symm).symm
  · obtain ⟨k, -, e', h, hc⟩ := he₁.2
    exact ⟨k, e', h, hc⟩
  · obtain ⟨k, -, e', h, hc⟩ := he.2
    exact ⟨k, e', h, hc⟩

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. The ordinary evaluation `e_{p,m,P}` over `S`. -/
def presEvalP (P : ZPres) :
    primeEntry p m P ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (constFamily.obj P.R))) :=
  (exists_presEvalP p m P).exists.choose

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. Characterizing lemma of `presEvalP`. -/
theorem presEvalP_spec (P : ZPres) :
    (∀ (r : ℕ) (b : P[P.n]) (J : Fin r ↪o Fin P.n) (y : Rm P[P.n] m),
      rmLocOf _ m y = (taylorDenom m : RmLoc P[P.n] m) *
        taylorSetInv (Graph.identityChart P.n) m J (rmLocOf _ m (rmMk _ m b)) →
      (presEvalP p m P).f r (presPolyForm p m P b J) =
        (ratC m).map ((pUnitC m p ((dFunctor m).obj (constFamily.obj P.R))).f r)
          (presEvalForm m P J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
    ∃ k : ℕ, (m < p.val → k = 0) ∧
      ∃ e' : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj (constFamily.obj P.R)),
        (((p.val ^ k : ℕ) : ℤ) • presEvalP p m P = e' ≫ (resC m).map (ratUnitC m _)) ∧
          IsContinuousPresEval p m P e' :=
  (exists_presEvalP p m P).exists.choose_spec

section Sec7a2Transpose

private theorem sec7a2_transpose_unique (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (g : K ⟶ (resC m).obj L) :
    ∃! e : (toSmC m).obj K ⟶ L, toSmUnitC m K ≫ (resC m).map e = g := by
  refine ⟨{ f := fun r ↦ ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv
      (K.X r) (L.X r)).symm (g.f r), comm' := ?_ }, ?_, ?_⟩
  · intro i j _
    have h1 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_left_symm
      (K.d i j) (g.f j)
    have h2 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_right_symm
      (g.f i) (L.d i j)
    have h3 : g.f i ≫ (ModuleCat.restrictScalars (algebraMap S (Sm m))).map (L.d i j) =
        K.d i j ≫ g.f j := g.comm i j
    exact (h2.symm.trans (congrArg _ h3)).trans h1
  · ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro e' he'
    ext r : 1
    have h : (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv _ _ (e'.f r) =
        g.f r :=
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).trans
        (HomologicalComplex.congr_hom he' r)
    exact (Equiv.eq_symm_apply _).2 h

end Sec7a2Transpose

/-- Paper: Complete proof of Lemma A.7.1.3, with Definition A.4.2.10, pp. 516, 569. `e_{p,m,P}` over `S_m`: the unique
transpose of `presEvalP` under extension of scalars along `S → S_m`. -/
theorem exists_presEvalSm (P : ZPres) :
    ∃! e : (toSmC m).obj (primeEntry p m P) ⟶ (ratCC m).obj ((dpFunctor m p).obj (constFamily.obj P.R)),
      toSmUnitC m _ ≫ (resC m).map e = presEvalP p m P :=
  sec7a2_transpose_unique m _ _ (presEvalP p m P)

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. `e_{p,m,P}` over `S_m`. -/
def presEvalSm (P : ZPres) :
    (toSmC m).obj (primeEntry p m P) ⟶ (ratCC m).obj ((dpFunctor m p).obj (constFamily.obj P.R)) :=
  (exists_presEvalSm p m P).exists.choose

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. `presEvalSm` is the transpose of `presEvalP`. -/
theorem presEvalSm_spec (P : ZPres) :
    toSmUnitC m _ ≫ (resC m).map (presEvalSm p m P) = presEvalP p m P :=
  (exists_presEvalSm p m P).exists.choose_spec

end Evaluation

section Fibre

variable (m : ℕ)

section Sec7a2RationalProduct

private theorem sec7a2_rat_jointly_injective {ι : Type} (m : ℕ)
    (M : ModuleCat.{0} (Sm m)) (N : ι → ModuleCat.{0} (Sm m))
    (f : ∀ i, M ⟶ N i) (hN : ∀ i, Module.IsTorsionFree ℤ (N i))
    (hf : ∀ y : M, (∀ i, f i y = 0) → y = 0)
    (x : (ratC m).obj M) (hx : ∀ i, (ratC m).map (f i) x = 0) : x = 0 := by
  let z : M ⊗[ℤ] ℚ := x
  let c := TensorProduct.comm ℤ M ℚ
  let u := TensorProduct.mk ℤ ℚ M 1
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) u (c z)
  have hz : (s : ℤ) • z = y ⊗ₜ[ℤ] (1 : ℚ) := by
    apply c.injective
    rw [map_zsmul]
    exact hs.trans (TensorProduct.comm_tmul ℤ M ℚ y 1).symm
  have hs' : (s : ℤ) • x = (ratUnit m).app M y := hz
  have hy : y = 0 := hf y fun i ↦ by
    have := hN i
    apply sec7a2_rat_unit_injective m (N i)
    have hn := congrArg (fun g : M ⟶ (ratC m).obj (N i) ↦ g y) ((ratUnit m).naturality (f i))
    change (ratUnit m).app (N i) (f i y) = (ratC m).map (f i) ((ratUnit m).app M y) at hn
    rw [hn, ← hs', map_zsmul, hx i, smul_zero]
  have hzero : c z = 0 := (IsLocalizedModule.smul_inj u s _ _).1 (by
    rw [smul_zero]
    exact hs.trans (hy ▸ map_zero u))
  exact c.injective (hzero.trans (map_zero c).symm)

private theorem sec7a2_product_degree_jointly_injective {ι : Type} (m r : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (y : (∏ᶜ K).X r)
    (hy : ∀ i, (Pi.π K i).f r y = 0) : y = 0 := by
  let F := HomologicalComplex.eval (ModuleCat.{0} (Sm m)) (.up ℕ) r
  let cmp := piComparison F K
  have : IsIso cmp := inferInstanceAs (IsIso (piComparison F K))
  let e := ModuleCat.piIsoPi (fun i ↦ (K i).X r)
  apply (ModuleCat.mono_iff_injective (cmp ≫ e.hom)).1 inferInstance
  funext i
  have hi : cmp ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (Pi.π K i).f r := by
    rw [ModuleCat.piIsoPi_hom_ker_subtype]
    exact piComparison_comp_π F K i
  have hy' := congrArg (fun g : (∏ᶜ K).X r ⟶ (K i).X r ↦ g y) hi
  rw [map_zero, Pi.zero_apply]
  exact hy'.trans (hy i)

private theorem sec7a2_rat_product_mono {ι : Type} (m : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (hK : ∀ i r, Module.IsTorsionFree ℤ ((K i).X r)) :
    Mono (piComparison (ratCC m) K) := by
  apply HomologicalComplex.mono_of_mono_f
  intro r
  rw [ModuleCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  refine sec7a2_rat_jointly_injective m ((∏ᶜ K).X r) (fun i ↦ (K i).X r)
    (fun i ↦ (Pi.π K i).f r) (fun i ↦ hK i r)
    (sec7a2_product_degree_jointly_injective m r K) x (fun i ↦ ?_)
  have hi := HomologicalComplex.congr_hom (piComparison_comp_π (ratCC m) K i) r
  rw [HomologicalComplex.comp_f] at hi
  have hi' := congrArg (fun g : ((ratCC m).obj (∏ᶜ K)).X r ⟶ ((ratCC m).obj (K i)).X r ↦ g x) hi
  rw [ModuleCat.comp_apply, hx, map_zero] at hi'
  exact hi'.symm

private def sec7a2_ratUnitWith (m : ℕ) (q : ℚ) :
    𝟭 (CochainComplex (ModuleCat.{0} (Sm m)) ℕ) ⟶ ratCC m where
  app _K :=
    { f := fun _r ↦ ModuleCat.ofHom
        { toFun := fun x ↦ x ⊗ₜ[ℤ] q
          map_add' := fun x y ↦ TensorProduct.add_tmul x y q
          map_smul' := fun c x ↦ (TensorProduct.smul_tmul' c x q).symm }
      comm' := fun _ _ _ ↦ rfl }
  naturality _ _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

private theorem sec7a2_clear_ratUnitWith (m : ℕ) (K : CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    {N : ℕ} (hN : 0 < N) :
    (N : ℤ) • (sec7a2_ratUnitWith m (N : ℚ)⁻¹).app K = ratUnitC m K := by
  ext r x
  change (N : ℤ) • (x ⊗ₜ[ℤ] (N : ℚ)⁻¹) = x ⊗ₜ[ℤ] (1 : ℚ)
  rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

private theorem sec7a2_presEvalP_common_denom (m : ℕ) (P : ZPres) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : Nat.Primes,
      ∃ e' : primeEntry p m P ⟶ (resC m).obj ((dpFunctor m p).obj (constFamily.obj P.R)),
        (N : ℤ) • presEvalP p m P = e' ≫ (resC m).map (ratUnitC m _) := by
  choose k hk h' using fun p : Nat.Primes ↦ (presEvalP_spec p m P).2
  choose e' he' _ using h'
  let S_p : Finset ℕ := (Finset.range (m + 1)).filter Nat.Prime
  let N : ℕ := ∏ q ∈ S_p, if hq : q.Prime then q ^ k ⟨q, hq⟩ else 1
  have hN : 0 < N := Finset.prod_pos fun q _ ↦ by
    split_ifs with hq
    · exact Nat.pow_pos hq.pos
    · exact Nat.one_pos
  refine ⟨N, hN, fun p ↦ ?_⟩
  by_cases hpm : p.val ≤ m
  · have hmem : p.val ∈ S_p :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpm), p.property⟩
    have hdvd : p.val ^ k p ∣ N := by
      have h := Finset.dvd_prod_of_mem (fun q ↦ if hq : q.Prime then q ^ k ⟨q, hq⟩ else 1) hmem
      rwa [dite_eq_left p.property] at h
    obtain ⟨d, hd⟩ := hdvd
    refine ⟨(d : ℤ) • e' p, ?_⟩
    rw [hd, Nat.cast_mul, mul_comm, mul_smul, he' p, Preadditive.zsmul_comp]
  · have hk0 : k p = 0 := hk p (Nat.lt_of_not_ge hpm)
    have h1 : presEvalP p m P = e' p ≫ (resC m).map (ratUnitC m _) := by
      have h := he' p
      rwa [hk0, pow_zero, Nat.cast_one, one_zsmul] at h
    exact ⟨(N : ℤ) • e' p, by rw [h1, Preadditive.zsmul_comp]⟩

end Sec7a2RationalProduct

/-- Paper: Complete proof of Lemma A.7.1.3, with Definition A.4.2.10, pp. 516, 569, display (A.4.2.13). The product
evaluation `e_P : ∏_p J_{p,m}(P, I_P) → W_m(R_S) = (∏_p D_{p,m}(R_S)) ⊗ ℚ`, taken on the product
before rationalization: its components are the `e_{p,m,P}` (as `evalProd_spec` on strings; unique since
the comparison of the rationalized product with the product of rationalizations is mono). -/
theorem exists_presEvalProd (P : ZPres) :
    ∃! e : (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P)) ⟶ wComplex m (constFamily.obj P.R),
      e ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (constFamily.obj P.R)) =
        Limits.Pi.map fun p ↦ presEvalSm p m P := by
  obtain ⟨N, hN, hb⟩ := sec7a2_presEvalP_common_denom m P
  choose integral hintegral using hb
  choose t ht using fun p ↦ (sec7a2_transpose_unique m _ _ (integral p)).exists
  have : (resC m).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
  have hclear (p : Nat.Primes) :
      t p ≫ ratUnitC m _ = (N : ℤ) • presEvalSm p m P := by
    refine (sec7a2_transpose_unique m _ _ ((N : ℤ) • presEvalP p m P)).unique ?_ ?_
    · rw [Functor.map_comp, ← Category.assoc, ht p, hintegral p]
    · rw [Functor.map_zsmul, Preadditive.comp_zsmul, presEvalSm_spec]
  let D := fun p : Nat.Primes ↦ (dpFunctor m p).obj (constFamily.obj P.R)
  let E := fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P)
  let unit := sec7a2_ratUnitWith m (N : ℚ)⁻¹
  let e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ D) :=
    Limits.Pi.map (f := E) (g := D) t ≫ unit.app (∏ᶜ D)
  have he : e ≫ piComparison (ratCC m) D =
      Limits.Pi.map (f := E) (g := fun p ↦ (ratCC m).obj (D p)) (fun p ↦ presEvalSm p m P) := by
    apply Pi.hom_ext
    intro p
    have hnat : unit.app (∏ᶜ D) ≫ (ratCC m).map (Pi.π D p) =
        Pi.π D p ≫ unit.app (D p) := (unit.naturality (Pi.π D p)).symm
    simp only [e, Category.assoc, piComparison_comp_π, Limits.Pi.map_π, hnat, Limits.Pi.map_π_assoc]
    have hscaled : (N : ℤ) • (Pi.π E p ≫ t p ≫ unit.app (D p)) =
        (N : ℤ) • (Pi.π E p ≫ presEvalSm p m P) := by
      calc
        _ = Pi.π E p ≫ t p ≫ ((N : ℤ) • unit.app (D p)) := by
          simp only [Preadditive.comp_zsmul]
        _ = _ := by
          rw [sec7a2_clear_ratUnitWith m (D p) hN, hclear, Preadditive.comp_zsmul]
    ext r x
    apply sec7a2_tensor_zsmul_injective ((D p).X r) hN
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hscaled r)) x
  have : Mono (piComparison (ratCC m) D) := sec7a2_rat_product_mono m D fun p r ↦ by
    have : Module.IsTorsionFree ℤ (((dFunctor m).obj (constFamily.obj P.R)).X r) :=
      sec7a2_forms_torsionFree (constFamily.obj P.R) m r
    exact sec7a2_completion_torsionFree p
  exact ⟨e, he, fun _ he' ↦ (cancel_mono (piComparison (ratCC m) D)).1 (he'.trans he.symm)⟩

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. The product evaluation `e_P`. -/
def presEvalProd (P : ZPres) :
    (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P)) ⟶ wComplex m (constFamily.obj P.R) :=
  (exists_presEvalProd m P).exists.choose

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. `presEvalProd` has components `e_{p,m,P}`. -/
theorem presEvalProd_spec (P : ZPres) :
    presEvalProd m P ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (constFamily.obj P.R)) =
      Limits.Pi.map fun p ↦ presEvalSm p m P :=
  (exists_presEvalProd m P).exists.choose_spec

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.3), with (ADI 4.2.14). The mapping fiber of
`diag − ev : (D_m(R_S) ⊗ ℚ) ⊕ ∏_p J_{p,m}(P, I_P) → W_m(R_S)` for an evaluation `ev` on the
product (the mapping cocone, as `fiber` on strings). -/
@[expose] def PresFibre (P : 𝒫)
    (ev : (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P.obj)) ⟶
      wComplex m (constFamily.obj P.obj.R)) :=
  CochainComplex.mappingCocone ((extZ m).map
    (biprod.desc (diagW m (constFamily.obj P.obj.R)) (-ev)))

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.3). The arithmetic fiber
`F_m(R, P) = F_m(P, I_P)`, with `ev` the inverse Taylor evaluation `presEvalProd`. -/
@[expose] def presFibre (P : 𝒫) : CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  PresFibre m P (presEvalProd m P.obj)

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569 ("An arrow of `𝒫` gives a map on each entry of the
arithmetic fiber diagram"). The map of sources `(D_m ⊗ ℚ) ⊕ ∏_p J_{p,m}` induced by an arrow:
de Rham functoriality of `R → R'` and the primewise maps. -/
@[expose] def presSourceMap {P P' : 𝒫} (f : P ⟶ P') :
    (ratCC m).obj ((dFunctor m).obj (constFamily.obj P.obj.R)) ⊞
        (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P.obj)) ⟶
      (ratCC m).obj ((dFunctor m).obj (constFamily.obj P'.obj.R)) ⊞
        (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P'.obj)) :=
  biprod.map ((ratCC m).map ((dFunctor m).map (constFamily.map f.hom.base)))
    (Limits.Pi.map fun p ↦ (toSmC m).map (primeMap p m f.hom))

/-- Paper: Complete proof of Lemma A.7.1.3, p. 569. The map `W_m(R_S) → W_m(R'_S)` induced by `R → R'`. -/
@[expose] def presTargetMap {P P' : 𝒫} (f : P ⟶ P') :
    wComplex m (constFamily.obj P.obj.R) ⟶ wComplex m (constFamily.obj P'.obj.R) :=
  (ratCC m).map (Limits.Pi.map fun p ↦ (dpFunctor m p).map (constFamily.map f.hom.base))

section Sec7a2PresEvalNat

private theorem sec7a2_taylorChartInv_rename {n n' : ℕ} (m : ℕ) (κ : Fin n ↪ Fin n') (i : Fin n)
    (b : RmLoc P[n] m) :
    taylorChartInv (Graph.identityChart n') m (κ i) (rmLocMap (MvPolynomial.rename κ) m b) =
      rmLocMap (MvPolynomial.rename κ) m (taylorChartInv (Graph.identityChart n) m i b) := by
  have h1 := LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n') m (κ i)).2
    (rmLocMap (MvPolynomial.rename κ) m (taylorChartInv (Graph.identityChart n) m i b))
  have h2 := LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n) m i).1 b
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  rw [← h1, taylorChart_rename m κ i, h2]

private theorem sec7a2_taylorChartInv_commute {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i j : Fin d) :
    Commute (taylorChartInv g m i) (taylorChartInv g m j) := by
  change taylorChartInv g m i ∘ₗ taylorChartInv g m j = taylorChartInv g m j ∘ₗ taylorChartInv g m i
  ext x
  have hti (y : RmLoc R m) := LinearMap.congr_fun (taylorChart_inv g m i).2 y
  have htj (y : RmLoc R m) := LinearMap.congr_fun (taylorChart_inv g m j).2 y
  have hti' (y : RmLoc R m) := LinearMap.congr_fun (taylorChart_inv g m i).1 y
  have htj' (y : RmLoc R m) := LinearMap.congr_fun (taylorChart_inv g m j).1 y
  have hcomm (y : RmLoc R m) :
      taylorChart g m i (taylorChart g m j y) = taylorChart g m j (taylorChart g m i y) :=
    LinearMap.congr_fun (taylorChart_commute g m i j) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hti htj hti' htj' ⊢
  calc
    taylorChartInv g m i (taylorChartInv g m j x)
      = taylorChartInv g m j (taylorChartInv g m i
          (taylorChart g m i (taylorChart g m j (taylorChartInv g m i (taylorChartInv g m j x))))) := by
        rw [hti, htj]
    _ = taylorChartInv g m j (taylorChartInv g m i
          (taylorChart g m j (taylorChart g m i (taylorChartInv g m i (taylorChartInv g m j x))))) := by
        rw [hcomm]
    _ = taylorChartInv g m j (taylorChartInv g m i x) := by
        rw [hti', htj']

private theorem sec7a2_list_prod_perm {M : Type*} [Monoid M] :
    ∀ {L₁ L₂ : List M}, L₁.Perm L₂ → (∀ x ∈ L₁, ∀ y ∈ L₁, Commute x y) → L₁.prod = L₂.prod := by
  intro L₁ L₂ hperm
  induction hperm with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hc
    rw [List.prod_cons, List.prod_cons, ih fun a ha b hb ↦ hc a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)]
  | swap x y l =>
    intro hc
    simp only [List.prod_cons, ← mul_assoc]
    congr 1
    exact (hc y (List.mem_cons_self ..) x (List.mem_cons_of_mem _ (List.mem_cons_self ..))).eq
  | trans h₁ _ ih₁ ih₂ =>
    intro hc
    exact (ih₁ hc).trans (ih₂ fun a ha b hb ↦ hc a (h₁.mem_iff.2 ha) b (h₁.mem_iff.2 hb))

private theorem sec7a2_taylorSetInv_rename {n n' r : ℕ} (m : ℕ) (κ : Fin n ↪ Fin n')
    (J : Fin r ↪o Fin n) (K₀ : Fin r ↪o Fin n') (σ : Equiv.Perm (Fin r))
    (hJK : ∀ k, κ (J k) = K₀ (σ k)) (b : RmLoc P[n] m) :
    taylorSetInv (Graph.identityChart n') m K₀ (rmLocMap (MvPolynomial.rename κ) m b) =
      rmLocMap (MvPolynomial.rename κ) m (taylorSetInv (Graph.identityChart n) m J b) := by
  have hperm : (List.ofFn fun k ↦ taylorChartInv (Graph.identityChart n') m (K₀ k)).Perm
      (List.ofFn fun k ↦ taylorChartInv (Graph.identityChart n') m (κ (J k))) := by
    have hfin : (List.finRange r).Perm ((List.finRange r).map σ) :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange r)
        ((List.nodup_finRange r).map σ.injective)).2 fun i ↦ by
        simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
        exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hm := hfin.map (fun k ↦ taylorChartInv (Graph.identityChart n') m (K₀ k))
    rw [← List.ofFn_eq_map, List.map_map] at hm
    have hfun : (fun k ↦ taylorChartInv (Graph.identityChart n') m (K₀ k)) ∘ σ =
        (fun k ↦ taylorChartInv (Graph.identityChart n') m (κ (J k))) := by
      funext k; simp only [Function.comp_apply, hJK k]
    rw [hfun, ← List.ofFn_eq_map] at hm
    exact hm
  have hprod : taylorSetInv (Graph.identityChart n') m K₀ =
      (List.ofFn fun k ↦ taylorChartInv (Graph.identityChart n') m (κ (J k))).prod := by
    refine sec7a2_list_prod_perm hperm fun x hx y hy ↦ ?_
    rw [List.mem_ofFn] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact sec7a2_taylorChartInv_commute (Graph.identityChart n') m (K₀ a) (K₀ c)
  rw [hprod, taylorSetInv]
  have hlist : ∀ (L : List (Fin n)) (x : RmLoc P[n] m),
      (L.map fun i ↦ taylorChartInv (Graph.identityChart n') m (κ i)).prod
          (rmLocMap (MvPolynomial.rename κ) m x) =
        rmLocMap (MvPolynomial.rename κ) m
          ((L.map fun i ↦ taylorChartInv (Graph.identityChart n) m i).prod x) := by
    intro L
    induction L with
    | nil => intro x; rfl
    | cons i tl ih =>
      intro x
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
        sec7a2_taylorChartInv_rename m κ i]
  simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using
    hlist ((List.finRange r).map J) b

private theorem sec7a2_presEvalP_nat (p : Nat.Primes) (m : ℕ) {P P' : ZPres} (f : P ⟶ P') :
    primeMap p m f ≫ presEvalP p m P' =
      presEvalP p m P ≫ (resC m).map ((ratCC m).map ((dpFunctor m p).map (constFamily.map f.base))) := by
  have : (resC m).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
  obtain ⟨hP_poly, k₁, -, e₁', he₁', hc₁⟩ := presEvalP_spec p m P
  obtain ⟨hP'_poly, k₂, -, e₂', he₂', hc₂⟩ := presEvalP_spec p m P'
  refine sec7a2_presEval_unique p m P (constFamily.obj P'.R) _ _ ?_ ?_ ?_
  · intro r b J
    obtain ⟨K₀, σ, hσ⟩ := sec7a2_exists_sort (f.vars.injective.comp J.injective)
    have hJK (k : Fin r) : f.vars (J k) = K₀ (σ k) := congrFun hσ k
    have hprime : (primeMap p m f).f r (presPolyForm p m P b J) =
        ((Equiv.Perm.sign σ : ℤ) : S) • presPolyForm p m P' (MvPolynomial.rename f.vars b) K₀ := by
      funext K
      change (((primeMap p m f).f r).hom (presPolyForm p m P b J) : (Fin r ↪o Fin P'.n) → _) K = _
      refine (primeMap_spec p m f r J K _).trans ?_
      change sec7a2_wedgeDet K (f.vars ∘ J) •
          envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m
            (sec7a2_ofHPrec p (P.idealAt p) m (algebraMap _ _ (toSp p _ b))) = _
      have hmap_of : envelopeHPrecMap p (P.idealAt p) f.vars (P'.idealAt p) (idealAt_le_comap p f) m
            (sec7a2_ofHPrec p (P.idealAt p) m (algebraMap _ _ (toSp p _ b))) =
          sec7a2_ofHPrec p (P'.idealAt p) m
            (algebraMap _ _ (toSp p _ (MvPolynomial.rename f.vars b))) := by
        refine Subtype.ext (funext fun a ↦ ?_)
        have hv := sec7a2_envelopeHPrecMap_val p (P.idealAt p) f.vars (P'.idealAt p)
          (idealAt_le_comap p f) m (sec7a2_ofHPrec p (P.idealAt p) m (algebraMap _ _ (toSp p _ b)))
          a (algebraMap _ _ (toSp p _ b)) rfl
        rw [hv, envelopeAlgMap_algebraMap]
        have htoSp : MvPolynomial.rename f.vars (toSp p _ b) =
            toSp p _ (MvPolynomial.rename f.vars b) := by
          have key : ((MvPolynomial.rename (R := Sp p) f.vars).restrictScalars S).comp (toSp p P.n) =
              (toSp p P'.n).comp (MvPolynomial.rename (R := S) f.vars) := by
            refine MvPolynomial.algHom_ext fun i ↦ ?_
            simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, toSp,
              MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, MvPolynomial.rename_X]
          exact congrArg (fun g ↦ g b) key
        rw [htoSp]
        rfl
      rw [hσ, sec7a2_wedgeDet_perm, sec7a2_wedgeDet_orderEmb, hmap_of]
      let c := sec7a2_ofHPrec p (P'.idealAt p) m
        (algebraMap _ _ (toSp p _ (MvPolynomial.rename f.vars b)))
      change (((Equiv.Perm.sign σ : ℤ) : S) * (if K = K₀ then (1 : S) else 0)) • c =
        ((Equiv.Perm.sign σ : ℤ) : S) • (if K = K₀ then c else 0)
      split_ifs with hKK
      · rw [mul_one]
      · rw [mul_zero, zero_smul, smul_zero]
    obtain ⟨-, y, hy⟩ := taylorDenom_clears (Graph.identityChart P.n) m J (rmMk _ m b)
    let y' : Rm P[P'.n] m := rmMap (MvPolynomial.rename f.vars) m y
    have hy' : rmLocOf _ m y' = (taylorDenom m : RmLoc P[P'.n] m) *
        taylorSetInv (Graph.identityChart P'.n) m K₀
          (rmLocOf _ m (rmMk _ m (MvPolynomial.rename f.vars b))) := by
      have h1 := congrArg (rmLocMap (MvPolynomial.rename f.vars) m) hy.symm
      rw [rmLocMap_of, map_mul, map_natCast,
        ← sec7a2_taylorSetInv_rename m f.vars J K₀ σ hJK] at h1
      simpa only [y', rmLocMap_of, rmMap_mk] using h1
    have hLHS : (primeMap p m f ≫ presEvalP p m P').f r (presPolyForm p m P b J) =
        (Equiv.Perm.sign σ : ℤ) • (ratC m).map ((pUnitC m p ((dFunctor m).obj (constFamily.obj P'.R))).f r)
          (presEvalForm m P' K₀ y' ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)) := by
      rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, hprime,
        show (((Equiv.Perm.sign σ : ℤ) : S) • presPolyForm p m P' (MvPolynomial.rename f.vars b) K₀ :
          (primeEntry p m P').X r) =
          (Equiv.Perm.sign σ : ℤ) • presPolyForm p m P' (MvPolynomial.rename f.vars b) K₀ from
          Int.cast_smul_eq_zsmul S _ _,
        map_zsmul, hP'_poly r (MvPolynomial.rename f.vars b) K₀ y' hy']
      rfl
    have hRHS : (presEvalP p m P ≫ (resC m).map ((ratCC m).map ((dpFunctor m p).map (constFamily.map f.base)))).f r
        (presPolyForm p m P b J) =
        (ratC m).map ((pUnitC m p ((dFunctor m).obj (constFamily.obj P'.R))).f r)
          (((dFunctor m).map (constFamily.map f.base)).f r (presEvalForm m P J y) ⊗ₜ[ℤ]
            ((taylorDenom m : ℚ)⁻¹)) := by
      rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, hP_poly r b J y hy.symm]
      let ω : (ratC m).obj (((dFunctor m).obj (constFamily.obj P.R)).X r) :=
        presEvalForm m P J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)
      have hnat : (pUnitC m p ((dFunctor m).obj (constFamily.obj P.R))).f r ≫
          ((dpFunctor m p).map (constFamily.map f.base)).f r =
          ((dFunctor m).map (constFamily.map f.base)).f r ≫
            (pUnitC m p ((dFunctor m).obj (constFamily.obj P'.R))).f r :=
        ModuleCat.hom_ext (LinearMap.ext fun z ↦ AdicCompletion.map_of _ _ z)
      have hrat := congrArg (fun g : (ratC m).obj (((dFunctor m).obj (constFamily.obj P.R)).X r) ⟶ _ ↦ g ω)
        (((ratC m).map_comp _ _).symm.trans ((congrArg (ratC m).map hnat).trans ((ratC m).map_comp _ _)))
      exact hrat
    have heval : ((dFunctor m).map (constFamily.map f.base)).f r (presEvalForm m P J y) =
        (Equiv.Perm.sign σ : ℤ) • presEvalForm m P' K₀ y' := by
      let aP : P[P.n] →ₐ[S] (constFamily.obj P.R).ring := P.augS
      let aP' : P[P'.n] →ₐ[S] (constFamily.obj P'.R).ring := P'.augS
      have hd := dMap_spec m (toAlg (constFamily.map f.base)) r
        (rmMap aP m y) (fun k ↦ rmMap aP m (rmMk _ m (MvPolynomial.X (J k))))
      have hrm (z : Rm P[P.n] m) :
          rmMap (toAlg (constFamily.map f.base)) m (rmMap aP m z) =
            rmMap aP' m (rmMap (MvPolynomial.rename f.vars) m z) := by
        obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective z
        change rmMk _ m (toAlg (constFamily.map f.base) (P.augS z₀)) =
          rmMk _ m (P'.augS (MvPolynomial.rename f.vars z₀))
        have hc := congrArg (fun φ ↦ φ z₀) (sec7a2_augS_comp f)
        exact congrArg (rmMk _ m) hc.symm
      have hrmX (k : Fin r) :
          rmMap (toAlg (constFamily.map f.base)) m (rmMap aP m (rmMk _ m (MvPolynomial.X (J k)))) =
            rmMap aP' m (rmMk _ m (MvPolynomial.X (K₀ (σ k)))) := by
        rw [hrm, rmMap_mk, MvPolynomial.rename_X, hJK k]
      have hperm_ι :
          exteriorPower.ιMulti (Rm (constFamily.obj P'.R).ring m) r
            (fun k ↦ KaehlerDifferential.D (Sm m) (Rm (constFamily.obj P'.R).ring m)
              (rmMap aP' m (rmMk _ m (MvPolynomial.X (K₀ (σ k)))))) =
          (Equiv.Perm.sign σ : ℤ) •
            exteriorPower.ιMulti (Rm (constFamily.obj P'.R).ring m) r
              (fun k ↦ KaehlerDifferential.D (Sm m) (Rm (constFamily.obj P'.R).ring m)
                (rmMap aP' m (rmMk _ m (MvPolynomial.X (K₀ k))))) := by
        simpa only [Units.smul_def, Function.comp_def] using
          (exteriorPower.ιMulti (Rm (constFamily.obj P'.R).ring m) r).map_perm
            (fun k ↦ KaehlerDifferential.D (Sm m) (Rm (constFamily.obj P'.R).ring m)
              (rmMap aP' m (rmMk _ m (MvPolynomial.X (K₀ k))))) σ
      change (dMap m (toAlg (constFamily.map f.base))).f r _ = _
      refine hd.trans ?_
      change rmMap (toAlg (constFamily.map f.base)) m (rmMap aP m y) •
          exteriorPower.ιMulti (Rm (constFamily.obj P'.R).ring m) r
            (fun j ↦ KaehlerDifferential.D (Sm m) (Rm (constFamily.obj P'.R).ring m)
              (rmMap (toAlg (constFamily.map f.base)) m (rmMap aP m (rmMk _ m (MvPolynomial.X (J j)))))) = _
      simp only [hrmX, hrm]
      rw [hperm_ι, smul_comm]
      rfl
    rw [hLHS, hRHS, heval]
    let ω' : (ratC m).obj (((dFunctor m).obj (constFamily.obj P'.R)).X r) :=
      presEvalForm m P' K₀ y' ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹)
    have htmul : ((Equiv.Perm.sign σ : ℤ) • presEvalForm m P' K₀ y') ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹) =
        (Equiv.Perm.sign σ : ℤ) • ω' :=
      TensorProduct.smul_tmul' (Equiv.Perm.sign σ : ℤ) _ _
    change (Equiv.Perm.sign σ : ℤ) • ((ratC m).map _).hom ω' =
      ((ratC m).map _).hom (((Equiv.Perm.sign σ : ℤ) • presEvalForm m P' K₀ y') ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))
    rw [htmul, map_zsmul]
  · refine ⟨k₂, primeMap p m f ≫ e₂', ?_, fun n ↦ ?_⟩
    · have h : ((p.val ^ k₂ : ℕ) : ℤ) • (primeMap p m f ≫ presEvalP p m P') =
          primeMap p m f ≫ (((p.val ^ k₂ : ℕ) : ℤ) • presEvalP p m P') :=
        (Preadditive.comp_zsmul _ _ _).symm
      rw [h, he₂', Category.assoc]
    · obtain ⟨a, ha⟩ := hc₂ n
      refine ⟨a, fun r x hx ↦ ha r ((primeMap p m f).f r x) fun K ↦ ?_⟩
      change (hPrecToRect p (P'.idealAt p) m a).toAddMonoidHom
        ((((primeMap p m f).f r).hom x : (Fin r ↪o Fin P'.n) → _) K) = 0
      rw [sec7a2_primeMap_apply, map_sum]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      change hPrecToRect p (P'.idealAt p) m a (sec7a2_wedgeDet K (f.vars ∘ J) •
        envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m ((x : (Fin r ↪o Fin P.n) → _) J)) = 0
      rw [Algebra.smul_def, map_mul, envelopeHPrecMap_proj, hx J, map_zero, mul_zero]
  · refine ⟨k₁, e₁' ≫ (resC m).map ((dpFunctor m p).map (constFamily.map f.base)), ?_, fun n ↦ ?_⟩
    · have h : ((p.val ^ k₁ : ℕ) : ℤ) •
          (presEvalP p m P ≫ (resC m).map ((ratCC m).map ((dpFunctor m p).map (constFamily.map f.base)))) =
          (((p.val ^ k₁ : ℕ) : ℤ) • presEvalP p m P) ≫
            (resC m).map ((ratCC m).map ((dpFunctor m p).map (constFamily.map f.base))) :=
        (Preadditive.zsmul_comp _ _ _).symm
      rw [h, he₁', Category.assoc, Category.assoc, ← (resC m).map_comp, ← (resC m).map_comp]
      congr 2
    · obtain ⟨a, ha⟩ := hc₁ n
      refine ⟨a, fun r x hx ↦ ?_⟩
      exact (AdicCompletion.map_val_apply (Ideal.span {((p.val : ℕ) : Sm m)})
        (((dFunctor m).map (constFamily.map f.base)).f r).hom (e₁'.f r x)).trans
        (by rw [ha r x hx, map_zero])

end Sec7a2PresEvalNat

section Sec7a2FibreFunctor

private theorem sec7a2_pUnitC_naturality (m : ℕ) (p : Nat.Primes)
    {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : K ⟶ L) :
    pUnitC m p K ≫ ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map φ = φ ≫ pUnitC m p L := by
  ext r : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ AdicCompletion.map_of _ _ x)

private theorem sec7a2_lift_map {m : ℕ} {X Y : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    {A B : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (u : ∀ p, A ⟶ X p) (v : ∀ p, B ⟶ Y p)
    (g : ∀ p, X p ⟶ Y p) (φ : A ⟶ B) (h : ∀ p, u p ≫ g p = φ ≫ v p) :
    (ratCC m).map (Pi.lift u) ≫ (ratCC m).map (Limits.Pi.map g) =
      (ratCC m).map φ ≫ (ratCC m).map (Pi.lift v) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  refine Pi.hom_ext _ _ fun p ↦ ?_
  simp [h]

private theorem sec7a2_transpose_natural (m : ℕ) {K K' : CochainComplex (ModuleCat.{0} S) ℕ}
    {L L' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : K ⟶ K') (ψ : L ⟶ L')
    (e : (toSmC m).obj K ⟶ L) (e' : (toSmC m).obj K' ⟶ L') (g : K ⟶ (resC m).obj L)
    (g' : K' ⟶ (resC m).obj L') (he : toSmUnitC m K ≫ (resC m).map e = g)
    (he' : toSmUnitC m K' ≫ (resC m).map e' = g') (hg : φ ≫ g' = g ≫ (resC m).map ψ) :
    (toSmC m).map φ ≫ e' = e ≫ ψ := by
  have hnat : toSmUnitC m K ≫ (resC m).map ((toSmC m).map φ) = φ ≫ toSmUnitC m K' := by
    ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality
      (φ.f r)).symm
  refine (sec7a2_transpose_unique m _ _ (φ ≫ g')).unique ?_ ?_
  · rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hnat, Category.assoc, he']
  · rw [CategoryTheory.Functor.map_comp, ← Category.assoc, he, hg]

private theorem sec7a2_prod_cancel {m : ℕ}
    {X Y E E' : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ X)) (e' : ∏ᶜ E' ⟶ (ratCC m).obj (∏ᶜ Y))
    (g : ∀ p, X p ⟶ Y p) (b : ∀ p, E p ⟶ E' p) (s : ∀ p, E p ⟶ (ratCC m).obj (X p))
    (s' : ∀ p, E' p ⟶ (ratCC m).obj (Y p))
    (he : e ≫ piComparison (ratCC m) X = Limits.Pi.map s)
    (he' : e' ≫ piComparison (ratCC m) Y = Limits.Pi.map s')
    (hs : ∀ p, b p ≫ s' p = s p ≫ (ratCC m).map (g p))
    (hmono : Mono (piComparison (ratCC m) Y)) :
    e ≫ (ratCC m).map (Limits.Pi.map g) = Limits.Pi.map b ≫ e' := by
  have hnat : (ratCC m).map (Limits.Pi.map g) ≫ piComparison (ratCC m) Y =
      piComparison (ratCC m) X ≫ Limits.Pi.map fun p ↦ (ratCC m).map (g p) := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π, piComparison_comp_π_assoc,
      ← CategoryTheory.Functor.map_comp]
  rw [← cancel_mono (piComparison (ratCC m) Y), Category.assoc, Category.assoc, hnat, he',
    ← Category.assoc, he, Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
  exact congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ (hs p).symm)

private theorem sec7a2_biprod_square {m : ℕ} {A A' E E' W W' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (d : A ⟶ W) (d' : A' ⟶ W') (e : E ⟶ W) (e' : E' ⟶ W') (a : A ⟶ A') (b : E ⟶ E') (w : W ⟶ W')
    (h1 : d ≫ w = a ≫ d') (h2 : e ≫ w = b ≫ e') :
    (extZ m).map (biprod.desc d (-e)) ≫ (extZ m).map w =
      (extZ m).map (biprod.map a b) ≫ (extZ m).map (biprod.desc d' (-e')) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
      biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, Preadditive.neg_comp,
      Preadditive.comp_neg, h1, h2]

private theorem sec7a2_presFiberMap_comm (m : ℕ) {P P' : 𝒫} (f : P ⟶ P') :
    (extZ m).map (biprod.desc (diagW m (constFamily.obj P.obj.R)) (-presEvalProd m P.obj)) ≫
        (extZ m).map (presTargetMap m f) =
      (extZ m).map (presSourceMap m f) ≫
        (extZ m).map (biprod.desc (diagW m (constFamily.obj P'.obj.R)) (-presEvalProd m P'.obj)) := by
  have hmono : Mono (piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (constFamily.obj P'.obj.R))) :=
    sec7a2_rat_product_mono m _ fun p r ↦ by
      have : Module.IsTorsionFree ℤ (((dFunctor m).obj (constFamily.obj P'.obj.R)).X r) :=
        sec7a2_forms_torsionFree (constFamily.obj P'.obj.R) m r
      exact sec7a2_completion_torsionFree p
  exact sec7a2_biprod_square _ _ _ _ _ _ _
    (sec7a2_lift_map _ _ _ _ fun p ↦
      sec7a2_pUnitC_naturality m p ((dFunctor m).map (constFamily.map f.hom.base)))
    (sec7a2_prod_cancel _ _ _ _ _ _ (presEvalProd_spec m P.obj) (presEvalProd_spec m P'.obj)
      (fun p ↦ sec7a2_transpose_natural m (primeMap p m f.hom)
        ((ratCC m).map ((dpFunctor m p).map (constFamily.map f.hom.base)))
        (presEvalSm p m P.obj) (presEvalSm p m P'.obj) _ _
        (presEvalSm_spec p m P.obj) (presEvalSm_spec p m P'.obj)
        (sec7a2_presEvalP_nat p m f.hom))
      hmono)

private theorem sec7a2_cone_map_congr {m : ℕ} {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm =
      CochainComplex.mappingCone.map φ₁ φ₂ a' b' comm' := by
  subst ha hb
  rfl

private theorem sec7a2_presSourceMap_id (m : ℕ) (P : 𝒫) : presSourceMap m (𝟙 P) = 𝟙 _ := by
  have h1 : (ratCC m).map ((dFunctor m).map (constFamily.map (𝟙 P : P ⟶ P).hom.base)) = 𝟙 _ := by
    change (ratCC m).map ((dFunctor m).map (constFamily.map (𝟙 P.obj.R))) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have h2 : (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (primeMap p m (𝟙 P : P ⟶ P).hom)) =
      𝟙 _ :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦
      (congrArg (toSmC m).map ((primeMap_functorial p m).1 P.obj)).trans ((toSmC m).map_id _))).trans
      Limits.Pi.map_id
  exact (congrArg₂ biprod.map h1 h2).trans (by apply biprod.hom_ext' <;> simp)

private theorem sec7a2_presTargetMap_id (m : ℕ) (P : 𝒫) : presTargetMap m (𝟙 P) = 𝟙 _ := by
  have h : (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (constFamily.map (𝟙 P : P ⟶ P).hom.base)) =
      𝟙 _ :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ by
      change (dpFunctor m p).map (constFamily.map (𝟙 P.obj.R)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])).trans Limits.Pi.map_id
  exact (congrArg (ratCC m).map h).trans ((ratCC m).map_id _)

private theorem sec7a2_presSourceMap_comp (m : ℕ) {P P' P'' : 𝒫} (f : P ⟶ P') (g : P' ⟶ P'') :
    presSourceMap m (f ≫ g) = presSourceMap m f ≫ presSourceMap m g := by
  have h1 : (ratCC m).map ((dFunctor m).map (constFamily.map (f ≫ g).hom.base)) =
      (ratCC m).map ((dFunctor m).map (constFamily.map f.hom.base)) ≫
        (ratCC m).map ((dFunctor m).map (constFamily.map g.hom.base)) := by
    change (ratCC m).map ((dFunctor m).map (constFamily.map (f.hom.base ≫ g.hom.base))) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have h2 : (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (primeMap p m (f ≫ g).hom)) =
      (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (primeMap p m f.hom)) ≫
        (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (primeMap p m g.hom)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦
      (congrArg (toSmC m).map ((primeMap_functorial p m).2 f.hom g.hom)).trans
        ((toSmC m).map_comp _ _))).trans (Limits.Pi.map_comp_map _ _).symm
  exact (congrArg₂ biprod.map h1 h2).trans (by apply biprod.hom_ext' <;> simp [presSourceMap])

private theorem sec7a2_presTargetMap_comp (m : ℕ) {P P' P'' : 𝒫} (f : P ⟶ P') (g : P' ⟶ P'') :
    presTargetMap m (f ≫ g) = presTargetMap m f ≫ presTargetMap m g := by
  have h : (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (constFamily.map (f ≫ g).hom.base)) =
      (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (constFamily.map f.hom.base)) ≫
        (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (constFamily.map g.hom.base)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ by
      change (dpFunctor m p).map (constFamily.map (f.hom.base ≫ g.hom.base)) = _
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp])).trans
      (Limits.Pi.map_comp_map _ _).symm
  exact (congrArg (ratCC m).map h).trans ((ratCC m).map_comp _ _)

open CochainComplex HomComplex in
private theorem sec7a2_cocone_map_fst {m : ℕ} {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
        (mappingCone.map φ₁ φ₂ a b comm) ≫ mappingCocone.fst φ₂ =
      mappingCocone.fst φ₁ ≫ a := by
  ext p : 1
  have hf : ∀ {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (φ : K ⟶ L),
      (mappingCocone.fst φ).f p = (mappingCone.fst φ).1.v (p + -1) p (by lia) := by
    intro K L φ
    simp only [mappingCocone.fst, Int.reduceNeg, HomologicalComplex.neg_f_apply,
      shiftFunctor_obj_X', Cocycle.homOf_f, Cocycle.leftShift_coe,
      Cochain.leftShift_v (n := 1) _ _ _ _ _ p _ (p + -1) (by lia), shiftFunctor_obj_X, mul_zero,
      Int.reduceSub, mul_neg, neg_mul, one_mul, neg_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, EuclideanDomain.div_self, zero_add, Int.negOnePow_one,
      shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
      Units.neg_smul, one_smul]
    rfl
  change (mappingCone.map φ₁ φ₂ a b comm).f (p + -1) ≫ (mappingCocone.fst φ₂).f p =
    (mappingCocone.fst φ₁).f p ≫ a.f p
  rw [hf φ₁, hf φ₂]
  apply mappingCone.ext_from φ₁ p (p + -1) (by lia)
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_fst_v,
      Category.comp_id]
    exact (mappingCone.inl_v_fst_v_assoc φ₁ p (p + -1) (by lia) (a.f p)).symm
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_fst_v, comp_zero]
    exact ((mappingCone.inr_f_fst_v_assoc φ₁ (p + -1) p (by lia) (a.f p)).trans zero_comp).symm

open CochainComplex HomComplex in
private theorem sec7a2_cocone_map_snd {m : ℕ} {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    (Cochain.ofHom ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
        (mappingCone.map φ₁ φ₂ a b comm) : mappingCocone φ₁ ⟶ mappingCocone φ₂)).comp
        (mappingCocone.snd φ₂) (zero_add (-1)) =
      (mappingCocone.snd φ₁).comp (Cochain.ofHom b) (add_zero (-1)) := by
  let g : mappingCocone φ₁ ⟶ mappingCocone φ₂ :=
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
      (mappingCone.map φ₁ φ₂ a b comm)
  change (Cochain.ofHom g).comp (mappingCocone.snd φ₂) (zero_add (-1)) = _
  ext p q hpq : 1
  obtain rfl : q = p + -1 := by lia
  have hs : ∀ {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℤ} (φ : K ⟶ L),
      (mappingCocone.snd φ).v p (p + -1) rfl = (mappingCone.snd φ).v (p + -1) (p + -1) (add_zero _) := by
    intro K L φ
    dsimp only [mappingCocone.snd, mappingCocone]
    rw [Cochain.leftShift_v _ (-1) (-1) (zero_add (-1)) p (p + -1) rfl (p + -1) (add_zero (p + -1))]
    simp [Int.negOnePow_even 2 ⟨1, rfl⟩]
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  change (mappingCone.map φ₁ φ₂ a b comm).f (p + -1) ≫ (mappingCocone.snd φ₂).v p (p + -1) rfl =
    (mappingCocone.snd φ₁).v p (p + -1) rfl ≫ b.f (p + -1)
  rw [hs φ₁, hs φ₂]
  apply mappingCone.ext_from φ₁ p (p + -1) (by lia)
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc, mappingCone.inl_v_snd_v,
      comp_zero]
    exact ((mappingCone.inl_v_snd_v_assoc φ₁ p (p + -1) (by lia) (b.f (p + -1))).trans zero_comp).symm
  · simp only [Int.reduceNeg, mappingCone.map, mappingCone.inr_f_desc_f_assoc,
      HomologicalComplex.comp_f, Category.assoc, mappingCone.inr_f_snd_v, Category.comp_id]
    exact (mappingCone.inr_f_snd_v_assoc φ₁ (p + -1) (b.f (p + -1))).symm

end Sec7a2FibreFunctor

/-- Paper: Complete Lemma A.7.1.3, p. 569 ("The arithmetic fiber `F_m` of (A.7.1.3) is functorial on `𝒫`"), with
its proof (the evaluations commute with the arrows by (4.2.19) and the commuting square of
augmentations). There is a functor `F_m : 𝒫 → Ch(S_m)` with `F_m(P) ≅ F_m(P, I_P)` whose maps are
the maps of mapping fibers induced by `presSourceMap` on the source (first projection `fst`) and by
`presTargetMap` on the target (the degree `−1` component `snd`). -/
theorem exists_presFibreFunctor :
    ∃ (F : 𝒫 ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (ι : ∀ P, F.obj P ≅ presFibre m P),
      ∀ {P P' : 𝒫} (f : P ⟶ P'),
        (ι P).inv ≫ F.map f ≫ (ι P').hom ≫ CochainComplex.mappingCocone.fst _ =
          CochainComplex.mappingCocone.fst _ ≫ (extZ m).map (presSourceMap m f) ∧
        (CochainComplex.HomComplex.Cochain.ofHom ((ι P).inv ≫ F.map f ≫ (ι P').hom)).comp
            (CochainComplex.mappingCocone.snd _) (zero_add (-1)) =
          (CochainComplex.mappingCocone.snd _).comp
            (CochainComplex.HomComplex.Cochain.ofHom ((extZ m).map (presTargetMap m f)))
            (add_zero (-1)) := by
  let F : 𝒫 ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
    { obj := fun P ↦ presFibre m P
      map := fun f ↦ (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
        ((extZ m).map (presSourceMap m f)) ((extZ m).map (presTargetMap m f))
        (sec7a2_presFiberMap_comm m f))
      map_id := fun P ↦ by
        have ha : (extZ m).map (presSourceMap m (𝟙 P)) = 𝟙 _ :=
          (congrArg (extZ m).map (sec7a2_presSourceMap_id m P)).trans ((extZ m).map_id _)
        have hb : (extZ m).map (presTargetMap m (𝟙 P)) = 𝟙 _ :=
          (congrArg (extZ m).map (sec7a2_presTargetMap_id m P)).trans ((extZ m).map_id _)
        have h := CochainComplex.mappingCone.map_id
          ((extZ m).map (biprod.desc (diagW m (constFamily.obj P.obj.R)) (-presEvalProd m P.obj)))
        exact (congrArg (shiftFunctor _ (-1 : ℤ)).map
          ((sec7a2_cone_map_congr _ _ ha hb _ _).trans h)).trans ((shiftFunctor _ (-1 : ℤ)).map_id _)
      map_comp := fun f g ↦ by
        have ha : (extZ m).map (presSourceMap m (f ≫ g)) =
            (extZ m).map (presSourceMap m f) ≫ (extZ m).map (presSourceMap m g) :=
          (congrArg (extZ m).map (sec7a2_presSourceMap_comp m f g)).trans ((extZ m).map_comp _ _)
        have hb : (extZ m).map (presTargetMap m (f ≫ g)) =
            (extZ m).map (presTargetMap m f) ≫ (extZ m).map (presTargetMap m g) :=
          (congrArg (extZ m).map (sec7a2_presTargetMap_comp m f g)).trans ((extZ m).map_comp _ _)
        have h := CochainComplex.mappingCone.map_comp _ _ _ _ _ (sec7a2_presFiberMap_comm m f)
          _ _ (sec7a2_presFiberMap_comm m g)
        exact (congrArg (shiftFunctor _ (-1 : ℤ)).map
          ((sec7a2_cone_map_congr _ _ ha hb _ _).trans h)).trans ((shiftFunctor _ (-1 : ℤ)).map_comp _ _) }
  refine ⟨F, fun P ↦ Iso.refl (presFibre m P), fun f ↦ ?_⟩
  simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  exact ⟨sec7a2_cocone_map_fst _ _ _ _ (sec7a2_presFiberMap_comm m f),
    sec7a2_cocone_map_snd _ _ _ _ (sec7a2_presFiberMap_comm m f)⟩

/-- Paper: Complete Lemma A.7.1.3, p. 569. The functor `F_m : 𝒫 → Ch(S_m)`. -/
def presFibreFunctor : 𝒫 ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  (exists_presFibreFunctor m).choose

/-- Paper: Complete Lemma A.7.1.3, p. 569. Characterizing lemma of `presFibreFunctor`. -/
theorem presFibreFunctor_spec :
    ∃ ι : ∀ P, (presFibreFunctor m).obj P ≅ presFibre m P,
      ∀ {P P' : 𝒫} (f : P ⟶ P'),
        (ι P).inv ≫ (presFibreFunctor m).map f ≫ (ι P').hom ≫ CochainComplex.mappingCocone.fst _ =
          CochainComplex.mappingCocone.fst _ ≫ (extZ m).map (presSourceMap m f) ∧
        (CochainComplex.HomComplex.Cochain.ofHom
            ((ι P).inv ≫ (presFibreFunctor m).map f ≫ (ι P').hom)).comp
            (CochainComplex.mappingCocone.snd _) (zero_add (-1)) =
          (CochainComplex.mappingCocone.snd _).comp
            (CochainComplex.HomComplex.Cochain.ofHom ((extZ m).map (presTargetMap m f)))
            (add_zero (-1)) :=
  (exists_presFibreFunctor m).choose_spec

section Sec7a2QuasiIsoFibre

private theorem sec7a2_isIso_toSmUnitC_primeEntry (p : Nat.Primes) (m : ℕ) (P : ZPres) :
    IsIso (toSmUnitC m (primeEntry p m P)) := by
  have hcomp (r : ℕ) : IsIso ((toSmUnitC m (primeEntry p m P)).f r) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let M : ModuleCat.{0} S := (primeEntry p m P).X r
    have hhm : ∀ x : M, (h ^ m : S) • x = 0 := fun x ↦ by
      funext J
      change (h ^ m : S) • ((x : (Fin r ↪o Fin P.n) → _) J) = 0
      rw [Algebra.smul_def]
      have h0 : algebraMap S (envelopeHPrec p (P.idealAt p) m) (h ^ m) = 0 := by
        refine Subtype.ext (funext fun a ↦ ?_)
        change Ideal.Quotient.mk (rectIdeal p (envelopeAlg p (P.idealAt p)) a m)
          (algebraMap S (envelopeAlg p (P.idealAt p)) (h ^ m)) = 0
        rw [map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [h0, zero_mul]
    let I : Ideal S := Ideal.span {h ^ m}
    have hbot : (I • (⊤ : Submodule S M)) = ⊥ := by
      rw [eq_bot_iff, Submodule.smul_le]
      intro s hs x _
      rw [Submodule.mem_bot]
      rw [Ideal.mem_span_singleton] at hs
      obtain ⟨c, rfl⟩ := hs
      rw [mul_comm, mul_smul, hhm x, smul_zero]
    let e : Sm m ⊗[S] M ≃ₗ[S] M :=
      (TensorProduct.quotTensorEquivQuotSMul M I).trans
        ((Submodule.quotEquivOfEq _ ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
    have he (x : M) : e ((toSmUnitC m (primeEntry p m P)).f r x) = x := by
      change (Submodule.quotEquivOfEqBot ⊥ rfl)
        ((Submodule.quotEquivOfEq _ ⊥ hbot)
          ((TensorProduct.quotTensorEquivQuotSMul M I) ((1 : S ⧸ I) ⊗ₜ[S] x))) = x
      rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk]
      rfl
    have hu : ⇑((toSmUnitC m (primeEntry p m P)).f r) = ⇑e.symm := funext fun x ↦
      e.injective ((he x).trans (e.apply_symm_apply x).symm)
    exact hu ▸ e.symm.bijective
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem sec7a2_quasiIso_toSmC_primeMap (p : Nat.Primes) (m : ℕ) {P P' : 𝒫} (f : P ⟶ P')
    (hR : P.obj.R = P'.obj.R) (hf : f.hom.base = eqToHom hR) :
    QuasiIso ((toSmC m).map (primeMap p m f.hom)) := by
  have hq : QuasiIso (primeMap p m f.hom) := quasiIso_primeMap p m f hR hf
  have h1 : IsIso (toSmUnitC m (primeEntry p m P.obj)) :=
    sec7a2_isIso_toSmUnitC_primeEntry p m P.obj
  have h2 : IsIso (toSmUnitC m (primeEntry p m P'.obj)) :=
    sec7a2_isIso_toSmUnitC_primeEntry p m P'.obj
  have hcomm : toSmUnitC m (primeEntry p m P.obj) ≫
      (resC m).map ((toSmC m).map (primeMap p m f.hom)) =
      primeMap p m f.hom ≫ toSmUnitC m (primeEntry p m P'.obj) := by
    ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality
      ((primeMap p m f.hom).f r)).symm
  have hres : QuasiIso ((resC m).map ((toSmC m).map (primeMap p m f.hom))) := by
    rw [← quasiIso_iff_comp_left (toSmUnitC m (primeEntry p m P.obj)) _, hcomm]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap S (Sm m)))).1 hres

private theorem sec7a2_shortComplex_homology_repr {m : ℕ}
    (T : ShortComplex (ModuleCat.{0} (Sm m))) (z : T.homology) :
    ∃ (x : T.X₂) (hx : x ∈ LinearMap.ker T.g.hom),
      T.homologyπ (T.moduleCatCyclesIso.inv ⟨x, hx⟩) = z := by
  have hsurj : Function.Surjective T.homologyπ := (ModuleCat.epi_iff_surjective T.homologyπ).1 inferInstance
  obtain ⟨c, rfl⟩ := hsurj z
  let y := T.moduleCatCyclesIso.hom c
  refine ⟨y.1, y.2, ?_⟩
  change T.homologyπ ((T.moduleCatCyclesIso.hom ≫ T.moduleCatCyclesIso.inv) c) = _
  rw [Iso.hom_inv_id, ModuleCat.id_apply]

private theorem sec7a2_shortComplex_homology_eq_zero_iff {m : ℕ}
    (T : ShortComplex (ModuleCat.{0} (Sm m))) (x : T.X₂) (hx : x ∈ LinearMap.ker T.g.hom) :
    T.homologyπ (T.moduleCatCyclesIso.inv ⟨x, hx⟩) = 0 ↔ ∃ w : T.X₁, T.f w = x := by
  constructor
  · intro h0
    have h1 := congrArg (fun u ↦ T.moduleCatHomologyIso.hom u) h0
    rw [map_zero, ← ModuleCat.comp_apply, ShortComplex.π_moduleCatCyclesIso_hom,
      ModuleCat.comp_apply, Iso.inv_hom_id_apply] at h1
    change (LinearMap.range T.moduleCatToCycles).mkQ ⟨x, hx⟩ = 0 at h1
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨w, hw⟩ := h1
    exact ⟨w, congrArg Subtype.val hw⟩
  · rintro ⟨w, hw⟩
    apply (ModuleCat.mono_iff_injective T.moduleCatHomologyIso.hom).1 inferInstance
    rw [map_zero, ← ModuleCat.comp_apply, ShortComplex.π_moduleCatCyclesIso_hom,
      ModuleCat.comp_apply, Iso.inv_hom_id_apply]
    change (LinearMap.range T.moduleCatToCycles).mkQ ⟨x, hx⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨w, Subtype.ext hw⟩

private theorem sec7a2_shortComplex_homologyMap_mk {m : ℕ}
    {T₁ T₂ : ShortComplex (ModuleCat.{0} (Sm m))} (u : T₁ ⟶ T₂)
    (x : T₁.X₂) (hx : x ∈ LinearMap.ker T₁.g.hom)
    (hx' : u.τ₂ x ∈ LinearMap.ker T₂.g.hom) :
    ShortComplex.homologyMap u (T₁.homologyπ (T₁.moduleCatCyclesIso.inv ⟨x, hx⟩)) =
      T₂.homologyπ (T₂.moduleCatCyclesIso.inv ⟨u.τ₂ x, hx'⟩) := by
  rw [← ModuleCat.comp_apply, ShortComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective T₂.iCycles).1 inferInstance
  rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
    ← ModuleCat.comp_apply T₁.moduleCatCyclesIso.inv T₁.iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles,
    ← ModuleCat.comp_apply T₂.moduleCatCyclesIso.inv T₂.iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

private theorem sec7a2_isIso_piComparison_homology (m : ℕ)
    (K : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (i : ℕ) :
    IsIso (piComparison (HomologicalComplex.homologyFunctor (ModuleCat.{0} (Sm m)) (.up ℕ) i) K) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} (Sm m)) (.up ℕ) i
  let eH := ModuleCat.piIsoPi (fun p : Nat.Primes ↦ (K p).homology i)
  suffices hbij : Function.Bijective (piComparison H K ≫ eH.hom) by
    have : IsIso (piComparison H K ≫ eH.hom) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
    exact IsIso.of_isIso_comp_right (piComparison H K) eH.hom
  have happly (z : (∏ᶜ K).homology i) (p : Nat.Primes) :
      ((piComparison H K ≫ eH.hom) z : ∀ q, (K q).homology i) p =
        HomologicalComplex.homologyMap (Pi.π K p) i z := by
    have hp : (piComparison H K ≫ eH.hom) ≫ ModuleCat.ofHom (LinearMap.proj p) =
        H.map (Pi.π K p) := by
      rw [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype]
      exact piComparison_comp_π H K p
    exact congrArg (fun g : (∏ᶜ K).homology i ⟶ (K p).homology i ↦ g z) hp
  let eX (j : ℕ) : (∏ᶜ K).X j ≅ ModuleCat.of (Sm m) (∀ p, (K p).X j) :=
    asIso (piComparison (HomologicalComplex.eval (ModuleCat.{0} (Sm m)) (.up ℕ) j) K) ≪≫
      ModuleCat.piIsoPi (fun p ↦ (K p).X j)
  have heX_inv (j : ℕ) (v : ∀ p, (K p).X j) (p : Nat.Primes) :
      (Pi.π K p).f j ((eX j).inv v) = v p := by
    have hp : (eX j).hom ≫ ModuleCat.ofHom (LinearMap.proj p) = (Pi.π K p).f j := by
      change piComparison (HomologicalComplex.eval _ (.up ℕ) j) K ≫
        (ModuleCat.piIsoPi (fun q ↦ (K q).X j)).hom ≫ ModuleCat.ofHom (LinearMap.proj p) = _
      rw [ModuleCat.piIsoPi_hom_ker_subtype]
      exact piComparison_comp_π (HomologicalComplex.eval _ (.up ℕ) j) K p
    have h := congrArg (fun g : (∏ᶜ K).X j ⟶ (K p).X j ↦ g ((eX j).inv v)) hp
    rw [ModuleCat.comp_apply, Iso.inv_hom_id_apply] at h
    exact h.symm
  let T := (∏ᶜ K).sc i
  let Tp (p : Nat.Primes) := (K p).sc i
  let u (p : Nat.Primes) : T ⟶ Tp p :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} (Sm m)) (.up ℕ) i).map (Pi.π K p)
  constructor
  · apply (injective_iff_map_eq_zero (piComparison H K ≫ eH.hom).hom).2
    intro z hz
    obtain ⟨x, hx, rfl⟩ := sec7a2_shortComplex_homology_repr T z
    rw [sec7a2_shortComplex_homology_eq_zero_iff]
    have hzp (p : Nat.Primes) :
        ∃ w : (Tp p).X₁, (Tp p).f w = (u p).τ₂ x := by
      have hx' : (u p).τ₂ x ∈ LinearMap.ker (Tp p).g.hom := by
        rw [LinearMap.mem_ker]
        have hc := congrArg (fun g : T.X₂ ⟶ (Tp p).X₃ ↦ g x) (u p).comm₂₃
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply, LinearMap.mem_ker.mp hx, map_zero] at hc
        exact hc
      rw [← sec7a2_shortComplex_homology_eq_zero_iff (Tp p) ((u p).τ₂ x) hx',
        ← sec7a2_shortComplex_homologyMap_mk (u p) x hx hx']
      have hp := congrFun hz p
      rw [Pi.zero_apply] at hp
      exact (happly _ p).symm.trans hp
    choose w hw using hzp
    refine ⟨(eX ((ComplexShape.up ℕ).prev i)).inv w, ?_⟩
    have hsub : T.f ((eX ((ComplexShape.up ℕ).prev i)).inv w) - x = 0 := by
      refine sec7a2_product_degree_jointly_injective m i K _ fun p ↦ ?_
      rw [map_sub, sub_eq_zero]
      change (u p).τ₂ (T.f ((eX ((ComplexShape.up ℕ).prev i)).inv w)) = (u p).τ₂ x
      rw [← ModuleCat.comp_apply, ← (u p).comm₁₂, ModuleCat.comp_apply,
        show (u p).τ₁ ((eX ((ComplexShape.up ℕ).prev i)).inv w) = w p from heX_inv _ w p, hw p]
    exact sub_eq_zero.mp hsub
  · intro c
    have hc (p : Nat.Primes) := sec7a2_shortComplex_homology_repr (Tp p) (c p)
    choose x hx hxc using hc
    let x' : T.X₂ := (eX i).inv x
    have hx' : x' ∈ LinearMap.ker T.g.hom := by
      rw [LinearMap.mem_ker]
      refine sec7a2_product_degree_jointly_injective m ((ComplexShape.up ℕ).next i) K _ fun p ↦ ?_
      change (u p).τ₃ (T.g x') = 0
      rw [← ModuleCat.comp_apply, ← (u p).comm₂₃, ModuleCat.comp_apply,
        show (u p).τ₂ x' = x p from heX_inv i x p]
      exact LinearMap.mem_ker.mp (hx p)
    refine ⟨T.homologyπ (T.moduleCatCyclesIso.inv ⟨x', hx'⟩), funext fun p ↦ ?_⟩
    rw [happly]
    have hxp : (u p).τ₂ x' = x p := heX_inv i x p
    have hx'p : (u p).τ₂ x' ∈ LinearMap.ker (Tp p).g.hom := hxp ▸ hx p
    refine (sec7a2_shortComplex_homologyMap_mk (u p) x' hx' hx'p).trans ?_
    have hsub : (⟨(u p).τ₂ x', hx'p⟩ : LinearMap.ker (Tp p).g.hom) = ⟨x p, hx p⟩ := Subtype.ext hxp
    rw [hsub]
    exact hxc p

private theorem sec7a2_quasiIso_pi_map (m : ℕ)
    {K L : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (g : ∀ p, K p ⟶ L p) (hg : ∀ p, QuasiIso (g p)) :
    QuasiIso (Limits.Pi.map g) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} (Sm m)) (.up ℕ) i
  have hgp (p : Nat.Primes) : IsIso (H.map (g p)) :=
    (quasiIsoAt_iff_isIso_homologyMap (g p) i).1 ((hg p).quasiIsoAt i)
  have hK : IsIso (piComparison H K) := sec7a2_isIso_piComparison_homology m K i
  have hL : IsIso (piComparison H L) := sec7a2_isIso_piComparison_homology m L i
  have hnat : H.map (Limits.Pi.map g) ≫ piComparison H L =
      piComparison H K ≫ Limits.Pi.map (fun p ↦ H.map (g p)) := by
    apply Pi.hom_ext
    intro p
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π, piComparison_comp_π_assoc,
      ← H.map_comp]
  have hcomp : IsIso (H.map (Limits.Pi.map g) ≫ piComparison H L) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Pi.map g)) (piComparison H L)

private theorem sec7a2_quasiIso_biprod_map (m : ℕ)
    {A A' B B' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (α : A ⟶ A') (β : B ⟶ B') [QuasiIso α] [QuasiIso β] :
    QuasiIso (biprod.map α β) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} (Sm m)) (.up ℕ) i
  have h1 : IsIso (H.map α) := (quasiIsoAt_iff_isIso_homologyMap α i).1 inferInstance
  have h2 : IsIso (H.map β) := (quasiIsoAt_iff_isIso_homologyMap β i).1 inferInstance
  let ginv : H.obj (A' ⊞ B') ⟶ H.obj (A ⊞ B) :=
    H.map biprod.fst ≫ inv (H.map α) ≫ H.map biprod.inl +
    H.map biprod.snd ≫ inv (H.map β) ≫ H.map biprod.inr
  refine ⟨⟨ginv, ?_, ?_⟩⟩
  · change H.map (biprod.map α β) ≫ ginv = 𝟙 (H.obj (A ⊞ B))
    dsimp only [ginv]
    have hL : H.map (biprod.map α β) ≫ H.map (biprod.fst : A' ⊞ B' ⟶ A') ≫
        inv (H.map α) ≫ H.map (biprod.inl : A ⟶ A ⊞ B) =
        H.map ((biprod.fst : A ⊞ B ⟶ A) ≫ (biprod.inl : A ⟶ A ⊞ B)) := by
      rw [← Category.assoc, ← H.map_comp, biprod.map_fst, H.map_comp,
        Category.assoc, IsIso.hom_inv_id_assoc, ← H.map_comp]
    have hR : H.map (biprod.map α β) ≫ H.map (biprod.snd : A' ⊞ B' ⟶ B') ≫
        inv (H.map β) ≫ H.map (biprod.inr : B ⟶ A ⊞ B) =
        H.map ((biprod.snd : A ⊞ B ⟶ B) ≫ (biprod.inr : B ⟶ A ⊞ B)) := by
      rw [← Category.assoc, ← H.map_comp, biprod.map_snd, H.map_comp,
        Category.assoc, IsIso.hom_inv_id_assoc, ← H.map_comp]
    rw [Preadditive.comp_add, hL, hR, ← H.map_add, biprod.total, H.map_id]
  · change ginv ≫ H.map (biprod.map α β) = 𝟙 (H.obj (A' ⊞ B'))
    dsimp only [ginv]
    have hL : (H.map (biprod.fst : A' ⊞ B' ⟶ A') ≫ inv (H.map α) ≫
        H.map (biprod.inl : A ⟶ A ⊞ B)) ≫ H.map (biprod.map α β) =
        H.map ((biprod.fst : A' ⊞ B' ⟶ A') ≫ (biprod.inl : A' ⟶ A' ⊞ B')) := by
      rw [Category.assoc, Category.assoc, ← H.map_comp, biprod.inl_map, H.map_comp,
        IsIso.inv_hom_id_assoc, ← H.map_comp]
    have hR : (H.map (biprod.snd : A' ⊞ B' ⟶ B') ≫ inv (H.map β) ≫
        H.map (biprod.inr : B ⟶ A ⊞ B)) ≫ H.map (biprod.map α β) =
        H.map ((biprod.snd : A' ⊞ B' ⟶ B') ≫ (biprod.inr : B' ⟶ A' ⊞ B')) := by
      rw [Category.assoc, Category.assoc, ← H.map_comp, biprod.inr_map, H.map_comp,
        IsIso.inv_hom_id_assoc, ← H.map_comp]
    rw [Preadditive.add_comp, hL, hR, ← H.map_add, biprod.total, H.map_id]

private theorem sec7a2_quasiIso_cocone_map {m : ℕ}
    {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
      (CochainComplex.mappingCone.map φ₁ φ₂ a b comm)) := by
  have h1 : IsIso (DerivedCategory.Q.map a) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; exact ha
  have h2 : IsIso (DerivedCategory.Q.map b) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; exact hb
  have h3 : IsIso (DerivedCategory.Q.map (CochainComplex.mappingCone.map φ₁ φ₂ a b comm)) :=
    Pretriangulated.isIso₃_of_isIso₁₂
      (DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap φ₁ φ₂ a b comm))
      (DerivedCategory.mappingCone_triangle_distinguished φ₁)
      (DerivedCategory.mappingCone_triangle_distinguished φ₂) h1 h2
  have hshift : IsIso (DerivedCategory.Q.map
      ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
        (CochainComplex.mappingCone.map φ₁ φ₂ a b comm))) := by
    have hcomm := (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.naturality
      (CochainComplex.mappingCone.map φ₁ φ₂ a b comm)
    have h4 : IsIso ((DerivedCategory.Q ⋙
        CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} (Sm m))) (-1 : ℤ)).map
          (CochainComplex.mappingCone.map φ₁ φ₂ a b comm)) := by
      change IsIso ((CategoryTheory.shiftFunctor
        (DerivedCategory (ModuleCat.{0} (Sm m))) (-1 : ℤ)).map
          (DerivedCategory.Q.map (CochainComplex.mappingCone.map φ₁ φ₂ a b comm)))
      infer_instance
    have hcomp : IsIso (DerivedCategory.Q.map
        ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
          (CochainComplex.mappingCone.map φ₁ φ₂ a b comm)) ≫
        (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone φ₂)) := by
      change IsIso ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ) ⋙
          DerivedCategory.Q).map (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) ≫
        (DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.app (CochainComplex.mappingCone φ₂))
      rw [hcomm]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.app _)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact hshift

end Sec7a2QuasiIsoFibre

/-- Paper: Complete Lemma A.7.1.3, p. 569 ("Each arrow over the identity of `R` induces an equivalence"), with its
proof ("Both ordinary entries are unchanged"). `F_m` sends every arrow lying over the identity of `R`
to a quasi-isomorphism. -/
theorem quasiIso_presFibreFunctor {P P' : 𝒫} (f : P ⟶ P')
    (hR : P.obj.R = P'.obj.R) (_hf : f.hom.base = eqToHom hR) :
    QuasiIso ((presFibreFunctor m).map f) := by
  obtain ⟨ι, hι⟩ := presFibreFunctor_spec m
  let ψ₁ := (extZ m).map (biprod.desc (diagW m (constFamily.obj P.obj.R)) (-presEvalProd m P.obj))
  let ψ₂ := (extZ m).map (biprod.desc (diagW m (constFamily.obj P'.obj.R)) (-presEvalProd m P'.obj))
  let a := (extZ m).map (presSourceMap m f)
  let b := (extZ m).map (presTargetMap m f)
  let comm := sec7a2_presFiberMap_comm m f
  let eP : (presFibreFunctor m).obj P ≅ CochainComplex.mappingCocone ψ₁ := ι P
  let eP' : (presFibreFunctor m).obj P' ≅ CochainComplex.mappingCocone ψ₂ := ι P'
  let g₁ : CochainComplex.mappingCocone ψ₁ ⟶ CochainComplex.mappingCocone ψ₂ :=
    eP.inv ≫ (presFibreFunctor m).map f ≫ eP'.hom
  let g₂ : CochainComplex.mappingCocone ψ₁ ⟶ CochainComplex.mappingCocone ψ₂ :=
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (Sm m)) ℤ) (-1 : ℤ)).map
      (CochainComplex.mappingCone.map ψ₁ ψ₂ a b comm)
  have hg : g₁ = g₂ := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
    have hid := CochainComplex.mappingCocone.id_X ψ₂ i (i + -1) rfl
    have hfst : g₁.f i ≫ (CochainComplex.mappingCocone.fst ψ₂).f i =
        g₂.f i ≫ (CochainComplex.mappingCocone.fst ψ₂).f i := by
      have h0 : g₁ ≫ CochainComplex.mappingCocone.fst ψ₂ =
          g₂ ≫ CochainComplex.mappingCocone.fst ψ₂ := by
        have hL : g₁ ≫ CochainComplex.mappingCocone.fst ψ₂ =
            CochainComplex.mappingCocone.fst ψ₁ ≫ a :=
          (Category.assoc eP.inv ((presFibreFunctor m).map f ≫ eP'.hom)
              (CochainComplex.mappingCocone.fst ψ₂)).trans
            ((congrArg (eP.inv ≫ ·)
              (Category.assoc ((presFibreFunctor m).map f) eP'.hom
                (CochainComplex.mappingCocone.fst ψ₂))).trans (hι f).1)
        exact hL.trans (sec7a2_cocone_map_fst ψ₁ ψ₂ a b comm).symm
      have h1 := HomologicalComplex.congr_hom h0 i
      simpa only [HomologicalComplex.comp_f] using h1
    have hsnd : g₁.f i ≫ (CochainComplex.mappingCocone.snd ψ₂).v i (i + -1) rfl =
        g₂.f i ≫ (CochainComplex.mappingCocone.snd ψ₂).v i (i + -1) rfl := by
      have h0 : (CochainComplex.HomComplex.Cochain.ofHom g₁).comp
            (CochainComplex.mappingCocone.snd ψ₂) (zero_add (-1)) =
          (CochainComplex.HomComplex.Cochain.ofHom g₂).comp
            (CochainComplex.mappingCocone.snd ψ₂) (zero_add (-1)) :=
        ((hι f).2 : _).trans (sec7a2_cocone_map_snd ψ₁ ψ₂ a b comm).symm
      have h2 := congrArg (fun C : CochainComplex.HomComplex.Cochain (CochainComplex.mappingCocone ψ₁) _ (-1) ↦
        C.v i (i + -1) rfl) h0
      rw [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
        CochainComplex.HomComplex.Cochain.ofHom_v,
        CochainComplex.HomComplex.Cochain.ofHom_v] at h2
      exact h2
    calc
      g₁.f i = g₁.f i ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = g₁.f i ≫ ((CochainComplex.mappingCocone.fst ψ₂).f i ≫
            (CochainComplex.mappingCocone.inl ψ₂).v i i (add_zero i) +
          (CochainComplex.mappingCocone.snd ψ₂).v i (i + -1) rfl ≫
            (CochainComplex.mappingCocone.inr ψ₂).val.v (i + -1) i (by lia)) := by
          rw [hid]
      _ = g₂.f i ≫ ((CochainComplex.mappingCocone.fst ψ₂).f i ≫
            (CochainComplex.mappingCocone.inl ψ₂).v i i (add_zero i) +
          (CochainComplex.mappingCocone.snd ψ₂).v i (i + -1) rfl ≫
            (CochainComplex.mappingCocone.inr ψ₂).val.v (i + -1) i (by lia)) := by
          simp only [Preadditive.comp_add, ← Category.assoc, hfst, hsnd]
      _ = g₂.f i := by rw [hid, Category.comp_id]
  have hbase : IsIso f.hom.base := by rw [_hf]; infer_instance
  have hα : QuasiIso ((ratCC m).map ((dFunctor m).map (constFamily.map f.hom.base))) := inferInstance
  have hβ : QuasiIso (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (primeMap p m f.hom)) :=
    sec7a2_quasiIso_pi_map m _ fun p ↦ sec7a2_quasiIso_toSmC_primeMap p m f hR _hf
  have hsrc : QuasiIso (presSourceMap m f) := sec7a2_quasiIso_biprod_map m _ _
  have ha : QuasiIso a := (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hsrc
  have hdp (p : Nat.Primes) : IsIso ((dpFunctor m p).map (constFamily.map f.hom.base)) := inferInstance
  have htgt : IsIso (presTargetMap m f) := by
    change IsIso ((ratCC m).map (Limits.Pi.map fun p ↦ (dpFunctor m p).map (constFamily.map f.hom.base)))
    infer_instance
  have hb : QuasiIso b := inferInstance
  have hg2 : QuasiIso g₂ := sec7a2_quasiIso_cocone_map ψ₁ ψ₂ a b comm ha hb
  have hg1 : QuasiIso ((ι P).inv ≫ (presFibreFunctor m).map f ≫ (ι P').hom) := by
    change QuasiIso g₁
    rw [hg]
    exact hg2
  have hstep : QuasiIso ((presFibreFunctor m).map f ≫ (ι P').hom) :=
    quasiIso_of_comp_left (ι P).inv ((presFibreFunctor m).map f ≫ (ι P').hom)
  exact quasiIso_of_comp_right ((presFibreFunctor m).map f) (ι P').hom

/-- Paper: Complete Lemma A.4.2.4, p. 513, applied to Definition 7.1.2 (see the deviation at
`ZPres.Generated.zero`). The arithmetic fiber of a presentation of the zero ring is zero. -/
theorem presFibre_zero (P : 𝒫) (_h : Subsingleton P.obj.R.ring) : IsZero (presFibre m P) := by
  have hsub : Subsingleton (constFamily.obj P.obj.R).ring :=
    sec7a2_subsingleton_constTensor P.obj.R _h
  have hq : Subsingleton ((constFamily.obj P.obj.R).ring ⧸ hIdeal (constFamily.obj P.obj.R).ring) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact congrArg _ (@Subsingleton.elim _ hsub x y)⟩
  have hnot : ¬ SpecialNonempty (constFamily.obj P.obj.R) := fun hnt ↦ by
    have := hnt
    exact @false_of_nontrivial_of_subsingleton _ hnt hq
  have hD : IsZero ((dFunctor m).obj (constFamily.obj P.obj.R)) :=
    isZero_dComplex_of_not_specialNonempty m (constFamily.obj P.obj.R) hnot
  have hmap_zero {C D : Type 1} [Category.{0} C] [Category.{0} D] [HasZeroMorphisms C]
      [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {X : CochainComplex C ℕ}
      (hX : IsZero X) : IsZero ((F.mapHomologicalComplex (.up ℕ)).obj X) :=
    (IsZero.iff_id_eq_zero _).2 (by
      rw [← (F.mapHomologicalComplex (.up ℕ)).map_id, hX.eq_of_src (𝟙 X) 0, Functor.map_zero])
  have hA : IsZero ((ratCC m).obj ((dFunctor m).obj (constFamily.obj P.obj.R))) :=
    hmap_zero (ratC m) hD
  have hDp (p : Nat.Primes) : IsZero ((dpFunctor m p).obj (constFamily.obj P.obj.R)) :=
    hmap_zero (pCompletion m p) hD
  have hProdD : IsZero (prodD m (constFamily.obj P.obj.R)) :=
    (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun p ↦ (hDp p).eq_of_tgt _ _)
  have hW : IsZero (wComplex m (constFamily.obj P.obj.R)) :=
    hmap_zero (ratC m) hProdD
  have hEp (p : Nat.Primes) : IsZero ((toSmC m).obj (primeEntry p m P.obj)) :=
    hmap_zero (ModuleCat.extendScalars (algebraMap S (Sm m))) (primeEntry_zero p m P.obj _h)
  have hB : IsZero (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P.obj)) :=
    (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun p ↦ (hEp p).eq_of_tgt _ _)
  have hSrc : IsZero (((ratCC m).obj ((dFunctor m).obj (constFamily.obj P.obj.R))) ⊞
      (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P.obj))) :=
    (IsZero.iff_id_eq_zero _).2 (biprod.hom_ext _ _ (hA.eq_of_tgt _ _) (hB.eq_of_tgt _ _))
  have hExtSrc : IsZero ((extZ m).obj (((ratCC m).obj ((dFunctor m).obj (constFamily.obj P.obj.R))) ⊞
      (∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeEntry p m P.obj)))) :=
    (IsZero.iff_id_eq_zero _).2 (by rw [← (extZ m).map_id, hSrc.eq_of_src (𝟙 _) 0, Functor.map_zero])
  have hExtW : IsZero ((extZ m).obj (wComplex m (constFamily.obj P.obj.R))) :=
    (IsZero.iff_id_eq_zero _).2 (by rw [← (extZ m).map_id, hW.eq_of_src (𝟙 _) 0, Functor.map_zero])
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  rw [HomologicalComplex.id_f, HomologicalComplex.zero_f]
  let φ := (extZ m).map (biprod.desc (diagW m (constFamily.obj P.obj.R)) (-presEvalProd m P.obj))
  have hid := CochainComplex.mappingCocone.id_X φ i (i - 1) (by omega)
  have hK : IsZero (((extZ m).obj _).X i) :=
    (IsZero.iff_id_eq_zero _).2 (by
      simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom (hExtSrc.eq_of_src (𝟙 _) 0) i)
  have hL : IsZero (((extZ m).obj _).X (i - 1)) :=
    (IsZero.iff_id_eq_zero _).2 (by
      simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom (hExtW.eq_of_src (𝟙 _) 0) (i - 1))
  change 𝟙 ((CochainComplex.mappingCocone φ).X i) = 0
  rw [← hid, hK.eq_of_tgt ((CochainComplex.mappingCocone.fst φ).f i) 0,
    hL.eq_of_tgt ((CochainComplex.mappingCocone.snd φ).v i (i - 1) (by omega)) 0,
    zero_comp, zero_comp, add_zero]

end Fibre

end Masullo.ADI.Scholze
