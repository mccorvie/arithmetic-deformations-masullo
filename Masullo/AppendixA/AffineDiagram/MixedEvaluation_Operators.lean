module

public import Masullo.AppendixA.AffineDiagram.MixedModule

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Realize inverse Taylor operators on polynomials using multiplication and
Jackson operators. The induction terminates because the precision in `h` is finite.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable {d : ℕ} (i : Fin d)
private theorem identity_scaling (b : P[d]) :
    (Graph.identityChart d).scaling i (algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) b) =
      algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) (ADII.jacksonShift i b) := by
  let g := Graph.identityChart d
  have hmap : g.map = AlgHom.id S P[d] := Graph.identityChart_map d
  have key : (g.scaling i).toAlgHom.comp (IsScalarTower.toAlgHom S P[d] _) =
      (IsScalarTower.toAlgHom S P[d] _).comp (ADII.jacksonShift i) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom]
    have hc := (g.scaling_spec i).2.2.2 j
    simp only [Chart.coord, hmap, AlgHom.id_apply] at hc
    rw [hc, ADII.jacksonShift, MvPolynomial.aeval_X]
    by_cases hj : j = i
    · simp only [ite_eq_left hj, map_mul]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp only [ite_eq_right hj]
  exact AlgHom.congr_fun key b

/-- The Jackson operator on the identity chart restricts to the polynomial operator. -/
public theorem identity_jackson (b : P[d]) :
    (Graph.identityChart d).jackson i (algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) b) =
      algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) (ADII.jacksonPolynomial i b) := by
  let g := Graph.identityChart d
  have hmap : g.map = AlgHom.id S P[d] := Graph.identityChart_map d
  refine (g.existsUnique_difference i _).unique (g.jackson_spec i _) ?_
  rw [identity_scaling, ← map_sub, ← ADII.jacksonPolynomial_difference i b,
    map_mul, map_mul, Chart.coord, hmap, AlgHom.id_apply, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
end

section
variable {A : Type} [CommRing A] [Algebra S A]
local notation "EndA" => A →ₗ[S] A

-- Descend on the h-order, and at fixed order induct on the derivative.
-- Writing J=T D expresses h^k D^(l+1) as h^k J D^l minus terms with strictly
-- greater h-order. This avoids defining separate derivations on the factors.
private theorem deriv_powers (B : Subring (EndA)) (x : A) (D : EndA) (m : ℕ)
    (hm : 0 < m) (hh : algebraMap S A h ^ m = 0)
    (hJ : taylor A x D m * D ∈ B)
    (hc : ∀ a < m, (Ring.inverse (((a+1).factorial : ℕ) : A) * x^a) • (1 : EndA) ∈ B)
    (hbase : ∀ n : ℕ, (algebraMap S A h ^ n) • (1 : EndA) ∈ B) (k l : ℕ) :
    (algebraMap S A h ^ k) • D ^ l ∈ B := by
  let h' := algebraMap S A h
  let term (a : ℕ) := (Ring.inverse (((a+1).factorial : ℕ) : A) * h'^a * x^a) • D^a
  have ht : taylor A x D m = 1 + ∑ a ∈ Finset.range (m-1), term (a+1) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    change ∑ a ∈ Finset.range (t+1), term a = 1 + ∑ a ∈ Finset.range t, term (a+1)
    rw [Finset.sum_range_succ', add_comm]
    simp only [term, zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one,
      pow_zero, mul_one, one_smul]
  suffices aux : ∀ b j : ℕ, m ≤ j+b → ∀ r : ℕ, (h'^j) • D^r ∈ B from aux m k (by omega) l
  intro b
  induction b with
  | zero =>
    intro j hj r
    have hz : h'^j = 0 := pow_eq_zero_of_le hj hh
    rw [hz, zero_smul]
    exact B.zero_mem
  | succ b ih =>
    intro j hj r
    induction r with
    | zero => rw [pow_zero]; exact hbase j
    | succ r hr =>
      have hin := B.mul_mem hJ hr
      have hcomm (F G : EndA) : F * (h'^j • G) = h'^j • (F * G) := by
        ext v
        change F (algebraMap S A h ^ j • G v) = algebraMap S A h ^ j • F (G v)
        rw [← map_pow, algebraMap_smul, algebraMap_smul, map_smul]
      rw [ht, hcomm, mul_assoc, ← pow_succ', add_mul, one_mul, smul_add] at hin
      suffices right : h'^j • ((∑ a ∈ Finset.range (m-1), term (a+1)) * D^(r+1)) ∈ B by
        simpa only [add_sub_cancel_right] using B.sub_mem hin right
      rw [Finset.sum_mul, Finset.smul_sum]
      refine B.sum_mem fun a ha ↦ ?_
      have h₁ := hc (a+1) (by have := Finset.mem_range.mp ha; omega)
      have h₂ := ih (j+(a+1)) (by omega) ((a+1)+(r+1))
      refine Eq.mp (congrArg (· ∈ B) ?_) (B.mul_mem h₁ h₂)
      dsimp only [term]
      rw [smul_mul_assoc, one_mul, smul_smul, smul_mul_assoc, smul_smul,
        pow_add h', pow_add D]
      congr 1
      ring

private theorem inverse_mem (B : Subring (EndA)) (x : A) (D : EndA) (m : ℕ) (hm : 0 < m)
    (hh : algebraMap S A h ^ m = 0)
    (hJ : taylor A x D m * D ∈ B)
    (hc : ∀ a < m, (Ring.inverse (((a+1).factorial : ℕ) : A) * x^a) • (1 : EndA) ∈ B)
    (hbase : ∀ n : ℕ, (algebraMap S A h ^ n) • (1 : EndA) ∈ B) :
    taylorInv A x D m ∈ B := by
  have hT : taylor A x D m ∈ B := by
    refine B.sum_mem fun a ha ↦ ?_
    have h₁ := hc a (Finset.mem_range.mp ha)
    have h₂ := deriv_powers B x D m hm hh hJ hc hbase a a
    have ht := B.mul_mem h₁ h₂
    rw [smul_mul_assoc, one_mul, smul_smul, mul_right_comm] at ht
    exact ht
  exact B.sum_mem fun a _ ↦ B.pow_mem (B.sub_mem B.one_mem hT) _
end

section
variable {d : ℕ} (m : ℕ) {V : Type} [AddCommGroup V] [Module S V] (K : ℕ → Submodule S V)
    (γ : P[d] →ₗ[S] V)
local notation "L" => RmLoc P[d] m
local notation "ρ" => AlgHom.comp (rmLocOf P[d] m) (rmMk P[d] m)

private def ops : Subring (L →ₗ[S] L) where
  carrier := {F | ∃ (k : ℕ) (D : V →ₗ[S] V), (∀ a, ∀ v ∈ K a, D v ∈ K a) ∧
    ∀ b, ∃ c, D (γ b) = γ c ∧ ρ c = (m.factorial ^ k : ℕ) • F (ρ b)}
  zero_mem' := ⟨0,0,fun a _ _ ↦ (K a).zero_mem, fun b ↦ ⟨0,(map_zero γ).symm, by
    rw [LinearMap.zero_apply, map_zero, smul_zero]⟩⟩
  one_mem' := ⟨0,1,fun _ _ hv ↦ hv, fun b ↦ ⟨b,rfl,by rw [pow_zero, one_smul]; rfl⟩⟩
  neg_mem' := by
    rintro F ⟨k,D,hD,h⟩
    refine ⟨k,-D,fun a v hv ↦ (K a).neg_mem (hD a v hv), fun b ↦ ?_⟩
    obtain ⟨c,hc,hc'⟩ := h b
    exact ⟨-c, by rw [map_neg, LinearMap.neg_apply, hc],
      by rw [map_neg, hc', LinearMap.neg_apply, smul_neg]⟩
  add_mem' := by
    rintro F G ⟨k,D,hD,h⟩ ⟨l,E,hE,g⟩
    refine ⟨k+l,m.factorial^l • D + m.factorial^k • E, fun a v hv ↦ ?_, fun b ↦ ?_⟩
    · exact (K a).add_mem ((K a).nsmul_mem (hD a v hv) _) ((K a).nsmul_mem (hE a v hv) _)
    obtain ⟨c,hc,hc'⟩ := h b
    obtain ⟨z,hz,hz'⟩ := g b
    refine ⟨m.factorial^l • c + m.factorial^k • z, ?_, ?_⟩
    · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hc, hz,
        map_add, map_nsmul, map_nsmul]
    · rw [map_add, map_nsmul, map_nsmul, hc', hz', LinearMap.add_apply, pow_add,
        smul_add, smul_comm (m.factorial^l), mul_smul, mul_smul]
  mul_mem' := by
    rintro F G ⟨k,D,hD,h⟩ ⟨l,E,hE,g⟩
    refine ⟨k+l,D.comp E,fun a v hv ↦ hD a _ (hE a v hv),fun b ↦ ?_⟩
    obtain ⟨c,hc,hc'⟩ := g b
    obtain ⟨z,hz,hz'⟩ := h c
    exact ⟨z,by rw [LinearMap.comp_apply,hc,hz],by rw [hz',hc',map_nsmul,pow_add,mul_smul]; rfl⟩

private theorem inv_fac (a : ℕ) (ha : a < m) :
    Ring.inverse (((a+1).factorial : ℕ) : L) • (1 : L →ₗ[S] L) ∈ ops m K γ := by
  obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_of_lt ha)
  refine ⟨1,c • LinearMap.id,fun n _ hv ↦ (K n).nsmul_mem hv c,fun b ↦ ⟨c • b,?_,?_⟩⟩
  · rw [map_nsmul]; rfl
  · have hinv := Ring.mul_inverse_cancel _ (taylor_factorial_isUnit P[d] m a ha)
    rw [LinearMap.smul_apply, map_nsmul, pow_one, hc, mul_comm, mul_smul]
    rw [nsmul_eq_mul _ (Ring.inverse _ • _), smul_eq_mul, ← mul_assoc, hinv, one_mul]
    rfl

private theorem ops_smul (hmul : ∀ t : P[d], ∃ D : V →ₗ[S] V,
    (∀ a, ∀ v ∈ K a, D v ∈ K a) ∧ ∀ b, D (γ b) = γ (t*b)) (t : P[d]) :
    ρ t • (1 : L →ₗ[S] L) ∈ ops m K γ := by
  obtain ⟨D,hD,he⟩ := hmul t
  refine ⟨0,D,hD,fun b ↦ ⟨t*b,he b,?_⟩⟩
  rw [map_mul, pow_zero, one_smul, LinearMap.smul_apply]
  rfl

private theorem ops_jackson (D : Fin d → V →ₗ[S] V)
    (hD : ∀ i a, ∀ v ∈ K a, D i v ∈ K a)
    (hγ : ∀ i b, D i (γ b) = γ (ADII.jacksonPolynomial i b)) (i : Fin d) :
    jacksonLoc (Graph.identityChart d) m i ∈ ops m K γ := by
  refine ⟨0,D i,hD i, fun b ↦ ⟨_,hγ i b,?_⟩⟩
  rw [pow_zero,one_smul]
  have hj := jacksonLoc_spec (Graph.identityChart d) m i
    (algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) b)
  have ev (x : P[d]) : AdicCompletion.evalₐ (hIdeal P[d]) m
      (algebraMap P[d] (AdicCompletion (hIdeal P[d]) P[d]) x) = (rmMk P[d] m x : Rm P[d] m) :=
    AdicCompletion.evalₐ_of _ _ _
  rw [identity_jackson, ev, ev] at hj
  exact hj.symm

/-- Paper: Complete Lemma A.4.2.21, pp. 523–524. A finite order inverse Taylor
operator on polynomial coefficients can be implemented on the mixed module
using only the mixed Jackson operators and ambient multiplication. A power
of `m!` suffices, and every rectangular kernel is preserved. -/
public theorem inverse_operator (hm : 1 ≤ m)
    (hmul : ∀ t : P[d], ∃ F : V →ₗ[S] V, (∀ a, ∀ v ∈ K a, F v ∈ K a) ∧ ∀ b, F (γ b) = γ (t*b))
    (D : Fin d → V →ₗ[S] V) (hD : ∀ i a, ∀ v ∈ K a, D i v ∈ K a)
    (hγ : ∀ i b, D i (γ b) = γ (ADII.jacksonPolynomial i b))
    {r : ℕ} (I : Fin r ↪o Fin d) :
    ∃ (k : ℕ) (F : V →ₗ[S] V), (∀ a, ∀ v ∈ K a, F v ∈ K a) ∧
      ∀ b, ∃ c, F (γ b) = γ c ∧ ρ c =
        (m.factorial ^ k : ℕ) • taylorSetInv (Graph.identityChart d) m I (ρ b) := by
  change taylorSetInv (Graph.identityChart d) m I ∈ ops m K γ
  refine (ops m K γ).list_prod_mem fun G hG ↦ ?_
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hG
  let g := Graph.identityChart d
  have hh : algebraMap S L h ^ m = 0 := by
    rw [← map_pow, IsScalarTower.algebraMap_apply S (Rm P[d] m) L]
    have h0 : algebraMap S (Rm P[d] m) (h ^ m) = 0 := by
      change Ideal.Quotient.mk (hIdeal P[d] ^ m) (algebraMap S P[d] (h ^ m)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m
    rw [h0, map_zero]
  have hJ := ops_jackson m K γ D hD hγ (I j)
  rw [jacksonLoc_eq_taylor] at hJ
  refine inverse_mem _ (coordLoc g m (I j)) (ordPartialLoc g m (I j)).toLinearMap m hm hh hJ ?_ ?_
  · intro a ha
    have ht := ops_smul m K γ hmul (MvPolynomial.X (I j) ^ a)
    rw [map_pow] at ht
    have he := (ops m K γ).mul_mem (inv_fac m K γ a ha) ht
    rw [smul_mul_assoc, one_mul, smul_smul] at he
    rw [coordLoc, Graph.identityChart_map, AlgHom.id_apply]
    exact he
  · intro n
    have he := ops_smul m K γ hmul (algebraMap S P[d] h ^ n)
    rw [map_pow, AlgHom.commutes] at he
    exact he
end
end Masullo.ADI.AffineDiagram.MixedProof
