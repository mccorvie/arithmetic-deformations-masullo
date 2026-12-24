module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedNewtonConvergence
import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorIteration_Imports

/-! Uniform Taylor convergence and last-position differentiation on the completed
framed diagonal (Complete, Lemma I.3.4.2.3, pp. 94–95). -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame
open CategoryTheory Opposite Masullo.Complete.Crystals
open scoped Simplicial

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)

section SpecialFibre
open Finset

private theorem prime_leibniz {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (δ : R →+ R) (D : V →+ V) (hd : ∀ a v, D (a • v) = a • D v + δ a • v)
    {p : ℕ} (hp : p.Prime) (hchar : ∀ v : V, p • v = 0) (a : R) (v : V) :
    D^[p] (a • v) = a • D^[p] v + δ^[p] a • v := by
  have formula (n : ℕ) : D^[n] (a • v) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • (δ^[ij.1] a • D^[ij.2] v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_antidiagonal_choose_succ_nsmul (fun i j => δ^[i] a • D^[j] v) n]
      simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hd, smul_add,
        sum_add_distrib, add_right_inj]
      refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
      rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]
  rw [formula, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, Nat.sub_zero, Nat.sub_self,
      Function.iterate_zero, id_eq]
  · intro i hi hne
    obtain ⟨m, hm⟩ := hp.dvd_choose_self hne (mem_range.mp hi)
    rw [hm, mul_comm, mul_smul, hchar, smul_zero]

/-- A derivation along an étale frame which kills the parameters vanishes. -/
private theorem etale_zero {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {d : ℕ} (c : MvPolynomial (Fin d) ℤ →+* R) (hc : c.Etale)
    (δ : R →+ V) (hd : ∀ a b, δ (a*b) = a • δ b + b • δ a)
    (hx : ∀ i, δ (c (MvPolynomial.X i)) = 0) (a : R) : δ a = 0 := by
  have h1 : δ 1 = 0 := by
    have h := hd 1 1
    simpa only [one_mul, one_smul, left_eq_add] using h
  have hbase (f : MvPolynomial (Fin d) ℤ) : δ (c f) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C n =>
      rw [show MvPolynomial.C n = (n : MvPolynomial (Fin d) ℤ) by simp, map_intCast,
        ← zsmul_one, map_zsmul, h1, smul_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | mul_X f i hf => rw [map_mul, hd, hx, hf, smul_zero, smul_zero, add_zero]
  algebraize [c]
  let P := MvPolynomial (Fin d) ℤ
  let _ : Module P V := Module.compHom V c
  let _ : IsScalarTower P R V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let L : R →ₗ[P] V := { δ with
    map_smul' := fun f x => by
      change δ (c f * x) = c f • δ x
      rw [hd, hbase, smul_zero, add_zero] }
  let E : Derivation P R V := Derivation.mk' L hd
  have : Subsingleton (Derivation P R V) :=
    (KaehlerDifferential.linearMapEquivDerivation P R).toEquiv.surjective.subsingleton
  exact DFunLike.congr_fun (Subsingleton.elim E 0) a

variable {F : Frame}

private theorem hx_regular (i : Fin F.dim) :
    IsSMulRegular A(F) (PowerSeries.X * F.x i) := by
  intro a b hab
  have hD : F.partialOp i + AddMonoidHom.mulRight (a - b) = F.partialOp i :=
    (F.exists_partial i).unique (fun t => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, mul_add, F.partial_spec,
        mul_left_comm, mul_sub, show PowerSeries.X * F.x i * a =
          PowerSeries.X * F.x i * b from hab, sub_self, mul_zero, add_zero]) (F.partial_spec i)
  have h := DFunLike.congr_fun hD 1
  simpa only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, one_mul, add_eq_left,
    sub_eq_zero] using h

private theorem partial_x (i j : Fin F.dim) :
    F.partialOp i (F.x j) = if i = j then 1 else 0 := by
  apply hx_regular i
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, partial_spec, (F.shift_spec i).2.2]
  split
  · subst j
    ring
  · rw [mul_zero, sub_self]

private theorem partial_one (i : Fin F.dim) : F.partialOp i 1 = 0 := by
  apply hx_regular i
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, partial_spec, map_one, sub_self, mul_zero]

end SpecialFibre

section Reduction
open PowerSeries

variable {F : Frame}

/-- On a module killed by p and h, the p-fold operator is linear. We test the
scalar p-th derivative on each vector, so no faithfulness assumption is needed. -/
private theorem reduced_linear {V : Type} [AddCommGroup V] [Module A(F) V]
    (i : Fin F.dim) (D : V →+ V)
    (hd : ∀ a v, D (a • v) = a • D v + F.partialOp i a • v)
    {p : ℕ} (hp : p.Prime) (hchar : ∀ v : V, p • v = 0)
    (hh : ∀ v : V, (X : A(F)) • v = 0) (a : A(F)) (v : V) :
    D^[p] (a • v) = a • D^[p] v := by
  have h := prime_leibniz _ D hd hp hchar
  let δ : F.R.obj →+ V :=
    { toFun := fun r => (F.partialOp i)^[p] (C r) • v
      map_zero' := by rw [map_zero, iterate_map_zero, zero_smul]
      map_add' := fun x y => by rw [map_add, iterate_map_add, add_smul] }
  let _ : Module F.R.obj V := Module.compHom V C
  have hmul (x y : F.R.obj) : δ (x*y) = x • δ y + y • δ x := by
    change (F.partialOp i)^[p] (C (x*y)) • v =
      C x • ((F.partialOp i)^[p] (C y) • v) + C y • ((F.partialOp i)^[p] (C x) • v)
    have he := h (C (x*y)) v
    rw [map_mul, mul_smul, h, h, smul_add, ← mul_smul, smul_comm ((F.partialOp i)^[p] (C x)),
      add_assoc] at he
    rw [map_mul]
    exact add_left_cancel he.symm
  have hx (j : Fin F.dim) : δ (F.coord (MvPolynomial.X j)) = 0 := by
    change (F.partialOp i)^[p] (C _) • v = 0
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.two_le
    rw [← F.x_def, hm, add_comm, Function.iterate_add_apply, Function.iterate_succ_apply,
      partial_x, Function.iterate_one]
    split <;> simp only [partial_one, map_zero, iterate_map_zero, zero_smul]
  have hc (r : F.R.obj) : (F.partialOp i)^[p] (C r) • v = 0 :=
    etale_zero F.coord F.etale δ hmul hx r
  rw [a.eq_shift_mul_X_add_const, add_smul, add_smul, mul_smul, mul_smul, hh, hh, smul_zero,
    zero_add, zero_add, h, hc, add_zero]

private def precision (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (k : ℕ) (t : R) : Submodule R V where
  carrier := {v | ∃ w z : V, v = k • w + t • z}
  zero_mem' := ⟨0, 0, by rw [smul_zero, smul_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨w,z,rfl⟩ ⟨w',z',rfl⟩
    exact ⟨w+w', z+z', by rw [smul_add, smul_add, add_add_add_comm]⟩
  smul_mem' := by
    rintro c _ ⟨w,z,rfl⟩
    exact ⟨c • w, c • z, by rw [smul_add, smul_comm c k, smul_comm c t]⟩

private theorem D_X (M : F.Connection) (i : Fin F.dim) (v : M.M) :
    M.D i ((X : A(F)) • v) = (X : A(F)) • M.D i v := by
  simpa only [PowerSeries.map_X] using M.scalar i X v

private theorem reduced_operator (M : F.Connection) (i : Fin F.dim) {p : ℕ} (hp : p.Prime) :
    let W := precision A(F) M.M p X
    ∃ D : (M.M ⧸ W) →+ (M.M ⧸ W), Function.Semiconj W.mkQ (M.D i) D ∧
      ∀ a : A(F), ∀ v, D^[p] (a • v) = a • D^[p] v := by
  intro W
  have hker : W.toAddSubgroup ≤ (W.mkQ.toAddMonoidHom.comp (M.D i)).ker := by
    rintro _ ⟨w,z,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    exact ⟨M.D i w, M.D i z, by rw [map_add, map_nsmul, D_X]⟩
  let D : (M.M ⧸ W) →+ (M.M ⧸ W) := QuotientAddGroup.lift _ _ hker
  have hd : Function.Semiconj W.mkQ (M.D i) D := fun _ => rfl
  have hh (v : M.M ⧸ W) : (X : A(F)) • v = 0 := by
    obtain ⟨w,rfl⟩ := W.mkQ_surjective v
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨0,w,by rw [smul_zero, zero_add]⟩
  refine ⟨D, hd, reduced_linear i D ?_ hp ?_ hh⟩
  · intro a v
    obtain ⟨w,rfl⟩ := W.mkQ_surjective v
    rw [← map_smul, ← hd.eq, M.leibniz, map_add, map_smul, map_smul, hd.eq, add_comm,
      ← sub_add_cancel (F.shift i a) a, ← partial_spec, add_smul, mul_smul, mul_smul,
      hh, zero_add]
  · intro v
    obtain ⟨w,rfl⟩ := W.mkQ_surjective v
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨w,0,by rw [smul_zero, add_zero]⟩

end Reduction

section Uniform
open PowerSeries

variable {F : Frame}

private theorem prime_cutoff (M : F.Connection) (i : Fin F.dim) {p : ℕ} (hp : p.Prime) :
    ∃ l : ℕ, ∀ v : M.M, ∃ w z, (M.D i)^[l] v = p • w + (X : A(F)) • z := by
  let W := precision A(F) M.M p X
  obtain ⟨D, hd, hlin⟩ := reduced_operator M i hp
  have := M.finite
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := A(F)) (M := M.M)
  choose b hb using fun j => M.quasiNilpotent (g j) i ⟨p,hp.pos⟩
  let N := Finset.univ.sup b
  have hgen (j) : W.mkQ ((M.D i)^[p*N] (g j)) = 0 := by
    obtain ⟨w,z,hw⟩ := hb j (p*N) ((Finset.le_sup (f := b) (Finset.mem_univ j)).trans
      (Nat.le_mul_of_pos_left N hp.pos))
    obtain ⟨t,ht⟩ := Nat.dvd_factorial hp.pos (le_refl p)
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    exact ⟨t • w,z,by rw [hw, PNat.mk_coe, ht, mul_smul]⟩
  refine ⟨p*N, fun v => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ _ = 0
  have hv : v ∈ Submodule.span A(F) (Set.range g) := hg.symm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; exact hgen j
  | zero => rw [iterate_map_zero, map_zero]
  | add x y _ _ hx hy => rw [iterate_map_add, map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have hc : Function.Commute (D^[p]) (fun v => a • v) := hlin a
    rw [(hd.iterate_right _).eq, map_smul, Function.iterate_mul, (hc.iterate_left N).eq,
      ← Function.iterate_mul, ← (hd.iterate_right _).eq, hx, smul_zero]

private theorem iterate_X (M : F.Connection) (i : Fin F.dim) (n : ℕ) (v : M.M) :
    (M.D i)^[n] ((X : A(F)) • v) = (X : A(F)) • (M.D i)^[n] v :=
  (Function.Commute.iterate_left (g := fun v => (X : A(F)) • v) (D_X M i) n) v

private theorem iterate_nat {V : Type} [AddCommGroup V] (D : V →+ V) (n k : ℕ) (v : V) :
    D^[n] (k • v) = k • D^[n] v :=
  (Function.Commute.iterate_left (g := fun v => k • v) (map_nsmul D k) n) v

/-- After m steps of length l, each summand has at least a factors p or s
factors h whenever a+s ≤ m+1. -/
private theorem raise_cutoff (M : F.Connection) (i : Fin F.dim) {p l : ℕ}
    (hl : ∀ v : M.M, ∃ w z, (M.D i)^[l] v = p • w + (X : A(F)) • z)
    (m a s : ℕ) (hm : a + s ≤ m + 1) (v : M.M) :
    ∃ w z, (M.D i)^[m*l] v = p^a • w + (X ^ s : A(F)) • z := by
  induction m generalizing a s v <;> cases a <;> cases s
  all_goals try first
    | exact ⟨_,0, by rw [pow_zero p, one_smul, smul_zero, add_zero]⟩
    | exact ⟨0,_, by rw [pow_zero (X : A(F)), one_smul, smul_zero, zero_add]⟩
  · omega
  rename_i m ih a s
  obtain ⟨u,t,ht⟩ := hl v
  obtain ⟨w,z,hw⟩ := ih a (s+1) (by omega) u
  obtain ⟨w',z',hw'⟩ := ih (a+1) s (by omega) t
  refine ⟨w + (X : A(F)) • w', p • z + z', ?_⟩
  rw [Nat.succ_mul, Function.iterate_add_apply, ht, iterate_map_add, iterate_nat, iterate_X,
    hw, hw', smul_add, smul_add, smul_add, smul_add, ← mul_smul, ← pow_succ',
    smul_comm p (X ^ (s+1) : A(F)), smul_comm (X : A(F)) (p^(a+1)), ← mul_smul,
    ← pow_succ', add_add_add_comm]

private theorem coprime_combine {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (t : R) {a b : ℕ} (hab : a.Coprime b) (x : V)
    (ha : ∃ w z, x = a • w + t • z) (hb : ∃ w z, x = b • w + t • z) :
    ∃ w z, x = (a*b) • w + t • z := by
  obtain ⟨w,z,hw⟩ := ha
  obtain ⟨w',z',hw'⟩ := hb
  obtain ⟨u,v,huv⟩ := hab.isCoprime
  refine ⟨u • w' + v • w, u • (a • z') + v • (b • z), ?_⟩
  calc
    x = (u * (a : ℤ) + v * (b : ℤ)) • x := by rw [huv, one_smul]
    _ = u • (a • (b • w' + t • z')) + v • (b • (a • w + t • z)) := by
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ← hw, ← hw']
    _ = _ := by
      simp only [smul_add]
      rw [add_add_add_comm, smul_comm a t, smul_comm b t, smul_comm u t, smul_comm v t,
        ← mul_smul, ← mul_smul b a, mul_comm b a, smul_comm u (a*b), smul_comm v (a*b)]

private theorem directional (M : F.Connection) (i : Fin F.dim) (k s : ℕ) (hk : 0 < k) :
    ∃ b, ∀ n : ℕ, b ≤ n → ∀ v : M.M, ∃ w z,
      (M.D i)^[n] v = k • w + (X ^ s : A(F)) • z := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    obtain ⟨l,hl⟩ := prime_cutoff M i hp
    refine ⟨(e+s-1)*l, fun n hn v => ?_⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Function.iterate_add_apply]
    exact raise_cutoff M i hl _ _ _ (by omega) _
  | coprime a b ha hb hab ia ib =>
    obtain ⟨l,hl⟩ := ia (by omega)
    obtain ⟨m,hm⟩ := ib (by omega)
    exact ⟨max l m, fun n hn v => coprime_combine _ hab _
      (hl n (le_trans (le_max_left ..) hn) v) (hm n (le_trans (le_max_right ..) hn) v)⟩

private theorem power_first (M : F.Connection) (ν : Fin F.dim → ℕ)
    (L : List (Fin F.dim)) (i : Fin F.dim) (hi : i ∈ L) (v : M.M) :
    ∃ w, L.foldr (fun j x => (M.D j)^[ν j] x) v = (M.D i)^[ν i] w := by
  induction L with
  | nil => simp only [List.not_mem_nil] at hi
  | cons j L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_,rfl⟩
    obtain ⟨w,hw⟩ := ih hi
    exact ⟨(M.D j)^[ν j] w, by rw [hw, (((M.commute j i).iterate_left _).iterate_right _).eq]⟩

end Uniform

variable {F : Frame}

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Uniform convergence of the ordered
mixed iterate in (I.3.4.2.4), written out as the increasing-coordinate fold. -/
theorem iterate_small (M : F.Connection) (k s : ℕ+) :
    ∃ b, ∀ ν : Fin F.dim → ℕ, b ≤ ∑ i, ν i → ∀ v : M.M, ∃ w z,
      (List.finRange F.dim).foldr (fun i x => (M.D i)^[ν i] x) v =
        k.val • w + (PowerSeries.X ^ s.val : A(F)) • z := by
  choose b hb using fun i => directional M i k.val s.val k.pos
  refine ⟨(∑ i, b i) + 1, fun ν hν v => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, b i ≤ ν i := by
    by_contra! h
    exact (Nat.not_succ_le_self _) (hν.trans (Finset.sum_le_sum fun i _ => (h i).le))
  obtain ⟨x,hx⟩ := power_first M ν _ i (List.mem_finRange i) v
  rw [hx]
  exact hb i _ hi x

local notation "S" => Polynomial ℤ
local notation "Z(" e ")" => MvPolynomial (Fin e) ℤ
local notation "B(" e "," n ")" => polyEnvelope e ⦋n⦌
local notation "T(" n "," s "," r ")" => (⦋n⦌, op s, op r)
local notation "D(" F "," n "," s "," r ")" => diagonalRing F T(n,s,r)
local notation "Dx(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F "," n ")" => Fin n → Fin (Frame.dim F) → ℕ

/-- The completed framed diagonal with one more position after simplex degree a. -/
@[expose] def Dnext (F : Frame) (a : ℕ) : CommRingCat := F.completedDiagonal.obj ⦋a+1⦌

/-- The endpoint at the new last position. -/
def pLast (F : Frame) (a : ℕ) : A(F) →+* Dx(F,a+1) :=
  F.powerEndpoint ⦋a+1⦌ (Fin.last (a+1))

theorem pLast_apply (a : ℕ) (f : A(F)) :
    F.pLast a f = F.powerEndpoint ⦋a+1⦌ (Fin.last (a+1)) f := by rfl

section Algebraic
open Masullo.ADII.Scholze.RelativeNerve
open scoped TensorProduct

variable {e : ℕ} (a : ℕ)

local notation "N(" e ")" =>
  Finset.card (Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e)))

private def polyS (e n : ℕ) : S →+* B(e,n) :=
  (polyCoeff e ⦋n⦌).comp MvPolynomial.C

private def polyAnchor (e n : ℕ) : Z(e) →+* B(e,n) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (polyPoint e ⦋n⦌ 0)

private theorem polyAnchor_X (e n : ℕ) (i : Fin e) :
    polyAnchor e n (MvPolynomial.X i) = polyPoint e ⦋n⦌ 0 i :=
  MvPolynomial.eval₂Hom_X' _ _ _

private def polyD (i : Fin e) : B(e,a+1) →+ B(e,a+1) :=
  (fractionPartial (diagonalPresentation e ⦋a+1⦌)
    (coordinateIndex e ⦋a+1⦌ (Fin.last (a+1)) i)).toAddMonoidHom

private theorem polyD_mul (i : Fin e) (u v : B(e,a+1)) :
    polyD a i (u*v) = polyD a i u * v +
      (u + polyS e (a+1) h * polyPoint e ⦋a+1⦌ (Fin.last (a+1)) i *
        polyD a i u) * polyD a i v := by
  have hmul := fractionPartial_mul (diagonalPresentation e ⦋a+1⦌)
    (coordinateIndex e ⦋a+1⦌ (Fin.last (a+1)) i) u v
  rw [map_mul] at hmul
  exact hmul

private theorem polyD_coeff (i : Fin e) (x : MvPolynomial (Fin ((⦋a+1⦌.len+1)*N(e))) S) :
    polyD a i (polyCoeff e ⦋a+1⦌ x) = polyCoeff e ⦋a+1⦌
      (jacksonPolynomial (coordinateIndex e ⦋a+1⦌ (Fin.last (a+1)) i) x) :=
  fractionPartial_coeff (diagonalPresentation e ⦋a+1⦌) _ x

private theorem polyD_scalar (i : Fin e) (c : S) :
    polyD a i (polyS e (a+1) c) = 0 := by
  rw [polyS, RingHom.comp_apply, polyD_coeff, polynomial_C, map_zero]

private theorem polyD_point (i : Fin e) (j : Fin (a+1+1)) (k : Fin e) :
    polyD a i (polyPoint e ⦋a+1⦌ j k) =
      if j = Fin.last (a+1) ∧ k = i then 1 else 0 := by
  have hv {n : ℕ} (l m : Fin n) :
      jacksonPolynomial l (MvPolynomial.X m) = if m = l then 1 else 0 := by
    by_cases he : m = l
    · subst m
      simpa [qInt_eq_sum] using jacksonPolynomial_X_pow l 1
    rw [ite_eq_right he]
    have hh : h ≠ 0 := by
      simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero l))
    rw [mul_zero, jacksonPolynomial_difference, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right he, sub_self]
  have he : coordinateIndex e ⦋a+1⦌ j k = coordinateIndex e ⦋a+1⦌ (Fin.last (a+1)) i ↔
      j = Fin.last (a+1) ∧ k = i := by
    change finProdFinEquiv (j, variableIndex e k) =
      finProdFinEquiv (Fin.last (a+1), variableIndex e i) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  rw [polyPoint, polyD_coeff, hv]
  split
  next h => rw [map_one, ite_eq_left (he.mp h)]
  next h => rw [map_zero, ite_eq_right (mt he.mpr h)]

private theorem polyD_anchor (i : Fin e) (c : Z(e)) :
    polyD a i (polyAnchor e (a+1) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C n =>
    have hone : polyD a i 1 = 0 := by simpa only [map_one] using polyD_scalar a i 1
    rw [show MvPolynomial.C n = (n : Z(e)) by simp, map_intCast, ← zsmul_one, map_zsmul,
      hone, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul_X x k hx =>
    rw [map_mul, polyAnchor_X, polyD_mul, hx, polyD_point, ite_eq_right (by simp), zero_mul,
      mul_zero, add_zero]

private theorem polyD_ideal (i : Fin e) (s r : ℕ+) (x : B(e,a+1))
    (hx : x ∈ diagonalIdeal e ⦋a+1⦌ s (r+1)) :
    polyD a i x ∈ diagonalIdeal e ⦋a+1⦌ s r := by
  let t := polyS e (a+1) h
  let U := diagonalPresentation e ⦋a+1⦌
  change x ∈ (show Ideal B(e,a+1) from U.fractional.G (r.val+1)) ⊔ (Ideal.span {t}) ^ s.val at hx
  change polyD a i x ∈ (show Ideal B(e,a+1) from U.fractional.G r.val) ⊔ (Ideal.span {t}) ^ s.val
  rw [Submodule.mem_sup] at hx ⊢
  obtain ⟨u,hu,v,hv,rfl⟩ := hx
  rw [map_add]
  refine ⟨_, fractionPartial_G U (coordinateIndex e ⦋a+1⦌ (Fin.last (a+1)) i) r.val hu,
    _, ?_, rfl⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv ⊢
  obtain ⟨w,rfl⟩ := hv
  have ht : polyD a i (t ^ s.val) = 0 := by
    unfold t
    rw [← map_pow, polyD_scalar]
  rw [polyD_mul, ht, zero_mul, mul_zero, add_zero, zero_add]
  exact dvd_mul_right _ _

private theorem liftTensorD {P R V W : Type} [CommRing P] [CommRing R] [CommRing V] [CommRing W]
    [Algebra P R] [Algebra P V] (g : R →+* W) (L : V →+ W)
    (bal : ∀ c x, L (algebraMap P V c * x) = g (algebraMap P R c) * L x) :
    ∃ f : R ⊗[P] V →+ W, ∀ y x, f (y ⊗ₜ x) = g y * L x := by
  let b : R →+ V →+ W :=
    { toFun y := (AddMonoidHom.mul (g y)).comp L
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_add' := fun x y => by rw [map_add, map_add]; rfl }
  refine ⟨TensorProduct.liftAddHom (R := P) b ?_, fun _ _ => rfl⟩
  intro c y x
  change g (c • y) * L x = g y * L (c • x)
  rw [Algebra.smul_def, Algebra.smul_def, bal, map_mul, mul_assoc, mul_left_comm]

end Algebraic

section Stages

private def polyAt (F : Frame) (n : ℕ) (s r : ℕ+) : B(F.dim,n) →+* D(F,n,s,r) :=
  (F.fromPoly T(n,s,r)).comp (polyResidue F.dim T(n,s,r))

private theorem polyAt_proj (n : ℕ) (s r : ℕ+) (b : B(F.dim,n)) :
    F.completedProj ⦋n⦌ s r (F.completedPolynomial ⦋n⦌ b) = F.polyAt n s r b :=
  F.completedPolynomial_proj _ _ _ _

private theorem transition_poly (n : ℕ) {s r s' r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r)
    (b : B(F.dim,n)) :
    F.levelTransition ⦋n⦌ hs hr (F.polyAt n s r b) = F.polyAt n s' r' b :=
  by
    rw [← polyAt_proj, ← polyAt_proj]
    exact F.completedProj_transition _ hs hr _

private theorem transition_chart (n : ℕ) {s r s' r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r)
    (x : F.R.obj) :
    F.levelTransition ⦋n⦌ hs hr (F.fromChart T(n,s,r) x) = F.fromChart T(n,s',r') x := by
  rw [levelTransition, ← endpointLift_zero, simplexMap_endpoint]
  exact DFunLike.congr_fun (F.endpointLift_zero _) x

private theorem stage_induction (n : ℕ) (s r : ℕ+) {P : D(F,n,s,r) → Prop}
    (term : ∀ c b, P (F.fromChart T(n,s,r) c * F.polyAt n s r b))
    (add : ∀ x y, P x → P y → P (x+y)) (x : D(F,n,s,r)) : P x := by
  refine F.diagonalRing_induction _ (fun c b => ?_) add x
  obtain ⟨b,rfl⟩ := polyResidue_surjective _ _ b
  exact term c b

private theorem mv_ext {e : ℕ} {R : Type} [CommRing R] {f g : Z(e) →+* R}
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C)
    (g.comp MvPolynomial.C)) n) hX

variable (a : ℕ) (i : Fin F.dim) (s r : ℕ+)

private theorem stage_exists :
    ∃ L : D(F,a+1,s,r+1) →+ D(F,a+1,s,r), ∀ c b,
      L (F.fromChart T(a+1,s,r+1) c * F.polyAt (a+1) s (r+1) b) =
        F.fromChart T(a+1,s,r) c * F.polyAt (a+1) s r (polyD a i b) := by
  let π := polyResidue F.dim T(a+1,s,r+1)
  let g := F.fromChart T(a+1,s,r)
  let L := (F.polyAt (a+1) s r).toAddMonoidHom.comp (polyD a i)
  have hk : π.toAddMonoidHom.ker ≤ L.ker := by
    intro b hb
    exact (congrArg (F.fromPoly T(a+1,s,r)) ((polyResidue_eq_zero_iff F.dim T(a+1,s,r) _).mpr
      (polyD_ideal a i s r b ((polyResidue_eq_zero_iff F.dim T(a+1,s,r+1) b).mp hb)))).trans
        (map_zero (F.fromPoly _))
  obtain ⟨u,hu⟩ := (polyResidue_surjective F.dim T(a+1,s,r+1)).hasRightInverse
  let l := π.toAddMonoidHom.liftOfRightInverse u hu ⟨L,hk⟩
  have hl (b : B(F.dim,a+1)) : l (polyResidue F.dim T(a+1,s,r+1) b) = F.polyAt (a+1) s r (polyD a i b) :=
    π.toAddMonoidHom.liftOfRightInverse_comp_apply u hu ⟨L,hk⟩ b
  have he (r : ℕ+) : (polyResidue F.dim T(a+1,s,r)).comp (polyAnchor F.dim (a+1)) =
      position F.dim T(a+1,s,r) 0 :=
    mv_ext fun j => by rw [RingHom.comp_apply, polyAnchor_X, position_X]
  let _ : Algebra Z(F.dim) F.R.obj := F.coord.toAlgebra
  let _ : Algebra Z(F.dim) (polyQuotient F.dim T(a+1,s,r+1)) :=
    (position F.dim T(a+1,s,r+1) 0).toAlgebra
  have bal : ∀ c x, l (position F.dim T(a+1,s,r+1) 0 c * x) = g (F.coord c) * l x := by
    intro c x
    obtain ⟨b,rfl⟩ := polyResidue_surjective _ _ x
    have hc : g (F.coord c) = F.polyAt (a+1) s r (polyAnchor F.dim (a+1) c) := by
      refine (CategoryTheory.congr_fun (F.diagonalRing_isPushout T(a+1,s,r)).w c).trans ?_
      exact congrArg (F.fromPoly _) (RingHom.congr_fun (he r) c).symm
    rw [← he, RingHom.comp_apply, ← map_mul, hl, hl, polyD_mul, polyD_anchor, zero_mul,
      mul_zero, add_zero, zero_add, map_mul, hc]
  obtain ⟨f,hf⟩ := liftTensorD (P := Z(F.dim)) g l bal
  refine ⟨f, fun x b => ?_⟩
  rw [polyAt, RingHom.comp_apply, fromChart_mul_fromPoly]
  exact (hf x _).trans (congrArg (g x * ·) (hl b))

private def stageD : D(F,a+1,s,r+1) →+ D(F,a+1,s,r) := (stage_exists a i s r).choose

private theorem stageD_term (c : F.R.obj) (b : B(F.dim,a+1)) :
    stageD a i s r (F.fromChart T(a+1,s,r+1) c * F.polyAt (a+1) s (r+1) b) =
      F.fromChart T(a+1,s,r) c * F.polyAt (a+1) s r (polyD a i b) :=
  (stage_exists a i s r).choose_spec c b

private theorem stageD_natural {s' r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r)
    (z : D(F,a+1,s,r+1)) :
    F.levelTransition ⦋a+1⦌ hs hr (stageD a i s r z) =
      stageD a i s' r' (F.levelTransition ⦋a+1⦌ hs (add_le_add_left hr 1) z) := by
  induction z using stage_induction (a+1) s (r+1) with
  | term c b => rw [stageD_term, map_mul, transition_chart, transition_poly, map_mul,
      transition_chart, transition_poly, stageD_term]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem exists_lastD (x : Dx(F,a+1)) :
    ∃ y : Dx(F,a+1), ∀ s r, F.completedProj ⦋a+1⦌ s r y =
      stageD a i s r (F.completedProj ⦋a+1⦌ s (r+1) x) := by
  refine F.exists_of_completedProj ⦋a+1⦌ _ fun hs hr => ?_
  rw [stageD_natural]
  exact congrArg _ (F.completedProj_transition _ hs (add_le_add_left hr 1) x)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Jackson differentiation in the new
last position. The residue at (s,r) uses only the input at (s,r+1). -/
def lastD : Dx(F,a+1) →+ Dx(F,a+1) where
  toFun x := (exists_lastD a i x).choose
  map_zero' := F.completed_ext fun s r => by
    rw [(exists_lastD a i 0).choose_spec, map_zero, map_zero, map_zero]
  map_add' x y := F.completed_ext fun s r => by
    rw [(exists_lastD a i (x+y)).choose_spec, map_add, map_add, map_add,
      (exists_lastD a i x).choose_spec, (exists_lastD a i y).choose_spec]

private theorem lastD_proj (x : Dx(F,a+1)) :
    F.completedProj ⦋a+1⦌ s r (lastD a i x) =
      stageD a i s r (F.completedProj ⦋a+1⦌ s (r+1) x) :=
  (exists_lastD a i x).choose_spec s r

/-- Continuity at every pair of precisions. -/
theorem lastD_congr {x y : Dx(F,a+1)}
    (hxy : F.completedProj ⦋a+1⦌ s (r+1) x = F.completedProj ⦋a+1⦌ s (r+1) y) :
    F.completedProj ⦋a+1⦌ s r (lastD a i x) = F.completedProj ⦋a+1⦌ s r (lastD a i y) := by
  rw [lastD_proj, lastD_proj, hxy]

end Stages

section Rules
open Masullo.ADII.Scholze.RelativeNerve

variable (a : ℕ) (i : Fin F.dim)

private theorem stageD_mul (s r : ℕ+) (x y : D(F,a+1,s,r+1)) :
    let t := F.levelTransition ⦋a+1⦌ (le_refl s) (show r ≤ r+1 by
      rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right ..)
    let L := stageD a i s r
    let c := F.polyAt (a+1) s r (polyS F.dim (a+1) h *
      polyPoint F.dim ⦋a+1⦌ (Fin.last (a+1)) i)
    L (x*y) = L x * t y + (t x + c * L x) * L y := by
  dsimp only
  induction x using stage_induction (a+1) s (r+1) with
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, map_add]; ring
  | term b u =>
    induction y using stage_induction (a+1) s (r+1) with
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add]; ring
    | term d v =>
      rw [mul_mul_mul_comm, ← map_mul, ← map_mul, stageD_term, stageD_term, stageD_term,
        polyD_mul]
      simp only [map_add, map_mul, transition_chart, transition_poly]
      ring

private theorem polyAt_h (n : ℕ) (s r : ℕ+) :
    F.completedProj ⦋n⦌ s r (F.completedDiagonalParameter ⦋n⦌) =
      F.polyAt n s r (polyS F.dim n h) := by
  rw [← powerAnchor_X, powerAnchor_proj, ← Polynomial.coe_X, truncSeries_coe,
    ← hₛ, p₀_h, levelScalar_apply, polyImage_apply]
  rfl

private theorem endpoint_point (n : ℕ) (j : Fin (n+1)) (k : Fin F.dim) :
    F.powerEndpoint ⦋n⦌ j (F.x k) = F.completedPolynomial ⦋n⦌ (polyPoint F.dim ⦋n⦌ j k) := by
  rw [x_def, powerEndpoint_C, completedEndpoint_coordinate]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Twisted Leibniz rule, including
the product of the derivatives with multiplier h yᵢ. -/
theorem lastD_mul (x y : Dx(F,a+1)) :
    lastD a i (x*y) = lastD a i x * y +
      (x + F.completedDiagonalParameter ⦋a+1⦌ * F.pLast a (F.x i) * lastD a i x) *
        lastD a i y := by
  apply F.completed_ext
  intro s r
  rw [lastD_proj, map_mul, stageD_mul]
  have tr (z : Dx(F,a+1)) : F.levelTransition ⦋a+1⦌ (le_refl s)
      (show r ≤ r+1 by rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right ..)
      (F.completedProj ⦋a+1⦌ s (r+1) z) = F.completedProj ⦋a+1⦌ s r z :=
    F.completedProj_transition _ _ _ z
  simp only [tr, map_mul, map_add, lastD_proj, pLast_apply,
    endpoint_point, polyAt_proj, polyAt_h]

/-- Integrability of the last-position differential operators. -/
theorem lastD_commute (j : Fin F.dim) : Function.Commute (lastD a i) (lastD a j) := by
  intro x
  apply F.completed_ext
  intro s r
  simp only [lastD_proj]
  generalize F.completedProj ⦋a+1⦌ s (r+1+1) x = z
  induction z using stage_induction (a+1) s (r+1+1) with
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | term c b =>
    rw [stageD_term, stageD_term, stageD_term, stageD_term]
    exact congrArg (fun z => F.fromChart T(a+1,s,r) c * F.polyAt (a+1) s r z)
      (fractionPartial_commute (diagonalPresentation F.dim ⦋a+1⦌)
        (coordinateIndex F.dim ⦋a+1⦌ (Fin.last (a+1)) i)
        (coordinateIndex F.dim ⦋a+1⦌ (Fin.last (a+1)) j) b)

private theorem lastD_poly (b : B(F.dim,a+1)) :
    lastD a i (F.completedPolynomial ⦋a+1⦌ b) = F.completedPolynomial ⦋a+1⦌ (polyD a i b) := by
  apply F.completed_ext
  intro s r
  rw [lastD_proj, polyAt_proj, polyAt_proj]
  simpa only [map_one, one_mul] using stageD_term a i s r 1 b

private theorem lastD_h : lastD a i (F.completedDiagonalParameter ⦋a+1⦌) = 0 := by
  have he : F.completedDiagonalParameter ⦋a+1⦌ =
      F.completedPolynomial ⦋a+1⦌ (polyS F.dim (a+1) h) := by
    apply F.completed_ext
    intro s r
    rw [polyAt_proj, polyAt_h]
  rw [he, lastD_poly, polyD_scalar, map_zero]

theorem lastD_point (j : Fin (a+1+1)) (k : Fin F.dim) :
    lastD a i (F.powerEndpoint ⦋a+1⦌ j (F.x k)) =
      if j = Fin.last (a+1) ∧ k = i then 1 else 0 := by
  rw [endpoint_point, lastD_poly, polyD_point]
  split <;> simp only [map_one, map_zero]

end Rules

section Regularity
open PowerSeries

/-- Multiplication by a coefficient acts pointwise on the unrestricted
uniqueness assertion of the Newton expansion. -/
theorem CompletedSums.anchor_mul {a : SimplexCategory} {x : F.completedDiagonal.obj a}
    {c : I(F,a.len) → A(F)} (hc : CompletedSums x c) (f : A(F)) :
    CompletedSums (F.powerAnchor a f * x) (fun ν => f * c ν) := by
  intro s r
  obtain ⟨L,hL⟩ := hc s r
  refine ⟨L, fun K hK => ?_⟩
  simp only [map_mul, mul_assoc, ← Finset.mul_sum, hL K hK, toQx_powerAnchor, ρ_p₀Q]

theorem powerAnchor_regular (a : SimplexCategory) {f : A(F)} (hf : IsLeftRegular f) :
    IsLeftRegular (F.powerAnchor a f) := by
  intro x y h
  obtain ⟨c,hc,_⟩ := F.completedExpansion a x
  obtain ⟨b,hb,_⟩ := F.completedExpansion a y
  have he : c = b := by
    have hx := hc.anchor_mul f
    rw [show F.powerAnchor a f * x = F.powerAnchor a f * y from h] at hx
    have hm := (F.completedExpansion a _).unique hx (hb.anchor_mul f)
    exact funext fun ν => hf (congrFun hm ν)
  subst b
  exact ((F.completedSummable_iff a c).mpr fun s => F.sums_restricted a s (hc s)).unique hc hb

private theorem series_regular {R : Type} [CommRing R] (f : PowerSeries R)
    (hf : IsLeftRegular (constantCoeff f)) : IsLeftRegular f := by
  have hpow (n : ℕ) (g : PowerSeries R) (hg : f * g = 0) : X^n ∣ g := by
    induction n generalizing g with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hz : constantCoeff g = 0 := hf (by
        dsimp only
        rw [← map_mul, hg, map_zero, mul_zero])
      obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hz
      rw [mul_left_comm] at hg
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih g (X_mul_cancel (hg.trans (mul_zero X).symm)))
  intro x y hxy
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hpow (n+1) _ (by rw [mul_sub, show f*x = f*y from hxy, sub_self]))
    n (Nat.lt_succ_self _)

private theorem nat_regular (n : ℕ) (hn : 0 < n) : IsLeftRegular (n : F.R.obj) := by
  have hc := F.etale
  algebraize [F.coord]
  have hreg : IsSMulRegular Z(F.dim) (n : Z(F.dim)) :=
    fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
  have hr : IsSMulRegular F.R.obj (algebraMap Z(F.dim) F.R.obj n) := hreg.of_flat
  rw [map_natCast] at hr
  exact hr

private def qEval (F : Frame) : S →+* A(F) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 + X)

private theorem qEval_X : F.qEval Polynomial.X = 1 + X := Polynomial.eval₂_X _ _

private theorem qEval_trunc (s : ℕ+) (x : S) :
    F.truncSeries s (F.qEval x) = F.evalQ s x := by
  suffices e : (F.truncSeries s).comp F.qEval = F.evalQ s from RingHom.congr_fun e x
  refine Polynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, qEval_X, evalQ_X, map_add, map_one, ← Polynomial.coe_X,
    truncSeries_coe, hₛ]

private theorem d_regular (n : ℕ) : IsLeftRegular (F.qEval (d n)) := by
  apply series_regular
  rw [d_eq_prod, map_prod, map_prod]
  apply IsLeftRegular.prod
  intro i _
  simp only [qInt_eq_sum, map_sum, map_pow, qEval_X, map_add, map_one, constantCoeff_X,
    add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact nat_regular _ (Nat.succ_pos _)

private def weightFactor (F : Frame) (n : ℕ) (ν : I(F,n)) : A(F) :=
  F.qEval (∏ j, ∏ i, d (ν j i))

private theorem weightFactor_regular {n : ℕ} (ν : I(F,n)) :
    IsLeftRegular (F.powerAnchor ⦋n⦌ (F.weightFactor n ν)) := by
  apply powerAnchor_regular
  simp only [weightFactor, map_prod]
  exact IsLeftRegular.prod fun j _ => IsLeftRegular.prod fun i _ => d_regular _

/-- Clearing the q-factorials is valid before projecting to finite precision. -/
private theorem gamma_clear {n : ℕ} (ν : I(F,n)) :
    F.powerAnchor ⦋n⦌ (F.weightFactor n ν) * F.Gamma ⦋n⦌ ν =
      ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
        (F.powerEndpoint ⦋n⦌ j.succ (F.x i) -
          (1 + F.completedDiagonalParameter ⦋n⦌) ^ k * F.powerAnchor ⦋n⦌ (F.x i)) := by
  apply F.completed_ext
  intro s r
  have hq : F.completedProj ⦋n⦌ s r (1 + F.completedDiagonalParameter ⦋n⦌) =
      F.levelScalar ⦋n⦌ s r Polynomial.X := by
    rw [← p₀_evalQ, evalQ_X, ← powerAnchor_X, map_add, map_add, map_one, map_one,
      powerAnchor_proj, ← Polynomial.coe_X, truncSeries_coe, hₛ]
  rw [map_mul, gamma_proj, powerAnchor_proj, weightFactor, qEval_trunc, p₀_evalQ,
    gammaLevel_factorial]
  simp only [map_prod, map_sub, map_mul, map_pow, hq, ← powerEndpoint_zero, endpoint_point,
    completedPolynomial_proj]

end Regularity

section BlockMaps
open Masullo.ADII.ToricPresentation

variable {n m : ℕ} (θ : Fin (n+1) → Fin (m+1))

private theorem renameBlocks (e : ℕ) :
    ∃ g : PresentationMap (diagonalPresentation e ⦋n⦌).toAmbient (diagonalPresentation e ⦋n⦌).J
        (diagonalPresentation e ⦋m⦌).toAmbient (diagonalPresentation e ⦋m⦌).J,
      g.toRingHom = (MvPolynomial.rename (blockIndex θ) (R := S)).toRingHom :=
  ToricPresentation.exists_rename _ _ (blockIndex_eval _ _)

private def polyBlocks (e : ℕ) : B(e,n) →+* B(e,m) :=
  fractionalMap (renameBlocks θ e).choose

private theorem polyBlocks_coeff (e : ℕ) (x) :
    polyBlocks θ e (polyCoeff e ⦋n⦌ x) =
      polyCoeff e ⦋m⦌ (MvPolynomial.rename (blockIndex θ) x) :=
  (RingHom.congr_fun (Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap _) _).trans
    ((PresentationMap.tensorMap_algebraMap _ x).trans
      (congrArg (polyCoeff e ⦋m⦌) (RingHom.congr_fun (renameBlocks θ e).choose_spec x)))

private theorem polyBlocks_point (e : ℕ) (j : Fin (n+1)) (i : Fin e) :
    polyBlocks θ e (polyPoint e ⦋n⦌ j i) = polyPoint e ⦋m⦌ (θ j) i := by
  rw [polyPoint, polyBlocks_coeff, MvPolynomial.rename_X, polyPoint, blockIndex,
    coordinateIndex, Equiv.symm_apply_apply, coordinateIndex]

variable (s r : ℕ+)

private def quotientBlocks (e : ℕ) :
    polyQuotient e T(n,s,r) →+* polyQuotient e T(m,s,r) :=
  Ideal.quotientMap (diagonalIdeal e ⦋m⦌ s r) (polyBlocks θ e) (by
    refine sup_le ?_ ?_
    · obtain ⟨hb, -, -⟩ := Masullo.Complete.Globalisation.change_quotients
        (renameBlocks θ e).choose (le_refl r.val)
      exact hb.trans (Ideal.comap_mono le_sup_left)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
        polyBlocks_coeff, AlgHom.commutes]
      exact le_sup_right)

private theorem quotientBlocks_residue (e : ℕ) (x : B(e,n)) :
    quotientBlocks θ s r e (polyResidue e T(n,s,r) x) =
      polyResidue e T(m,s,r) (polyBlocks θ e x) :=
  by
    rw [polyResidue_def, polyResidue_def]
    exact Ideal.quotientMap_mk

private theorem quotientBlocks_position (e : ℕ) (j : Fin (n+1)) :
    (quotientBlocks θ s r e).comp (position e T(n,s,r) j) = position e T(m,s,r) (θ j) :=
  mv_ext fun i => by
    rw [RingHom.comp_apply, position_X, quotientBlocks_residue, polyBlocks_point, position_X]

private theorem quotientBlocks_aug (e : ℕ) (x : polyQuotient e T(n,s,r)) :
    polyAugmentation e T(m,s,r) (quotientBlocks θ s r e x) = polyAugmentation e T(n,s,r) x := by
  have hpos (l : ℕ) (j : Fin (l+1)) :
      (polyAugmentation e T(l,s,r)).comp (position e T(l,s,r) j) = RingHom.id _ :=
    mv_ext fun i => by rw [RingHom.comp_apply, position_X, polyAugmentation_point, RingHom.id_apply]
  let c := polyAugmentation e T(n,s,r) x
  have hn : IsNilpotent (x - position e T(n,s,r) 0 c) := by
    apply polyAugmentation_nil
    rw [map_sub, ← RingHom.comp_apply, hpos, RingHom.id_apply]
    exact sub_self _
  have hz := ((hn.map (quotientBlocks θ s r e)).map (polyAugmentation e T(m,s,r))).eq_zero
  rw [map_sub, map_sub, ← RingHom.comp_apply (quotientBlocks θ s r e), quotientBlocks_position,
    ← RingHom.comp_apply (polyAugmentation e T(m,s,r)) (position _ _ _), hpos,
    RingHom.id_apply, sub_eq_zero] at hz
  exact hz

variable (F)

private theorem stageBlocks_exists :
    ∃ g : D(F,n,s,r) →+* D(F,m,s,r),
      (∀ c, g (F.fromChart T(n,s,r) c) = F.endpointLift T(m,s,r) (θ 0) c) ∧
      ∀ b, g (F.fromPoly T(n,s,r) b) = F.fromPoly T(m,s,r) (quotientBlocks θ s r F.dim b) := by
  let f := F.endpointLift T(m,s,r) (θ 0)
  let l := (F.fromPoly T(m,s,r)).comp (quotientBlocks θ s r F.dim)
  have he : f.comp F.coord = l.comp (position F.dim T(n,s,r) 0) := by
    refine mv_ext fun i => ?_
    simp only [f, l, RingHom.comp_apply, endpointLift_coordinate, position_X]
    rw [quotientBlocks_residue, polyBlocks_point]
  have P := F.diagonalRing_isPushout T(n,s,r)
  let g := P.desc (CommRingCat.ofHom f) (CommRingCat.ofHom l) (CommRingCat.hom_ext he)
  exact ⟨g.hom, fun c => CategoryTheory.congr_fun (P.inl_desc _ _ _) c,
    fun b => CategoryTheory.congr_fun (P.inr_desc _ _ _) b⟩

private def stageBlocks : D(F,n,s,r) →+* D(F,m,s,r) :=
  (stageBlocks_exists F θ s r).choose

private theorem stageBlocks_chart (c : F.R.obj) :
    stageBlocks F θ s r (F.fromChart T(n,s,r) c) = F.endpointLift T(m,s,r) (θ 0) c :=
  (stageBlocks_exists F θ s r).choose_spec.1 c

private theorem stageBlocks_fromPoly (b : polyQuotient F.dim T(n,s,r)) :
    F.stageBlocks θ s r (F.fromPoly T(n,s,r) b) =
      F.fromPoly T(m,s,r) (quotientBlocks θ s r F.dim b) :=
  (stageBlocks_exists F θ s r).choose_spec.2 b

private theorem stageBlocks_poly (b : B(F.dim,n)) :
    stageBlocks F θ s r (F.polyAt n s r b) = F.polyAt m s r (polyBlocks θ F.dim b) := by
  rw [polyAt, RingHom.comp_apply, stageBlocks_fromPoly,
    quotientBlocks_residue]
  rfl

private theorem stageBlocks_endpoint (j : Fin (n+1)) (c : F.R.obj) :
    stageBlocks F θ s r (F.endpointLift T(n,s,r) j c) = F.endpointLift T(m,s,r) (θ j) c := by
  have ha (x : D(F,n,s,r)) : F.diagonalAugmentation T(m,s,r) (stageBlocks F θ s r x) =
      F.diagonalAugmentation T(n,s,r) x := by
    induction x using F.diagonalRing_induction T(n,s,r) with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x b =>
      rw [map_mul, stageBlocks_chart, stageBlocks_fromPoly, map_mul,
        map_mul, endpointLift_augmentation, diagonalAugmentation_chart, diagonalAugmentation_poly,
        diagonalAugmentation_poly, quotientBlocks_aug]
  have he : (stageBlocks F θ s r).comp (F.endpointLift T(n,s,r) j) =
      F.endpointLift T(m,s,r) (θ j) := by
    refine (F.existsUnique_endpointLift _ _).unique ⟨fun i => ?_, fun x => ?_⟩
      ⟨F.endpointLift_coordinate _ _, F.endpointLift_augmentation _ _⟩
    · rw [RingHom.comp_apply, endpointLift_coordinate, stageBlocks_fromPoly,
        quotientBlocks_residue, polyBlocks_point]
    · rw [RingHom.comp_apply, ha, endpointLift_augmentation]
  exact RingHom.congr_fun he c

private theorem stageBlocks_natural {s' r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r) (x : D(F,n,s,r)) :
    F.levelTransition ⦋m⦌ hs hr (stageBlocks F θ s r x) =
      stageBlocks F θ s' r' (F.levelTransition ⦋n⦌ hs hr x) := by
  induction x using stage_induction n s r with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | term c b =>
    rw [map_mul, map_mul, map_mul, map_mul, stageBlocks_chart, stageBlocks_poly, transition_poly,
      transition_chart, transition_poly, stageBlocks_chart, stageBlocks_poly, levelTransition,
      simplexMap_endpoint]
    rfl

private theorem blockLift (x : Dx(F,n)) : ∃ y : Dx(F,m), ∀ s r,
    F.completedProj ⦋m⦌ s r y = stageBlocks F θ s r (F.completedProj ⦋n⦌ s r x) := by
  refine F.exists_of_completedProj ⦋m⦌ _ fun hs hr => ?_
  rw [stageBlocks_natural]
  exact congrArg _ (F.completedProj_transition _ hs hr x)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Reindex the positions of a simplex
by any function, including a permutation that moves the first position. -/
def reindexBlocks : Dx(F,n) →+* Dx(F,m) where
  toFun x := (blockLift F θ x).choose
  map_zero' := F.completed_ext fun s r => by
    rw [(blockLift F θ 0).choose_spec, map_zero, map_zero, map_zero]
  map_one' := F.completed_ext fun s r => by
    rw [(blockLift F θ 1).choose_spec, map_one, map_one, map_one]
  map_add' x y := F.completed_ext fun s r => by
    rw [(blockLift F θ (x+y)).choose_spec, map_add, map_add, map_add,
      (blockLift F θ x).choose_spec, (blockLift F θ y).choose_spec]
  map_mul' x y := F.completed_ext fun s r => by
    rw [(blockLift F θ (x*y)).choose_spec, map_mul, map_mul, map_mul,
      (blockLift F θ x).choose_spec, (blockLift F θ y).choose_spec]

private theorem blocks_proj (x : Dx(F,n)) :
    F.completedProj ⦋m⦌ s r (F.reindexBlocks θ x) = stageBlocks F θ s r (F.completedProj ⦋n⦌ s r x) :=
  (blockLift F θ x).choose_spec s r

theorem reindexBlocks_congr {x y : Dx(F,n)}
    (he : F.completedProj ⦋n⦌ s r x = F.completedProj ⦋n⦌ s r y) :
    F.completedProj ⦋m⦌ s r (F.reindexBlocks θ x) = F.completedProj ⦋m⦌ s r (F.reindexBlocks θ y) := by
  rw [blocks_proj, blocks_proj, he]

theorem reindexBlocks_endpoint (j : Fin (n+1)) (f : A(F)) :
    F.reindexBlocks θ (F.powerEndpoint ⦋n⦌ j f) = F.powerEndpoint ⦋m⦌ (θ j) f := by
  refine RingHom.congr_fun (F.powerEndpoint_unique ⦋m⦌ (θ j)
    ((F.reindexBlocks θ).comp (F.powerEndpoint ⦋n⦌ j)) (fun c => ?_) ?_) f
  · apply F.completed_ext
    intro s r
    rw [RingHom.comp_apply, powerEndpoint_C, blocks_proj, completedEndpoint_proj,
      stageBlocks_endpoint, completedEndpoint_proj]
  · apply F.completed_ext
    intro s r
    rw [RingHom.comp_apply, powerEndpoint_X, blocks_proj, polyAt_h, stageBlocks_poly, polyAt_h,
      polyS, RingHom.comp_apply, polyBlocks_coeff, MvPolynomial.rename_C]
    rfl

end BlockMaps

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The completed partial sums
eventually agree with the section at every pair of precisions. -/
theorem CompletedSums.proj {n : ℕ} {x : Dx(F,n)} {c : I(F,n) → A(F)} (hc : CompletedSums x c)
    (s r : ℕ+) : ∃ L : Finset (I(F,n)), ∀ K, L ⊆ K →
      F.completedProj ⦋n⦌ s r (∑ ν ∈ K, F.powerAnchor ⦋n⦌ (c ν) * F.Gamma ⦋n⦌ ν) =
        F.completedProj ⦋n⦌ s r x := by
  obtain ⟨L,hL⟩ := hc s r
  refine ⟨L, fun K hK => ?_⟩
  rw [map_sum]
  simp only [map_mul, powerAnchor_proj, gamma_proj]
  exact (hL K hK).trans (F.ρ_toQx _ _ _ _)

section Exchange
variable {n m : ℕ}

/-- Continuous ring maps on the framed diagonal are determined by their
restrictions to the power series endpoints. -/
theorem powerEndpoint_ext (g u : Dx(F,n) →+* Dx(F,m))
    (hg : ∀ s r, ∃ s' r', ∀ x y, F.completedProj ⦋n⦌ s' r' x = F.completedProj ⦋n⦌ s' r' y →
      F.completedProj ⦋m⦌ s r (g x) = F.completedProj ⦋m⦌ s r (g y) ∧
      F.completedProj ⦋m⦌ s r (u x) = F.completedProj ⦋m⦌ s r (u y))
    (he : ∀ j f, g (F.powerEndpoint ⦋n⦌ j f) = u (F.powerEndpoint ⦋n⦌ j f))
    (hh : g (F.completedDiagonalParameter ⦋n⦌) = F.completedDiagonalParameter ⦋m⦌) :
    g = u := by
  have ha (f) : g (F.powerAnchor ⦋n⦌ f) = u (F.powerAnchor ⦋n⦌ f) := by
    rw [← powerEndpoint_zero, he]
  have hu : u (F.completedDiagonalParameter ⦋n⦌) = F.completedDiagonalParameter ⦋m⦌ := by
    rw [← hh, ← powerAnchor_X, ha]
  have hs : (g.comp (F.powerAnchor ⦋n⦌)).comp F.qEval =
      (F.powerAnchor ⦋m⦌).comp F.qEval := by
    refine Polynomial.ringHom_ext (fun k => by rw [← @Int.cast_id k]; simp only [map_intCast]) ?_
    simp only [RingHom.comp_apply, qEval_X, map_add, map_one, powerAnchor_X, hh]
  have hw (ν : I(F,n)) : g (F.powerAnchor ⦋n⦌ (F.weightFactor n ν)) =
      F.powerAnchor ⦋m⦌ (F.weightFactor n ν) := RingHom.congr_fun hs _
  have hγ (ν : I(F,n)) : g (F.Gamma ⦋n⦌ ν) = u (F.Gamma ⦋n⦌ ν) := by
    have reg : IsLeftRegular (F.powerAnchor ⦋m⦌ (F.weightFactor n ν)) := by
      apply powerAnchor_regular
      simp only [weightFactor, map_prod]
      exact IsLeftRegular.prod fun _ _ => IsLeftRegular.prod fun _ _ => d_regular _
    apply reg
    dsimp only
    rw [← hw, ← map_mul, ha, ← map_mul, gamma_clear]
    simp only [map_prod, map_sub, map_mul, map_pow, map_add, map_one, hh, hu, he, ha]
  refine RingHom.ext fun x => F.completed_ext fun s r => ?_
  obtain ⟨s',r',ht⟩ := hg s r
  obtain ⟨c,hc,_⟩ := F.completedExpansion ⦋n⦌ x
  obtain ⟨L,hL⟩ := hc.proj s' r'
  obtain ⟨h₁,h₂⟩ := ht _ _ (hL L (le_refl _))
  rw [← h₁, ← h₂]
  simp only [map_sum, map_mul, ha, hγ]

variable (F) (σ : Equiv.Perm (Fin (n+1)))

private theorem perm_cancel (z : Dx(F,n)) :
    F.reindexBlocks σ.symm (F.reindexBlocks σ z) = z := by
  refine RingHom.congr_fun (powerEndpoint_ext
    ((F.reindexBlocks σ.symm).comp (F.reindexBlocks σ)) (RingHom.id _) ?_ ?_ ?_) z
  · exact fun s r => ⟨s,r, fun _ _ h => ⟨F.reindexBlocks_congr σ.symm s r
      (F.reindexBlocks_congr σ s r h), h⟩⟩
  · intro j f
    rw [RingHom.comp_apply, reindexBlocks_endpoint, reindexBlocks_endpoint,
      Equiv.symm_apply_apply, RingHom.id_apply]
  · rw [← F.powerEndpoint_X ⦋n⦌ 0, RingHom.comp_apply, reindexBlocks_endpoint,
      reindexBlocks_endpoint, Equiv.symm_apply_apply]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The automorphism of the completed
diagonal permuting entire positions, including the coefficient position. -/
def permuteBlocks : Dx(F,n) ≃+* Dx(F,n) :=
  { F.reindexBlocks σ with
    invFun := F.reindexBlocks σ.symm
    left_inv := F.perm_cancel σ
    right_inv := F.perm_cancel σ.symm }

theorem permuteBlocks_endpoint (j : Fin (n+1)) (f : A(F)) :
    F.permuteBlocks σ (F.powerEndpoint ⦋n⦌ j f) = F.powerEndpoint ⦋n⦌ (σ j) f :=
  F.reindexBlocks_endpoint σ j f

/-- Regularity of the coordinate in *any* position by moving it to the anchor. -/
theorem endpoint_regular (j : Fin (n+1)) (i : Fin F.dim) :
    IsLeftRegular (F.powerEndpoint ⦋n⦌ j (F.x i)) := by
  intro x y h
  let σ := Equiv.swap j 0
  have he := congrArg (F.permuteBlocks σ) (show F.powerEndpoint ⦋n⦌ j (F.x i) * x =
    F.powerEndpoint ⦋n⦌ j (F.x i) * y from h)
  rw [map_mul, map_mul, permuteBlocks_endpoint, show σ j = 0 from Equiv.swap_apply_left ..,
    powerEndpoint_zero] at he
  exact (F.permuteBlocks σ).injective (powerAnchor_regular _ (hx_regular i).of_mul he)

end Exchange

section Dilation

private theorem etale_series_ext {R B : Type} [CommRing R] [CommRing B] {e : ℕ}
    (c : Z(e) →+* R) (hc : c.Etale) (g u : PowerSeries R →+* B)
    (hX : g PowerSeries.X = u PowerSeries.X) (hn : IsNilpotent (u PowerSeries.X))
    (hx : ∀ j, g (PowerSeries.C (c (MvPolynomial.X j))) =
      u (PowerSeries.C (c (MvPolynomial.X j))))
    (h0 : ∀ t, u PowerSeries.X ∣ g t - u t) : g = u := by
  algebraize [c]
  let φ := g.comp PowerSeries.C
  let ψ := u.comp PowerSeries.C
  have hbase : φ.comp c = ψ.comp c := mv_ext hx
  let _ : Algebra Z(e) B := (φ.comp c).toAlgebra
  let G : R →ₐ[Z(e)] B := { φ with commutes' := fun _ => rfl }
  let U : R →ₐ[Z(e)] B := { ψ with commutes' := fun t => (RingHom.congr_fun hbase t).symm }
  obtain ⟨n,hn⟩ := hn
  let I := Ideal.span {u PowerSeries.X}
  have hI : IsNilpotent I := ⟨n, by
    unfold I
    rw [Ideal.span_singleton_pow, hn]
    exact Ideal.span_singleton_eq_bot.mpr rfl⟩
  have hC (r) : g (PowerSeries.C r) = u (PowerSeries.C r) :=
    DFunLike.congr_fun (Algebra.FormallyUnramified.ext I hI (g₁ := G) (g₂ := U)
      fun t => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h0 (PowerSeries.C t)))) r
  have hp : g.comp Polynomial.coeToPowerSeries.ringHom =
      u.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, hX]
  refine RingHom.ext fun f => ?_
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n f, map_add, map_add, map_mul, map_mul,
    map_pow, map_pow, hX, hn, zero_mul, zero_mul, zero_add, zero_add]
  exact RingHom.congr_fun hp (PowerSeries.trunc n f)

variable (a : ℕ) (i : Fin F.dim)

private theorem lastD_one : lastD a i 1 = 0 := by
  simpa only [map_one] using lastD_poly a i (polyS F.dim (a+1) 1) |>.trans
    (by rw [polyD_scalar, map_zero])

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Dilation of the last coordinate. -/
def lastShift : Dx(F,a+1) →+* Dx(F,a+1) where
  toFun x := x + F.completedDiagonalParameter ⦋a+1⦌ * F.pLast a (F.x i) * lastD a i x
  map_zero' := by rw [map_zero, mul_zero, add_zero]
  map_one' := by rw [lastD_one, mul_zero, add_zero]
  map_add' x y := by rw [map_add, mul_add, add_add_add_comm]
  map_mul' x y := by rw [lastD_mul]; ring

theorem lastShift_apply (x : Dx(F,a+1)) :
    lastShift a i x = x + F.completedDiagonalParameter ⦋a+1⦌ * F.pLast a (F.x i) * lastD a i x :=
  by rfl

theorem lastD_leibniz (x y : Dx(F,a+1)) :
    lastD a i (x*y) = lastD a i x * y + lastShift a i x * lastD a i y :=
  lastD_mul a i x y

private theorem lastShift_ext (j : Fin (a+1+1)) (u : A(F) →+* Dx(F,a+1))
    (hu : u PowerSeries.X = F.completedDiagonalParameter ⦋a+1⦌)
    (hx : ∀ k, lastShift a i (F.powerEndpoint ⦋a+1⦌ j (F.x k)) = u (F.x k))
    (h0 : ∀ f, F.completedDiagonalParameter ⦋a+1⦌ ∣ u f - F.powerEndpoint ⦋a+1⦌ j f)
    (f : A(F)) : lastShift a i (F.powerEndpoint ⦋a+1⦌ j f) = u f := by
  apply F.completed_ext
  intro s r
  let π := F.completedProj ⦋a+1⦌ s r
  refine RingHom.congr_fun (etale_series_ext F.coord F.etale
    (π.comp ((lastShift a i).comp (F.powerEndpoint ⦋a+1⦌ j))) (π.comp u) ?_ ?_ ?_ ?_) f
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, powerEndpoint_X,
      lastShift_apply, lastD_h, mul_zero, add_zero, hu]
  · refine ⟨s.val, ?_⟩
    rw [RingHom.comp_apply, hu]
    have h := F.levelScalar_h_pow ⦋a+1⦌ s r
    rw [levelScalar_apply, polyImage_apply] at h
    rw [show π (F.completedDiagonalParameter ⦋a+1⦌) = _ from polyAt_h _ _ _]
    exact h
  · intro k
    rw [← F.x_def, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hx]
  · intro t
    simp only [RingHom.comp_apply, hu, ← map_sub]
    apply map_dvd
    rw [lastShift_apply, add_comm (F.powerEndpoint ⦋a+1⦌ j t), add_sub_assoc, ← neg_sub (u t)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_neg.mpr (h0 t))

private theorem hy_regular :
    IsLeftRegular (F.completedDiagonalParameter ⦋a+1⦌ * F.pLast a (F.x i)) := by
  rw [pLast_apply]
  exact (F.completedDiagonal_h_regular _).left.mul (F.endpoint_regular _ _)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Dilation intertwines the two
étale lifts on the entire last power series endpoint. -/
theorem lastShift_endpoint (f : A(F)) :
    lastShift a i (F.pLast a f) = F.pLast a (F.shift i f) := by
  simp only [pLast_apply]
  refine lastShift_ext a i _ ((F.powerEndpoint ⦋a+1⦌ (Fin.last (a+1))).comp (F.shift i))
    ?_ ?_ ?_ f
  · rw [RingHom.comp_apply, (F.shift_spec i).1, powerEndpoint_X]
  · intro k
    rw [RingHom.comp_apply, (F.shift_spec i).2.2, lastShift_apply, lastD_point, pLast_apply]
    by_cases e : i = k
    · subst k
      simp only [and_self, ↓reduceIte, map_mul, map_add, map_one, powerEndpoint_X]
      ring
    · simp only [e, Ne.symm e, and_false, ↓reduceIte, mul_zero, add_zero]
  · intro x
    rw [RingHom.comp_apply, ← map_sub, ← partial_spec, map_mul, map_mul, powerEndpoint_X]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The last derivative is the
framed scalar Jackson derivative on that endpoint. -/
theorem lastD_endpoint (f : A(F)) :
    lastD a i (F.pLast a f) = F.pLast a (F.partialOp i f) := by
  apply hy_regular a i
  dsimp only
  have he := lastShift_endpoint a i f
  rw [lastShift_apply] at he
  rw [← eq_sub_iff_add_eq'] at he
  have hx : F.pLast a PowerSeries.X = F.completedDiagonalParameter ⦋a+1⦌ := by
    rw [pLast_apply, powerEndpoint_X]
  rw [he, ← hx, ← map_mul, ← map_mul, partial_spec, map_sub]

/-- Every earlier power series endpoint is constant for the new derivative. -/
theorem lastD_previous (j : Fin (a+1+1)) (hj : j ≠ Fin.last (a+1)) (f : A(F)) :
    lastD a i (F.powerEndpoint ⦋a+1⦌ j f) = 0 := by
  have he := lastShift_ext a i j (F.powerEndpoint ⦋a+1⦌ j) (F.powerEndpoint_X _ j)
    (fun k => by rw [lastShift_apply, lastD_point, ite_eq_right (fun h => hj h.1),
      mul_zero, add_zero]) (fun x => by rw [sub_self]; exact dvd_zero _) f
  rw [lastShift_apply, add_eq_left] at he
  exact hy_regular a i (he.trans (mul_zero _).symm)

theorem lastD_anchor (f : A(F)) : lastD a i (F.powerAnchor ⦋a+1⦌ f) = 0 := by
  rw [← powerEndpoint_zero]
  exact lastD_previous a i 0 (by simp) f

theorem lastD_anchor_mul (f : A(F)) (x : Dx(F,a+1)) :
    lastD a i (F.powerAnchor ⦋a+1⦌ f * x) = F.powerAnchor ⦋a+1⦌ f * lastD a i x := by
  rw [lastD_mul, lastD_anchor, zero_mul, mul_zero, add_zero, zero_add]

end Dilation

section Newton
open Finset

private def numerator {R : Type} [CommRing R] (q x y : R) (n : ℕ) :=
  ∏ k ∈ range n, (y - q^k * x)

private theorem numerator_succ {R : Type} [CommRing R] (q x y : R) (n : ℕ) :
    numerator q x y (n+1) = (y-q^n*x) * numerator q x y n := by
  rw [numerator, prod_range_succ, mul_comm]
  rfl

/-- The one-variable Jackson identity with the factorial cleared. -/
private theorem jackson_num {R : Type} [CommRing R] (D : R →+ R) (h x y : R)
    (hD : ∀ u v, D (u*v) = D u * v + (u + h*y*D u)*D v)
    (h1 : D 1 = 0) (hx : ∀ k : ℕ, D ((1+h)^k * x) = 0) (hy : D y = 1) (n : ℕ) :
    D (numerator (1+h) x y n) =
      (∑ k ∈ range n, (1+h)^k) * numerator (1+h) x y (n-1) := by
  induction n with
  | zero => simp only [numerator, range_zero, prod_empty, h1, sum_empty, zero_mul]
  | succ n ih =>
    rw [numerator_succ, hD, map_sub, hx, hy, sub_zero, one_mul, mul_one, ih,
      Nat.add_sub_cancel, sum_range_succ', pow_zero]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, numerator_succ]
      simp only [pow_succ' (1+h) _, ← mul_sum]
      ring

private theorem killed_product {ι R : Type} [CommRing R] (D : R →+ R) (c : R)
    (hD : ∀ u v, D (u*v) = D u * v + (u + c*D u)*D v) (h1 : D 1 = 0)
    (L : Finset ι) (f : ι → R) (hf : ∀ j ∈ L, D (f j) = 0) :
    D (∏ j ∈ L, f j) = 0 := by
  classical
  induction L using Finset.induction_on with
  | empty => rw [prod_empty, h1]
  | @insert i L hi ih =>
    rw [prod_insert hi, hD, hf i (mem_insert_self ..), ih (fun j hj => hf j (mem_insert_of_mem hj)),
      zero_mul, mul_zero, add_zero]

/-- Decrement only the chosen variable in the new last row. -/
@[expose] def lastPred {a e : ℕ} (ν : Fin (a+1) → Fin e → ℕ) (i : Fin e) :
    Fin (a+1) → Fin e → ℕ :=
  fun j k => if (j,k) = (Fin.last a,i) then ν j k - 1 else ν j k

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The lowered Newton element,
with value zero when the indicated exponent was zero. -/
@[expose] def fall (F : Frame) {a : ℕ} (ν : I(F,a+1)) (i : Fin F.dim) : Dx(F,a+1) :=
  if ν (Fin.last a) i = 0 then 0 else F.Gamma ⦋a+1⦌ (lastPred ν i)

variable (a : ℕ) (i : Fin F.dim) (ν : I(F,a+1))

private def numAt (z : Fin (a+1) × Fin F.dim) :=
  numerator (1 + F.completedDiagonalParameter ⦋a+1⦌) (F.powerAnchor ⦋a+1⦌ (F.x z.2))
    (F.powerEndpoint ⦋a+1⦌ z.1.succ (F.x z.2)) (ν z.1 z.2)

private theorem gamma_num :
    F.powerAnchor ⦋a+1⦌ (F.weightFactor (a+1) ν) * F.Gamma ⦋a+1⦌ ν =
      ∏ z, numAt a ν z := by
  rw [gamma_clear, Fintype.prod_prod_type]
  rfl

private theorem lastD_qx (k : Fin F.dim) (l : ℕ) :
    lastD a i ((1 + F.completedDiagonalParameter ⦋a+1⦌)^l * F.powerAnchor ⦋a+1⦌ (F.x k)) = 0 := by
  rw [← powerAnchor_X, ← map_one (F.powerAnchor ⦋a+1⦌), ← map_add, ← map_pow,
    ← map_mul, lastD_anchor]

private theorem lastD_other (z : Fin (a+1) × Fin F.dim) (hz : z ≠ (Fin.last a,i)) :
    lastD a i (numAt a ν z) = 0 := by
  rw [numAt, numerator]
  refine killed_product _ _ (lastD_mul a i) (lastD_one a i) _ _ (fun k _ => ?_)
  have he : ¬ (z.1.succ = Fin.last (a+1) ∧ z.2 = i) := fun h =>
    hz (Prod.ext (Fin.succ_injective _ h.1) h.2)
  rw [map_sub, lastD_qx, lastD_point, ite_eq_right he, sub_self]

private theorem lastD_num :
    lastD a i (∏ z, numAt a ν z) =
      F.powerAnchor ⦋a+1⦌ (F.qEval (qInt (ν (Fin.last a) i))) *
        ∏ z, numAt a (lastPred ν i) z := by
  let b := (Fin.last a,i)
  have hother : lastD a i (∏ z ∈ univ.erase b, numAt a ν z) = 0 :=
    killed_product _ _ (lastD_mul a i) (lastD_one a i) _ _
      (fun z hz => lastD_other a i ν z (mem_erase.mp hz).1)
  have he : (∏ z ∈ univ.erase b, numAt a (lastPred ν i) z) =
      ∏ z ∈ univ.erase b, numAt a ν z := by
    refine prod_congr rfl fun z hz => ?_
    rw [numAt, numAt, lastPred, ite_eq_right (mem_erase.mp hz).1]
  rw [← mul_prod_erase _ _ (mem_univ b), ← mul_prod_erase _ (numAt a (lastPred ν i))
    (mem_univ b), he, lastD_mul, hother, mul_zero, add_zero, ← mul_assoc]
  apply congrArg (· * _)
  have hy : lastD a i (F.pLast a (F.x i)) = 1 := by
    rw [pLast_apply, lastD_point, ite_eq_left ⟨rfl,rfl⟩]
  have hj := jackson_num (lastD a i) _ _ _ (lastD_mul a i) (lastD_one a i) (lastD_qx a i i)
    hy (ν (Fin.last a) i)
  simp only [qInt_eq_sum, map_sum, map_pow, qEval_X, map_add, map_one, powerAnchor_X,
    numAt, b, lastPred, ↓reduceIte]
  rw [pLast_apply] at hj
  exact hj

private theorem factor_pred (hn : ν (Fin.last a) i ≠ 0) :
    F.weightFactor (a+1) ν = F.qEval (qInt (ν (Fin.last a) i)) *
      F.weightFactor (a+1) (lastPred ν i) := by
  rw [weightFactor, weightFactor, ← map_mul]
  apply congrArg
  let b := (Fin.last a,i)
  rw [← Fintype.prod_prod_type' (fun j k => d (ν j k)),
    ← Fintype.prod_prod_type' (fun j k => d (lastPred ν i j k)),
    ← mul_prod_erase _ _ (mem_univ b), ← mul_prod_erase _ (fun z => d (lastPred ν i z.1 z.2))
      (mem_univ b), ← mul_assoc]
  apply congrArg₂ (· * ·)
  · simp only [lastPred, b, ↓reduceIte]
    generalize ν (Fin.last a) i = l at hn ⊢
    cases l with
    | zero => contradiction
    | succ l => rw [Nat.add_sub_cancel, d_eq_prod, prod_range_succ, ← d_eq_prod, mul_comm]
  · refine prod_congr rfl fun z hz => ?_
    rw [lastPred, ite_eq_right (mem_erase.mp hz).1]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Differentiation lowers the
Newton exponent with coefficient one, even on a higher simplex. -/
theorem lastD_gamma :
    lastD a i (F.Gamma ⦋a+1⦌ ν) = F.fall ν i := by
  apply weightFactor_regular ν
  dsimp only
  rw [← lastD_anchor_mul, gamma_num, lastD_num, fall]
  split
  next hn => rw [hn, qInt_eq_sum, range_zero, sum_empty, map_zero, map_zero, zero_mul, mul_zero]
  next hn => rw [factor_pred a i ν hn, map_mul, mul_assoc, gamma_num]

end Newton

section Coefficients
open Finset

/-- Increment the selected exponent in the last row. -/
@[expose] def lastSucc {a e : ℕ} (i : Fin e) (ν : Fin (a+1) → Fin e → ℕ) :
    Fin (a+1) → Fin e → ℕ :=
  fun j k => if (j,k) = (Fin.last a,i) then ν j k + 1 else ν j k

variable {a : ℕ} (i : Fin F.dim)

theorem lastPred_lastSucc (ν : I(F,a+1)) : lastPred (lastSucc i ν) i = ν := by
  funext j k
  simp only [lastPred, lastSucc]
  split <;> simp only [Nat.add_sub_cancel]

theorem lastSucc_lastPred (ν : I(F,a+1)) (h : ν (Fin.last a) i ≠ 0) :
    lastSucc i (lastPred ν i) = ν := by
  funext j k
  simp only [lastPred, lastSucc]
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    omega
  next => rfl

theorem lastD_gamma_succ (ν : I(F,a+1)) :
    lastD a i (F.Gamma ⦋a+1⦌ (lastSucc i ν)) = F.Gamma ⦋a+1⦌ ν := by
  rw [lastD_gamma, fall, lastPred_lastSucc, ite_eq_right]
  simp only [lastSucc, ↓reduceIte, Nat.succ_ne_zero, not_false_eq_true]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The termwise derivative of
a convergent series has its coefficients shifted by one. -/
theorem CompletedSums.lastD_shift {x : Dx(F,a+1)} {c : I(F,a+1) → A(F)}
    (hc : CompletedSums x c) :
    CompletedSums (lastD a i x) (fun ν => c (lastSucc i ν)) := by
  classical
  intro s r
  obtain ⟨L,hL⟩ := hc.proj s (r+1)
  refine ⟨L.image (fun ν => lastPred ν i), fun K hK => ?_⟩
  let t (ν : I(F,a+1)) := F.powerAnchor ⦋a+1⦌ (c ν) * F.Gamma ⦋a+1⦌ ν
  let U := K.image (lastSucc i)
  have h := lastD_congr a i s r (hL (L ∪ U) subset_union_left)
  have he : (∑ ν ∈ L ∪ U, lastD a i (t ν)) = ∑ ν ∈ U, lastD a i (t ν) := by
    symm
    apply sum_subset subset_union_right
    intro ν hν hn
    have hz : ν (Fin.last a) i = 0 := by
      by_contra hne
      have hνL := (mem_union.mp hν).resolve_right hn
      exact hn (mem_image.mpr ⟨lastPred ν i, hK (mem_image_of_mem _ hνL),
        lastSucc_lastPred i ν hne⟩)
    unfold t
    rw [lastD_anchor_mul, lastD_gamma, fall, ite_eq_left hz, mul_zero]
  have hi : Function.Injective (lastSucc (a := a) i) :=
    Function.LeftInverse.injective (g := fun ν => lastPred ν i) (lastPred_lastSucc i)
  rw [ρ_toQx, ← h, map_sum (lastD a i)]
  change _ = F.completedProj ⦋a+1⦌ s r (∑ ν ∈ L ∪ U, lastD a i (t ν))
  rw [he, sum_image hi.injOn, map_sum]
  simp only [t, lastD_anchor_mul, lastD_gamma_succ, map_mul, powerAnchor_proj, gamma_proj]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The Newton coefficients of a section
of the full two-limit diagonal, as power series in h. -/
def taylorCoeff (F : Frame) (n : ℕ) (x : Dx(F,n)) : I(F,n) → A(F) :=
  (F.completedExpansion ⦋n⦌ x).exists.choose

theorem sums_taylorCoeff (n : ℕ) (x : Dx(F,n)) : CompletedSums x (F.taylorCoeff n x) :=
  (F.completedExpansion ⦋n⦌ x).exists.choose_spec

theorem taylorCoeff_lastD (x : Dx(F,a+1)) (ν : I(F,a+1)) :
    F.taylorCoeff (a+1) (lastD a i x) ν = F.taylorCoeff (a+1) x (lastSucc i ν) :=
  congrFun ((F.completedExpansion ⦋a+1⦌ _).unique (sums_taylorCoeff _ _)
    ((sums_taylorCoeff _ x).lastD_shift i)) ν

end Coefficients

section Previous

variable (a : ℕ) (i : Fin F.dim)

open NewtonTensor in
/-- The anchor-linear operator for tensoring with a coefficient module. -/
def lastDLinear : Dx(F,a+1) →ₗ[A(F)] Dx(F,a+1) where
  toFun := lastD a i
  map_add' := map_add _
  map_smul' f x := lastD_anchor_mul a i f x

open NewtonTensor in
theorem lastDLinear_apply (x : Dx(F,a+1)) : lastDLinear a i x = lastD a i x := by rfl

/-- The entire completed simplex on any collection of previous positions
is held fixed, even if its first position moves. -/
theorem lastD_previous_blocks {n : ℕ} (θ : Fin (n+1) → Fin (a+1+1))
    (hθ : ∀ j, θ j ≠ Fin.last (a+1)) (x : Dx(F,n)) :
    lastD a i (F.reindexBlocks θ x) = 0 := by
  have he : (lastShift a i).comp (F.reindexBlocks θ) = F.reindexBlocks θ := by
    apply powerEndpoint_ext
    · intro s r
      refine ⟨s,r+1, fun x y h => ?_⟩
      have hr : r ≤ r+1 := by rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right ..
      have h' := F.reindexBlocks_congr θ s (r+1) h
      have h₀ := congrArg (F.levelTransition ⦋a+1⦌ (le_refl s) hr) h'
      have ht (z : Dx(F,a+1)) := F.completedProj_transition ⦋a+1⦌ (le_refl s) hr z
      have h₁ := (ht _).symm.trans (h₀.trans (ht _))
      refine ⟨?_,h₁⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, lastShift_apply, lastShift_apply,
        map_add, map_add, h₁]
      simp only [map_mul, lastD_congr a i s r h']
    · intro j f
      rw [RingHom.comp_apply, reindexBlocks_endpoint, lastShift_apply, lastD_previous _ _ _ (hθ j),
        mul_zero, add_zero]
    · rw [RingHom.comp_apply, ← F.powerEndpoint_X ⦋n⦌ 0, reindexBlocks_endpoint, powerEndpoint_X,
        lastShift_apply, lastD_h, mul_zero, add_zero]
  have hx := RingHom.congr_fun he x
  rw [RingHom.comp_apply, lastShift_apply, add_eq_left] at hx
  exact hy_regular a i (hx.trans (mul_zero _).symm)

theorem lastD_commute_shift (j : Fin F.dim) (hij : i ≠ j) :
    Function.Commute (lastD a i) (lastShift a j) := by
  intro x
  have hz : lastD a i (F.pLast a (F.x j)) = 0 := by
    rw [lastD_endpoint, partial_x, ite_eq_right hij, map_zero]
  rw [lastShift_apply, map_add, lastD_mul, lastD_mul, lastD_h, hz, (lastD_commute a i j).eq, lastShift_apply]
  ring

theorem lastShift_commute (j : Fin F.dim) :
    Function.Commute (lastShift a i) (lastShift a j) := by
  by_cases he : j = i
  · subst j
    exact Function.Commute.refl _
  intro x
  have hz : lastShift a i (F.pLast a (F.x j)) = F.pLast a (F.x j) := by
    rw [lastShift_endpoint, (F.shift_spec i).2.2, ite_eq_right (Ne.symm he)]
  have hh : lastShift a i (F.completedDiagonalParameter ⦋a+1⦌) =
      F.completedDiagonalParameter ⦋a+1⦌ := by rw [lastShift_apply, lastD_h, mul_zero, add_zero]
  rw [lastShift_apply a j, map_add, map_mul, map_mul, hh, hz,
    ← (lastD_commute_shift a j i he).eq, lastShift_apply a j]

end Previous

/-- Reindexing by a monotone function agrees with the original diagonal functor. -/
theorem reindexBlocks_simplex {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    F.reindexBlocks θ.toOrderHom = (F.completedDiagonal.map θ).hom := by
  apply powerEndpoint_ext
  · intro s r
    refine ⟨s,r,fun x y h => ⟨F.reindexBlocks_congr _ _ _ h, ?_⟩⟩
    exact (F.completedDiagonal_map_proj θ s r x).trans
      ((congrArg _ h).trans (F.completedDiagonal_map_proj θ s r y).symm)
  · intro j f
    rw [reindexBlocks_endpoint, powerEndpoint_vertex, powerEndpoint_vertex]
    exact (CategoryTheory.congr_fun (F.completedDiagonal.map_comp
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) θ) (F.vertexIso.symm f))
  · rw [← F.powerEndpoint_X ⦋n⦌ 0, reindexBlocks_endpoint, powerEndpoint_X]

section Evaluation
variable {n : ℕ}

private theorem fold_gamma (ν : I(F,n)) (hν : ν ≠ 0) :
    F.reindexBlocks (fun _ : Fin (n+1) => (0 : Fin 1)) (F.Gamma ⦋n⦌ ν) = 0 := by
  let g := F.reindexBlocks (fun _ : Fin (n+1) => (0 : Fin 1))
  have he (f : A(F)) : g (F.powerAnchor ⦋n⦌ f) = F.powerAnchor ⦋0⦌ f := by
    rw [← powerEndpoint_zero, ← powerEndpoint_zero F ⦋0⦌]
    exact F.reindexBlocks_endpoint _ _ _
  have reg : IsLeftRegular (F.powerAnchor ⦋0⦌ (F.weightFactor n ν)) := by
    apply powerAnchor_regular
    simp only [weightFactor, map_prod]
    exact IsLeftRegular.prod fun _ _ => IsLeftRegular.prod fun _ _ => d_regular _
  obtain ⟨j,i,hji⟩ : ∃ j i, ν j i ≠ 0 := by
    by_contra! h
    exact hν (funext fun j => funext (h j))
  apply reg
  dsimp only
  rw [mul_zero, ← he, ← map_mul, gamma_clear, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hji)) ?_
  rw [pow_zero, one_mul, map_sub, he]
  unfold g
  rw [reindexBlocks_endpoint, powerEndpoint_zero, sub_self]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Setting all positions equal
extracts the constant Newton coefficient. Together with `taylorCoeff_lastD`
this evaluates successive derivatives on the diagonal. -/
theorem taylorCoeff_zero (x : Dx(F,n)) :
    F.reindexBlocks (fun _ : Fin (n+1) => (0 : Fin 1)) x =
      F.powerAnchor ⦋0⦌ (F.taylorCoeff n x 0) := by
  classical
  apply F.completed_ext
  intro s r
  obtain ⟨L,hL⟩ := (sums_taylorCoeff n x).proj s r
  rw [← F.reindexBlocks_congr _ s r (hL (insert 0 L) (Finset.subset_insert _ _)), map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self ..)]
  · rw [map_mul, show F.Gamma ⦋n⦌ 0 = 1 from F.gamma_zero _, map_one, mul_one,
      ← powerEndpoint_zero, reindexBlocks_endpoint, powerEndpoint_zero]
  · intro ν _ hn
    rw [map_mul, fold_gamma ν hn, mul_zero]

end Evaluation

open scoped TensorProduct NewtonTensor in
/-- Paper: Complete (I.3.4.2.4), p. 94. The ordered iterates sum to a unique
section of the completed first diagonal with coefficients in M. -/
theorem iterate_summable (M : F.Connection) (v : M.M) :
    ∃! x : Dx(F,1) ⊗[A(F)] M.M, CompletedModuleSums x (fun ν =>
      (List.finRange F.dim).foldr (fun i w => (M.D i)^[ν 0 i] w) v) := by
  have := M.finite
  have := M.projective
  apply (F.completedModuleSummable_iff ⦋1⦌ _).mpr
  intro k s
  obtain ⟨b,hb⟩ := iterate_small M k s
  refine (Set.finite_range (fun t : Fin 1 → Fin F.dim → Fin b =>
    fun j i => (t j i).val)).subset ?_
  intro ν hν
  have h : (∑ i, ν 0 i) < b := lt_of_not_ge fun e => hν (hb (ν 0) e v)
  refine ⟨fun j i => ⟨ν j i, ?_⟩, rfl⟩
  rw [Subsingleton.elim j 0]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := ν 0) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) h

end Masullo.ADII.Site.Frame
