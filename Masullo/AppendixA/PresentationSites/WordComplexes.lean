module

public import Masullo.AppendixA.PresentationSites.ObstructionAndDescent
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Masullo.AppendixA.PresentationSites.WordComplexes_Imports

/-! Complete, Appendix A.

ADI v1, §§5.4–5.5, pp. 59–64: the category of sequences of labels, its alternating complexes,
and the ambient algebra of a sequence.

The category `Word I` of nonempty sequences of labels (Definition 5.5.1, `def:i46-word-ambient`),
`Δ_inj` as the one-letter sequences (Definition 5.4.1), the alternating complex of a covariant
diagram on sequences, which represents derived sections on the indiscrete sites of Definitions
5.4.2 and 5.5.3 (proofs of Propositions 5.4.4 and 5.5.7), and the ambient `A_w` with its list `v_w`
for a family of presentations with chosen equations (Definition 5.5.1, and Definition 5.4.1 for a
single presentation).

Universes: Definition 5.5.1 allows a family containing every presentation with chosen equations in
the fixed universe, so the labels live in an arbitrary universe `u` (for instance `I = MarkedObj R :
Type 1`); the coefficient modules stay small and the alternating complexes live in
`ModuleCat.{u}`.

The ambient `A_n = P^{⊗(n+1)}[U_{ij}]` of Definition 5.4.1 is the one-letter case of the ambient
`A_w = (A_{i₀} ⊗ ⋯ ⊗ A_{iₙ})[U_{bc}]` of a sequence: on the word `(∗, …, ∗)` of length `n + 1` the two
constructions coincide literally (the same selector `s` is placed in every pair of positions, as
"repeated occurrences of the same ordered pair of labels use the same chosen lift").

The `Λ`-structure, augmentation and regularity of the tensor ambients (Proposition 3.3.18 /
Lemma 5.5.2) are constructed in the proof of `exists_wordPres`. The presentation of `A_w` is then
chosen by its characterizing properties, and the factor inclusions likewise (`exists_wordMap`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

universe u

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Sequences of labels and `Δ_inj` -/

section Words

/-- Paper: Complete Definition A.5.5.1, p. 539, and Definition 5.4.1, pp. 59–60. A nonempty finite sequence of
labels `w = (i₀, …, iₙ)`; positions are distinguished even at repeated letters. -/
structure Word (I : Type u) where
  /-- The sequence has `len + 1` positions. -/
  len : ℕ
  /-- The label at each position. -/
  letter : Fin (len + 1) → I

/-- Paper: Complete Definition A.5.5.1, p. 539. An arrow `w → w'`: an increasing injection of positions
identifying `w` with the corresponding subsequence of `w'`. -/
@[ext]
structure Word.Hom {I : Type u} (w w' : Word I) where
  /-- The increasing injection of positions. -/
  emb : Fin (w.len + 1) ↪o Fin (w'.len + 1)
  /-- It identifies `w` with a subsequence of `w'`. -/
  compat : ∀ b, w'.letter (emb b) = w.letter b

/-- Paper: Complete Definition A.5.5.1, p. 539. The category of sequences, with the subsequence inclusions. -/
instance instCategoryWordSec5e (I : Type u) : Category (Word I) where
  Hom := Word.Hom
  id _ := ⟨RelEmbedding.refl _, fun _ ↦ rfl⟩
  comp f g := ⟨f.emb.trans g.emb, fun b ↦ (g.compat _).trans (f.compat b)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Paper: Complete Definition A.5.4.1, p. 534. The category `Δ_inj` of the nonempty ordinals `[n]` and
strictly increasing maps, realized as the sequences in a single letter. -/
@[expose] def DeltaInj : Type := Word Unit

/-- Paper: Complete Definition A.5.4.1, p. 534. The category structure on `Δ_inj`. -/
instance instCategoryDeltaInjSec5e : Category DeltaInj := inferInstanceAs (Category (Word Unit))

/-- Paper: Complete Definition A.5.4.1, p. 534. The ordinal `[n] = {0, …, n}` of `Δ_inj`. -/
@[expose] def DeltaInj.mk (n : ℕ) : DeltaInj := (⟨n, fun _ ↦ ()⟩ : Word Unit)

/-- Paper: Complete Definition A.5.4.1, p. 534. Arrows `[n] → [n']` of `Δ_inj` are exactly the strictly
increasing maps `{0, …, n} → {0, …, n'}`. -/
theorem deltaInj_hom (n n' : ℕ) :
    Nonempty ((DeltaInj.mk n ⟶ DeltaInj.mk n') ≃ (Fin (n + 1) ↪o Fin (n' + 1))) :=
  ⟨{ toFun := fun f ↦ Word.Hom.emb f
     invFun := fun e ↦ (⟨e, fun _ ↦ rfl⟩ : Word.Hom (⟨n, fun _ ↦ ()⟩ : Word Unit) ⟨n', fun _ ↦ ()⟩)
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl }⟩

/-- Paper: Complete Proposition A.5.4.4, proof, and Proposition A.5.5.8, proof, pp. 535, 541. The coface
`u_j : w ∖ j → w` omitting position `j` of a sequence of length `n + 2`. -/
@[expose] def faceHom {I : Type u} {n : ℕ} (w : Fin (n + 2) → I) (j : Fin (n + 2)) :
    (⟨n, w ∘ j.succAbove⟩ : Word I) ⟶ ⟨n + 1, w⟩ :=
  ⟨Fin.succAboveOrderEmb j, fun _ ↦ rfl⟩

end Words

/-! ### The alternating complex of a covariant diagram on sequences -/

section Sec5eAltHelpers

private theorem sec5e_alt_succAbove (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hji : (j : ℕ) ≤ i) :
    (Fin.succAboveOrderEmb i).trans (Fin.succAboveOrderEmb j) =
      (Fin.succAboveOrderEmb (j.castLT (lt_of_le_of_lt hji i.is_lt))).trans
        (Fin.succAboveOrderEmb i.succ) := by
  ext k
  simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply,
    Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_castLT] at * <;> omega

private theorem sec5e_alt_sq {M : Type*} [AddCommGroup M] {n : ℕ}
    (G : (Fin (n + 1) ↪o Fin (n + 3)) → M) :
    ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (i : ℕ))) •
      G ((Fin.succAboveOrderEmb i).trans (Fin.succAboveOrderEmb j)) = 0 := by
  rw [← Finset.sum_product']
  let Pr := Fin (n + 3) × Fin (n + 2)
  let Sd : Finset Pr := {p : Pr | (p.1 : ℕ) ≤ (p.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl Sd, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ p : Pr, p ∈ Sd → Pr := fun p hp =>
    (p.2.succ, Fin.castLT p.1 (lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.2.is_lt))
  apply Finset.sum_bij φ
  · intro p hp
    simp_rw [Sd, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hp ⊢
    omega
  · rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' h
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    simp only [φ] at h1 h2
    rw [Prod.mk_inj]
    refine ⟨?_, Fin.succ_injective _ h1⟩
    have h3 := congr_arg Fin.val h2
    simp only [Fin.val_castLT] at h3
    exact Fin.ext h3
  · rintro ⟨j', i'⟩ hp'
    simp_rw [Sd, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hp'
    have hj' : j' ≠ 0 := by
      rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hp'
    refine ⟨(Fin.castSucc i', j'.pred hj'), ?_, ?_⟩
    · simp only [Sd, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp only [φ, Fin.succ_pred, Fin.castLT_castSucc]
  · rintro ⟨j, i⟩ hp
    have hji : (j : ℕ) ≤ i := by simpa [Sd] using hp
    simp only [φ]
    rw [sec5e_alt_succAbove n i j hji, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

end Sec5eAltHelpers

section Alternating

variable {k : Type} [CommRing k] {I : Type u} (F : Word I ⥤ ModuleCat.{0} k)

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541 (and Proposition 5.4.4, proof, p. 60). The degree `n`
term `C^n = ∏_{w ∈ I^{n+1}} M_w` of the alternating complex (in the universe `u` of the labels; the
coefficient ring `k` is `S` or `Ŝ`). -/
@[expose] def altTerm (n : ℕ) : ModuleCat.{u} k :=
  ModuleCat.of k (∀ w : Fin (n + 1) → I, F.obj ⟨n, w⟩)

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The alternating coface differential
`(dc)_w = Σ_{j=0}^{n+1} (−1)ʲ uⱼ(c_{w∖j})`. -/
@[expose] def altD (n : ℕ) : altTerm F n ⟶ altTerm F (n + 1) :=
  ModuleCat.ofHom (LinearMap.pi fun w ↦ ∑ j : Fin (n + 2),
    ((-1 : ℤ) ^ (j : ℕ)) • ((F.map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove)))

section Sec5eAltApply

private theorem sec5e_altD_apply (m : ℕ) (x : altTerm F m) (v : Fin (m + 2) → I) :
    (altD F m).hom x v =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (faceHom v j)).hom (x (v ∘ j.succAbove)) := by
  refine (LinearMap.sum_apply Finset.univ (fun j : Fin (m + 2) ↦ ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.map (faceHom v j)).hom ∘ₗ LinearMap.proj (R := k)
      (φ := fun w : Fin (m + 1) → I ↦ F.obj ⟨m, w⟩) (v ∘ j.succAbove))) x).trans ?_
  rfl

end Sec5eAltApply

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The alternating coface differential squares to zero. -/
theorem altD_comp (n : ℕ) : altD F n ≫ altD F (n + 1) = 0 := by
  ext c
  funext w
  have key := sec5e_alt_sq (n := n) (M := F.obj ⟨n + 2, w⟩) fun e ↦
    (F.map (X := (⟨n, w ∘ e⟩ : Word I)) (Y := ⟨n + 2, w⟩) ⟨e, fun _ ↦ rfl⟩).hom (c (w ∘ e))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, sec5e_altD_apply]
  simp only [sec5e_altD_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp]
    rfl
  · rfl

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541, and Proposition 5.4.4, proof, p. 60. The alternating
complex `C^•` of a covariant diagram of `S`-modules on sequences (on `Δ_inj` it has term `M([n])`
in degree `n` and differential `Σᵢ (−1)ⁱ M(δⁱ)`). -/
@[expose] def altComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (altTerm F) (altD F) (altD_comp F)

variable {F} {G : Word I ⥤ ModuleCat.{0} k}

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. A map of diagrams acts componentwise on the
alternating complexes, commuting with the coface differentials. -/
theorem altMap_comm (α : F ⟶ G) (i j : ℕ) (_hij : (ComplexShape.up ℕ).Rel i j) :
    ModuleCat.ofHom (LinearMap.pi fun w ↦ (α.app ⟨i, w⟩).hom ∘ₗ LinearMap.proj w) ≫
        (altComplex G).d i j =
      (altComplex F).d i j ≫
        ModuleCat.ofHom (LinearMap.pi fun w ↦ (α.app ⟨j, w⟩).hom ∘ₗ LinearMap.proj w) := by
  obtain rfl : i + 1 = j := _hij
  have hG : (altComplex G).d i (i + 1) = altD G i := CochainComplex.of_d _ _ _
  have hF : (altComplex F).d i (i + 1) = altD F i := CochainComplex.of_d _ _ _
  rw [hG, hF]
  ext c
  funext w
  change (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((G.map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove)))
      (fun w' ↦ (α.app ⟨i, w'⟩).hom (c w')) =
    (α.app ⟨i + 1, w⟩).hom ((∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((F.map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove))) c)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact (congrArg (fun f ↦ f.hom (c (w ∘ j.succAbove))) (α.naturality (faceHom w j))).symm

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The componentwise map of alternating complexes. -/
@[expose] def altMap (α : F ⟶ G) : altComplex F ⟶ altComplex G where
  f n := ModuleCat.ofHom (LinearMap.pi fun w ↦ (α.app ⟨n, w⟩).hom ∘ₗ LinearMap.proj w)
  comm' := altMap_comm α

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The quasi-isomorphisms of `ℤ`-indexed complexes of
`k`-modules in the universe `u` of the labels (for `u = 0` this is `AffineDiagram.qis`). -/
@[expose] def qisU (k : Type) [CommRing k] : MorphismProperty (CochainComplex (ModuleCat.{u} k) ℤ) :=
  fun _ _ f ↦ QuasiIso f

open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimit) in
/-- Paper: Complete Proposition A.5.4.4, proof, p. 535, and Proposition 5.5.7, proof, p. 64 ("this complex
computes derived sections ... including when labels repeat or `I` is infinite"). For a covariant
diagram `M` of `k`-modules on sequences (a sheaf on the indiscrete site `𝒲ᵒᵖ`), the alternating
complex computes the derived sections: it is a homotopy limit of `M`, placed in degree zero, in the
`ℤ`-indexed complexes of `k`-modules (in the universe of the labels, `M` being lifted to it) with the
quasi-isomorphisms (resolving the constant diagram by the free diagrams on sequences, whose
evaluation is the augmented chain complex of a simplex). -/
theorem altComplex_computes (F : Word I ⥤ ModuleCat.{0} k) :
    IsHomotopyLimit (qisU.{u} k)
      (F ⋙ ModuleCat.uliftFunctor.{u, 0} k ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
      ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k)).obj (altComplex F)) := by
  sorry

end Alternating

/-! ### Definition 5.4.1 / Definition 5.5.1: the ambient algebra of a sequence -/

section Sec5eWordMapHelpers

private theorem sec5e_wm_lift_single {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] {B : Type*}
    [CommRing B] [Algebra k B] (f : ∀ i, A i →ₐ[k] B) :
    ∃ g : (⨂[k] i, A i) →ₐ[k] B, ∀ i x, g (PiTensorProduct.singleAlgHom i x) = f i x := by
  refine ⟨PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k ι B).compLinearMap fun i ↦ (f i).toLinearMap) ?_ ?_, ?_⟩
  · simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.one_apply, map_one, Finset.prod_const_one]
  · intro x y
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  · intro i x
    rw [PiTensorProduct.singleAlgHom_apply]
    refine (PiTensorProduct.lift.tprod (R := k) _).trans ?_
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply]
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private theorem sec5e_wm_existsUnique {k : Type*} [CommRing k] {ι σ : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] {B : Type*}
    [CommRing B] [Algebra k B] (f : ∀ i, A i →ₐ[k] B) (y : σ → B) :
    ∃! ρ : MvPolynomial σ (⨂[k] i, A i) →ₐ[k] B,
      (∀ i x, ρ (((IsScalarTower.toAlgHom k (⨂[k] i, A i) (MvPolynomial σ (⨂[k] i, A i))).comp
        (PiTensorProduct.singleAlgHom (R := k) (A := A) i)) x) = f i x) ∧
      ∀ p, ρ (MvPolynomial.X p) = y p := by
  obtain ⟨g, hg⟩ := sec5e_wm_lift_single f
  refine ⟨MvPolynomial.aevalTower g y, ⟨?_, ?_⟩, ?_⟩
  · intro i x
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aevalTower_algebraMap, hg]
  · intro p
    rw [MvPolynomial.aevalTower_X]
  · rintro ρ ⟨h1, h2⟩
    refine MvPolynomial.algHom_ext' (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_) ?_
    · have := h1 i x
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this ⊢
      rw [this, MvPolynomial.aevalTower_algebraMap, hg]
    · intro p
      rw [h2, MvPolynomial.aevalTower_X]

end Sec5eWordMapHelpers

section Wc316Lambda

open TauCeti MvPolynomial

private theorem wc316_coordinates {A : Type*} [CommRing A] [IsAddTorsionFree A] {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

/-- A ring map commuting with the Adams operations at `x` commutes with the exterior powers of `x`
when the target is torsion-free. -/
private theorem wc316_map_lambda {A B : Type*} [CommRing A] [CommRing B] [IsAddTorsionFree B]
    (L : PreLambdaStructure A) (M : PreLambdaStructure B) (f : A →+* B) (x : A) (y : B)
    (h : ∀ n, n ≠ 0 → f (L.adams n x) = M.adams n y) (n : ℕ) :
    f (L.lambda n x) = M.lambda n y := by
  have hab : (fun r ↦ f (L.lambda (r + 1) x)) = fun r ↦ M.lambda (r + 1) y := by
    refine wc316_coordinates fun n hn ↦ ?_
    rw [← M.adams_eq_aeval_lambdaAdamsPoly, ← h n hn, L.adams_eq_aeval_lambdaAdamsPoly]
    exact (MvPolynomial.comp_aeval_apply (R := ℤ)
      (fun r ↦ L.lambda (r + 1) x) f.toIntAlgHom (lambdaAdamsPoly n)).symm
  cases n with
  | zero => rw [L.lambda_zero, M.lambda_zero, map_one]
  | succ n => exact congrFun hab n

/-- An element on which the Adams operations are the powers is a line element. -/
private theorem wc316_isLine {B : Type*} [CommRing B] [IsAddTorsionFree B]
    (M : PreLambdaStructure B) (l : B) (h : ∀ n, n ≠ 0 → M.adams n l = l ^ n) : M.IsLine l := by
  let g : Multiplicative ℕ := Multiplicative.ofAdd 1
  let f : MonoidAlgebra ℤ (Multiplicative ℕ) →+* B :=
    (MonoidAlgebra.lift ℤ B (Multiplicative ℕ) (powersHom B l)).toRingHom
  have hf : f (MonoidAlgebra.of ℤ _ g) = l := by
    refine (MonoidAlgebra.lift_of _ _).trans ?_
    simp [g, powersHom_apply]
  refine (PreLambdaStructure.isLine_iff _).2 fun n hn ↦ ?_
  rw [← wc316_map_lambda (PreLambdaStructure.lineMonomial _) M f (MonoidAlgebra.of ℤ _ g) l
    (fun n hn ↦ ?_) n, (PreLambdaStructure.isLine_lineMonomial_of g).lambda_eq_zero hn, map_zero]
  rw [PreLambdaStructure.lineMonomial_adams_of hn, map_pow, map_pow, hf, h n hn]

/-- The Adams criterion with operations indexed by the positive integers only: the missing
operation `ψ⁰` is supplied on `B × ℤ` by the projection to `ℤ`. -/
private theorem wc316_special {B : Type*} [CommRing B] [IsAddTorsionFree B] (ψ : ℕ → B →+* B)
    (hone : ∀ x, ψ 1 x = x)
    (hmul : ∀ n m, n ≠ 0 → m ≠ 0 → ∀ x, ψ n (ψ m x) = ψ (n * m) x)
    (hfrob : ∀ p : ℕ, p.Prime → ∀ x, (p : B) ∣ ψ p x - x ^ p) :
    ∃ L : PreLambdaStructure B, L.IsSpecial ∧ ∀ n, n ≠ 0 → ∀ x, L.adams n x = ψ n x := by
  let χ : ℕ → B × ℤ →+* B × ℤ := fun n ↦
    if n = 0 then ((Int.castRingHom B).comp (RingHom.snd B ℤ)).prod (RingHom.snd B ℤ)
    else ((ψ n).comp (RingHom.fst B ℤ)).prod (RingHom.snd B ℤ)
  have h0 : ∀ x, χ 0 x = ((x.2 : B), x.2) := fun x ↦ by simp only [χ, ite_true]; rfl
  have h1 : ∀ n, n ≠ 0 → ∀ x, χ n x = (ψ n x.1, x.2) := fun n hn x ↦ by
    simp only [χ, ite_eq_right hn]; rfl
  obtain ⟨Λ, hΛ, had⟩ := ADIV.specialLambda_of_frobenius_lifts (R := B × ℤ) χ
    (fun x ↦ by rw [h1 1 one_ne_zero, hone])
    (fun n m x ↦ by
      by_cases hn : n = 0
      · subst hn
        rw [Nat.zero_mul, h0, h0]
        by_cases hm : m = 0
        · subst hm; rw [h0]
        · rw [h1 m hm]
      · by_cases hm : m = 0
        · subst hm
          rw [Nat.mul_zero, h0, h1 n hn, map_intCast]
        · rw [h1 m hm, h1 n hn, h1 _ (mul_ne_zero hn hm), hmul n m hn hm])
    (fun p x ↦ by
      obtain ⟨a, ha⟩ := hfrob p.1 p.2 x.1
      have := Fact.mk p.2
      have hz : ((p.1 : ℕ) : ℤ) ∣ x.2 - x.2 ^ p.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card, sub_self]
      obtain ⟨b, hb⟩ := hz
      refine ⟨(a, b), ?_⟩
      rw [h1 _ p.2.ne_zero]
      exact Prod.ext (by simpa using ha) (by simpa using hb))
  have hind : ∀ n (x y : B × ℤ), x.1 = y.1 → (Λ.lambda n x).1 = (Λ.lambda n y).1 := by
    intro n x y hxy
    have hab : (fun r ↦ (Λ.lambda (r + 1) x).1) = fun r ↦ (Λ.lambda (r + 1) y).1 := by
      refine wc316_coordinates fun n hn ↦ ?_
      have key : ∀ z : B × ℤ, aeval (fun r ↦ (Λ.lambda (r + 1) z).1) (lambdaAdamsPoly n) =
          ψ n z.1 := fun z ↦ by
        have := congrArg Prod.fst (had n hn z)
        rw [h1 n hn, Λ.adams_eq_aeval_lambdaAdamsPoly] at this
        refine Eq.trans ?_ this
        exact (MvPolynomial.comp_aeval_apply (R := ℤ)
          (fun r ↦ Λ.lambda (r + 1) z) (RingHom.fst B ℤ).toIntAlgHom (lambdaAdamsPoly n)).symm
      rw [key, key, hxy]
    cases n with
    | zero => rw [Λ.lambda_zero, Λ.lambda_zero]
    | succ n => exact congrFun hab n
  let L : PreLambdaStructure B :=
    { lambda := fun n x ↦ (Λ.lambda n (x, 0)).1
      lambda_zero := fun x ↦ by rw [Λ.lambda_zero]; rfl
      lambda_one := fun x ↦ by rw [Λ.lambda_one]
      lambda_add := fun n x y ↦ by
        rw [← add_zero (0 : ℤ), ← Prod.mk_add_mk, Λ.lambda_add, Prod.fst_sum]
        simp only [Prod.fst_mul, add_zero] }
  let f : PreLambdaHom Λ L :=
    { RingHom.fst B ℤ with map_lambda' := fun n x ↦ hind n x (x.1, 0) rfl }
  have hf : ∀ x, f x = x.1 := fun x ↦ rfl
  refine ⟨L, hΛ.of_surjective f fun x ↦ ⟨(x, 0), rfl⟩, fun n hn x ↦ ?_⟩
  have := f.map_adams n (x, 0)
  rw [hf, hf, had n hn, h1 n hn] at this
  exact this.symm

end Wc316Lambda

section Wc316Lift

variable {k : Type*} [CommRing k] {ι σ : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]

/-- Ring maps out of `(⨂ Aᵢ)[U]` may be prescribed on the factors as soon as they agree on the
base. -/
private theorem wc316_lift {B : Type*} [CommRing B] (g : k →+* B) (f : ∀ i, A i →+* B)
    (h : ∀ i c, f i (algebraMap k (A i) c) = g c) (y : σ → B) :
    ∃ ρ : MvPolynomial σ (⨂[k] i, A i) →+* B,
      (∀ i x, ρ (MvPolynomial.C (PiTensorProduct.singleAlgHom (R := k) (A := A) i x)) = f i x) ∧
      ∀ p, ρ (MvPolynomial.X p) = y p := by
  let := g.toAlgebra
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := sec5e_wm_existsUnique (k := k) (A := A) (σ := σ)
    (fun i ↦ ({ f i with commutes' := h i } : A i →ₐ[k] B)) y
  exact ⟨ρ.toRingHom, h1, h2⟩

/-- Ring maps out of `(⨂ Aᵢ)[U]` are determined by the factors and the variables. -/
private theorem wc316_ext [Nonempty ι] {B : Type*} [CommRing B]
    {ρ τ : MvPolynomial σ (⨂[k] i, A i) →+* B}
    (h1 : ∀ i x, ρ (MvPolynomial.C (PiTensorProduct.singleAlgHom (R := k) (A := A) i x)) =
      τ (MvPolynomial.C (PiTensorProduct.singleAlgHom (R := k) (A := A) i x)))
    (h2 : ∀ p, ρ (MvPolynomial.X p) = τ (MvPolynomial.X p)) : ρ = τ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine MvPolynomial.ringHom_ext' ?_ h2
  have hc : ∀ c : k, τ (MvPolynomial.C (algebraMap k (⨂[k] i, A i) c)) =
      ρ (MvPolynomial.C (algebraMap k (⨂[k] i, A i) c)) := fun c ↦ by
    rw [← AlgHom.commutes (PiTensorProduct.singleAlgHom (R := k) (A := A) i₀) c, h1]
  let := ((ρ.comp MvPolynomial.C).comp (algebraMap k (⨂[k] i, A i))).toAlgebra
  let ρ' : (⨂[k] i, A i) →ₐ[k] B := { ρ.comp MvPolynomial.C with commutes' := fun _ ↦ rfl }
  let τ' : (⨂[k] i, A i) →ₐ[k] B := { τ.comp MvPolynomial.C with commutes' := hc }
  have : ρ' = τ' := PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ h1 i x
  exact congrArg AlgHom.toRingHom this

end Wc316Lift

section Wc316TensorLambda

open TauCeti

/-- The special structure on `(⨂ Aᵢ)[U]` extending those of the factors, with line variables. -/
private theorem wc316_tensorLambda {ι σ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    [IsAddTorsionFree (MvPolynomial σ (⨂[S] i, A i))]
    (L : ∀ i, PreLambdaStructure (A i)) (hL : ∀ i, (L i).IsSpecial)
    (hq : ∀ i n, n ≠ 0 → (L i).adams n (algebraMap S (A i) Polynomial.X) =
      algebraMap S (A i) Polynomial.X ^ n) :
    ∃ M : PreLambdaStructure (MvPolynomial σ (⨂[S] i, A i)), M.IsSpecial ∧
      (∀ n, n ≠ 0 → M.adams n (MvPolynomial.C (algebraMap S (⨂[S] i, A i) Polynomial.X)) =
        MvPolynomial.C (algebraMap S (⨂[S] i, A i) Polynomial.X) ^ n) ∧
      (∀ i n x, M.lambda n (MvPolynomial.C (PiTensorProduct.singleAlgHom (R := S) (A := A) i x)) =
        MvPolynomial.C (PiTensorProduct.singleAlgHom (R := S) (A := A) i ((L i).lambda n x))) ∧
      ∀ p, M.IsLine (MvPolynomial.X p) := by
  let c : ∀ i, A i →+* MvPolynomial σ (⨂[S] i, A i) := fun i ↦
    MvPolynomial.C.comp (PiTensorProduct.singleAlgHom (R := S) (A := A) i).toRingHom
  have hc : ∀ i x, c i x =
    MvPolynomial.C (PiTensorProduct.singleAlgHom (R := S) (A := A) i x) := fun _ _ ↦ rfl
  let a : S →+* MvPolynomial σ (⨂[S] i, A i) := MvPolynomial.C.comp (algebraMap S (⨂[S] i, A i))
  have hca : ∀ i s, c i (algebraMap S (A i) s) = a s := fun i s ↦
    congrArg MvPolynomial.C (AlgHom.commutes _ s)
  have hex : ∀ n, ∃ ρ : MvPolynomial σ (⨂[S] i, A i) →+* MvPolynomial σ (⨂[S] i, A i),
      n ≠ 0 → (∀ i x, ρ (c i x) = c i ((L i).adams n x)) ∧
        ∀ p, ρ (MvPolynomial.X p) = MvPolynomial.X p ^ n := by
    intro n
    by_cases hn : n = 0
    · exact ⟨RingHom.id _, fun h ↦ absurd hn h⟩
    · obtain ⟨ρ, h1, h2⟩ := wc316_lift (k := S) (A := A)
        (a.comp (Polynomial.expand ℤ n).toRingHom)
        (fun i ↦ (c i).comp ((hL i).adamsRingHom hn)) (fun i s ↦ by
          refine RingHom.congr_fun (f := ((c i).comp ((hL i).adamsRingHom hn)).comp
            (algebraMap S (A i))) (Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_) s
          change c i ((hL i).adamsRingHom hn (algebraMap S (A i) Polynomial.X)) =
            a (Polynomial.expand ℤ n Polynomial.X)
          rw [(hL i).coe_adamsRingHom hn, hq i n hn, map_pow, hca, Polynomial.expand_X, map_pow])
        (fun p : σ ↦ MvPolynomial.X p ^ n)
      refine ⟨ρ, fun _ ↦ ⟨fun i x ↦ (h1 i x).trans ?_, h2⟩⟩
      rw [RingHom.comp_apply, (hL i).coe_adamsRingHom hn]
  choose ψ hψ using hex
  have hfrob : ∀ p : ℕ, p.Prime → ∀ x, (p : MvPolynomial σ (⨂[S] i, A i)) ∣ ψ p x - x ^ p := by
    intro p hp x
    have := Fact.mk hp
    let Q := MvPolynomial σ (⨂[S] i, A i) ⧸ Ideal.span {(p : MvPolynomial σ (⨂[S] i, A i))}
    let mk : MvPolynomial σ (⨂[S] i, A i) →+* Q := Ideal.Quotient.mk _
    have hp0 : (p : Q) = 0 := by
      rw [← map_natCast mk p]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hadd : ∀ u v : Q, (u + v) ^ p = u ^ p + v ^ p := by
      intro u v
      rcases subsingleton_or_nontrivial Q with h | h
      · exact Subsingleton.elim _ _
      · have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
        exact add_pow_char u v p
    let fr : MvPolynomial σ (⨂[S] i, A i) →+* Q :=
      { toFun := fun u ↦ mk u ^ p
        map_one' := by rw [map_one, one_pow]
        map_mul' := fun u v ↦ by rw [map_mul, mul_pow]
        map_zero' := by rw [map_zero, zero_pow hp.ne_zero]
        map_add' := fun u v ↦ by rw [map_add, hadd] }
    have heq : mk.comp (ψ p) = fr := by
      refine wc316_ext (fun i x ↦ ?_) fun v ↦ ?_
      · change mk (ψ p (c i x)) = mk (c i x) ^ p
        obtain ⟨y, hy⟩ := (L i).natCast_dvd_adams_sub_pow hp x
        rw [(hψ p hp.ne_zero).1, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub, ← map_sub, hy,
          map_mul, map_natCast, map_mul, map_natCast, hp0, zero_mul]
      · change mk (ψ p (MvPolynomial.X v)) = mk (MvPolynomial.X v) ^ p
        rw [(hψ p hp.ne_zero).2, map_pow]
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact (RingHom.congr_fun heq x).trans (map_pow mk x p).symm
  obtain ⟨M, hM, had⟩ := wc316_special ψ
    (RingHom.congr_fun (g := RingHom.id _) (wc316_ext
      (fun i x ↦ ((hψ 1 one_ne_zero).1 i x).trans (by rw [(L i).adams_one]; rfl))
      fun p ↦ ((hψ 1 one_ne_zero).2 p).trans (pow_one _)))
    (fun n m hn hm ↦ RingHom.congr_fun (f := (ψ n).comp (ψ m)) (wc316_ext
      (fun i x ↦ by
        change ψ n (ψ m (c i x)) = ψ (n * m) (c i x)
        rw [(hψ m hm).1, (hψ n hn).1, (hψ _ (mul_ne_zero hn hm)).1, (hL i).adams_adams])
      fun p ↦ by
        change ψ n (ψ m (MvPolynomial.X p)) = ψ (n * m) (MvPolynomial.X p)
        rw [(hψ m hm).2, map_pow, (hψ n hn).2, (hψ _ (mul_ne_zero hn hm)).2, pow_mul]))
    hfrob
  refine ⟨M, hM, fun n hn ↦ ?_, fun i n x ↦ ?_, fun p ↦ wc316_isLine M _ fun n hn ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    change M.adams n (a Polynomial.X) = a Polynomial.X ^ n
    rw [← hca i₀, had n hn, (hψ n hn).1, hq i₀ n hn, map_pow]
  · exact (wc316_map_lambda (L i) M (c i) x _
      (fun n hn ↦ ((hψ n hn).1 i x).symm.trans (had n hn _).symm) n).symm
  · rw [had n hn, (hψ n hn).2]

end Wc316TensorLambda

section Wc316Cons

variable {k : Type} [CommRing k]

/-- Splitting off the first factor of a finite tensor product of algebras. -/
private theorem wc316_cons {m : ℕ} (A : Fin (m + 1) → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] :
    ∃ e : (⨂[k] i, A i) ≃ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ),
      (∀ x, e (PiTensorProduct.singleAlgHom 0 x) = x ⊗ₜ 1) ∧
      ∀ i x, e (PiTensorProduct.singleAlgHom i.succ x) =
        1 ⊗ₜ PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i x := by
  obtain ⟨f, hf⟩ := sec5e_wm_lift_single (k := k) (A := A)
    (B := A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
    (fun i ↦ Fin.cases (motive := fun i ↦ A i →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
      Algebra.TensorProduct.includeLeft
      (fun i ↦ Algebra.TensorProduct.includeRight.comp
        (PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i)) i)
  obtain ⟨g, hg⟩ := sec5e_wm_lift_single (k := k) (A := fun i : Fin m ↦ A i.succ)
    (B := ⨂[k] i, A i) (fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := A) i.succ)
  have h0 : ∀ x, f (PiTensorProduct.singleAlgHom 0 x) = x ⊗ₜ 1 := fun x ↦ hf 0 x
  have hs : ∀ (i : Fin m) x, f (PiTensorProduct.singleAlgHom i.succ x) =
      1 ⊗ₜ PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i x :=
    fun i x ↦ hf i.succ x
  let g' : A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ) →ₐ[k] (⨂[k] i, A i) :=
    Algebra.TensorProduct.productMap (PiTensorProduct.singleAlgHom (R := k) (A := A) 0) g
  refine ⟨AlgEquiv.ofAlgHom f g' ?_ ?_, h0, hs⟩
  · refine Algebra.TensorProduct.ext' fun x y ↦ ?_
    have h2 : (f.comp g) = Algebra.TensorProduct.includeRight :=
      PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
        change f (g (PiTensorProduct.singleAlgHom i x)) = 1 ⊗ₜ PiTensorProduct.singleAlgHom i x
        rw [hg, hs]
    change f (g' (x ⊗ₜ y)) = x ⊗ₜ y
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, h0]
    refine (congrArg _ (DFunLike.congr_fun h2 y)).trans ?_
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  · refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
    change g' (f (PiTensorProduct.singleAlgHom i x)) = PiTensorProduct.singleAlgHom i x
    refine Fin.cases (motive := fun i ↦ ∀ x : A i, g' (f (PiTensorProduct.singleAlgHom i x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := A) i x) (fun x ↦ ?_) (fun i x ↦ ?_) i x
    · rw [h0, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    · rw [hs, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, hg]

/-- A finite tensor product of flat algebras is flat. -/
private theorem wc316_flat : ∀ {m : ℕ} (A : Fin m → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Module.Flat k (A i)], Module.Flat k (⨂[k] i, A i)
  | 0, A, _, _, _ => Module.Flat.of_linearEquiv (PiTensorProduct.isEmptyEquiv (Fin 0))
  | m + 1, A, _, _, _ => by
    obtain ⟨e, -, -⟩ := wc316_cons (k := k) A
    have := wc316_flat (fun i : Fin m ↦ A i.succ)
    exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- A finite tensor product of flat ring maps is flat. -/
private theorem wc316_flat_map : ∀ {m : ℕ} (A B : Fin m → Type) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (f : ∀ i, A i →ₐ[k] B i) (_ : ∀ i, (f i).toRingHom.Flat)
    (F : (⨂[k] i, A i) →ₐ[k] ⨂[k] i, B i)
    (_ : ∀ i x, F (PiTensorProduct.singleAlgHom i x) = PiTensorProduct.singleAlgHom i (f i x)),
    F.toRingHom.Flat
  | 0, A, B, _, _, _, _, f, _, F, _ => by
    refine RingHom.Flat.of_bijective ?_
    let a := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := A)
    let b := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := B)
    have h : ∀ x, F x = b.symm (a x) := fun x ↦ by
      refine LinearMap.congr_fun (f := F.toLinearMap) (g := (a.trans b.symm).toLinearMap)
        (PiTensorProduct.ext (MultilinearMap.ext fun y ↦ ?_)) x
      have hy : PiTensorProduct.tprod k y = 1 :=
        congrArg (PiTensorProduct.tprod k) (Subsingleton.elim _ _)
      change F (PiTensorProduct.tprod k y) = b.symm (a (PiTensorProduct.tprod k y))
      rw [PiTensorProduct.isEmptyEquiv_apply_tprod, hy, map_one, LinearEquiv.eq_symm_apply]
      exact PiTensorProduct.isEmptyEquiv_apply_tprod (R := k) (Fin 0) (s := B) 1
    have h' : (F.toRingHom : (⨂[k] i, A i) → ⨂[k] i, B i) = (a.trans b.symm) := funext h
    rw [h']
    exact (a.trans b.symm).bijective
  | m + 1, A, B, _, _, _, _, f, hf, F, hF => by
    obtain ⟨e, he0, hes⟩ := wc316_cons (k := k) A
    obtain ⟨e', he0', hes'⟩ := wc316_cons (k := k) B
    obtain ⟨G, hG⟩ := sec5e_wm_lift_single (k := k) (A := fun i : Fin m ↦ A i.succ)
      (B := ⨂[k] i : Fin m, B i.succ) (fun i ↦ (PiTensorProduct.singleAlgHom (R := k)
        (A := fun i : Fin m ↦ B i.succ) i).comp (f i.succ))
    have hGf := wc316_flat_map (fun i : Fin m ↦ A i.succ) (fun i : Fin m ↦ B i.succ)
      (fun i ↦ f i.succ) (fun i ↦ hf i.succ) G hG
    have hcomp : F = (e'.symm.toAlgHom.comp (Algebra.TensorProduct.map (f 0) G)).comp
        e.toAlgHom := by
      refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
      change F (PiTensorProduct.singleAlgHom i x) =
        e'.symm (Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x)))
      rw [hF, AlgEquiv.eq_symm_apply]
      refine Fin.cases (motive := fun i ↦ ∀ x : A i, e' (PiTensorProduct.singleAlgHom i (f i x)) =
        Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x)))
        (fun x ↦ ?_) (fun i x ↦ ?_) i x
      · rw [he0, he0', Algebra.TensorProduct.map_tmul, map_one]
      · rw [hes, hes', Algebra.TensorProduct.map_tmul, map_one, hG]
        rfl
    rw [hcomp]
    have he : (e.toAlgHom.toRingHom).Flat := RingHom.Flat.of_bijective e.bijective
    have he' : (e'.symm.toAlgHom.toRingHom).Flat := RingHom.Flat.of_bijective e'.symm.bijective
    exact he.comp ((RingHom.Flat.tensorProductMap (hf 0) hGf).comp he')

end Wc316Cons

section Wc316Regular

open RingTheory.Sequence

private theorem wc316_wr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
    {l : List A} (hl : IsWeaklyRegular A l) : IsWeaklyRegular B (l.map f) := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  exact hl.of_flat

/-- Concatenation through a quotient ring. -/
private theorem wc316_wr_append {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) {l l' : List A} (hk : RingHom.ker f = Ideal.ofList l)
    (hl : IsWeaklyRegular A l) (hl' : IsWeaklyRegular B (l'.map f)) :
    IsWeaklyRegular A (l ++ l') := by
  let := f.toAlgebra
  have hk' : (Ideal.ofList l • ⊤ : Submodule A A) = LinearMap.ker (Algebra.linearMap A B) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hk]
    rfl
  rw [isWeaklyRegular_append_iff]
  refine ⟨hl, ?_⟩
  rw [((Submodule.quotEquivOfEq _ _ hk').trans
    ((Algebra.linearMap A B).quotKerEquivOfSurjective hf)).isWeaklyRegular_congr]
  have h : IsWeaklyRegular B (l'.map (algebraMap A B)) := hl'
  exact (isWeaklyRegular_map_algebraMap_iff B B l').mp h

/-- The factor lists, in the order of the factors, form a weakly regular sequence of a finite
tensor product with quotient the tensor product of the quotients. -/
private theorem wc316_factors {k : Type} [CommRing k] : ∀ {m : ℕ} (A B : Fin m → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    [∀ i, Module.Flat k (A i)] [∀ i, Module.Flat k (B i)]
    (f : ∀ i, A i →ₐ[k] B i) (_ : ∀ i, Function.Surjective (f i)) (l : ∀ i, List (A i))
    (_ : ∀ i, RingHom.ker (f i) = Ideal.ofList (l i)) (_ : ∀ i, IsWeaklyRegular (A i) (l i))
    (F : (⨂[k] i, A i) →ₐ[k] ⨂[k] i, B i)
    (_ : ∀ i x, F (PiTensorProduct.singleAlgHom i x) = PiTensorProduct.singleAlgHom i (f i x)),
    Function.Surjective F ∧
      RingHom.ker F = Ideal.ofList ((List.finRange m).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)) ∧
      IsWeaklyRegular (⨂[k] i, A i) ((List.finRange m).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i))
  | 0, A, B, _, _, _, _, _, _, f, _, l, _, _, F, _ => by
    let a := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := A)
    let b := PiTensorProduct.isEmptyEquiv (R := k) (Fin 0) (s := B)
    have h : ∀ x, F x = b.symm (a x) := fun x ↦ by
      refine LinearMap.congr_fun (f := F.toLinearMap) (g := (a.trans b.symm).toLinearMap)
        (PiTensorProduct.ext (MultilinearMap.ext fun y ↦ ?_)) x
      have hy : PiTensorProduct.tprod k y = 1 :=
        congrArg (PiTensorProduct.tprod k) (Subsingleton.elim _ _)
      change F (PiTensorProduct.tprod k y) = b.symm (a (PiTensorProduct.tprod k y))
      rw [PiTensorProduct.isEmptyEquiv_apply_tprod, hy, map_one, LinearEquiv.eq_symm_apply]
      exact PiTensorProduct.isEmptyEquiv_apply_tprod (R := k) (Fin 0) (s := B) 1
    have h' : (F : (⨂[k] i, A i) → ⨂[k] i, B i) = (a.trans b.symm) := funext h
    have hb : Function.Bijective F := h' ▸ (a.trans b.symm).bijective
    refine ⟨hb.2, ?_, ?_⟩
    · rw [List.finRange_zero, List.flatMap_nil, Ideal.ofList_nil]
      exact (RingHom.injective_iff_ker_eq_bot (F : (⨂[k] i, A i) →+* ⨂[k] i, B i)).mp hb.1
    · rw [List.finRange_zero, List.flatMap_nil]
      exact .nil _ _
  | m + 1, A, B, _, _, _, _, _, _, f, hf, l, hk, hl, F, hF => by
    obtain ⟨e, he0, hes⟩ := wc316_cons (k := k) A
    obtain ⟨e', he0', hes'⟩ := wc316_cons (k := k) B
    obtain ⟨G, hG⟩ := sec5e_wm_lift_single (k := k) (A := fun i : Fin m ↦ A i.succ)
      (B := ⨂[k] i : Fin m, B i.succ) (fun i ↦ (PiTensorProduct.singleAlgHom (R := k)
        (A := fun i : Fin m ↦ B i.succ) i).comp (f i.succ))
    obtain ⟨hGs, hGk, hGl⟩ := wc316_factors (fun i : Fin m ↦ A i.succ)
      (fun i : Fin m ↦ B i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i ↦ l i.succ)
      (fun i ↦ hk i.succ) (fun i ↦ hl i.succ) G hG
    have hFe : ∀ x, e' (F x) = Algebra.TensorProduct.map (f 0) G (e x) := by
      refine DFunLike.congr_fun (F := (⨂[k] i, A i) →ₐ[k] B 0 ⊗[k] (⨂[k] i : Fin m, B i.succ))
        (f := e'.toAlgHom.comp F)
        (g := (Algebra.TensorProduct.map (f 0) G).comp e.toAlgHom) ?_
      refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
      change e' (F (PiTensorProduct.singleAlgHom i x)) =
        Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x))
      rw [hF]
      refine Fin.cases (motive := fun i ↦ ∀ x : A i, e' (PiTensorProduct.singleAlgHom i (f i x)) =
        Algebra.TensorProduct.map (f 0) G (e (PiTensorProduct.singleAlgHom i x)))
        (fun x ↦ ?_) (fun i x ↦ ?_) i x
      · rw [he0, he0', Algebra.TensorProduct.map_tmul, map_one]
      · rw [hes, hes', Algebra.TensorProduct.map_tmul, map_one, hG]
        rfl
    set Λ := (List.finRange m).flatMap fun i ↦
      (l i.succ).map (PiTensorProduct.singleAlgHom (R := k) (A := fun i : Fin m ↦ A i.succ) i)
      with hΛ
    have hlist : ((List.finRange (m + 1)).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)).map e =
        (l 0).map (Algebra.TensorProduct.includeLeft :
          A 0 →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)) ++
        Λ.map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)) := by
      rw [List.finRange_succ, List.flatMap_cons, List.map_append, List.map_map, hΛ]
      congr 1
      · exact List.map_congr_left fun x _ ↦ he0 x
      · rw [List.flatMap_map, List.map_flatMap, List.map_flatMap]
        refine congrArg (fun q ↦ List.flatMap q (List.finRange m)) (funext fun i ↦ ?_)
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun x _ ↦ hes i x
    have hflat := wc316_flat (k := k) (fun i : Fin m ↦ A i.succ)
    have hl0 : IsWeaklyRegular (A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
        ((l 0).map (Algebra.TensorProduct.includeLeft :
          A 0 →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))) :=
      (hl 0).of_flat
    have hΛr : IsWeaklyRegular (B 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))
        (Λ.map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] B 0 ⊗[k] (⨂[k] i : Fin m, A i.succ))) := by
      refine wc316_wr_map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] B 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)).toRingHom ?_ hGl
      let := Algebra.TensorProduct.rightAlgebra (R := k) (A := B 0) (B := ⨂[k] i : Fin m, A i.succ)
      exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv
        (Algebra.TensorProduct.commRight k (⨂[k] i : Fin m, A i.succ) (B 0)).symm.toLinearEquiv)
    have happ := wc316_wr_append
      (Algebra.TensorProduct.map (f 0) (AlgHom.id k (⨂[k] i : Fin m, A i.succ))).toRingHom
      (TensorProduct.map_surjective (hf 0) Function.surjective_id)
      (l' := Λ.map (Algebra.TensorProduct.includeRight :
          (⨂[k] i : Fin m, A i.succ) →ₐ[k] A 0 ⊗[k] (⨂[k] i : Fin m, A i.succ)))
      ((Algebra.TensorProduct.rTensor_ker _ (hf 0)).trans (by
        rw [hk 0]; exact Ideal.map_ofList _ _)) hl0 (by
        rw [List.map_map]
        convert hΛr using 1
        refine List.map_congr_left fun x _ ↦ ?_
        change Algebra.TensorProduct.map (f 0) (AlgHom.id k _) (1 ⊗ₜ x) = 1 ⊗ₜ x
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl)
    have hsurj : Function.Surjective (Algebra.TensorProduct.map (f 0) G) :=
      TensorProduct.map_surjective (hf 0) hGs
    refine ⟨fun y ↦ ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hsurj (e' y)
      exact ⟨e.symm z, e'.injective (by rw [hFe, e.apply_symm_apply, hz])⟩
    · have hker : RingHom.ker (Algebra.TensorProduct.map (f 0) G) = Ideal.ofList
          (((List.finRange (m + 1)).flatMap fun i ↦
            (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)).map e) := by
        rw [hlist, Ideal.ofList_append, Algebra.TensorProduct.map_ker _ _ (hf 0) hGs, hk 0, hGk]
        exact congrArg₂ _ (Ideal.map_ofList _ _) (Ideal.map_ofList _ _)
      have h1 := (Ideal.map_ofList e.toRingEquiv.toRingHom _).trans hker.symm
      refine Ideal.ext fun x ↦ ?_
      have h2 : x ∈ RingHom.ker F ↔ e x ∈ RingHom.ker (Algebra.TensorProduct.map (f 0) G) := by
        rw [RingHom.mem_ker, RingHom.mem_ker, ← hFe]
        exact (map_eq_zero_iff e' e'.injective).symm
      rw [h2, ← h1]
      exact Ideal.mem_map_of_equiv e.toRingEquiv _ |>.trans
        ⟨fun ⟨y, hy, h⟩ ↦ e.injective h ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
    · refine (AddEquiv.isWeaklyRegular_congr (e := e.toLinearEquiv.toAddEquiv) (bs := List.map e _)
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ map_mul e r x))).mpr ?_
      rw [hlist]
      exact happ

end Wc316Regular

section Wc316Elimination

open RingTheory.Sequence

/-- Weak regularity of a list, tested at each element modulo an arbitrary admissible prefix. -/
private theorem wc316_prefix {W α : Type} [CommRing W] {l₀ : List W} (h₀ : IsWeaklyRegular W l₀)
    (eq : α → W) (r : α → α → Prop) (H : ∀ a (L' : List α), (∀ b ∈ L', r b a) →
      IsSMulRegular (W ⧸ Ideal.ofList (l₀ ++ L'.map eq)) (eq a)) (L : List α) (hL : L.Pairwise r) :
    IsWeaklyRegular W (l₀ ++ L.map eq) := by
  induction L using List.reverseRecOn with
  | nil => rwa [List.map_nil, List.append_nil]
  | append_singleton L a ih =>
    rw [List.pairwise_append] at hL
    rw [List.map_append, ← List.append_assoc, isWeaklyRegular_append_iff]
    refine ⟨ih hL.1, (isWeaklyRegular_singleton_iff _ _).mpr ?_⟩
    have h : (Ideal.ofList (l₀ ++ L.map eq) • ⊤ : Submodule W W) =
        Ideal.ofList (l₀ ++ L.map eq) := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [h]
    exact H a L fun b hb ↦ hL.2.2 b hb a (List.mem_singleton_self a)

/-- A ring map to polynomials over a quotient that splits the quotient map detects regularity. -/
private theorem wc316_nzd {W : Type} [CommRing W] (l : List W)
    (θ : W →+* Polynomial (W ⧸ Ideal.ofList l)) (hl : ∀ g ∈ l, θ g = 0) (a : W ⧸ Ideal.ofList l)
    (ev : ∀ w, (θ w).eval a = Ideal.Quotient.mk (Ideal.ofList l) w) (x : W)
    (hx : ∀ g, θ x * g = 0 → g = 0) : IsSMulRegular (W ⧸ Ideal.ofList l) x := by
  have hJ : Ideal.ofList l ≤ RingHom.ker θ := Ideal.span_le.mpr fun g hg ↦ hl g hg
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun m hm ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective m
  have h1 : x * f ∈ Ideal.ofList l := Ideal.Quotient.eq_zero_iff_mem.mp hm
  have h2 : θ x * θ f = 0 := by rw [← map_mul]; exact hJ h1
  rw [← ev, hx _ h2, Polynomial.eval_zero]

/-- Multiplication by `aX - 1` is injective on polynomials, for every `a`. -/
private theorem wc316_mul_X_sub_one {B : Type} [CommRing B] (a : B) (g : Polynomial B)
    (h : (Polynomial.C a * Polynomial.X - 1) * g = 0) : g = 0 := by
  have hg : g = Polynomial.C a * (Polynomial.X * g) := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at h
    exact h.symm
  ext n
  rw [Polynomial.coeff_zero]
  induction n with
  | zero => rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  | succ n ih => rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih, mul_zero]

/-- The equations `U_p s_p - 1` in distinct fresh variables extend any weakly regular sequence. -/
private theorem wc316_pairs {T σ : Type} [CommRing T] {l₀ : List T} (h₀ : IsWeaklyRegular T l₀)
    (s : σ → T) (L : List σ) (hL : L.Nodup) :
    IsWeaklyRegular (MvPolynomial σ T) (l₀.map MvPolynomial.C ++
      L.map fun p ↦ MvPolynomial.X p * MvPolynomial.C (s p) - 1) := by
  classical
  refine wc316_prefix (wc316_wr_map MvPolynomial.C
    (RingHom.flat_algebraMap_iff.mpr inferInstance) h₀) _ (· ≠ ·) (fun q L' hq ↦ ?_) L hL
  set l := l₀.map MvPolynomial.C ++
    L'.map fun p ↦ (MvPolynomial.X p * MvPolynomial.C (s p) - 1 : MvPolynomial σ T) with hl
  let mk := Ideal.Quotient.mk (Ideal.ofList l)
  have hmk : ∀ g ∈ l, mk g = 0 := fun g hg ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
  let θ : MvPolynomial σ T →+* Polynomial (MvPolynomial σ T ⧸ Ideal.ofList l) :=
    MvPolynomial.eval₂Hom ((Polynomial.C.comp mk).comp MvPolynomial.C) fun p ↦
      if p = q then Polynomial.C (mk (MvPolynomial.X p)) * Polynomial.X
      else Polynomial.C (mk (MvPolynomial.X p))
  have hC : ∀ t, θ (MvPolynomial.C t) = Polynomial.C (mk (MvPolynomial.C t)) := fun t ↦
    MvPolynomial.eval₂Hom_C _ _ _
  have hX : ∀ p, θ (MvPolynomial.X p) =
      if p = q then Polynomial.C (mk (MvPolynomial.X p)) * Polynomial.X
      else Polynomial.C (mk (MvPolynomial.X p)) := fun p ↦ MvPolynomial.eval₂Hom_X' _ _ _
  refine wc316_nzd l θ (fun g hg ↦ ?_) 1 (fun w ↦ ?_) _ fun g hg ↦ ?_
  · have hg0 := hmk g hg
    rw [hl, List.mem_append, List.mem_map, List.mem_map] at hg
    rcases hg with ⟨t, -, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hC, hg0, map_zero]
    · rw [map_sub, map_mul, map_one, hC, hX, ite_eq_right (hq p hp), ← map_mul, ← map_one Polynomial.C,
        ← map_sub, ← map_one mk, ← map_mul, ← map_sub, hg0, map_zero]
  · refine RingHom.congr_fun (f := (Polynomial.evalRingHom 1).comp θ) (g := mk)
      (MvPolynomial.ringHom_ext (fun t ↦ ?_) fun p ↦ ?_) w
    · change (θ (MvPolynomial.C t)).eval 1 = _
      rw [hC, Polynomial.eval_C]
    · change (θ (MvPolynomial.X p)).eval 1 = _
      rw [hX]
      split_ifs
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
      · rw [Polynomial.eval_C]
  · rw [map_sub, map_mul, map_one, hC, hX, ite_eq_left rfl, mul_right_comm, ← map_mul] at hg
    exact wc316_mul_X_sub_one _ g hg

/-- The consecutive differences of the variables in a tensor power of a polynomial ring form a
weakly regular sequence. -/
private theorem wc316_differences (k : Type) [CommRing k] (n d : ℕ) :
    IsWeaklyRegular (⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k)
      (((List.finRange n).flatMap fun b ↦ (List.finRange d).map fun j ↦ (b, j)).map fun p ↦
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
          p.1.succ (MvPolynomial.X p.2) -
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
          p.1.castSucc (MvPolynomial.X p.2)) := by
  set t : Fin (n + 1) → Fin d → ⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k := fun b j ↦
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
      b (MvPolynomial.X j) with ht
  change IsWeaklyRegular _ (List.map (fun p : Fin n × Fin d ↦
    t p.1.succ p.2 - t p.1.castSucc p.2) _)
  rw [← List.nil_append (List.map _ _)]
  refine wc316_prefix (.nil _ _) _
    (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) (fun q L' hq ↦ ?_) _ ?_
  · set l := ([] : List (⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k)) ++
      L'.map (fun p : Fin n × Fin d ↦ t p.1.succ p.2 - t p.1.castSucc p.2) with hl
    let mk := Ideal.Quotient.mkₐ k (Ideal.ofList l)
    have hmk : ∀ g ∈ l, mk g = 0 := fun g hg ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
    obtain ⟨θ, hθ⟩ := sec5e_wm_lift_single (k := k)
      (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k)
      (B := Polynomial ((⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l))
      (fun b ↦ MvPolynomial.aeval fun j ↦ if b = q.1.succ ∧ j = q.2 then Polynomial.X
        else Polynomial.C (mk (t b j)))
    have hθt : ∀ b j, θ (t b j) = if b = q.1.succ ∧ j = q.2 then Polynomial.X
        else Polynomial.C (mk (t b j)) := fun b j ↦
      (hθ b _).trans (MvPolynomial.aeval_X _ _)
    have hc : ∀ j, θ (t q.1.castSucc j) = Polynomial.C (mk (t q.1.castSucc j)) := fun j ↦ by
      rw [hθt, ite_eq_right fun h ↦ (Fin.castSucc_lt_succ (i := q.1)).ne h.1]
    refine wc316_nzd l θ.toRingHom (fun g hg ↦ ?_) (mk (t q.1.succ q.2)) (fun w ↦ ?_) _ fun g hg ↦ ?_
    · have hg0 := hmk g hg
      rw [hl, List.nil_append, List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      change θ (t p.1.succ p.2 - t p.1.castSucc p.2) = 0
      have h1 : ¬ (p.1.succ = q.1.succ ∧ p.2 = q.2) := fun h ↦ by
        have h' := Fin.succ_injective _ h.1
        rcases hq p hp with h2 | h2
        · exact h2.ne h'
        · exact h2.2 h.2
      have h2 : ¬ (p.1.castSucc = q.1.succ ∧ p.2 = q.2) := fun h ↦ by
        have h' := congrArg Fin.val h.1
        rw [Fin.val_castSucc, Fin.val_succ] at h'
        rcases hq p hp with h2 | h2
        · have := Fin.lt_def.mp h2
          omega
        · rw [h2.1] at h'
          omega
      rw [map_sub, hθt, hθt, ite_eq_right h1, ite_eq_right h2, ← map_sub, ← map_sub, hg0, map_zero]
    · let evk : Polynomial ((⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l) →ₐ[k]
          ((⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l) :=
        (Polynomial.aeval (R := (⨂[k] _ : Fin (n + 1), MvPolynomial (Fin d) k) ⧸ Ideal.ofList l)
          (mk (t q.1.succ q.2))).restrictScalars k
      have hev : ∀ f, evk f = f.eval (mk (t q.1.succ q.2)) := fun f ↦
        congrFun (Polynomial.coe_aeval_eq_eval _) f
      refine (hev _).symm.trans (DFunLike.congr_fun (f := evk.comp θ) (g := mk) ?_ w)
      refine PiTensorProduct.algHom_ext fun b ↦ MvPolynomial.algHom_ext fun j ↦ ?_
      change evk (θ (t b j)) = mk (t b j)
      rw [hev, hθt]
      split_ifs with h
      · rw [Polynomial.eval_X, h.1, h.2]
      · rw [Polynomial.eval_C]
    · change θ (t q.1.succ q.2 - t q.1.castSucc q.2) * g = 0 at hg
      rw [map_sub, hc, hθt, ite_eq_left ⟨rfl, rfl⟩] at hg
      exact (Polynomial.monic_X_sub_C _).mul_right_eq_zero_iff.mp hg
  · refine List.pairwise_flatMap.mpr ⟨fun b _ ↦ ?_, ?_⟩
    · exact List.pairwise_map.mpr ((List.nodup_finRange d).imp fun h ↦ .inr ⟨rfl, h⟩)
    · refine (List.pairwise_lt_finRange n).imp fun {b c} h x hx y hy ↦ ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hy
      exact .inl h

/-- The factor lists followed by the consecutive differences of lifted étale parameters form a
weakly regular sequence. -/
private theorem wc316_tensor_regular {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    [Module.Flat k R] {n d : ℕ} (g : MvPolynomial (Fin d) k →ₐ[k] R) (hg : g.toRingHom.Flat)
    (A : Fin (n + 1) → Type) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Module.Flat k (A i)] (f : ∀ i, A i →ₐ[k] R) (hf : ∀ i, Function.Surjective (f i))
    (l : ∀ i, List (A i)) (hk : ∀ i, RingHom.ker (f i) = Ideal.ofList (l i))
    (hl : ∀ i, IsWeaklyRegular (A i) (l i)) (a : ∀ i, Fin d → A i)
    (ha : ∀ i j, f i (a i j) = g (MvPolynomial.X j)) :
    IsWeaklyRegular (⨂[k] i, A i) (((List.finRange (n + 1)).flatMap fun i ↦
        (l i).map (PiTensorProduct.singleAlgHom (R := k) (A := A) i)) ++
      ((List.finRange n).flatMap fun b ↦ (List.finRange d).map fun j ↦ (b, j)).map fun p ↦
        PiTensorProduct.singleAlgHom (R := k) (A := A) p.1.succ (a p.1.succ p.2) -
        PiTensorProduct.singleAlgHom (R := k) (A := A) p.1.castSucc (a p.1.castSucc p.2)) := by
  obtain ⟨F, hF⟩ := sec5e_wm_lift_single (k := k) (A := A) (B := ⨂[k] _ : Fin (n + 1), R)
    (fun i ↦ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ R) i).comp (f i))
  obtain ⟨G, hG⟩ := sec5e_wm_lift_single (k := k)
    (A := fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k) (B := ⨂[k] _ : Fin (n + 1), R)
    (fun i ↦ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) ↦ R) i).comp g)
  obtain ⟨hFs, hFk, hFl⟩ := wc316_factors A (fun _ ↦ R) f hf l hk hl F hF
  have hGf := wc316_flat_map (fun _ : Fin (n + 1) ↦ MvPolynomial (Fin d) k) (fun _ ↦ R)
    (fun _ ↦ g) (fun _ ↦ hg) G hG
  refine wc316_wr_append F.toRingHom hFs hFk hFl ?_
  have h := wc316_wr_map G.toRingHom hGf (wc316_differences k n d)
  rw [List.map_map] at h ⊢
  convert h using 1
  refine List.map_congr_left fun p _ ↦ ?_
  change F (_ - _) = G (_ - _)
  rw [map_sub, map_sub, hF, hF, hG, hG, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.comp_apply, ha, ha]

end Wc316Elimination

section Wc316Misc

private theorem wc316_ofFn {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A) :
    Ideal.span (Set.range f) = Ideal.ofList (List.ofFn f) :=
  congrArg Ideal.span (Set.ext fun a ↦ (List.mem_ofFn' f a).symm)

/-- A flat algebra over `ℤ[q]` is torsion-free. -/
private theorem wc316_torsionFree (A : Type) [CommRing A] [Algebra S A] [Module.Flat S A] :
    IsAddTorsionFree A where
  eq_of_nsmul_eq_nsmul_of_addCommute := by
    intro n hn x y _ hxy
    have h0 : IsSMulRegular S (n : S) := fun x y hxy ↦
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hxy
    have h1 : IsSMulRegular A (algebraMap S A (n : S)) := h0.of_flat
    refine h1 ?_
    change algebraMap S A (n : S) * x = algebraMap S A (n : S) * y
    rw [map_natCast, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact hxy

end Wc316Misc

section Ambient

variable {R : Type} [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.4.1, p. 534, and Definition 5.5.1, p. 62 (as in Definition 3.6.10,
`PresentationFlag.IsSelector`). An element `s ∈ A ⊗_S A'` lies above the diagonal idempotent of
`R ⊗_C R` (`C = S[t₁, …, t_d] → R` the auxiliary chart, lifted to `a` in `A` and `a'` in `A'`):
modulo the ideal `J` generated by both augmentation kernels and the parameter differences
`a'_k − a_k` (so that `(A ⊗ A')/J = R ⊗_C R`), `s` is idempotent, has value `1` under
multiplication `R ⊗ R → R`, and kills the graph differences. -/
@[expose] def IsPairSelector {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (U : SitePresentation A R) (U' : SitePresentation A' R) {e : ℕ} (a : Fin e → A) (a' : Fin e → A')
    (s : A ⊗[S] A') : Prop :=
  let l := (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
  let r := (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
  let J := (RingHom.ker U.ε.toRingHom).map l ⊔ (RingHom.ker U'.ε.toRingHom).map r ⊔
    Ideal.span (Set.range fun k ↦ r (a' k) - l (a k))
  Algebra.TensorProduct.productMap U.ε U'.ε s = 1 ∧ s * s - s ∈ J ∧
    ∀ x y, U.ε x = U'.ε y → s * (l x - r y) ∈ J

variable (R) in
/-- Paper: Complete Definition A.5.5.1, p. 539 (and Definition 5.4.1, pp. 59–60, for a single presentation). A
family `(fᵢ : Aᵢ ↠ R, vᵢ)_{i ∈ I}` of presentations with chosen regular equations of `R` (in the sense
of Definition 5.2.1; the index type lives in an arbitrary universe, so that the family may contain
every presentation with chosen equations, `I = MarkedObj R`), an
auxiliary étale coordinate map `C = S[t₁, …, t_d] → R`, lifts `a_{i,k} ∈ Aᵢ` of the parameters, and
for every ordered pair `(i, j)`, including `i = j`, an element `s_{ij} ∈ Aᵢ ⊗_S Aⱼ` above the
diagonal idempotent of `R ⊗_C R`. -/
structure FlagData (I : Type u) where
  /-- The presentations with chosen equations. -/
  fam : I → MarkedObj R
  /-- The number of auxiliary parameters. -/
  dim : ℕ
  /-- The auxiliary étale coordinate map `C → R`. -/
  aux : Chart S R dim
  /-- The lifts `a_{i,k}` of the parameters. -/
  lift : ∀ i, Fin dim → (fam i).A
  /-- They lift the parameters. -/
  lift_spec : ∀ i k, (fam i).U.ε (lift i k) = aux.map (MvPolynomial.X k)
  /-- The pair selectors `s_{ij}`. -/
  sel : ∀ i j, (fam i).A ⊗[S] (fam j).A
  /-- Each lies above the diagonal idempotent. -/
  sel_spec : ∀ i j, IsPairSelector (fam i).U (fam j).U (lift i) (lift j) (sel i j)

variable {I : Type u} (D : FlagData R I)

/-- Paper: Complete Definition A.5.5.1, p. 539. The ordered pairs of positions `b < c` of a sequence of length
`n + 1`, indexing the variables `U_{bc}`. -/
@[expose] def Pairs (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

namespace FlagData

/-- Paper: Complete Definition A.5.5.1, p. 539, `eq:i46-word-ambient` (and `eq:i46-tensor-ambient`). The
ambient algebra `A_w = (A_{i₀} ⊗_S ⋯ ⊗_S A_{iₙ})[U_{bc} : 0 ≤ b < c ≤ n]`, with distinct tensor
factors even at repeated letters. -/
@[expose] def wordRing (w : Word I) : Type :=
  MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)

/-- Paper: Complete Definition A.5.5.1, p. 539. `A_w` is a commutative ring. -/
instance instCommRingWordRingSec5e (w : Word I) : CommRing (wordRing D w) :=
  inferInstanceAs (CommRing (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)))

/-- Paper: Complete Definition A.5.5.1, p. 539. `A_w` is an `S`-algebra. -/
instance instAlgebraWordRingSec5e (w : Word I) : Algebra S (wordRing D w) :=
  inferInstanceAs (Algebra S (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)))

/-- Paper: Complete Definition A.5.5.1, p. 539. The inclusion `A_{i_b} → A_w` of the factor at position `b`;
`x ↦ x^{(b)}`. -/
@[expose] def factorIncl (w : Word I) (b : Fin (w.len + 1)) : (D.fam (w.letter b)).A →ₐ[S] wordRing D w :=
  (IsScalarTower.toAlgHom S (⨂[S] b, (D.fam (w.letter b)).A)
    (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A))).comp
    (PiTensorProduct.singleAlgHom (R := S) (A := fun b ↦ (D.fam (w.letter b)).A) b)

/-- Paper: Complete Definition A.5.5.1, p. 539. The variable `U_{bc}` of `A_w`. -/
@[expose] def pairVar (w : Word I) (p : Pairs w.len) : wordRing D w :=
  MvPolynomial.X p

/-- Paper: Complete Definition A.5.5.1, p. 539. The chosen selector `s_{i_b i_c}^{(b,c)}` placed in the ordered
factors at positions `b, c`. -/
@[expose] def selIn (w : Word I) (b c : Fin (w.len + 1)) : wordRing D w :=
  Algebra.TensorProduct.productMap (D.factorIncl w b) (D.factorIncl w c)
    (D.sel (w.letter b) (w.letter c))

/-- Paper: Complete Definition A.5.5.1, p. 539. The list `v_w`: the factor lists in the order of positions,
then the differences `a_{i_{b+1},k}^{(b+1)} − a_{i_b,k}^{(b)}` for consecutive positions, and finally
`U_{bc} s_{i_b i_c}^{(b,c)} − 1` for `b < c` in lexicographic order. -/
@[expose] def wordList (w : Word I) : List (wordRing D w) :=
  ((List.finRange (w.len + 1)).flatMap fun b ↦
      List.ofFn fun e ↦ D.factorIncl w b ((D.fam (w.letter b)).U.equation e)) ++
    ((List.finRange w.len).flatMap fun b ↦ List.ofFn fun k ↦
      D.factorIncl w b.succ (D.lift _ k) - D.factorIncl w b.castSucc (D.lift _ k)) ++
    ((List.finRange (w.len + 1)).flatMap fun b ↦ (List.finRange (w.len + 1)).filterMap fun c ↦
      if hbc : b < c then some (D.pairVar w ⟨(b, c), hbc⟩ * D.selIn w b c - 1) else none)

section Wc316WordPres

open RingTheory.Sequence

variable (w : Word I)

/-- The combined augmentation: the factor augmentations, with every pair variable sent to `1`. -/
private theorem wc316_augmentation : ∃ ε : wordRing D w →ₐ[S] R,
    (∀ b x, ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x) ∧ ∀ p, ε (D.pairVar w p) = 1 :=
  (sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ (D.fam (w.letter b)).U.ε) (fun _ ↦ 1)).exists

private theorem wc316_selIn (ε : wordRing D w →ₐ[S] R)
    (hε : ∀ b x, ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x) (b c : Fin (w.len + 1)) :
    ε (D.selIn w b c) = 1 := by
  have h : ε.comp (Algebra.TensorProduct.productMap (D.factorIncl w b) (D.factorIncl w c)) =
      Algebra.TensorProduct.productMap (D.fam (w.letter b)).U.ε (D.fam (w.letter c)).U.ε :=
    Algebra.TensorProduct.ext' fun x y ↦ by
      rw [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, map_mul, hε, hε,
        Algebra.TensorProduct.productMap_apply_tmul]
  exact (DFunLike.congr_fun h _).trans (D.sel_spec _ _).1

/-- Membership in the list `v_w`. -/
private theorem wc316_mem {z : wordRing D w} : z ∈ D.wordList w ↔
    (∃ b e, z = D.factorIncl w b ((D.fam (w.letter b)).U.equation e)) ∨
    (∃ (b : Fin w.len) (j : Fin D.dim), z = D.factorIncl w b.succ (D.lift _ j) -
      D.factorIncl w b.castSucc (D.lift _ j)) ∨
    ∃ (b c : Fin (w.len + 1)) (h : b < c),
      z = D.pairVar w ⟨(b, c), h⟩ * D.selIn w b c - 1 := by
  rw [wordList, List.mem_append, List.mem_append, or_assoc, List.mem_flatMap, List.mem_flatMap,
    List.mem_flatMap]
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact ⟨fun ⟨b, _, h⟩ ↦ let ⟨e, he⟩ := (List.mem_ofFn' _ _).mp h; ⟨b, e, he.symm⟩,
      fun ⟨b, e, h⟩ ↦ ⟨b, List.mem_finRange b, (List.mem_ofFn' _ _).mpr ⟨e, h.symm⟩⟩⟩
  · exact ⟨fun ⟨b, _, h⟩ ↦ let ⟨e, he⟩ := (List.mem_ofFn' _ _).mp h; ⟨b, e, he.symm⟩,
      fun ⟨b, e, h⟩ ↦ ⟨b, List.mem_finRange b, (List.mem_ofFn' _ _).mpr ⟨e, h.symm⟩⟩⟩
  · constructor
    · rintro ⟨b, -, h⟩
      obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp h
      by_cases hbc : b < c
      · rw [dite_eq_left hbc] at hc
        exact ⟨b, c, hbc, (Option.some_inj.mp hc).symm⟩
      · rw [dite_eq_right hbc] at hc
        cases hc
    · rintro ⟨b, c, hbc, rfl⟩
      exact ⟨b, List.mem_finRange b, List.mem_filterMap.mpr
        ⟨c, List.mem_finRange c, dite_eq_left hbc⟩⟩

/-- In any `S`-algebra in which the list `v_w` vanishes, two factors agree on elements with the same
image in `R`, and the pair variables become `1`. -/
private theorem wc316_agree {Q : Type} [CommRing Q] [Algebra S Q] (π : wordRing D w →ₐ[S] Q)
    (hπ : ∀ z ∈ D.wordList w, π z = 0) :
    (∀ b c x y, (D.fam (w.letter b)).U.ε x = (D.fam (w.letter c)).U.ε y →
      π (D.factorIncl w b x) = π (D.factorIncl w c y)) ∧ ∀ p, π (D.pairVar w p) = 1 := by
  have hker : ∀ b x, (D.fam (w.letter b)).U.ε x = 0 → π (D.factorIncl w b x) = 0 := by
    intro b x hx
    have h : Ideal.span (Set.range (D.fam (w.letter b)).U.equation) ≤
        RingHom.ker (π.comp (D.factorIncl w b)) := by
      rw [Ideal.span_le]
      rintro _ ⟨e, rfl⟩
      exact hπ _ ((D.wc316_mem w).mpr (.inl ⟨b, e, rfl⟩))
    rw [(D.fam (w.letter b)).U.generates] at h
    exact h hx
  have hdiff : ∀ b j, π (D.factorIncl w b (D.lift _ j)) = π (D.factorIncl w 0 (D.lift _ j)) := by
    intro b j
    induction b using Fin.induction with
    | zero => rfl
    | succ b ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact hπ _ ((D.wc316_mem w).mpr (.inr (.inl ⟨b, j, rfl⟩)))
  have hpair : ∀ b c (h : b < c), (∀ x y, (D.fam (w.letter b)).U.ε x =
      (D.fam (w.letter c)).U.ε y → π (D.factorIncl w b x) = π (D.factorIncl w c y)) ∧
      π (D.pairVar w ⟨(b, c), h⟩) = 1 := by
    intro b c h
    let φ : (D.fam (w.letter b)).A ⊗[S] (D.fam (w.letter c)).A →ₐ[S] Q :=
      π.comp (Algebra.TensorProduct.productMap (D.factorIncl w b) (D.factorIncl w c))
    have hl : ∀ x, φ (x ⊗ₜ 1) = π (D.factorIncl w b x) := fun x ↦
      congrArg π ((Algebra.TensorProduct.productMap_apply_tmul _ _ x 1).trans
        (by rw [map_one, mul_one]))
    have hr : ∀ y, φ (1 ⊗ₜ y) = π (D.factorIncl w c y) := fun y ↦
      congrArg π ((Algebra.TensorProduct.productMap_apply_tmul _ _ 1 y).trans
        (by rw [map_one, one_mul]))
    obtain ⟨-, hs2, hsd⟩ := D.sel_spec (w.letter b) (w.letter c)
    have hJ : (RingHom.ker (D.fam (w.letter b)).U.ε.toRingHom).map (Algebra.TensorProduct.includeLeft :
        (D.fam (w.letter b)).A →ₐ[S] (D.fam (w.letter b)).A ⊗[S] (D.fam (w.letter c)).A) ⊔
        (RingHom.ker (D.fam (w.letter c)).U.ε.toRingHom).map (Algebra.TensorProduct.includeRight :
        (D.fam (w.letter c)).A →ₐ[S] (D.fam (w.letter b)).A ⊗[S] (D.fam (w.letter c)).A) ⊔
        Ideal.span (Set.range fun j ↦ (1 ⊗ₜ D.lift (w.letter c) j - D.lift (w.letter b) j ⊗ₜ 1 :
          (D.fam (w.letter b)).A ⊗[S] (D.fam (w.letter c)).A)) ≤ RingHom.ker φ := by
      refine sup_le (sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hl x).trans (hker b x hx))
        (Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hr y).trans (hker c y hy))) (Ideal.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      refine (map_sub φ _ _).trans ?_
      rw [hl, hr, hdiff b, hdiff c, sub_self]
    have h1 : π (D.pairVar w ⟨(b, c), h⟩) * φ (D.sel _ _) = 1 := by
      rw [← sub_eq_zero]
      have := hπ _ ((D.wc316_mem w).mpr (.inr (.inr ⟨b, c, h, rfl⟩)))
      rwa [map_sub, map_mul, map_one] at this
    have h2 : φ (D.sel _ _) * φ (D.sel _ _) = φ (D.sel (w.letter b) (w.letter c)) := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact hJ hs2
    have h3 : φ (D.sel (w.letter b) (w.letter c)) = 1 := by
      calc φ (D.sel (w.letter b) (w.letter c)) =
          π (D.pairVar w ⟨(b, c), h⟩) * φ (D.sel _ _) * φ (D.sel _ _) := by rw [h1, one_mul]
        _ = 1 := by rw [mul_assoc, h2, h1]
    refine ⟨fun x y hxy ↦ ?_, by rwa [h3, mul_one] at h1⟩
    have h4 : φ (D.sel _ _ * (x ⊗ₜ 1 - 1 ⊗ₜ y)) = 0 := hJ (hsd x y hxy)
    rwa [map_mul, h3, one_mul, map_sub, hl, hr, sub_eq_zero] at h4
  refine ⟨fun b c x y hxy ↦ ?_, fun p ↦ (hpair p.1.1 p.1.2 p.2).2⟩
  rcases lt_trichotomy b c with h | rfl | h
  · exact (hpair b c h).1 x y hxy
  · rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact hker b _ (by rw [map_sub, hxy, sub_self])
  · exact ((hpair c b h).1 y x hxy.symm).symm

/-- The list `v_w` generates the kernel of the combined augmentation. -/
private theorem wc316_kernel (ε : wordRing D w →ₐ[S] R)
    (hε : ∀ b x, ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x)
    (hU : ∀ p, ε (D.pairVar w p) = 1) :
    RingHom.ker ε.toRingHom = Ideal.ofList (D.wordList w) := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr fun z hz ↦ ?_)
  · let π := Ideal.Quotient.mkₐ S (Ideal.ofList (D.wordList w))
    obtain ⟨h1, h2⟩ := D.wc316_agree w π fun z hz ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz)
    let U₀ := (D.fam (w.letter 0)).U
    let τ : R →+* wordRing D w ⧸ Ideal.ofList (D.wordList w) :=
      RingHom.liftOfSurjective U₀.ε.toRingHom U₀.onto
        ⟨(π.comp (D.factorIncl w 0)).toRingHom, fun x hx ↦ by
          have := h1 0 0 x 0 (hx.trans (map_zero _).symm)
          exact this.trans (by rw [map_zero, map_zero])⟩
    have hτ : ∀ x, τ (U₀.ε x) = π (D.factorIncl w 0 x) := fun x ↦
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
    have key : π.toRingHom = τ.comp ε.toRingHom := by
      refine wc316_ext (k := S) (A := fun b ↦ (D.fam (w.letter b)).A) (fun b x ↦ ?_) fun p ↦ ?_
      · change π (D.factorIncl w b x) = τ (ε (D.factorIncl w b x))
        obtain ⟨y, hy⟩ := U₀.onto ((D.fam (w.letter b)).U.ε x)
        rw [hε, ← hy, hτ]
        exact h1 b 0 x y hy.symm
      · change π (D.pairVar w p) = τ (ε (D.pairVar w p))
        rw [h2, hU, map_one]
    refine Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun key z).trans ?_)
    exact (congrArg τ hz).trans (map_zero τ)
  · change ε z = 0
    rcases (D.wc316_mem w).mp hz with ⟨b, e, rfl⟩ | ⟨b, j, rfl⟩ | ⟨b, c, h, rfl⟩
    · rw [hε]
      have : (D.fam (w.letter b)).U.equation e ∈ RingHom.ker (D.fam (w.letter b)).U.ε.toRingHom :=
        (D.fam (w.letter b)).U.generates ▸ Ideal.subset_span ⟨e, rfl⟩
      exact this
    · rw [map_sub, hε, hε, D.lift_spec, D.lift_spec, sub_self]
    · have h1 := hU ⟨(b, c), h⟩
      rw [map_sub, map_mul, map_one, h1, D.wc316_selIn w ε hε, mul_one, sub_self]

private theorem wc316_nontrivial (D : FlagData R I) (w : Word I) : Nontrivial R := by
  let U := (D.fam (w.letter 0)).U
  by_contra hR
  rw [not_nontrivial_iff_subsingleton] at hR
  refine U.regular.top_ne_smul ?_
  have h1 : (1 : (D.fam (w.letter 0)).A) ∈ RingHom.ker U.ε.toRingHom := Subsingleton.elim _ _
  have h2 : Ideal.ofList (List.ofFn U.equation) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← wc316_ofFn, U.generates]
    exact h1
  rw [h2, Ideal.smul_eq_mul, Ideal.mul_top]

/-- The positions `b < c` in lexicographic order. -/
private def wc316_pairList (n : ℕ) : List (Pairs n) :=
  (List.finRange (n + 1)).flatMap fun b ↦ (List.finRange (n + 1)).filterMap fun c ↦
    if h : b < c then some ⟨(b, c), h⟩ else none

private theorem wc316_pairList_nodup (n : ℕ) : (wc316_pairList n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun b _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange _).filterMap fun c c' p hc hc' ↦ ?_
    rw [Option.mem_def] at hc hc'
    split_ifs at hc hc'
    exact (congrArg (fun q : Pairs n ↦ q.1.2) (Option.some_inj.mp hc)).trans
      (congrArg (fun q : Pairs n ↦ q.1.2) (Option.some_inj.mp hc')).symm
  · refine (List.nodup_finRange _).imp fun {b b'} h p hp hp' ↦ h ?_
    obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hp
    obtain ⟨c', -, hc'⟩ := List.mem_filterMap.mp hp'
    split_ifs at hc hc'
    exact (congrArg (fun q : Pairs n ↦ q.1.1) (Option.some_inj.mp hc)).trans
      (congrArg (fun q : Pairs n ↦ q.1.1) (Option.some_inj.mp hc')).symm

/-- The list `v_w` is weakly regular. -/
private theorem wc316_weaklyRegular : IsWeaklyRegular (wordRing D w) (D.wordList w) := by
  let A : Fin (w.len + 1) → Type := fun b ↦ (D.fam (w.letter b)).A
  let i : ∀ b, A b →ₐ[S] ⨂[S] b, A b := PiTensorProduct.singleAlgHom (R := S) (A := A)
  have hAf : ∀ b, Module.Flat S (A b) := fun b ↦ (D.fam (w.letter b)).U.flat
  have hg : D.aux.map.toRingHom.Flat :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 D.aux.etale).1
  have hR : Module.Flat S R := by
    refine RingHom.flat_algebraMap_iff.mp ?_
    rw [← D.aux.map.comp_algebraMap]
    exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp hg
  have h₀ := wc316_tensor_regular D.aux.map hg A (fun b ↦ (D.fam (w.letter b)).U.ε)
    (fun b ↦ (D.fam (w.letter b)).U.onto) (fun b ↦ List.ofFn (D.fam (w.letter b)).U.equation)
    (fun b ↦ ((D.fam (w.letter b)).U.generates.symm.trans (wc316_ofFn _)))
    (fun b ↦ (D.fam (w.letter b)).U.regular.toIsWeaklyRegular) (fun b ↦ D.lift (w.letter b))
    (fun b j ↦ D.lift_spec _ j)
  have h := wc316_pairs h₀ (fun p : Pairs w.len ↦ Algebra.TensorProduct.productMap
    (i p.1.1) (i p.1.2) (D.sel (w.letter p.1.1) (w.letter p.1.2))) _ (wc316_pairList_nodup w.len)
  have hsel : ∀ b c, D.selIn w b c = MvPolynomial.C (Algebra.TensorProduct.productMap
      (i b) (i c) (D.sel (w.letter b) (w.letter c))) := fun b c ↦ by
    let κ : (⨂[S] b, A b) →ₐ[S] wordRing D w :=
      IsScalarTower.toAlgHom S (⨂[S] b, A b) (MvPolynomial (Pairs w.len) (⨂[S] b, A b))
    have : Algebra.TensorProduct.productMap (D.factorIncl w b) (D.factorIncl w c) =
        κ.comp (Algebra.TensorProduct.productMap (i b) (i c)) :=
      Algebra.TensorProduct.ext' fun x y ↦
        (Algebra.TensorProduct.productMap_apply_tmul _ _ x y).trans
          ((congrArg κ (Algebra.TensorProduct.productMap_apply_tmul (i b) (i c) x y)).trans
            (map_mul κ _ _)).symm
    exact DFunLike.congr_fun this _
  suffices hlist : D.wordList w = _ from hlist ▸ h
  rw [List.map_append, wordList]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [List.map_flatMap]
    refine congrArg (fun q ↦ List.flatMap q _) (funext fun b ↦ ?_)
    rw [List.map_ofFn, List.map_ofFn]
    rfl
  · rw [List.map_map, List.map_flatMap]
    refine congrArg (fun q ↦ List.flatMap q _) (funext fun b ↦ ?_)
    rw [List.map_map, List.ofFn_eq_map]
    exact List.map_congr_left fun j _ ↦ (map_sub MvPolynomial.C _ _).symm
  · rw [wc316_pairList, List.map_flatMap]
    refine congrArg (fun q ↦ List.flatMap q _) (funext fun b ↦ ?_)
    rw [List.map_filterMap]
    refine congrArg (fun q ↦ List.filterMap q _) (funext fun c ↦ ?_)
    split_ifs with hbc
    · rw [hsel]
      rfl
    · rfl

end Wc316WordPres

/-- Paper: Complete Definition A.5.4.1, p. 534, Definition 5.5.1, p. 62, and Lemma 5.5.2, p. 63, first
assertion (with Proposition 3.3.18, `prop:largerfaces`). The tensor ambient is an `S`-flat
`Λ`-`S`-algebra (Adams operations factorwise, `Ψʳ(U) = Uʳ`), the augmentation
multiplies the images of the factors and sends every `U_{bc}` to `1`, and the list `v_w` regularly
generates its kernel. -/
theorem exists_wordPres (w : Word I) :
    ∃ U : SitePresentation (wordRing D w) R, List.ofFn U.equation = D.wordList w ∧
      (∀ b x, U.ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x) ∧
      (∀ p, U.ε (D.pairVar w p) = 1) ∧
      (∀ b n x, U.lambda.lambda n (D.factorIncl w b x) =
        D.factorIncl w b ((D.fam (w.letter b)).U.lambda.lambda n x)) ∧
      ∀ p, U.lambda.IsLine (D.pairVar w p) := by
  let A : Fin (w.len + 1) → Type := fun b ↦ (D.fam (w.letter b)).A
  have hAf : ∀ b, Module.Flat S (A b) := fun b ↦ (D.fam (w.letter b)).U.flat
  have hT : Module.Flat S (⨂[S] b, A b) := wc316_flat A
  have hW : Module.Flat S (MvPolynomial (Pairs w.len) (⨂[S] b, A b)) :=
    Module.Flat.trans S (⨂[S] b, A b) _
  have hWt := wc316_torsionFree (MvPolynomial (Pairs w.len) (⨂[S] b, A b))
  obtain ⟨M, hM, hMq, hMf, hMl⟩ := wc316_tensorLambda (σ := Pairs w.len) (A := A)
    (fun b ↦ (D.fam (w.letter b)).U.lambda) (fun b ↦ (D.fam (w.letter b)).U.special)
    (fun b ↦ (D.fam (w.letter b)).U.adams_q)
  obtain ⟨ε, hε, hU⟩ := D.wc316_augmentation w
  have hk := D.wc316_kernel w ε hε hU
  have hl : List.ofFn (D.wordList w).get = D.wordList w := List.ofFn_get _
  have := D.wc316_nontrivial w
  refine ⟨{ lambda := M
            special := hM
            adams_q := hMq
            flat := hW
            ε := ε
            onto := fun r ↦ ?_
            arity := (D.wordList w).length
            equation := (D.wordList w).get
            generates := ?_
            regular := ?_ }, hl, hε, hU, fun b n x ↦ hMf b n x, hMl⟩
  · obtain ⟨x, hx⟩ := (D.fam (w.letter 0)).U.onto r
    exact ⟨D.factorIncl w 0 x, (hε 0 x).trans hx⟩
  · rw [hk, wc316_ofFn, hl]
  · rw [hl]
    refine ⟨D.wc316_weaklyRegular w, fun h ↦ ?_⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hk] at h
    exact RingHom.ker_ne_top ε.toRingHom h.symm

/-- Paper: Complete Definition A.5.5.1, p. 539. The presentation with chosen equations `(A_w ↠ R, v_w)`. -/
def wordPres (w : Word I) : SitePresentation (wordRing D w) R := (D.exists_wordPres w).choose

/-- Paper: Complete Definition A.5.5.1, p. 539. The characterizing properties of `(A_w ↠ R, v_w)`. -/
theorem wordPres_spec (w : Word I) :
    List.ofFn (D.wordPres w).equation = D.wordList w ∧
      (∀ b x, (D.wordPres w).ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x) ∧
      (∀ p, (D.wordPres w).ε (D.pairVar w p) = 1) ∧
      (∀ b n x, (D.wordPres w).lambda.lambda n (D.factorIncl w b x) =
        D.factorIncl w b ((D.fam (w.letter b)).U.lambda.lambda n x)) ∧
      ∀ p, (D.wordPres w).lambda.IsLine (D.pairVar w p) :=
  (D.exists_wordPres w).choose_spec

/-- Paper: Complete Definition A.5.5.1, p. 539. The sequence ambient as an object of `𝒯_R`. -/
@[expose] def wordObj (w : Word I) : MarkedObj R :=
  ⟨CommAlgCat.of S (wordRing D w), D.wordPres w⟩

/-- Paper: Complete Definition A.5.5.1, p. 539. A subsequence inclusion on pair variables:
`U_{bc} ↦ U_{e(b) e(c)}`. -/
@[expose] def pairMap {w w' : Word I} (e : w ⟶ w') (p : Pairs w.len) : Pairs w'.len :=
  ⟨(e.emb p.1.1, e.emb p.1.2), e.emb.strictMono p.2⟩

/-- Paper: Complete Definition A.5.5.1, p. 539, and the paragraph after Definition 5.4.1, p. 60. An increasing
injection `e : w → w'` induces the factor inclusion `A_w → A_{w'}`, sending the factor at position
`b` identically to the factor at `e(b)` and `U_{bc}` to `U_{e(b)e(c)}`. -/
theorem exists_wordMap {w w' : Word I} (e : w ⟶ w') :
    ∃! ρ : wordRing D w →ₐ[S] wordRing D w',
      (∀ b x, ρ (D.factorIncl w b x) = D.factorIncl w' (e.emb b)
        ((eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat b).symm)).hom x)) ∧
      ∀ p, ρ (D.pairVar w p) = D.pairVar w' (pairMap e p) :=
  sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ (D.factorIncl w' (e.emb b)).comp
      (eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat b).symm)).hom)
    (fun p ↦ D.pairVar w' (pairMap e p))

/-- Paper: Complete Definition A.5.5.1, p. 539. The factor inclusion `A_w → A_{w'}`. -/
def wordMap {w w' : Word I} (e : w ⟶ w') : wordRing D w →ₐ[S] wordRing D w' :=
  (D.exists_wordMap e).exists.choose

/-- Paper: Complete Definition A.5.5.1, p. 539. The characterizing properties of the factor inclusion
`A_w → A_{w'}`. -/
theorem wordMap_spec {w w' : Word I} (e : w ⟶ w') :
    (∀ b x, D.wordMap e (D.factorIncl w b x) = D.factorIncl w' (e.emb b)
      ((eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat b).symm)).hom x)) ∧
    ∀ p, D.wordMap e (D.pairVar w p) = D.pairVar w' (pairMap e p) :=
  (D.exists_wordMap e).exists.choose_spec

section Sec5eWordMapAlgebra

private theorem sec5e_wordRing_ext {w : Word I} {B : Type*} [CommRing B] [Algebra S B]
    {f g : wordRing D w →ₐ[S] B}
    (hf : ∀ b x, f (D.factorIncl w b x) = g (D.factorIncl w b x))
    (hp : ∀ p, f (D.pairVar w p) = g (D.pairVar w p)) : f = g :=
  (sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ f.comp (D.factorIncl w b)) (fun p ↦ f (D.pairVar w p))).unique
      ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩ ⟨fun b x ↦ (hf b x).symm, fun p ↦ (hp p).symm⟩

private theorem sec5e_transport_aug {i j : I} (hij : i = j) (x : (D.fam i).A) :
    (D.fam j).U.ε ((eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom x) =
      (D.fam i).U.ε x := by
  subst j
  rfl

private theorem sec5e_transport_lambda {i j : I} (hij : i = j) (x : (D.fam i).A) (n : ℕ) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom ((D.fam i).U.lambda.lambda n x) =
      (D.fam j).U.lambda.lambda n ((eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom x) := by
  subst j
  rfl

private theorem sec5e_wordMap_aug {w w' : Word I} (e : w ⟶ w') :
    (D.wordPres w').ε.comp (D.wordMap e) = (D.wordPres w).ε := by
  apply sec5e_wordRing_ext D
  · intro b x
    rw [AlgHom.comp_apply, (D.wordMap_spec e).1, (D.wordPres_spec w').2.1, (D.wordPres_spec w).2.1]
    exact sec5e_transport_aug D (e.compat b).symm x
  · intro p
    rw [AlgHom.comp_apply, (D.wordMap_spec e).2, (D.wordPres_spec w').2.2.1, (D.wordPres_spec w).2.2.1]

private theorem sec5e_map_line {A B : Type*} [CommRing A] [CommRing B]
    {L : TauCeti.PreLambdaStructure A} {M : TauCeti.PreLambdaStructure B}
    (f : A →+* B) {x : A} (hx : L.IsLine x) (hy : M.IsLine (f x)) (n : ℕ) :
    f (L.lambda n x) = M.lambda n (f x) := by
  rcases n with _ | _ | n
  · rw [L.lambda_zero, M.lambda_zero, map_one]
  · rw [L.lambda_one, M.lambda_one]
  · rw [hx.lambda_eq_zero (by omega), hy.lambda_eq_zero (by omega), map_zero]

/-- The elements on which the map preserves all λ-operations form a subalgebra.
The universal property of the word ring makes its inclusion surjective. -/
private theorem sec5e_lambda_of_generators {w : Word I} {B : Type*} [CommRing B] [Algebra S B]
    (L : TauCeti.PreLambdaStructure (wordRing D w)) (M : TauCeti.PreLambdaStructure B)
    (hL : L.IsSpecial) (hM : M.IsSpecial) (f : wordRing D w →ₐ[S] B)
    (hf : ∀ b x n, f (L.lambda n (D.factorIncl w b x)) = M.lambda n (f (D.factorIncl w b x)))
    (hp : ∀ p n, f (L.lambda n (D.pairVar w p)) = M.lambda n (f (D.pairVar w p))) :
    ∀ n x, f (L.lambda n x) = M.lambda n (f x) := by
  let C : Subalgebra S (wordRing D w) :=
    { carrier := {x | ∀ n, f (L.lambda n x) = M.lambda n (f x)}
      algebraMap_mem' := fun s ↦ by
        simpa only [Set.mem_ofPred_eq, AlgHom.commutes] using hf 0 (algebraMap S _ s)
      zero_mem' := by
        intro n
        cases n with
        | zero => rw [L.lambda_zero, M.lambda_zero, map_one]
        | succ n => rw [map_zero f, L.lambda_apply_zero_of_ne_zero (Nat.succ_ne_zero _),
            M.lambda_apply_zero_of_ne_zero (Nat.succ_ne_zero _), map_zero]
      one_mem' := sec5e_map_line f.toRingHom hL.isLine_one (by simpa only [map_one] using hM.isLine_one)
      add_mem' := by
        intro x y hx hy n
        rw [L.lambda_add, map_sum, map_add, M.lambda_add]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hx, hy]
      mul_mem' := by
        intro x y hx hy n
        rw [hL.lambda_mul, map_mul, hM.lambda_mul]
        change (f.toRingHom.toIntAlgHom) (MvPolynomial.aeval _ _) = _
        rw [MvPolynomial.comp_aeval_apply]
        congr 2
        funext i
        cases i with
        | inl i => exact hx (i + 1)
        | inr i => exact hy (i + 1) }
  let g₀ := sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ (D.factorIncl w b).codRestrict C (hf b)) (fun p ↦ ⟨D.pairVar w p, hp p⟩)
  let g : wordRing D w →ₐ[S] C := g₀.exists.choose
  have hg := g₀.exists.choose_spec
  have hid : C.val.comp g = AlgHom.id S (wordRing D w) := by
    apply sec5e_wordRing_ext D
    · intro b x
      exact congrArg Subtype.val (hg.1 b x)
    · intro p
      exact congrArg Subtype.val (hg.2 p)
  intro n x
  have hx : (g x : wordRing D w) = x := DFunLike.congr_fun hid x
  exact hx ▸ (g x).property n

private theorem sec5e_wordMap_lambda {w w' : Word I} (e : w ⟶ w') :
    ∀ n x, D.wordMap e ((D.wordPres w).lambda.lambda n x) =
      (D.wordPres w').lambda.lambda n (D.wordMap e x) := by
  apply sec5e_lambda_of_generators D _ _ (D.wordPres w).special (D.wordPres w').special
  · intro b x n
    rw [(D.wordPres_spec w).2.2.2.1, (D.wordMap_spec e).1, (D.wordMap_spec e).1,
      (D.wordPres_spec w').2.2.2.1]
    exact congrArg (D.factorIncl w' (e.emb b)) (sec5e_transport_lambda D (e.compat b).symm x n)
  · intro p n
    exact sec5e_map_line (D.wordMap e).toRingHom ((D.wordPres_spec w).2.2.2.2 p)
      (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, (D.wordMap_spec e).2]
        using (D.wordPres_spec w').2.2.2.2 (pairMap e p)) n

end Sec5eWordMapAlgebra

section Sec5eEquationLabels

/-- An equation occurrence, indexed by its factor, consecutive edge, or pair of positions. -/
private inductive sec5e_EquationLabel (w : Word I) : Type
  | factor (b : Fin (w.len + 1)) (i : Fin (D.fam (w.letter b)).U.arity)
  | edge (b : Fin w.len) (k : Fin D.dim)
  | pair (p : Pairs w.len)

private def sec5e_labelValue (w : Word I) : sec5e_EquationLabel D w → wordRing D w
  | .factor b i => D.factorIncl w b ((D.fam (w.letter b)).U.equation i)
  | .edge b k => D.factorIncl w b.succ (D.lift _ k) - D.factorIncl w b.castSucc (D.lift _ k)
  | .pair p => D.pairVar w p * D.selIn w p.1.1 p.1.2 - 1

private def sec5e_pairAt {n : ℕ} (b c : Fin (n + 1)) : Option (Pairs n) :=
  if h : b < c then some ⟨(b, c), h⟩ else none

private theorem sec5e_pairAt_mem {n : ℕ} {b c : Fin (n + 1)} {p : Pairs n}
    (h : p ∈ sec5e_pairAt b c) : p.1 = (b, c) := by
  unfold sec5e_pairAt at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h).symm
  · contradiction

private def sec5e_labels (w : Word I) : List (sec5e_EquationLabel D w) :=
  ((List.finRange (w.len + 1)).sigma
    (fun b ↦ List.finRange (D.fam (w.letter b)).U.arity)).map (fun p ↦ .factor p.1 p.2) ++
  (List.finRange w.len ×ˢ List.finRange D.dim).map (fun p ↦ .edge p.1 p.2) ++
  ((List.finRange (w.len + 1)).flatMap fun b ↦
    (List.finRange (w.len + 1)).filterMap (sec5e_pairAt b)).map .pair

private theorem sec5e_labels_nodup (w : Word I) : (sec5e_labels D w).Nodup := by
  have hp : ((List.finRange (w.len + 1)).flatMap fun b ↦
      (List.finRange (w.len + 1)).filterMap (sec5e_pairAt b)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun b _ ↦ (List.nodup_finRange _).filterMap ?_, (List.nodup_finRange _).imp ?_⟩
    · intro c c' p h h'
      exact (congrArg Prod.snd (sec5e_pairAt_mem h)).symm.trans
        (congrArg Prod.snd (sec5e_pairAt_mem h'))
    · intro b b' h p hp hp'
      obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hp
      obtain ⟨c', _, hc'⟩ := List.mem_filterMap.mp hp'
      exact h ((congrArg Prod.fst (sec5e_pairAt_mem hc)).symm.trans
        (congrArg Prod.fst (sec5e_pairAt_mem hc')))
  rw [sec5e_labels, List.nodup_append', List.nodup_append']
  refine ⟨⟨((List.nodup_finRange _).sigma fun _ ↦ List.nodup_finRange _).map ?_,
    ((List.nodup_finRange _).product (List.nodup_finRange _)).map ?_, ?_⟩,
    hp.map (fun _ _ h ↦ sec5e_EquationLabel.pair.inj h), ?_⟩
  · rintro ⟨b, i⟩ ⟨b', i'⟩ h
    exact Sigma.ext (sec5e_EquationLabel.factor.inj h).1 (sec5e_EquationLabel.factor.inj h).2
  · intro p q h
    exact Prod.ext (sec5e_EquationLabel.edge.inj h).1 (sec5e_EquationLabel.edge.inj h).2
  · simp [List.disjoint_left]
  · simp only [List.disjoint_left, List.mem_append, List.mem_map]
    rintro z (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) ⟨_, _, h⟩ <;> cases h

private theorem sec5e_mem_labels (w : Word I) (a : sec5e_EquationLabel D w) :
    a ∈ sec5e_labels D w := by
  cases a with
  | factor b i =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨⟨b, i⟩, List.mem_sigma.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩))
  | edge b k =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(b, k), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩))
  | pair p =>
    have hp : p ∈ (List.finRange (w.len + 1)).flatMap (fun b ↦
        (List.finRange (w.len + 1)).filterMap (sec5e_pairAt b)) :=
      List.mem_flatMap.mpr ⟨p.1.1, List.mem_finRange _, List.mem_filterMap.mpr
        ⟨p.1.2, List.mem_finRange _, dite_eq_left p.2⟩⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem sec5e_labelValues (w : Word I) :
    (sec5e_labels D w).map (sec5e_labelValue D w) = D.wordList w := by
  simp only [sec5e_labels, wordList, List.map_append, List.sigma, SProd.sprod,
    List.product, List.map_flatMap, List.finRange, List.map_ofFn,
    List.map_filterMap]
  apply congrArg₂ List.append rfl
  congr 1
  funext b
  congr 1
  funext c
  by_cases h : b < c
  · rw [sec5e_pairAt, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [sec5e_pairAt, dite_eq_right h, dite_eq_right h]
    rfl

/-- The labels distinguish the occurrences of equations by their positions in the list. -/
private theorem sec5e_equationIndex (w : Word I) :
    ∃ f : Fin (D.wordPres w).arity ≃ sec5e_EquationLabel D w,
      ∀ i, (D.wordPres w).equation i = sec5e_labelValue D w (f i) := by
  have heq := (D.wordPres_spec w).1.trans (sec5e_labelValues D w).symm
  have hlen : (D.wordPres w).arity = (sec5e_labels D w).length := by
    simpa only [List.length_ofFn, List.length_map] using congrArg List.length heq
  let f : Fin (D.wordPres w).arity → sec5e_EquationLabel D w :=
    fun i ↦ (sec5e_labels D w)[i.val]'(hlen ▸ i.isLt)
  have hinj : Function.Injective f := fun _ _ h ↦
    Fin.ext ((sec5e_labels_nodup D w).getElem_inj_iff.mp h)
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨i, hi, ha⟩ := List.mem_iff_getElem.mp (sec5e_mem_labels D w a)
    exact ⟨⟨i, hlen.symm ▸ hi⟩, ha⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i ↦ ?_⟩
  have h := congrArg (fun l : List (wordRing D w) ↦ l[i.val]?) heq
  have ha : (sec5e_labels D w)[i.val]? = some (f i) := getElem?_pos _ _ (hlen ▸ i.isLt)
  rw [List.getElem?_ofFn, dite_eq_left i.isLt, List.getElem?_map, ha, Option.map_some] at h
  exact Option.some.inj h

end Sec5eEquationLabels

section Sec5eEquationImages

private theorem sec5e_transport_equation {i j : I} (hij : i = j)
    (q : Fin (D.fam i).U.arity) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom ((D.fam i).U.equation q) =
      (D.fam j).U.equation (Fin.cast (congrArg (fun i ↦ (D.fam i).U.arity) hij) q) := by
  subst j
  rfl

private theorem sec5e_transport_lift {i j : I} (hij : i = j) (k : Fin D.dim) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom (D.lift i k) = D.lift j k := by
  subst j
  rfl

private theorem sec5e_transport_selector {i j i' j' : I} (hi : i = i') (hj : j = j')
    {B : Type*} [CommRing B] [Algebra S B]
    (f : (D.fam i').A →ₐ[S] B) (g : (D.fam j').A →ₐ[S] B) :
    Algebra.TensorProduct.productMap
        (f.comp (eqToHom (congrArg (fun i ↦ (D.fam i).A) hi)).hom)
        (g.comp (eqToHom (congrArg (fun i ↦ (D.fam i).A) hj)).hom) (D.sel i j) =
      Algebra.TensorProduct.productMap f g (D.sel i' j') := by
  subst i'
  subst j'
  rfl

private theorem sec5e_wordMap_selector {w w' : Word I} (e : w ⟶ w')
    (b c : Fin (w.len + 1)) :
    D.wordMap e (D.selIn w b c) = D.selIn w' (e.emb b) (e.emb c) := by
  rw [selIn, ← AlgHom.comp_apply, Algebra.TensorProduct.comp_productMap, selIn]
  have hf (p : Fin (w.len + 1)) :
      (D.wordMap e).comp (D.factorIncl w p) = (D.factorIncl w' (e.emb p)).comp
        (eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat p).symm)).hom :=
    AlgHom.ext ((D.wordMap_spec e).1 p)
  rw [hf, hf]
  exact sec5e_transport_selector D (e.compat b).symm (e.compat c).symm _ _

private def sec5e_interval {w w' : Word I} (e : w ⟶ w') (b : Fin w.len) : Finset ℕ :=
  Finset.Ico (e.emb b.castSucc).val (e.emb b.succ).val

private def sec5e_edgeLabel {w w' : Word I} (e : w ⟶ w') (b : Fin w.len) (k : Fin D.dim) :
    {m // m ∈ sec5e_interval e b} ↪ sec5e_EquationLabel D w' where
  toFun m := .edge ⟨m.val, by
    have hm := (Finset.mem_Ico.mp m.property).2
    have he := (e.emb b.succ).isLt
    omega⟩ k
  inj' := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg Fin.val (sec5e_EquationLabel.edge.inj hxy).1

private theorem sec5e_edgeImage {w w' : Word I} (e : w ⟶ w') (b : Fin w.len) (k : Fin D.dim) :
    D.wordMap e (sec5e_labelValue D w (.edge b k)) =
      ∑ a ∈ (sec5e_interval e b).attach.map (sec5e_edgeLabel D e b k), sec5e_labelValue D w' a := by
  rw [Finset.sum_map]
  simp only [sec5e_labelValue, map_sub, (D.wordMap_spec e).1]
  rw [sec5e_transport_lift D (e.compat b.succ).symm k,
    sec5e_transport_lift D (e.compat b.castSucc).symm k]
  let value : Fin (w'.len + 1) → wordRing D w' := fun p ↦ D.factorIncl w' p (D.lift _ k)
  let v : ℕ → wordRing D w' := fun m ↦ value (Fin.ofNat _ m)
  have hlt : (e.emb b.castSucc).val < (e.emb b.succ).val :=
    e.emb.strictMono (by exact b.castSucc_lt_succ)
  have hcoe (p : Fin (w'.len + 1)) : Fin.ofNat (w'.len + 1) p.val = p :=
    Fin.ext (Nat.mod_eq_of_lt p.isLt)
  calc
    _ = v (e.emb b.succ).val - v (e.emb b.castSucc).val :=
      (congrArg₂ (· - ·) (congrArg value (hcoe (e.emb b.succ)))
        (congrArg value (hcoe (e.emb b.castSucc)))).symm
    _ = ∑ m ∈ sec5e_interval e b, (v (m + 1) - v m) :=
      (Finset.sum_Ico_sub v hlt.le).symm
    _ = _ := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro m _
      have hm := (Finset.mem_Ico.mp m.property).2
      have he := (e.emb b.succ).isLt
      have h₁ : Fin.ofNat (w'.len + 1) (m.val + 1) =
          (Fin.mk m.val (by omega) : Fin w'.len).succ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h₂ : Fin.ofNat (w'.len + 1) m.val =
          (Fin.mk m.val (by omega) : Fin w'.len).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      exact congrArg₂ (· - ·) (congrArg value h₁) (congrArg value h₂)

private def sec5e_labelSupport {w w' : Word I} (e : w ⟶ w') :
    sec5e_EquationLabel D w → Finset (sec5e_EquationLabel D w')
  | .factor b i => singleton
    (.factor (e.emb b) (Fin.cast (congrArg (fun i ↦ (D.fam i).U.arity) (e.compat b).symm) i))
  | .edge b k => (sec5e_interval e b).attach.map (sec5e_edgeLabel D e b k)
  | .pair p => singleton (.pair (pairMap e p))

private theorem sec5e_labelImage {w w' : Word I} (e : w ⟶ w') (a : sec5e_EquationLabel D w) :
    D.wordMap e (sec5e_labelValue D w a) =
      ∑ a' ∈ sec5e_labelSupport D e a, sec5e_labelValue D w' a' := by
  cases a with
  | factor b i =>
    simp only [sec5e_labelSupport, Finset.sum_singleton, sec5e_labelValue, (D.wordMap_spec e).1]
    rw [sec5e_transport_equation D (e.compat b).symm i]
  | edge b k => exact sec5e_edgeImage D e b k
  | pair p =>
    simp only [sec5e_labelSupport, Finset.sum_singleton, sec5e_labelValue, map_sub, map_mul,
      map_one, (D.wordMap_spec e).2, sec5e_wordMap_selector]
    rfl

private theorem sec5e_interval_eq {w w' : Word I} (e : w ⟶ w')
    {b c : Fin w.len} {m : ℕ} (hb : m ∈ sec5e_interval e b) (hc : m ∈ sec5e_interval e c) :
    b = c := by
  have hb := Finset.mem_Ico.mp hb
  have hc := Finset.mem_Ico.mp hc
  rcases lt_trichotomy b c with h | h | h
  · have he := e.emb.monotone (show b.succ ≤ c.castSucc from h)
    exact (not_le_of_gt hb.2 (Nat.le_trans he hc.1)).elim
  · exact h
  · have he := e.emb.monotone (show c.succ ≤ b.castSucc from h)
    exact (not_le_of_gt hc.2 (Nat.le_trans he hb.1)).elim

private theorem sec5e_support_disjoint {w w' : Word I} (e : w ⟶ w') :
    Pairwise fun a b ↦ Disjoint (sec5e_labelSupport D e a) (sec5e_labelSupport D e b) := by
  classical
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro z ha hb
  apply hab
  cases a <;> cases b <;>
    simp only [sec5e_labelSupport, Finset.mem_singleton, Finset.mem_map, Finset.mem_attach,
      true_and] at ha hb
  case factor.factor a i b j =>
    obtain ⟨h, hh⟩ := sec5e_EquationLabel.factor.inj (ha.symm.trans hb)
    have hab : a = b := e.emb.injective h
    subst b
    have hcast := eq_of_heq hh
    have hij : i = j := Fin.cast_injective
      (congrArg (fun i ↦ (D.fam i).U.arity) (e.compat a).symm) hcast
    rw [hij]
  case edge.edge a k b l =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    obtain ⟨h, hkl⟩ := sec5e_EquationLabel.edge.inj (hm.trans hn.symm)
    have hmn : m.val = n.val := congrArg Fin.val h
    have hab := sec5e_interval_eq e m.property (hmn.symm ▸ n.property)
    rw [hab, hkl]
  case pair.pair p q =>
    have h := congrArg Subtype.val (sec5e_EquationLabel.pair.inj (ha.symm.trans hb))
    have hpq : p = q := Subtype.ext (Prod.ext
      (e.emb.injective (congrArg Prod.fst h)) (e.emb.injective (congrArg Prod.snd h)))
    rw [hpq]
  case factor.edge =>
    obtain ⟨n, hn⟩ := hb
    cases hn.trans ha
  case edge.factor =>
    obtain ⟨m, hm⟩ := ha
    cases hm.trans hb
  case pair.edge =>
    obtain ⟨n, hn⟩ := hb
    cases hn.trans ha
  case edge.pair =>
    obtain ⟨m, hm⟩ := ha
    cases hm.trans hb
  case factor.pair => cases ha.symm.trans hb
  case pair.factor => cases ha.symm.trans hb

end Sec5eEquationImages

/-- Paper: Complete Lemma A.5.5.2, p. 539, second assertion, and the paragraph after Definition 5.4.1,
p. 59. Every subsequence inclusion preserves the filtrations of `eq:i46-marked-symbols`: each
skipped difference becomes a sum of consecutive differences along disjoint intervals, and factor
and pair equations go to their named copies (addition identity, Lemma 5.2.3). -/
theorem wordMap_admissible {w w' : Word I} (e : w ⟶ w') :
    IsAdmissible (D.wordPres w) (D.wordPres w') (D.wordMap e) := by
  classical
  obtain ⟨f, hf⟩ := sec5e_equationIndex D w
  obtain ⟨g, hg⟩ := sec5e_equationIndex D w'
  refine isAdmissible_of_disjoint (sec5e_wordMap_lambda D e) (sec5e_wordMap_aug D e)
    (fun i ↦ (sec5e_labelSupport D e (f i)).map g.symm.toEmbedding) ?_ ?_
  · intro i j hij
    exact (Finset.disjoint_map _).mpr (sec5e_support_disjoint D e (fun h ↦ hij (f.injective h)))
  · intro i
    rw [hf, sec5e_labelImage, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Equiv.toEmbedding_apply, hg, Equiv.apply_symm_apply]

/-- Paper: Complete Lemma A.5.5.2, p. 539, third assertion. The identity subsequence induces the identity. -/
theorem wordMap_id (w : Word I) : D.wordMap (𝟙 w) = AlgHom.id S _ := by
  refine (D.exists_wordMap (𝟙 w)).unique (D.wordMap_spec (𝟙 w)) ⟨fun b x ↦ ?_, fun p ↦ ?_⟩
  · rfl
  · rfl

section Sec5eWordMapComp

private theorem sec5e_eqToHom_trans {i j l : I} (h1 : i = j) (h2 : j = l) (x : (D.fam i).A) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) h2)).hom
        ((eqToHom (congrArg (fun i ↦ (D.fam i).A) h1)).hom x) =
      (eqToHom (congrArg (fun i ↦ (D.fam i).A) (h1.trans h2))).hom x := by
  subst h1
  subst h2
  rfl

end Sec5eWordMapComp

/-- Paper: Complete Lemma A.5.5.2, p. 539, third assertion ("the resulting coefficient maps compose"). -/
theorem wordMap_comp {w w' w'' : Word I} (e : w ⟶ w') (e' : w' ⟶ w'') :
    D.wordMap (e ≫ e') = (D.wordMap e').comp (D.wordMap e) := by
  refine (D.exists_wordMap (e ≫ e')).unique (D.wordMap_spec (e ≫ e')) ⟨fun b x ↦ ?_, fun p ↦ ?_⟩
  · rw [AlgHom.comp_apply, (D.wordMap_spec e).1, (D.wordMap_spec e').1]
    exact congrArg (D.factorIncl w'' (e'.emb (e.emb b)))
      (sec5e_eqToHom_trans D (e.compat b).symm (e'.compat (e.emb b)).symm x)
  · rw [AlgHom.comp_apply, (D.wordMap_spec e).2, (D.wordMap_spec e').2]
    rfl

/-- Paper: Complete Definition A.5.5.1 and Lemma A.5.5.2, p. 539 (and Definition 5.4.1, pp. 59–60, for
`I = Unit`). The diagram of sequence ambients and subsequence inclusions in `𝒯_R`. -/
@[expose] def wordDiagram : Word I ⥤ MarkedObj R where
  obj := D.wordObj
  map e := ⟨D.wordMap e, D.wordMap_admissible e⟩
  map_id w := Subtype.ext (D.wordMap_id w)
  map_comp e e' := Subtype.ext (D.wordMap_comp e e')

end FlagData

end Ambient

end Masullo.ADI.Globalization
