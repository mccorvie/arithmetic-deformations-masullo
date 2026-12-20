module

public import Masullo.AppendixA.Primewise.GraphComplex
public import Masullo.AppendixA.CoordinateChange.PullbackRestriction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.AppendixA.Primewise.LastAlgebraComparison_Imports

/-! Complete, Appendix A.

ADI v1, §4.1.2, pp. 42–45: Lemma 4.1.9 and Proposition 4.1.10.

The sections at the last algebra into the completed Aomoto–Jackson complex of a polynomial
graph, their invertibility after `(p, h)`-completion in `D(A_p)`, and the comparison of the
integral pullback of (3.4.13) with the primewise graph maps.

Derived `(p, h)`-completions and the derived limits `R lim` are modeled by termwise
`(p, h)`-adic completion, following `Masullo.ADI.overHat` for `D(Ŝ)`: the terms are flat over
the base and the towers are termwise surjective, as the proof of Lemma 4.1.9 notes. -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open CategoryTheory
open Masullo.ADII (h qInt)
open TauCeti
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

local instance instPrimeFactSec4e (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Private helpers: the `(p, h)`-adic completion of `S` as a tower limit -/

section ApAdicHelpers

variable (p : Nat.Primes)

private theorem s4e_rect_le_pow (n : ℕ) : rectIdeal p S n n ≤ phIdeal p S ^ n := by
  rw [rectIdeal, Ideal.span_le]
  rintro x (rfl | rfl)
  · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n
  · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) n

private theorem s4e_pow_le_rect (n : ℕ) : phIdeal p S ^ (2 * n) ≤ rectIdeal p S n n := by
  have hJ : phIdeal p S = Ideal.span {(p.val : S)} ⊔ Ideal.span {algebraMap S S h} := by
    rw [phIdeal, Ideal.span_insert]
  have hR : rectIdeal p S n n =
      Ideal.span {(p.val : S)} ^ n ⊔ Ideal.span {algebraMap S S h} ^ n := by
    rw [rectIdeal, Ideal.span_insert, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  rw [hJ, hR, two_mul]
  exact Ideal.sup_pow_add_le_pow_sup_pow

private theorem s4e_level_le_pow (n : ℕ) : (diagSystem p S).level n ≤ phIdeal p S ^ n :=
  s4e_rect_le_pow p n

private theorem s4e_pow_le_level (n : ℕ) : phIdeal p S ^ (2 * n) ≤ (diagSystem p S).level n :=
  s4e_pow_le_rect p n

/-- Evaluation of a compatible family at level `n`. -/
private noncomputable def s4eEval (n : ℕ) : (diagSystem p S).limit →+* S ⧸ (diagSystem p S).level n :=
  (Pi.evalRingHom _ n).comp (diagSystem p S).limit.subtype

private theorem s4eEval_apply (n : ℕ) (x : (diagSystem p S).limit) : s4eEval p n x = x.val n := rfl

private theorem s4eToAdic_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (phIdeal p S) hle).comp
        ((Ideal.Quotient.factor (s4e_level_le_pow p n)).comp (s4eEval p n)) =
      (Ideal.Quotient.factor (s4e_level_le_pow p m)).comp (s4eEval p m) := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hm : x.val m = Ideal.Quotient.mk _ a := by
    rw [← System.compat _ x hle, ← ha]
    rfl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, s4eEval_apply, s4eEval_apply,
    ← ha, hm, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
  rfl

/-- The tower limit to Mathlib's adic completion. -/
private noncomputable def s4eToAdic : (diagSystem p S).limit →+* AdicCompletion (phIdeal p S) S :=
  AdicCompletion.liftRingHom (phIdeal p S)
    (fun n ↦ (Ideal.Quotient.factor (s4e_level_le_pow p n)).comp (s4eEval p n))
    (fun hle ↦ s4eToAdic_compat p hle)

private theorem s4eToAdic_evalₐ (x : (diagSystem p S).limit) (n : ℕ) (a : S)
    (ha : x.val n = Ideal.Quotient.mk ((diagSystem p S).level n) a) :
    AdicCompletion.evalₐ (phIdeal p S) n (s4eToAdic p x) = Ideal.Quotient.mk _ a := by
  rw [s4eToAdic, AdicCompletion.evalₐ_liftRingHom _ _ (fun hle ↦ s4eToAdic_compat p hle), RingHom.comp_apply, s4eEval_apply, ha,
    Ideal.Quotient.factor_mk]

/-- Mathlib's adic completion to the tower limit, reading level `n` at level `2n`. -/
private noncomputable def s4eOfAdic (y : AdicCompletion (phIdeal p S) S) : (diagSystem p S).limit :=
  ⟨fun n ↦ Ideal.Quotient.factor (s4e_pow_le_level p n) (AdicCompletion.evalₐ _ (2 * n) y), by
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ y
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, System.step, Ideal.Quotient.factor_mk,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    have := AdicCompletion.Ideal.mk_eq_mk (phIdeal p S) (show 2 * n ≤ 2 * (n + 1) by omega) c
    rw [Ideal.Quotient.eq] at this
    exact s4e_pow_le_level p n this⟩

private theorem s4eOfAdic_val (y : AdicCompletion (phIdeal p S) S) (n : ℕ) :
    (s4eOfAdic p y).val n =
      Ideal.Quotient.factor (s4e_pow_le_level p n) (AdicCompletion.evalₐ _ (2 * n) y) := rfl

private theorem s4e_evalₐ_compat (y : AdicCompletion (phIdeal p S) S) {m n : ℕ} (hmn : m ≤ n)
    (a : S) (ha : AdicCompletion.evalₐ _ n y = Ideal.Quotient.mk _ a) :
    AdicCompletion.evalₐ _ m y = Ideal.Quotient.mk _ a := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ y
  rw [AdicCompletion.evalₐ_mk] at ha ⊢
  rw [← AdicCompletion.Ideal.mk_eq_mk (phIdeal p S) hmn c, Ideal.Quotient.eq]
  rw [Ideal.Quotient.eq] at ha
  exact Ideal.pow_le_pow_right hmn ha

private theorem s4e_ofAdic_toAdic (x : (diagSystem p S).limit) :
    s4eOfAdic p (s4eToAdic p x) = x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (2 * n))
  have hn : x.val n = Ideal.Quotient.mk _ a := by
    rw [← System.compat _ x (show n ≤ 2 * n by omega), ← ha]
    rfl
  rw [s4eOfAdic_val, s4eToAdic_evalₐ p x (2 * n) a ha.symm, Ideal.Quotient.factor_mk, hn]

private theorem s4e_toAdic_ofAdic (y : AdicCompletion (phIdeal p S) S) :
    s4eToAdic p (s4eOfAdic p y) = y := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (2 * n) y)
  have hv : (s4eOfAdic p y).val n = Ideal.Quotient.mk _ a := by
    rw [s4eOfAdic_val, ← ha, Ideal.Quotient.factor_mk]
  rw [s4eToAdic_evalₐ p _ n a hv, s4e_evalₐ_compat p y (show n ≤ 2 * n by omega) a ha.symm]

private theorem s4eToAdic_of (s : S) :
    s4eToAdic p ((diagSystem p S).of s) = algebraMap S (AdicCompletion (phIdeal p S) S) s := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [s4eToAdic_evalₐ p _ n s rfl, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.evalₐ_of]

end ApAdicHelpers

/-! ### Private helpers: non-vacuity in `D(A_p)` -/

section WitnessHelpers

variable (p : Nat.Primes)

/-- The character `S → ℤ/n`, `q ↦ 1`, killing `h` (and `(p, h)` for `n = p`). -/
private noncomputable def s4eChi (n : ℕ) : S →+* ZMod n :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod n)) 1

private theorem s4eChi_h (n : ℕ) : s4eChi n h = 0 := by
  rw [s4eChi, h, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one, sub_self]

private theorem s4eChi_ph (r : S) (hr : r ∈ phIdeal p S) : s4eChi p.val r = 0 := by
  have : phIdeal p S ≤ RingHom.ker (s4eChi p.val) := by
    rw [phIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, Algebra.algebraMap_self_apply, s4eChi_h]
  exact this hr

private theorem s4e_adic_nontrivial {M : Type} [AddCommGroup M] [Module S M]
    (π : M →+ ZMod p.val) (hπ : ∀ (r : S) (x : M), π (r • x) = s4eChi p.val r * π x)
    (x₀ : M) (hx₀ : π x₀ ≠ 0) : ¬ Subsingleton (AdicCompletion (phIdeal p S) M) := by
  intro hsub
  apply hx₀
  have h0 : AdicCompletion.of (phIdeal p S) M x₀ = 0 := Subsingleton.elim _ _
  have h1 := congrArg (AdicCompletion.eval (phIdeal p S) M 1) h0
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  refine Submodule.smul_induction_on h1 (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [hπ, s4eChi_ph p r (by rwa [pow_one] at hr), zero_mul]
  · rw [map_add, ha, hb, add_zero]

private noncomputable def s4eChiBar (n : ℕ) : S ⧸ (Ideal.span {h ^ 1} : Ideal S) →+* ZMod n :=
  Ideal.Quotient.lift _ (s4eChi n) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, pow_one, s4eChi_h, mul_zero]

/-- The residue map `S → S/(h)` as an `S`-linear map into the restricted module. -/
private noncomputable def s4eResHom : ModuleCat.of S S ⟶
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).obj
      (ModuleCat.of (S ⧸ (Ideal.span {h ^ 1} : Ideal S)) (S ⧸ (Ideal.span {h ^ 1} : Ideal S))) :=
  ModuleCat.ofHom
    { toFun := fun s ↦ Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S) s
      map_add' := map_add _
      map_smul' := fun r s ↦ by
        rw [smul_eq_mul, map_mul]
        rfl }

/-- Its adjoint `(S/h) ⊗_S S → S/h`. -/
private noncomputable def s4eResAdj :
    (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).obj
      (ModuleCat.of S S) ⟶
    ModuleCat.of (S ⧸ (Ideal.span {h ^ 1} : Ideal S)) (S ⧸ (Ideal.span {h ^ 1} : Ideal S)) :=
  ((ModuleCat.extendRestrictScalarsAdj
    (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).homEquiv _ _).symm s4eResHom

private theorem s4eResAdj_one_tmul :
    s4eResAdj ((1 : S ⧸ (Ideal.span {h ^ 1} : Ideal S)) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)] (1 : S)) = 1 := by
  have := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (φ := s4eResAdj) (m := (1 : S))
  rw [s4eResAdj, Equiv.apply_symm_apply] at this
  exact this.symm.trans (map_one (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)))

private theorem s4e_not_isZero_Q_single {A : Type} [CommRing A]
    (F : ModuleCat.{0} S ⥤ ModuleCat.{0} A) [F.PreservesZeroMorphisms] (X : ModuleCat.{0} S)
    (hX : ¬ Limits.IsZero (F.obj X)) :
    ¬ Limits.IsZero ((F.mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).obj
        ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj X)) := by
  intro hZ
  apply hX
  let K := (F.mapHomologicalComplex (.up ℕ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj X)
  have h1 : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) 0).obj
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) :=
    Functor.map_isZero _ hZ
  have h2 : Limits.IsZero ((K.extend ComplexShape.embeddingUpNat).homology 0) :=
    h1.of_iso (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) 0).app _).symm)
  have h3 : Limits.IsZero (K.homology 0) :=
    h2.of_iso (K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).symm
  have h4 : Limits.IsZero (((HomologicalComplex.single (ModuleCat.{0} A) (.up ℕ) 0).obj
      (F.obj X)).homology 0) :=
    h3.of_iso ((HomologicalComplex.homologyFunctor _ _ 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).app X)).symm
  exact h4.of_iso (HomologicalComplex.singleObjHomologySelfIso _ _ _).symm

end WitnessHelpers

/-! ### Completion into `D(A_p)` -/

section DerivedBase

variable (p : Nat.Primes)

/-- Paper: Complete Lemma A.4.1.10, p. 509. Degreewise `(p, h)`-adic completion, with the canonical action of
`A_p` in its `(p, h)`-adic model `lim S/(p, h)ⁿ`. -/
@[expose] def phCompletion : ModuleCat.{0} S ⥤ ModuleCat.{0} (AdicCompletion (phIdeal p S) S) where
  obj M := ModuleCat.of _ (AdicCompletion (phIdeal p S) M)
  map f := ModuleCat.ofHom (AdicCompletion.map (phIdeal p S) f.hom)
  map_id M := congrArg ModuleCat.ofHom (AdicCompletion.map_id (phIdeal p S) M)
  map_comp f g := congrArg ModuleCat.ofHom (AdicCompletion.map_comp (phIdeal p S) f.hom g.hom).symm

instance instPhCompletionPreservesZeroSec4e : (phCompletion p).PreservesZeroMorphisms where
  map_zero X Y := congrArg ModuleCat.ofHom (map_zero (AdicCompletion.map (phIdeal p S) (M := X) (N := Y)))

/-- Paper: Complete Definition A.4.1.1, p. 506. The `(p, h)`-adic completion of `S`, which carries the action
on `phCompletion`, is `A_p = ℤ_p[[h]]` compatibly with `q ↦ 1 + h`. -/
theorem exists_apEquiv_adic : ∃ e : AdicCompletion (phIdeal p S) S ≃+* PowerSeries (PadicInt p.val),
    ∀ s : S, e (algebraMap S _ s) = toAp p s := by
  obtain ⟨e₀, he₀⟩ := exists_apEquiv p
  let ψ : (diagSystem p S).limit ≃+* AdicCompletion (phIdeal p S) S :=
    RingEquiv.ofBijective (s4eToAdic p)
      ⟨Function.LeftInverse.injective (s4e_ofAdic_toAdic p),
        Function.RightInverse.surjective (s4e_toAdic_ofAdic p)⟩
  refine ⟨ψ.symm.trans e₀, fun s ↦ ?_⟩
  have : ψ.symm (algebraMap S _ s) = (diagSystem p S).of s := by
    rw [RingEquiv.symm_apply_eq]
    exact (s4eToAdic_of p s).symm
  rw [RingEquiv.trans_apply, this, he₀]

/-- Paper: Complete Lemma A.4.1.10, p. 509. Reduction `M ↦ M/hᵐM` of an `S`-module, as an `S`-module. -/
@[expose] def hReduction (m : ℕ) : ModuleCat.{0} S ⥤ ModuleCat.{0} S :=
  ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ m})) ⋙
    ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {h ^ m}))

instance instHReductionPreservesZeroSec4e (m : ℕ) : (hReduction m).PreservesZeroMorphisms :=
  inferInstanceAs ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ m})) ⋙
    ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {h ^ m}))).PreservesZeroMorphisms)

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). `L ↦ L_p`, the `(p, h)`-completion of a complex
of `S`-modules, placed in `D(A_p)`.
Deviation: `R lim_m R lim_a` is computed termwise, as the proof of Lemma 4.1.9 justifies for the
complexes used here; on complexes with `(p, h)`-complete terms this is the identity on terms. -/
@[expose] def overAp :
    CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{0} (AdicCompletion (phIdeal p S) S)) :=
  ((phCompletion p).mapHomologicalComplex (.up ℕ)) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). `L ↦ L_{p,m} = R lim_a (L/hᵐL)/pᵃ` in `D(A_p)`.
Deviation: computed termwise, as for `overAp`. -/
@[expose] def overApMod (m : ℕ) :
    CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{0} (AdicCompletion (phIdeal p S) S)) :=
  ((hReduction m ⋙ phCompletion p).mapHomologicalComplex (.up ℕ)) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma A.4.1.10, p. 509. Non-vacuity: the completed rank-one module is nonzero, also in
`D(A_p)` after reduction modulo `h`. -/
theorem overAp_witness :
    ¬ Limits.IsZero ((phCompletion p).obj (ModuleCat.of S S)) ∧
      ¬ Limits.IsZero ((overAp p).obj ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj (ModuleCat.of S S))) ∧
      ¬ Limits.IsZero ((overApMod p 1).obj ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj (ModuleCat.of S S))) := by
  have h1 : ¬ Limits.IsZero ((phCompletion p).obj (ModuleCat.of S S)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine s4e_adic_nontrivial p (s4eChi p.val).toAddMonoidHom
      (fun r x ↦ map_mul (s4eChi p.val) r x) (1 : S) ?_
    have key : s4eChi p.val 1 ≠ 0 := by
      rw [map_one]
      exact one_ne_zero
    exact key
  have h3 : ¬ Limits.IsZero ((hReduction 1 ⋙ phCompletion p).obj (ModuleCat.of S S)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    let π : ((hReduction 1).obj (ModuleCat.of S S) : Type) →+ ZMod p.val :=
      (s4eChiBar p.val).toAddMonoidHom.comp s4eResAdj.hom.toAddMonoidHom
    refine s4e_adic_nontrivial p π (fun r x ↦ ?_)
      ((1 : S ⧸ (Ideal.span {h ^ 1} : Ideal S)) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)] (1 : S)) ?_
    · have key : ∀ x' : ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S))).obj
          (ModuleCat.of S S) : Type),
          s4eChiBar p.val (s4eResAdj.hom (Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S) r • x')) =
            s4eChi p.val r * s4eChiBar p.val (s4eResAdj.hom x') := fun x' ↦ by
        rw [map_smul, smul_eq_mul, map_mul, s4eChiBar, Ideal.Quotient.lift_mk]
      exact key x
    · have key : s4eChiBar p.val (s4eResAdj
          ((1 : S ⧸ (Ideal.span {h ^ 1} : Ideal S)) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {h ^ 1} : Ideal S)] (1 : S))) ≠ 0 := by
        rw [s4eResAdj_one_tmul, map_one]
        exact one_ne_zero
      exact key
  exact ⟨h1, s4e_not_isZero_Q_single (phCompletion p) (ModuleCat.of S S) h1,
    s4e_not_isZero_Q_single (hReduction 1 ⋙ phCompletion p) (ModuleCat.of S S) h3⟩

end DerivedBase

/-! ### Private helpers: relabelling maps of Jackson complexes -/

section RelabelHelpers

variable {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
  {e e' : ℕ} (ι : Fin e ↪o Fin e')

private theorem s4e_exists_of_range {r : ℕ} (K : Fin r ↪o Fin e')
    (hK : ∀ k, K k ∈ Set.range ι) : ∃ J : Fin r ↪o Fin e, K = J.trans ι := by
  choose g hg using hK
  refine ⟨OrderEmbedding.ofStrictMono g fun ⦃a b⦄ hab ↦ ?_, ?_⟩
  · have : ι (g a) < ι (g b) := by rw [hg, hg]; exact K.lt_iff_lt.mpr hab
    exact ι.lt_iff_lt.mp this
  · ext k
    exact congrArg Fin.val (hg k).symm

private theorem s4e_trans_injective {r : ℕ} :
    Function.Injective fun J : Fin r ↪o Fin e ↦ J.trans ι := by
  intro J J' hJ
  ext k
  have := congrArg (fun K : Fin r ↪o Fin e' ↦ K k) hJ
  simp only [RelEmbedding.trans_apply] at this
  exact congrArg Fin.val (ι.injective this)

/-- Relabel the wedges along `ι`, applying `φ` to the coefficients, and kill off-range wedges. -/
private noncomputable def s4eRelabel (φ : A →ₗ[S] B) (r : ℕ) :
    ((Fin r ↪o Fin e) → A) →ₗ[S] ((Fin r ↪o Fin e') → B) := by
  classical
  exact LinearMap.pi fun K ↦
    if hK : ∃ J : Fin r ↪o Fin e, K = J.trans ι then φ ∘ₗ LinearMap.proj hK.choose else 0

private theorem s4eRelabel_trans (φ : A →ₗ[S] B) (r : ℕ) (x : (Fin r ↪o Fin e) → A)
    (J : Fin r ↪o Fin e) : s4eRelabel ι φ r x (J.trans ι) = φ (x J) := by
  have hK : ∃ J' : Fin r ↪o Fin e, J.trans ι = J'.trans ι := ⟨J, rfl⟩
  simp only [s4eRelabel, LinearMap.pi_apply, dite_eq_left hK, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [← s4e_trans_injective ι hK.choose_spec]

private theorem s4eRelabel_off (φ : A →ₗ[S] B) (r : ℕ) (x : (Fin r ↪o Fin e) → A)
    (K : Fin r ↪o Fin e') (hK : ∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) :
    s4eRelabel ι φ r x K = 0 := by
  have hK' : ¬ ∃ J : Fin r ↪o Fin e, K = J.trans ι := fun ⟨J, hJ⟩ ↦ hK J hJ
  simp only [s4eRelabel, LinearMap.pi_apply, dite_eq_right hK', LinearMap.zero_apply]

private theorem s4eRelabel_comm (D : Fin e → A →ₗ[S] A) (D' : Fin e' → B →ₗ[S] B)
    (φ : A →ₗ[S] B) (hφ : ∀ i a, φ (D i a) = D' (ι i) (φ a))
    (hnew : ∀ j, j ∉ Set.range ι → ∀ a, D' j (φ a) = 0) (r : ℕ) (x : (Fin r ↪o Fin e) → A) :
    ADII.jacksonDifferential D' r (s4eRelabel ι φ r x) =
      s4eRelabel ι φ (r + 1) (ADII.jacksonDifferential D r x) := by
  funext K
  by_cases hK : ∃ J : Fin (r + 1) ↪o Fin e, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [s4eRelabel_trans]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : j.succAboveOrderEmb.trans (J.trans ι) = (j.succAboveOrderEmb.trans J).trans ι := rfl
    rw [this, s4eRelabel_trans, RelEmbedding.trans_apply, hφ]
  · rw [s4eRelabel_off ι φ _ _ K fun J hJ ↦ hK ⟨J, hJ⟩]
    simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hJ : ∃ J : Fin r ↪o Fin e, j.succAboveOrderEmb.trans K = J.trans ι
    · obtain ⟨J, hJ⟩ := hJ
      have hj : K j ∉ Set.range ι := by
        rintro hKj
        refine hK (s4e_exists_of_range ι K fun k ↦ ?_)
        rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k', rfl⟩
        · exact hKj
        · refine ⟨J k', ?_⟩
          have := congrArg (fun L : Fin r ↪o Fin e' ↦ L k') hJ
          simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply] at this
          exact this.symm
      rw [hJ, s4eRelabel_trans, hnew _ hj, smul_zero]
    · rw [s4eRelabel_off ι φ _ _ _ fun J' hJ' ↦ hJ ⟨J', hJ'⟩, map_zero, smul_zero]

private theorem s4e_jacksonComplex_d (D : Fin e → A →ₗ[S] A)
    (comm : ∀ i j, Function.Commute (D i) (D j)) (r : ℕ) :
    (ADII.jacksonComplex D comm).d r (r + 1) = ModuleCat.ofHom (ADII.jacksonDifferential D r) :=
  CochainComplex.of_d (V := ModuleCat S) (α := ℕ)
    (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin e) → A))
    (fun b ↦ ModuleCat.ofHom (ADII.jacksonDifferential D b)) r

private theorem s4e_exists_relabelHom (D : Fin e → A →ₗ[S] A)
    (comm : ∀ i j, Function.Commute (D i) (D j)) (D' : Fin e' → B →ₗ[S] B)
    (comm' : ∀ i j, Function.Commute (D' i) (D' j))
    (φ : A →ₗ[S] B) (hφ : ∀ i a, φ (D i a) = D' (ι i) (φ a))
    (hnew : ∀ j, j ∉ Set.range ι → ∀ a, D' j (φ a) = 0) :
    ∃ F : ADII.jacksonComplex D comm ⟶ ADII.jacksonComplex D' comm',
      (∀ r x (J : Fin r ↪o Fin e), F.f r x (J.trans ι) = φ (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) → F.f r x K = 0 := by
  refine ⟨CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (s4eRelabel ι φ r)) fun r ↦ ?_,
    fun r x J ↦ s4eRelabel_trans ι φ r x J, fun r x K hK ↦ s4eRelabel_off ι φ r x K hK⟩
  rw [s4e_jacksonComplex_d, s4e_jacksonComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (s4eRelabel_comm ι D D' φ hφ hnew r y).symm)

end RelabelHelpers

section LinearHelpers

private theorem s4e_algebraMap_of_h {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) (s : S) :
    f (algebraMap S A s) = algebraMap S B s := by
  have key : f.comp (algebraMap S A) = algebraMap S B := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((f.comp (algebraMap S A)).comp Polynomial.C)
        ((algebraMap S B).comp Polynomial.C)) a
    · have hX : (Polynomial.X : S) = h + 1 := by rw [h, sub_add_cancel]
      rw [RingHom.comp_apply, hX, map_add, map_one, map_add, map_one, hf, map_add, map_one]
  exact RingHom.congr_fun key s

/-- A ring map of `S`-algebras preserving `h` as an `S`-linear map. -/
private noncomputable def s4eLin {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) : A →ₗ[S] B where
  toFun := f
  map_add' := map_add f
  map_smul' s x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, s4e_algebraMap_of_h f hf, RingHom.id_apply]

private theorem s4eLin_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra S A]
    [Algebra S B] (f : A →+* B) (hf : f (algebraMap S A h) = algebraMap S B h) (x : A) :
    s4eLin f hf x = f x := rfl

end LinearHelpers

section EnvelopeHelpers

variable (p : Nat.Primes)
variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))
  {e' : ℕ} (ι : Fin e ↪ Fin e') (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
  (hI : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))

private theorem s4e_completeToHPrec_h (m : ℕ) :
    completeToHPrec p I m (algebraMap S (envelopeComplete p I) h) =
      algebraMap S (envelopeHPrec p I m) h := rfl

private theorem s4e_envelopeCompleteMap_val (x : envelopeComplete p I) (n : ℕ) (y : envelopeAlg p I)
    (hy : x.val n = Ideal.Quotient.mk _ y) :
    (envelopeCompleteMap p I ι I' hI x).val n = Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val n) = _
  rw [hy]
  rfl

private theorem s4e_envelopeHPrecMap_val (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a = Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

private theorem s4e_envelopeCompleteMap_h :
    envelopeCompleteMap p I ι I' hI (algebraMap S (envelopeComplete p I) h) =
      algebraMap S (envelopeComplete p I') h := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [s4e_envelopeCompleteMap_val p I ι I' hI _ n (algebraMap S _ h) rfl, envelopeAlgMap_h]
  rfl

private theorem s4e_envelopeHPrecMap_h (m : ℕ) :
    envelopeHPrecMap p I ι I' hI m (algebraMap S (envelopeHPrec p I m) h) =
      algebraMap S (envelopeHPrec p I' m) h := by
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [s4e_envelopeHPrecMap_val p I ι I' hI m _ a (algebraMap S _ h) rfl, envelopeAlgMap_h]
  rfl

private theorem s4e_envelopeCompleteMap_jackson (i : Fin e) (x : envelopeComplete p I) :
    envelopeCompleteMap p I ι I' hI (jacksonComplete p I i x) =
      jacksonComplete p I' (ι i) (envelopeCompleteMap p I ι I' hI x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [s4e_envelopeCompleteMap_val p I ι I' hI _ n _ (jacksonComplete_spec p I i x n y hy.symm),
    jacksonComplete_spec p I' (ι i) _ n _ (s4e_envelopeCompleteMap_val p I ι I' hI x n y hy.symm),
    envelopeAlgMap_jackson]

private theorem s4e_envelopeCompleteMap_jackson_new (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeComplete p I) :
    jacksonComplete p I' j (envelopeCompleteMap p I ι I' hI x) = 0 := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [jacksonComplete_spec p I' j _ n _ (s4e_envelopeCompleteMap_val p I ι I' hI x n y hy.symm),
    envelopeAlgMap_jackson_new p I ι I' hI j hj, map_zero]
  rfl

private theorem s4e_envelopeHPrecMap_jackson (m : ℕ) (i : Fin e) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι I' hI m (jacksonHPrec p I m i x) =
      jacksonHPrec p I' m (ι i) (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [s4e_envelopeHPrecMap_val p I ι I' hI m _ a _ (jacksonHPrec_spec p I m i x a y hy.symm),
    jacksonHPrec_spec p I' m (ι i) _ a _ (s4e_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson]

private theorem s4e_envelopeHPrecMap_jackson_new (m : ℕ) (j : Fin e') (hj : j ∉ Set.range ι)
    (x : envelopeHPrec p I m) :
    jacksonHPrec p I' m j (envelopeHPrecMap p I ι I' hI m x) = 0 := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [jacksonHPrec_spec p I' m j _ a _ (s4e_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_jackson_new p I ι I' hI j hj, map_zero]
  rfl

end EnvelopeHelpers

/-! ### Maps of complexes from Lemma 4.1.8 -/

section ComplexMaps

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Lemma A.4.1.9, p. 509. The projection `E_p → E_{p,m}` is `S`-linear. -/
theorem completeToHPrec_algebraMap (m : ℕ) (s : S) :
    completeToHPrec p I m (algebraMap S (envelopeComplete p I) s) =
      algebraMap S (envelopeHPrec p I m) s := rfl

/-- Paper: Complete Definition A.4.1.7, p. 508. The projection `J_p(P, I) → J_{p,m}(P, I)` acts on the
coefficient of every wedge. -/
theorem exists_toHPrecComplex (m : ℕ) : ∃ F : completeComplex p I ⟶ hPrecComplex p I m,
    ∀ r x J, F.f r x J = completeToHPrec p I m (x J) := by
  obtain ⟨F, hF, -⟩ := s4e_exists_relabelHom (RelEmbedding.refl (α := Fin e) (· ≤ ·))
    (jacksonComplete p I) (jacksonComplete_commute p I) (jacksonHPrec p I m)
    (jacksonHPrec_commute p I m)
    (s4eLin (completeToHPrec p I m) (s4e_completeToHPrec_h p I m))
    (fun i a ↦ completeToHPrec_jackson p I m i a) (fun j hj ↦ (hj ⟨j, rfl⟩).elim)
  exact ⟨F, fun r x J ↦ hF r x J⟩

/-- Paper: Complete Definition A.4.1.7, p. 508. The projection `J_p(P, I) → J_{p,m}(P, I)`. -/
def toHPrecComplex (m : ℕ) : completeComplex p I ⟶ hPrecComplex p I m :=
  (exists_toHPrecComplex p I m).choose

/-- Paper: Complete Definition A.4.1.7, p. 508. `toHPrecComplex` acts coefficientwise by `completeToHPrec`. -/
theorem toHPrecComplex_apply (m : ℕ) (r : ℕ) (x : (completeComplex p I).X r) (J : Fin r ↪o Fin e) :
    (toHPrecComplex p I m).f r x J = completeToHPrec p I m (x J) :=
  (exists_toHPrecComplex p I m).choose_spec r x J

variable {e' : ℕ} (ι : Fin e ↪o Fin e') (I' : Ideal (MvPolynomial (Fin e') (Sp p)))

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion is a strict map
`J_p(P, I) → J_p(P', I')`: it keeps each wedge, relabelled along the order-preserving inclusion
of variables, and applies the induced map of Lemma 4.1.5 to its coefficient. -/
theorem exists_faceComplete
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    ∃ F : completeComplex p I ⟶ completeComplex p I',
      (∀ r x (J : Fin r ↪o Fin e),
        F.f r x (J.trans ι) = envelopeCompleteMap p I ι.toEmbedding I' hI (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) → F.f r x K = 0 :=
  s4e_exists_relabelHom ι (jacksonComplete p I) (jacksonComplete_commute p I)
    (jacksonComplete p I') (jacksonComplete_commute p I')
    (s4eLin (envelopeCompleteMap p I ι.toEmbedding I' hI)
      (s4e_envelopeCompleteMap_h p I ι.toEmbedding I' hI))
    (fun i a ↦ s4e_envelopeCompleteMap_jackson p I ι.toEmbedding I' hI i a)
    (fun j hj a ↦ s4e_envelopeCompleteMap_jackson_new p I ι.toEmbedding I' hI j hj a)

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion on `J_p`. -/
def faceComplete (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    completeComplex p I ⟶ completeComplex p I' :=
  (exists_faceComplete p I ι I' hI).choose

/-- Paper: Complete Lemma A.4.1.9, p. 509. `faceComplete` relabels wedges along `ι` and kills off-range
wedges. -/
theorem faceComplete_spec (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    (∀ r x (J : Fin r ↪o Fin e),
      (faceComplete p I ι I' hI).f r x (J.trans ι) =
        envelopeCompleteMap p I ι.toEmbedding I' hI (x J)) ∧
    ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) →
      (faceComplete p I ι I' hI).f r x K = 0 :=
  (exists_faceComplete p I ι I' hI).choose_spec

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion is a strict map
`J_{p,m}(P, I) → J_{p,m}(P', I')`. -/
theorem exists_faceHPrec (m : ℕ)
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    ∃ F : hPrecComplex p I m ⟶ hPrecComplex p I' m,
      (∀ r x (J : Fin r ↪o Fin e),
        F.f r x (J.trans ι) = envelopeHPrecMap p I ι.toEmbedding I' hI m (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) → F.f r x K = 0 :=
  s4e_exists_relabelHom ι (jacksonHPrec p I m) (jacksonHPrec_commute p I m)
    (jacksonHPrec p I' m) (jacksonHPrec_commute p I' m)
    (s4eLin (envelopeHPrecMap p I ι.toEmbedding I' hI m)
      (s4e_envelopeHPrecMap_h p I ι.toEmbedding I' hI m))
    (fun i a ↦ s4e_envelopeHPrecMap_jackson p I ι.toEmbedding I' hI m i a)
    (fun j hj a ↦ s4e_envelopeHPrecMap_jackson_new p I ι.toEmbedding I' hI m j hj a)

/-- Paper: Complete Lemma A.4.1.9, p. 509. The exterior map of a polynomial factor inclusion on `J_{p,m}`. -/
def faceHPrec (m : ℕ) (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    hPrecComplex p I m ⟶ hPrecComplex p I' m :=
  (exists_faceHPrec p I ι I' m hI).choose

/-- Paper: Complete Lemma A.4.1.9, p. 509. `faceHPrec` relabels wedges along `ι` and kills off-range
wedges. -/
theorem faceHPrec_spec (m : ℕ)
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    (∀ r x (J : Fin r ↪o Fin e),
      (faceHPrec p I ι I' m hI).f r x (J.trans ι) =
        envelopeHPrecMap p I ι.toEmbedding I' hI m (x J)) ∧
    ∀ r x (K : Fin r ↪o Fin e'), (∀ J : Fin r ↪o Fin e, K ≠ J.trans ι) →
      (faceHPrec p I ι I' m hI).f r x K = 0 :=
  (exists_faceHPrec p I ι I' m hI).choose_spec

end ComplexMaps

section EpsAtHelper

variable (p : Nat.Primes)

private theorem s4e_epsAt_toSp {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
    (b : P[T.vars]) : epsAt p T (toSp p _ b) = (1 : Sp p) ⊗ₜ[S] T.data.ε b := by
  have key : ((epsAt p T).restrictScalars S).comp (toSp p T.vars) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R)).comp T.data.ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, AlgHom.restrictScalars_apply, epsAt, MvPolynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply]
  exact congrArg (fun F ↦ F b) key

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂}
  (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂) (f : R₁ →ₐ[S] R₂)

private theorem s4e_graphAug_target (b : MvPolynomial (Fin T₂.vars) (Sp p)) :
    graphAug p T₁ T₂ f (MvPolynomial.rename (Fin.natAdd T₁.vars) b) =
      epsAt p T₂.toPolynomialPresentation b := by
  rw [graphAug, MvPolynomial.aeval_rename, epsAt]
  refine congrArg (fun g ↦ MvPolynomial.aeval g b) (funext fun j ↦ ?_)
  rw [Function.comp_apply, Fin.append_right]

private theorem s4e_graphAug_source (a : MvPolynomial (Fin T₁.vars) (Sp p)) :
    graphAug p T₁ T₂ f (MvPolynomial.rename (Fin.castAdd T₂.vars) a) =
      MvPolynomial.aeval (fun i ↦ (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) a := by
  rw [graphAug, MvPolynomial.aeval_rename]
  refine congrArg (fun g ↦ MvPolynomial.aeval g a) (funext fun i ↦ ?_)
  rw [Function.comp_apply, Fin.append_left]

private theorem s4e_graphAug_source_toSp (b : P[T₁.vars]) :
    graphAug p T₁ T₂ f (MvPolynomial.rename (Fin.castAdd T₂.vars) (toSp p _ b)) =
      (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε b) := by
  rw [s4e_graphAug_source]
  have key : ((MvPolynomial.aeval (fun i ↦ (1 : Sp p) ⊗ₜ[S] f (T₁.data.ε (MvPolynomial.X i))) :
      MvPolynomial (Fin T₁.vars) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R₂).restrictScalars S).comp (toSp p T₁.vars) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R₂)).comp
        (f.comp T₁.data.ε) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply, AlgHom.comp_apply]
  exact congrArg (fun F ↦ F b) key

end EpsAtHelper

/-! ### Private helpers: the coefficient map from the ordinary completion -/

section CoeffHelpers
variable (p : Nat.Primes)

private theorem s4e_h_dvd_qInt_sub : h ∣ qInt p.val - (p.val : S) := by
  rw [ADII.qInt_eq_sum]
  have : (p.val : S) = ∑ _i ∈ Finset.range p.val, (1 : S) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem s4e_fraction_mem (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    (toricAmbient p e).fraction p x ∈ envelopeAlg p I :=
  Algebra.subset_adjoin ⟨x, hx, 0, rfl⟩

private theorem s4e_mul_fraction (x : MvPolynomial (Fin e) (Sp p)) :
    algebraMap _ (Localization ((toricAmbient p e).denoms p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val)) *
        (toricAmbient p e).fraction p x =
      algebraMap _ (Localization ((toricAmbient p e).denoms p))
        ((toricAmbient p e).lambda.adams p.val x) := by
  let d : (toricAmbient p e).denoms p := ⟨algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap _ (Localization ((toricAmbient p e).denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply _ d)).trans (IsLocalization.mk'_spec' _ _ d)

private theorem s4e_pow_mem_ph (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    algebraMap _ (envelopeAlg p I) x ^ p.val ∈ phIdeal p (envelopeAlg p I) := by
  let := (toricAmbient p e).deltaRing p
  obtain ⟨c, hc⟩ := s4e_h_dvd_qInt_sub p
  let fr : envelopeAlg p I := ⟨_, s4e_fraction_mem p I x hx⟩
  let δx : envelopeAlg p I := algebraMap _ _ (DeltaRing.delta p.val x)
  have key : algebraMap _ (envelopeAlg p I) x ^ p.val =
      algebraMap S (envelopeAlg p I) h * (algebraMap S (envelopeAlg p I) c * fr) +
        (p.val : envelopeAlg p I) * (fr - δx) := by
    apply Subtype.ext
    have hfr := s4e_mul_fraction p x
    rw [← ADII.Ambient.frobenius_deltaRing, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast] at hfr
    have hd := congrArg (fun s : S ↦ algebraMap _ (Localization ((toricAmbient p e).denoms p))
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) s)) hc
    simp only [map_sub, map_natCast, map_mul] at hd
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub,
      SubringClass.coe_natCast, Subalgebra.coe_algebraMap, δx, fr,
      IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p))]
    linear_combination (-1 : Localization ((toricAmbient p e).denoms p)) * hfr +
      (toricAmbient p e).fraction p x * hd
  rw [key, phIdeal]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private theorem s4e_pow_le_rectA (A : Type*) [CommRing A] [Algebra S A] (n : ℕ) :
    phIdeal p A ^ (2 * n) ≤ rectIdeal p A n n := by
  have hJ : phIdeal p A = Ideal.span {(p.val : A)} ⊔ Ideal.span {algebraMap S A h} := by
    rw [phIdeal, Ideal.span_insert]
  have hR : rectIdeal p A n n =
      Ideal.span {(p.val : A)} ^ n ⊔ Ideal.span {algebraMap S A h} ^ n := by
    rw [rectIdeal, Ideal.span_insert, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  rw [hJ, hR, two_mul]
  exact Ideal.sup_pow_add_le_pow_sup_pow

end CoeffHelpers

section AbstractLevel

private theorem s4e_abstract_level_le {A B : Type*} [CommRing A] [CommRing B] (ψ : B →+* A)
    {O : Ideal B} {J K : Ideal A} {k m : ℕ} (hk : Ideal.map ψ O ^ k ≤ J) (hJ : J ^ m ≤ K) :
    O ^ (k * m) ≤ K.comap ψ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, pow_mul]
  exact (Ideal.pow_right_mono hk m).trans hJ

/-- Precision-`m` residue of an adic completion followed by a ring map. -/
private noncomputable def s4eAbsLevel {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ) : AdicCompletion O B →+* A ⧸ K :=
  (Ideal.quotientMap K ψ hm).comp (AdicCompletion.evalₐ O m).toRingHom

private theorem s4eAbsLevel_mk {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ)
    (c : AdicCompletion.AdicCauchySequence O B) :
    s4eAbsLevel O K ψ m hm (AdicCompletion.mk _ _ c) = Ideal.Quotient.mk K (ψ (c.val m)) := by
  rw [s4eAbsLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]

private theorem s4eAbsLevel_of {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ) (b : B) :
    s4eAbsLevel O K ψ m hm (algebraMap B (AdicCompletion O B) b) = Ideal.Quotient.mk K (ψ b) := by
  rw [s4eAbsLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of,
    Ideal.quotientMap_mk]

private theorem s4eAbsLevel_zero {A B : Type} [CommRing A] [CommRing B] (O : Ideal B)
    (K : Ideal A) (ψ : B →+* A) (m : ℕ) (hm : O ^ m ≤ K.comap ψ) (x : AdicCompletion O B)
    (hx : x.val m = 0) : s4eAbsLevel O K ψ m hm x = 0 := by
  rw [s4eAbsLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _)),
    AdicCompletion.eval_apply, hx, map_zero, map_zero]

end AbstractLevel

section CoeffMap

variable (p : Nat.Primes)
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
  (T : FramedPresentation g) {e : ℕ} (ι : Fin T.vars ↪o Fin e)
  (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- The polynomial coefficient map `P → E^alg(P', I)`. -/
private noncomputable def s4ePsi : P[T.vars] →+* envelopeAlg p I :=
  (algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)).comp
    ((MvPolynomial.rename ι : MvPolynomial (Fin T.vars) (Sp p) →ₐ[Sp p] _).toRingHom.comp
      (toSp p T.vars).toRingHom)

private theorem s4ePsi_apply (b : P[T.vars]) : s4ePsi p T ι I b =
    algebraMap (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I) (MvPolynomial.rename ι (toSp p _ b)) :=
  rfl

private theorem s4ePsi_h : s4ePsi p T ι I (algebraMap S _ h) = algebraMap S (envelopeAlg p I) h := by
  rw [s4ePsi_apply, AlgHom.commutes,
    IsScalarTower.algebraMap_apply S (Sp p) (MvPolynomial (Fin T.vars) (Sp p)), AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply S (Sp p) (MvPolynomial (Fin e) (Sp p)),
    ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p)) (envelopeAlg p I)]

private theorem s4e_exists_pow_le
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    ∃ k, Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (Ideal.FG.map (IsNoetherian.noetherian _) _)
  rw [Ideal.map_le_iff_le_comap, PolynomialPresentation.ordinaryIdeal, sup_le_iff]
  constructor
  · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      s4ePsi_h]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · intro b hb
    exact ⟨p.val, s4e_pow_mem_ph p I _ (hI b hb)⟩

private theorem s4e_level_le {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I)) (n : ℕ) :
    T.ordinaryIdeal ^ (k * (2 * n)) ≤
      (rectIdeal p (envelopeAlg p I) n n).comap (s4ePsi p T ι I) :=
  s4e_abstract_level_le (s4ePsi p T ι I) (K := rectIdeal p (envelopeAlg p I) n n) hk
    (s4e_pow_le_rectA p (envelopeAlg p I) n)



/-- The coefficient map from the ordinary completion to `E_p`. -/
private noncomputable def s4eKappa {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I)) :
    AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I where
  toFun x := ⟨fun n ↦ s4eAbsLevel T.ordinaryIdeal (rectIdeal p (envelopeAlg p I) n n)
      (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n) x, by
    refine TauCeti.mem_ringTowerLimit.mpr fun n ↦ ?_
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    have hc := AdicCompletion.Ideal.mk_eq_mk T.ordinaryIdeal
      (show k * (2 * n) ≤ k * (2 * (n + 1)) from Nat.mul_le_mul_left k (by omega)) c
    rw [Ideal.Quotient.eq] at hc
    rw [s4eAbsLevel_mk, s4eAbsLevel_mk]
    have hl := s4e_level_le p T ι I hk n hc
    simp only [Ideal.mem_comap, map_sub] at hl
    exact Ideal.Quotient.eq.mpr hl⟩
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)))
  map_one' := Subtype.ext (funext fun n ↦ map_one (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)))
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)) x y)
  map_mul' x y := Subtype.ext (funext fun n ↦ map_mul (s4eAbsLevel T.ordinaryIdeal
    (rectIdeal p (envelopeAlg p I) n n) (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n)) x y)

private theorem s4eKappa_val {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I))
    (x : AdicCompletion T.ordinaryIdeal P[T.vars]) (n : ℕ) :
    (s4eKappa p T ι I hk x).val n = s4eAbsLevel T.ordinaryIdeal (rectIdeal p (envelopeAlg p I) n n)
      (s4ePsi p T ι I) (k * (2 * n)) (s4e_level_le p T ι I hk n) x := rfl

private theorem s4eKappa_algebraMap {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I))
    (b : P[T.vars]) :
    s4eKappa p T ι I hk (algebraMap _ _ b) =
      (diagSystem p (envelopeAlg p I)).of (s4ePsi p T ι I b) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [s4eKappa_val, s4eAbsLevel_of]
  rfl

private theorem s4eKappa_cont {k : ℕ}
    (hk : Ideal.map (s4ePsi p T ι I) T.ordinaryIdeal ^ k ≤ phIdeal p (envelopeAlg p I))
    (n : ℕ) (x : AdicCompletion T.ordinaryIdeal P[T.vars])
    (hx : x.val (k * (2 * n)) = 0) : (s4eKappa p T ι I hk x).val n = 0 := by
  rw [s4eKappa_val, s4eAbsLevel_zero _ _ _ _ _ x hx]

end CoeffMap

section CoeffUnique

variable (p : Nat.Primes)
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
  (T : FramedPresentation g) {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem s4e_val_eq_zero_of_le {x : AdicCompletion T.ordinaryIdeal P[T.vars]} {m n : ℕ}
    (hmn : m ≤ n) (hx : x.val n = 0) : x.val m = 0 := by
  rw [← x.prop hmn, hx, map_zero]

/-- Two maps continuous for the two systems of precisions agreeing on polynomials agree. -/
private theorem s4e_kappa_unique (κ κ' : AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I)
    (hκ : ∀ b : P[T.vars], κ (algebraMap _ _ b) = κ' (algebraMap _ _ b))
    (cκ : ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (κ x).val n = 0)
    (cκ' : ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (κ' x).val n = 0) :
    κ = κ' := by
  refine RingHom.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨r, hr⟩ := cκ n
  obtain ⟨r', hr'⟩ := cκ' n
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  set b := c.val (max r r')
  have hd : (AdicCompletion.mk _ _ c - algebraMap _ (AdicCompletion T.ordinaryIdeal P[T.vars]) b).val
      (max r r') = 0 := by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    change (AdicCompletion.mk _ _ c).val (max r r') - (AdicCompletion.of _ _ b).val (max r r') = 0
    rw [AdicCompletion.of_apply, sub_eq_zero]
    rfl
  have e1 := hr _ (s4e_val_eq_zero_of_le T (le_max_left r r') hd)
  have e2 := hr' _ (s4e_val_eq_zero_of_le T (le_max_right r r') hd)
  rw [RingHom.map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero] at e1 e2
  rw [e1, e2, hκ]

end CoeffUnique

/-! ### Lemma 4.1.9: the section at the last algebra -/

section LastVertex

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
  (T : FramedPresentation g) {e : ℕ} (ι : Fin T.vars ↪o Fin e)
  (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Lemma A.4.1.10, p. 509. The ordinary `(h, I)`-adic completion of the presentation at `R`
maps to `E_p(P, I)` once its block of variables is included in `P` with the kernel landing in
`I`: modulo `(p, h)` each ordinary generator has `p`th power zero, and there are finitely many.
The map is the unique one extending the polynomial coefficients and continuous for the two
systems of precisions. -/
theorem exists_coeffComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    ∃! κ : AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I,
      (∀ b : P[T.vars], κ (algebraMap _ _ b) = (diagSystem p (envelopeAlg p I)).of
        (algebraMap Pₚ[e] (envelopeAlg p I) (MvPolynomial.rename ι (toSp p _ b)))) ∧
      ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars], x.val r = 0 → (κ x).val n = 0 := by
  obtain ⟨k, hk⟩ := s4e_exists_pow_le p T ι I hI
  refine ⟨s4eKappa p T ι I hk, ⟨fun b ↦ s4eKappa_algebraMap p T ι I hk b,
    fun n ↦ ⟨k * (2 * n), s4eKappa_cont p T ι I hk n⟩⟩, ?_⟩
  rintro κ' ⟨h1, h2⟩
  exact s4e_kappa_unique p T I _ _
    (fun b ↦ (h1 b).trans (s4eKappa_algebraMap p T ι I hk b).symm) h2
    (fun n ↦ ⟨_, s4eKappa_cont p T ι I hk n⟩)

/-- Paper: Complete Lemma A.4.1.10, p. 509. The coefficient map from the ordinary completion to `E_p(P, I)`. -/
def coeffComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    AdicCompletion T.ordinaryIdeal P[T.vars] →+* envelopeComplete p I :=
  (exists_coeffComplete p T ι I hI).exists.choose

/-- Paper: Complete Lemma A.4.1.10, p. 509. `coeffComplete` extends the polynomial inclusion continuously. -/
theorem coeffComplete_spec
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    (∀ b : P[T.vars], coeffComplete p T ι I hI (algebraMap _ _ b) =
      (diagSystem p (envelopeAlg p I)).of
        (algebraMap Pₚ[e] (envelopeAlg p I) (MvPolynomial.rename ι (toSp p _ b)))) ∧
    ∀ n, ∃ r, ∀ x : AdicCompletion T.ordinaryIdeal P[T.vars],
      x.val r = 0 → (coeffComplete p T ι I hI x).val n = 0 :=
  (exists_coeffComplete p T ι I hI).exists.choose_spec

section CoeffJackson

private theorem s4e_polyJackson_toSp (i : Fin e) (b : P[e]) :
    polyJackson p i (toSp p e b) = toSp p e (ADII.jacksonPolynomial i b) := by
  have hden : primeToDenoms p ≤ nonZeroDivisors S := by
    rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
    intro n hn
    refine mem_nonZeroDivisors_of_ne_zero ?_
    simp only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
    rintro rfl
    exact hn (dvd_zero _)
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors (Sp p) hden
  have hne : algebraMap S Pₚ[e] h * MvPolynomial.X i ≠ 0 := by
    refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
    rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
      map_eq_zero_iff _ (IsLocalization.injective (Sp p) hden)]
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hX (j : Fin e) : toSp p e (MvPolynomial.X j) = MvPolynomial.X j := by
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
  have hC (s : S) : toSp p e (MvPolynomial.C s) = algebraMap S Pₚ[e] s :=
    (toSp p e).commutes s
  have hs : ((scaling p i).restrictScalars S).comp (toSp p e) =
      (toSp p e).comp (ADII.jacksonShift i) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hX,
      scaling, ADII.jacksonShift, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs
    · rw [map_mul, hC, hX]
    · rw [hX]
  have hb := AlgHom.congr_fun hs b
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.comp_apply] at hb
  apply mul_left_cancel₀ hne
  rw [polyJackson_spec, hb, ← map_sub, ← ADII.jacksonPolynomial_difference, map_mul, map_mul, hC, hX]

private theorem s4ePsi_factor (b : P[T.vars]) :
    s4ePsi p T ι I b = envelopeAlgMap p ⊥ ι.toEmbedding I bot_le
      (algebraMap Pₚ[T.vars] (envelopeAlg p (⊥ : Ideal Pₚ[T.vars])) (toSp p _ b)) := by
  exact (envelopeAlgMap_algebraMap p ⊥ ι.toEmbedding I bot_le (toSp p T.vars b)).symm

local notation "H" => AdicCompletion T.ordinaryIdeal P[T.vars]

/-- Pass a polynomial Jackson identity to the two completions. A polynomial approximant
must work both before and after the ordinary derivative, which can lose precision. -/
private theorem s4e_coeff_jackson
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I)
    (j : Fin e) (D : H →ₗ[S] H)
    (hD : ∀ r, ∃ s, ∀ x : H, x.val s = 0 → (D x).val r = 0)
    (hpoly : ∀ b : P[T.vars], coeffComplete p T ι I hI (D (algebraMap _ H b)) =
      (diagSystem p (envelopeAlg p I)).of (jackson p I j (s4ePsi p T ι I b))) (x : H) :
    coeffComplete p T ι I hI (D x) = jacksonComplete p I j (coeffComplete p T ι I hI x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨r, hr⟩ := (coeffComplete_spec p T ι I hI).2 n
  obtain ⟨s, hs⟩ := hD r
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  let b := c.val (max r s)
  have hd : (AdicCompletion.mk _ _ c - algebraMap _ H b).val (max r s) = 0 := by
    rw [AdicCompletion.val_sub_apply, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self_apply, AdicCompletion.of_apply, sub_eq_zero]
    rfl
  have hx := hr _ (s4e_val_eq_zero_of_le T (le_max_left r s) hd)
  have hy := hr _ (hs _ (s4e_val_eq_zero_of_le T (le_max_right r s) hd))
  rw [RingHom.map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero,
    (coeffComplete_spec p T ι I hI).1] at hx
  rw [map_sub, RingHom.map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero, hpoly] at hy
  rw [hy, jacksonComplete_spec p I j _ n (s4ePsi p T ι I b) hx]
  rfl

end CoeffJackson

/-- Paper: Complete Lemma A.4.1.10, p. 509. The coefficient map gives a strict map from the ordinary Jackson
complex of the presentation to `J_p(P, I)`, keeping each wedge along the inclusion of variables.
It commutes with the Jackson operators by formal étaleness as in Proposition 3.4.6. -/
theorem exists_kComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    ∃ k : T.ordinaryComplex ⟶ completeComplex p I,
      (∀ r x (J : Fin r ↪o Fin T.vars), k.f r x (J.trans ι) = coeffComplete p T ι I hI (x J)) ∧
      ∀ r x (K : Fin r ↪o Fin e), (∀ J : Fin r ↪o Fin T.vars, K ≠ J.trans ι) → k.f r x K = 0 := by
  have hh : coeffComplete p T ι I hI (algebraMap S (AdicCompletion T.ordinaryIdeal P[T.vars]) h) =
      algebraMap S (envelopeComplete p I) h := by
    rw [IsScalarTower.algebraMap_apply S P[T.vars] (AdicCompletion T.ordinaryIdeal P[T.vars]),
      (coeffComplete_spec p T ι I hI).1, ← s4ePsi_apply, s4ePsi_h]
    rfl
  refine s4e_exists_relabelHom ι T.ordinaryPartial T.ordinaryPartial_commute
    (jacksonComplete p I) (jacksonComplete_commute p I)
    (s4eLin (coeffComplete p T ι I hI) hh) ?_ ?_
  · intro i x
    refine s4e_coeff_jackson p T ι I hI (ι.toEmbedding i) (T.ordinaryPartial i)
      (T.ordinaryPartial_cont i) (fun b ↦ ?_) x
    rw [T.ordinaryPartial_algebraMap, (coeffComplete_spec p T ι I hI).1, ← s4ePsi_apply,
      s4ePsi_factor, s4ePsi_factor, ← envelopeAlgMap_jackson p ⊥ ι.toEmbedding I bot_le i,
      jackson_algebraMap, s4e_polyJackson_toSp]
  · intro j hj x
    have he := s4e_coeff_jackson p T ι I hI j 0
      (fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩) (fun b ↦ by
        rw [s4ePsi_factor, envelopeAlgMap_jackson_new p ⊥ ι.toEmbedding I bot_le j hj,
          LinearMap.zero_apply, map_zero, map_zero]
        rfl) x
    rw [LinearMap.zero_apply, map_zero] at he
    exact he.symm

/-- Paper: Complete Lemma A.4.1.10, p. 509. The strict map from the ordinary Jackson complex to `J_p(P, I)`. -/
def kComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    T.ordinaryComplex ⟶ completeComplex p I :=
  (exists_kComplete p T ι I hI).choose

/-- Paper: Complete Lemma A.4.1.10, p. 509. `kComplete` applies `coeffComplete` on `ι`-relabelled wedges and
kills off-range wedges. -/
theorem kComplete_spec
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    (∀ r x (J : Fin r ↪o Fin T.vars),
      (kComplete p T ι I hI).f r x (J.trans ι) = coeffComplete p T ι I hI (x J)) ∧
    ∀ r x (K : Fin r ↪o Fin e), (∀ J : Fin r ↪o Fin T.vars, K ≠ J.trans ι) →
      (kComplete p T ι I hI).f r x K = 0 :=
  (exists_kComplete p T ι I hI).choose_spec

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). The section `j_{R,p} : L → J_p(P, I)` determined by
the chosen étale coordinates: the section `ℓ` of (3.3.34) into the ordinary completion, followed
by the coefficient map to `E_p`. Its `(p, h)`-completion is the printed map `L_p → J_p(P, I)`. -/
@[expose] def jComplete
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    g.complex ⟶ completeComplex p I :=
  T.ell ≫ kComplete p T ι I hI

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14). The section `j_{R,p,m} : L → J_{p,m}(P, I)`. -/
@[expose] def jHPrec (m : ℕ)
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    g.complex ⟶ hPrecComplex p I m :=
  jComplete p T ι I hI ≫ toHPrecComplex p I m

/-- Paper: Complete Lemma A.4.1.10, p. 509. The base-changed presentation ideal `ker(S_(p)[x] → S_(p) ⊗ R)`. -/
@[expose] def presIdeal : Ideal Pₚ[T.vars] := RingHom.ker (epsAt p T.toPolynomialPresentation).toRingHom

/-- Paper: Complete Lemma A.4.1.10, p. 509. The presentation itself is the graph of the string of length zero
at `R`: its kernel lands in its own base-changed kernel. -/
theorem presIdeal_mem (b : P[T.vars]) (hb : b ∈ RingHom.ker T.data.ε.toRingHom) :
    MvPolynomial.rename (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (toSp p _ b) ∈ presIdeal p T := by
  rw [RingHom.mem_ker] at hb
  rw [presIdeal, RingHom.mem_ker]
  change epsAt p T.toPolynomialPresentation (MvPolynomial.rename id (toSp p _ b)) = 0
  rw [MvPolynomial.rename_id_apply, s4e_epsAt_toSp]
  rw [show T.data.ε b = 0 from hb, TensorProduct.tmul_zero]

section PrecisionLimit

open Limits HomologicalComplex CountableMilnorTower
open scoped Pointwise

local notation "ApH" => AdicCompletion (phIdeal p S) S
local notation "upZ" => ComplexShape.up ℤ

private def s4e_cut (m : ℕ) : 𝟭 (ModuleCat.{0} S) ⟶ hReduction m :=
  (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk (Ideal.span {h ^ m}))).unit

private theorem s4e_cut_spec (m : ℕ) (M : ModuleCat.{0} S) :
    Function.Surjective ((s4e_cut m).app M) ∧
      ∀ x : M, (s4e_cut m).app M x = 0 ↔ ∃ y : M, h ^ m • y = x := by
  let J := Ideal.span {h ^ m}
  let e : ((hReduction m).obj M) ≃ₗ[S] M ⧸ (J • (⊤ : Submodule S M)) :=
    TensorProduct.quotTensorEquivQuotSMul M J
  have he (x : M) : e ((s4e_cut m).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul J x
  constructor
  · intro y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩
  · intro x
    rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero]
    dsimp only [J]
    rw [Submodule.ideal_span_singleton_smul]
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, hy⟩⟩

private theorem s4e_cut_epi (m : ℕ) (M : ModuleCat.{0} S) : Epi ((s4e_cut m).app M) :=
  (ModuleCat.epi_iff_surjective _).mpr (s4e_cut_spec m M).1

private theorem s4e_step_exists (m : ℕ) :
    ∃ t : hReduction (m + 1) ⟶ hReduction m, ∀ M,
      (s4e_cut (m+1)).app M ≫ t.app M = (s4e_cut m).app M := by
  have H (M : ModuleCat.{0} S) :
      LinearMap.ker ((s4e_cut (m+1)).app M).hom ≤ LinearMap.ker ((s4e_cut m).app M).hom := by
    intro x hx
    obtain ⟨y, rfl⟩ := ((s4e_cut_spec (m+1) M).2 x).mp hx
    exact ((s4e_cut_spec m M).2 _).mpr ⟨h • y, by rw [pow_succ, mul_smul]⟩
  let t (M : ModuleCat.{0} S) := ModuleCat.ofHom
    (((s4e_cut (m+1)).app M).hom.liftOfSurjective (s4e_cut_spec (m+1) M).1
      ⟨((s4e_cut m).app M).hom, H M⟩)
  have ht (M) : (s4e_cut (m+1)).app M ≫ t M = (s4e_cut m).app M :=
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LinearMap.equivOfSurjective_apply _ (H M))
  refine ⟨⟨t, fun X Y f ↦ ?_⟩, ht⟩
  have := s4e_cut_epi (m+1) X
  apply (cancel_epi ((s4e_cut (m+1)).app X)).mp
  rw [← Category.assoc, ← (s4e_cut (m+1)).naturality, Category.assoc, ht, ← Category.assoc, ht]
  exact (s4e_cut m).naturality f

private theorem s4e_val_inj {M N : ModuleCat.{0} S} (m : ℕ) (q : M ⟶ N)
    (hs : Function.Surjective q) (hk : ∀ x : M, q x = 0 → ∃ y : M, h ^ m • y = x)
    (x y : AdicCompletion (phIdeal p S) M)
    (he : AdicCompletion.map (phIdeal p S) q.hom x = AdicCompletion.map (phIdeal p S) q.hom y) :
    x.val m = y.val m := by
  let J := phIdeal p S ^ m
  have hi : Function.Injective (q.hom.reduceModIdeal J) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero] at ha
    have hmap : Submodule.map q.hom (J • ⊤ : Submodule S M) = J • ⊤ := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hs]
    obtain ⟨w, hw, hwv⟩ := hmap.ge ha
    obtain ⟨z, hz⟩ := hk (v - w) (by rw [map_sub, hwv, sub_self])
    have hh : h ∈ phIdeal p S := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [Submodule.Quotient.mk_eq_zero, ← sub_add_cancel v w, ← hz]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hh m)
      Submodule.mem_top) hw
  exact hi (congrArg (fun z : AdicCompletion (phIdeal p S) N ↦ z.val m) he)

private def s4e_leg (K : CochainComplex (ModuleCat.{0} S) ℤ) (m : ℕ) :
    ((phCompletion p).mapHomologicalComplex upZ).obj K ⟶
      ((hReduction m ⋙ phCompletion p).mapHomologicalComplex upZ).obj K where
  f i := (phCompletion p).map ((s4e_cut m).app (K.X i))
  comm' i j _ := by
    exact ((phCompletion p).map_comp _ _).symm.trans (((phCompletion p).congr_map
      ((s4e_cut m).naturality (K.d i j)).symm).trans ((phCompletion p).map_comp _ _))

private def s4e_step (K : CochainComplex (ModuleCat.{0} S) ℤ) (m : ℕ) :
    ((hReduction (m+1) ⋙ phCompletion p).mapHomologicalComplex upZ).obj K ⟶
      ((hReduction m ⋙ phCompletion p).mapHomologicalComplex upZ).obj K where
  f i := (phCompletion p).map ((s4e_step_exists m).choose.app (K.X i))
  comm' i j _ := by
    exact ((phCompletion p).map_comp _ _).symm.trans (((phCompletion p).congr_map
      ((s4e_step_exists m).choose.naturality (K.d i j)).symm).trans ((phCompletion p).map_comp _ _))

private def s4e_tower (K : CochainComplex (ModuleCat.{0} S) ℤ) : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ApH) ℤ :=
  Functor.ofOpSequence (X := fun m ↦
    ((hReduction m ⋙ phCompletion p).mapHomologicalComplex upZ).obj K) (s4e_step p K)

private def s4e_cone (K : CochainComplex (ModuleCat.{0} S) ℤ) : Cone (s4e_tower p K) where
  pt := ((phCompletion p).mapHomologicalComplex upZ).obj K
  π := NatTrans.ofOpSequence (s4e_leg p K) (by
    intro m
    simp only [Functor.const_obj_map, s4e_tower,
      Functor.ofOpSequence_map_homOfLE_succ]
    exact HomologicalComplex.hom_ext _ _ fun i ↦
      (((phCompletion p).map_comp _ _).symm.trans
        ((phCompletion p).congr_map ((s4e_step_exists m).choose_spec (K.X i)))).symm)

private theorem s4e_leg_surj (M : ModuleCat.{0} S) (m : ℕ) :
    Function.Surjective ((phCompletion p).map ((s4e_cut m).app M)) :=
  AdicCompletion.map_surjective (phIdeal p S) (f := ((s4e_cut m).app M).hom)
    (s4e_cut_spec m M).1

private def s4e_lim (K : CochainComplex (ModuleCat.{0} S) ℤ) : IsLimit (s4e_cone p K) := by
  apply HomologicalComplex.isLimitOfEval (s4e_tower p K) (s4e_cone p K)
  intro i
  let E := HomologicalComplex.eval (ModuleCat.{0} ApH) upZ i
  let U := CategoryTheory.forget (ModuleCat.{0} ApH)
  let : ReflectsLimit (s4e_tower p K ⋙ E) U := reflectsLimit_of_reflectsIsomorphisms _ _
  apply isLimitOfReflects U
  apply Classical.choice
  let s := U.mapCone (E.mapCone (s4e_cone p K))
  apply (Types.isLimit_iff s).mpr
  intro u hu
  let M := K.X i
  let A := AdicCompletion (phIdeal p S) M
  have hs (m : ℕ) : Function.Surjective (s.π.app ⟨m⟩) := s4e_leg_surj p M m
  choose z hz using fun m : ℕ ↦ hs m (u ⟨m⟩)
  have hh {m n : ℕ} (hmn : m ≤ n) : s.π.app ⟨m⟩ (z n) = u ⟨m⟩ := by
    let f := (homOfLE hmn).op
    exact (ConcreteCategory.congr_hom (s.w f) (z n)).symm.trans
      ((congrArg (((s4e_tower p K ⋙ E) ⋙ U).map f) (hz n)).trans (hu f))
  have hev (m : ℕ) (x y : A) (he : s.π.app ⟨m⟩ x = s.π.app ⟨m⟩ y) : x.val m = y.val m :=
    s4e_val_inj p m ((s4e_cut m).app M) (s4e_cut_spec m M).1
      (fun x ↦ ((s4e_cut_spec m M).2 x).mp) x y he
  let a : A := ⟨fun m ↦ (z m : A).val m, fun {m n} hmn ↦
    ((z n : A).property hmn).trans (hev m (z n) (z m) ((hh hmn).trans (hz m).symm))⟩
  have ha (m : ℕ) : s.π.app ⟨m⟩ a = u ⟨m⟩ := by
    rw [← hz m]
    apply AdicCompletion.ext
    intro j
    let n := max j m
    have hj : a.val j = (z n : A).val j :=
      hev j (z j) (z n) ((hz j).trans (hh (le_max_left j m)).symm)
    have he : s.π.app ⟨m⟩ (z n) = s.π.app ⟨m⟩ (z m) :=
      (hh (le_max_right j m)).trans (hz m).symm
    exact (congrArg (((s4e_cut m).app M).hom.reduceModIdeal (phIdeal p S ^ j)) hj).trans
      (congrArg (fun b : AdicCompletion (phIdeal p S) ((hReduction m).obj M) ↦ b.val j) he)
  exact ⟨a, fun j ↦ ha j.unop, fun y hy ↦ AdicCompletion.ext fun m ↦ hev m y a
    ((hy ⟨m⟩).trans (ha m).symm)⟩

private theorem s4e_augmentation (K : CochainComplex (ModuleCat.{0} S) ℤ) :
    QuasiIso (TowerAugmentation.augmentationMap (TowerAugmentation.ofCone (s4e_cone p K))) := by
  have (m : ℕ) : Epi ((s4e_cone p K).π.app ⟨m⟩) :=
    HomologicalComplex.epi_of_epi_f _ (fun i ↦
      (ModuleCat.epi_iff_surjective _).mpr (s4e_leg_surj p (K.X i) m))
  have (m : ℕ) : Epi ((s4e_tower p K).map (homOfLE (Nat.le_succ m)).op) :=
    epi_of_epi_fac ((s4e_cone p K).w (homOfLE (Nat.le_succ m)).op)
  exact quasiIso_augmentationMap_ofCone _ (s4e_lim p K)

/-- A degreewise completed map is a quasi-isomorphism if all its completed reductions are.
The two surjective towers compute their derived limits by the Milnor sequence. -/
private theorem s4e_milnor {K L : CochainComplex (ModuleCat.{0} S) ℤ} (f : K ⟶ L)
    (hf : ∀ m, QuasiIso (((hReduction m ⋙ phCompletion p).mapHomologicalComplex upZ).map f)) :
    QuasiIso (((phCompletion p).mapHomologicalComplex upZ).map f) := by
  let t : s4e_tower p K ⟶ s4e_tower p L := NatTrans.ofOpSequence
    (fun m ↦ ((hReduction m ⋙ phCompletion p).mapHomologicalComplex upZ).map f) (by
      intro m
      simp only [s4e_tower, Functor.ofOpSequence_map_homOfLE_succ]
      exact HomologicalComplex.hom_ext _ _ fun i ↦
        ((phCompletion p).map_comp _ _).symm.trans (((phCompletion p).congr_map
          ((s4e_step_exists m).choose.naturality (f.f i)).symm).trans
            ((phCompletion p).map_comp _ _)))
  have hq := map_quasiIso_and_milnor_triangle.1 t hf
  have hk := s4e_augmentation p K
  have hl := s4e_augmentation p L
  have hw := TowerAugmentation.augmentationMap_naturality
    (TowerAugmentation.ofCone (s4e_cone p K)) (TowerAugmentation.ofCone (s4e_cone p L))
    (((phCompletion p).mapHomologicalComplex upZ).map f) t (fun n ↦
      HomologicalComplex.hom_ext _ _ fun i ↦
        ((phCompletion p).map_comp _ _).symm.trans (((phCompletion p).congr_map
          ((s4e_cut n).naturality (f.f i))).trans ((phCompletion p).map_comp _ _)))
  apply (quasiIso_iff_comp_right _ _ (hφ' := hl)).mp
  exact (congrArg (fun u ↦ QuasiIso u) hw).mpr (quasiIso_comp _ _ (hφ := hk) (hφ' := hq))

private theorem s4e_extend_iff (E : ModuleCat.{0} S ⥤ ModuleCat.{0} ApH)
    [E.PreservesZeroMorphisms] {K L : CochainComplex (ModuleCat.{0} S) ℕ} (f : K ⟶ L) :
    IsIso (DerivedCategory.Q.map
      (extendMap ((E.mapHomologicalComplex (.up ℕ)).map f) ComplexShape.embeddingUpNat)) ↔
    QuasiIso ((E.mapHomologicalComplex upZ).map (extendMap f ComplexShape.embeddingUpNat)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  let e := ComplexShape.embeddingUpNat
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (mapHomologicalComplexExtendIso E K e).symm (mapHomologicalComplexExtendIso E L e).symm
    (mapHomologicalComplexExtendIso_inv_naturality E K f e).symm)).symm

private theorem s4e_reduce_iso (m : ℕ) {M N : ModuleCat.{0} S} (v : M ⟶ N)
    (hs : Function.Surjective v) (hk : ∀ x : M, v x = 0 → ∃ y : M, h ^ m • y = x) :
    IsIso ((hReduction m).map v) := by
  let a := (s4e_cut m).app M
  let b := (s4e_cut m).app N
  let w := (hReduction m).map v
  have he (x : M) : w (a x) = b (v x) :=
    ConcreteCategory.congr_hom ((s4e_cut m).naturality v).symm x
  apply (ConcreteCategory.isIso_iff_bijective w).mpr
  constructor
  · refine (injective_iff_map_eq_zero w.hom).mpr fun z hz ↦ ?_
    have ha : ∃ x : M, a x = z := (s4e_cut_spec m M).1 z
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, hy⟩ := ((s4e_cut_spec m N).2 (v x)).mp ((he x).symm.trans hz)
    obtain ⟨t, rfl⟩ := hs y
    have hv : v.hom (x - h ^ m • t) = 0 :=
      (map_sub v.hom _ _).trans (sub_eq_zero.mpr (hy.symm.trans (map_smul v.hom _ _).symm))
    obtain ⟨u, hu⟩ := hk (x - h ^ m • t) hv
    exact ((s4e_cut_spec m M).2 x).mpr ⟨u + t, by rw [smul_add, hu, sub_add_cancel]⟩
  · intro y
    obtain ⟨t, rfl⟩ := (s4e_cut_spec m N).1 y
    obtain ⟨x, rfl⟩ := hs t
    exact ⟨a x, he x⟩

private theorem s4e_precision_iso {e : ℕ} (I : Ideal Pₚ[e]) (m : ℕ)
    (hs : Function.Surjective (completeToHPrec p I m))
    (hk : RingHom.ker (completeToHPrec p I m) =
      Ideal.span {algebraMap S (envelopeComplete p I) h ^ m}) :
    IsIso ((overApMod p m).map (toHPrecComplex p I m)) := by
  let E := (hReduction m).mapHomologicalComplex (.up ℕ)
  let v := toHPrecComplex p I m
  have (r : ℕ) : IsIso ((E.map v).f r) := by
    refine s4e_reduce_iso m (v.f r) (fun y ↦ ?_) (fun x hx ↦ ?_)
    · choose z hz using fun J ↦ hs (y J)
      exact ⟨z, funext fun J ↦ (toHPrecComplex_apply p I m r z J).trans (hz J)⟩
    · have hdiv (J : Fin r ↪o Fin e) : ∃ z, h ^ m • z = x J := by
        have he : x J ∈ RingHom.ker (completeToHPrec p I m) :=
          (toHPrecComplex_apply p I m r x J).symm.trans (congrFun hx J)
        rw [hk, Ideal.mem_span_singleton] at he
        obtain ⟨z, hz⟩ := he
        exact ⟨z, by rw [Algebra.smul_def, map_pow, ← hz]⟩
      choose z hz using hdiv
      exact ⟨z, funext hz⟩
  have := HomologicalComplex.Hom.isIso_of_components (E.map v)
  exact (overAp p).map_isIso (E.map v)

end PrecisionLimit

variable {R₁ : Type} [CommRing R₁] [Algebra S R₁] {d₁ : ℕ} {g₁ : Chart S R₁ d₁}
  (T₁ : FramedPresentation g₁) (f : R₁ →ₐ[S] R)

/-- Paper: Complete Definition A.4.1.2, p. 506. The kernel of the source presentation lands in the graph
ideal under the source endpoint. -/
theorem graph_source_mem (b : P[T₁.vars]) (hb : b ∈ RingHom.ker T₁.data.ε.toRingHom) :
    MvPolynomial.rename (Fin.castAddOrderEmb T.vars) (toSp p _ b) ∈ graphIdeal p T₁ T f := by
  rw [RingHom.mem_ker] at hb
  rw [graphIdeal, RingHom.mem_ker]
  change graphAug p T₁ T f (MvPolynomial.rename (Fin.castAdd T.vars) (toSp p _ b)) = 0
  rw [s4e_graphAug_source_toSp, show T₁.data.ε b = 0 from hb, map_zero, TensorProduct.tmul_zero]

/-- Paper: Complete Definition A.4.1.2, p. 506. The kernel of the target presentation lands in the graph
ideal under the target endpoint. -/
theorem graph_target_mem (b : P[T.vars]) (hb : b ∈ RingHom.ker T.data.ε.toRingHom) :
    MvPolynomial.rename (Fin.natAddOrderEmb T₁.vars) (toSp p _ b) ∈ graphIdeal p T₁ T f := by
  rw [RingHom.mem_ker] at hb
  rw [graphIdeal, RingHom.mem_ker]
  change graphAug p T₁ T f (MvPolynomial.rename (Fin.natAdd T₁.vars) (toSp p _ b)) = 0
  rw [s4e_graphAug_target, s4e_epsAt_toSp]
  rw [show T.data.ε b = 0 from hb, TensorProduct.tmul_zero]

/-- Paper: Complete Definition A.4.1.2, p. 506. The target endpoint carries the base-changed presentation
ideal into the graph ideal. -/
theorem presIdeal_le_graph :
    presIdeal p T ≤ (graphIdeal p T₁ T f).comap
      (MvPolynomial.rename (Fin.natAddOrderEmb T₁.vars) : Pₚ[T.vars] →ₐ[Sp p] Pₚ[T₁.vars + T.vars]) := by
  intro x hx
  rw [presIdeal, RingHom.mem_ker] at hx
  rw [Ideal.mem_comap, graphIdeal, RingHom.mem_ker]
  change graphAug p T₁ T f (MvPolynomial.rename (Fin.natAdd T₁.vars) x) = 0
  rw [s4e_graphAug_target]
  exact hx

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the polynomial graph of `f : R₁ → R` (a string of length one
ending at `R`), `j_{R,p,m} : L_{p,m} → J_{p,m}(P_f, I_f)` is a quasi-isomorphism for every `m`. -/
theorem quasiIso_jHPrec_graph (m : ℕ) :
    IsIso ((overApMod p m).map
      (jHPrec p T (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T f) m (graph_target_mem p T T₁ f))) := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the polynomial graph of `f : R₁ → R`,
`j_{R,p} : L_p → J_p(P_f, I_f)` is a quasi-isomorphism, so it is invertible in `D(A_p)`. -/
theorem quasiIso_jComplete_graph :
    IsIso ((overAp p).map
      (jComplete p T (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T f) (graph_target_mem p T T₁ f))) := by
  let j := jComplete p T (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T f)
    (graph_target_mem p T T₁ f)
  apply (s4e_extend_iff p (phCompletion p) j).mpr
  refine s4e_milnor p _ fun m ↦ (s4e_extend_iff p (hReduction m ⋙ phCompletion p) j).mp ?_
  obtain ⟨hs, hk⟩ := envelope_quotient_h p T₁ T f m
  have := s4e_precision_iso p _ m hs hk
  have hq := quasiIso_jHPrec_graph p T T₁ f m
  rw [jHPrec, Functor.map_comp] at hq
  exact IsIso.of_isIso_comp_right ((overApMod p m).map j)
    ((overApMod p m).map (toHPrecComplex p (graphIdeal p T₁ T f) m))

section EmptySource

private def s4e_empty_pres : Presentation P[0] P[0] where
  lambda := (toric_polynomial (Fin 0)).choose
  special := (toric_polynomial (Fin 0)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 0)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[0])
  ε := AlgHom.id S P[0]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private def s4e_empty_frame : FramedPresentation (Graph.identityChart 0) where
  toPolynomialPresentation := ⟨0, s4e_empty_pres, (toric_polynomial (Fin 0)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ (inferInstanceAs (IsEmpty (Fin 0)))
    ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩
  extendsChart := by
    change (AlgHom.id S P[0]).comp (MvPolynomial.rename id) = (Graph.identityChart 0).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[0] (List.ofFn (Fin.elim0 : Fin 0 → P[0]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil _ _
  jacobian := by
    have : IsEmpty (Fin s4e_empty_pres.arity) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Matrix.det_isEmpty]
    exact isUnit_one

/-- A graph with no source variables is exactly the presentation of the target. -/
private theorem s4e_pres_of_graph
    (C : ∀ n, (Fin T.vars ↪o Fin n) → Ideal Pₚ[n] → Prop)
    (hc : ∀ (U : FramedPresentation (Graph.identityChart 0)) (u : P[0] →ₐ[S] R),
      C (U.vars + T.vars) (Fin.natAddOrderEmb U.vars) (graphIdeal p U T u)) :
    C T.vars (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) := by
  have H (n : ℕ) (hn : n = T.vars) (ι : Fin T.vars ↪o Fin n)
      (hi : ∀ i, (ι i).val = i.val) (a : Pₚ[n] →ₐ[Sp p] Sp p ⊗[S] R)
      (ha : ∀ b, a (MvPolynomial.rename ι b) = epsAt p T.toPolynomialPresentation b)
      (hC : C n ι (RingHom.ker a.toRingHom)) :
      C T.vars (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) := by
    subst n
    have hid : ι = RelEmbedding.refl (α := Fin T.vars) (· ≤ ·) :=
      RelEmbedding.ext fun i ↦ Fin.ext (hi i)
    subst ι
    have he : a = epsAt p T.toPolynomialPresentation := AlgHom.ext fun b ↦
      (congrArg a (MvPolynomial.rename_id_apply b)).symm.trans (ha b)
    subst a
    exact hC
  let u : P[0] →ₐ[S] R := MvPolynomial.aeval Fin.elim0
  exact H (0 + T.vars) (Nat.zero_add _) (Fin.natAddOrderEmb 0) (fun i ↦ Nat.zero_add i.val)
    (graphAug p s4e_empty_frame T u) (s4e_graphAug_target p s4e_empty_frame T u)
    (hc s4e_empty_frame u)

end EmptySource

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the presentation at `R` itself (a string of length zero),
`j_{R,p,m} : L_{p,m} → J_{p,m}(P, I)` is a quasi-isomorphism for every `m`. -/
theorem quasiIso_jHPrec_presentation (m : ℕ) :
    IsIso ((overApMod p m).map
      (jHPrec p T (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) m (presIdeal_mem p T))) := by
  refine s4e_pres_of_graph p T (fun n ι I ↦ ∀ hI, IsIso ((overApMod p m).map
    (jHPrec p T ι I m hI))) (fun U u _ ↦ ?_) (presIdeal_mem p T)
  exact quasiIso_jHPrec_graph p T U u m

/-- Paper: Complete Lemma A.4.1.10, p. 509. For the presentation at `R` itself (a string of length zero),
`j_{R,p} : L_p → J_p(P, I)` is a quasi-isomorphism. -/
theorem quasiIso_jComplete_presentation :
    IsIso ((overAp p).map
      (jComplete p T (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) (presIdeal_mem p T))) := by
  refine s4e_pres_of_graph p T (fun n ι I ↦ ∀ hI, IsIso ((overAp p).map
    (jComplete p T ι I hI))) (fun U u _ ↦ ?_) (presIdeal_mem p T)
  exact quasiIso_jComplete_graph p T U u

section FaceSection

local notation "idVars" => RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)

/-- The coefficient map for a block factors through the presentation by uniqueness. -/
private theorem s4e_coeff_face
    (hi : presIdeal p T ≤ I.comap (MvPolynomial.rename ι : Pₚ[T.vars] →ₐ[Sp p] Pₚ[e]))
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    (envelopeCompleteMap p (presIdeal p T) ι.toEmbedding I hi).comp
      (coeffComplete p T idVars (presIdeal p T) (presIdeal_mem p T)) =
      coeffComplete p T ι I hI := by
  refine s4e_kappa_unique p T I _ _ (fun b ↦ ?_) (fun n ↦ ?_)
    (coeffComplete_spec p T ι I hI).2
  · rw [RingHom.comp_apply, (coeffComplete_spec p T idVars _ (presIdeal_mem p T)).1,
      (coeffComplete_spec p T ι I hI).1]
    have hid : MvPolynomial.rename idVars (toSp p T.vars b) = toSp p T.vars b :=
      MvPolynomial.rename_id_apply _
    rw [hid]
    refine Subtype.ext (funext fun n ↦ ?_)
    let y := algebraMap Pₚ[T.vars] (envelopeAlg p (presIdeal p T)) (toSp p T.vars b)
    exact (s4e_envelopeCompleteMap_val p _ ι.toEmbedding I hi
      ((diagSystem p (envelopeAlg p (presIdeal p T))).of y) n y rfl).trans
        (congrArg (Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) n n))
          (envelopeAlgMap_algebraMap p _ ι.toEmbedding I hi (toSp p T.vars b)))
  · obtain ⟨r, hr⟩ := (coeffComplete_spec p T idVars _ (presIdeal_mem p T)).2 n
    refine ⟨r, fun x hx ↦ ?_⟩
    rw [RingHom.comp_apply, s4e_envelopeCompleteMap_val p _ ι.toEmbedding I hi _ n 0
      ((hr x hx).trans (map_zero _).symm), map_zero, map_zero]

private theorem s4e_j_face
    (hi : presIdeal p T ≤ I.comap (MvPolynomial.rename ι : Pₚ[T.vars] →ₐ[Sp p] Pₚ[e]))
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    jComplete p T idVars (presIdeal p T) (presIdeal_mem p T) ≫
      faceComplete p (presIdeal p T) ι I hi = jComplete p T ι I hI := by
  rw [jComplete, jComplete, Category.assoc]
  apply congrArg (T.ell ≫ ·)
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ funext fun K ↦ ?_)
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  by_cases hK : ∃ J : Fin r ↪o Fin T.vars, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [(faceComplete_spec p _ ι I hi).1, (kComplete_spec p T ι I hI).1]
    have hj : (kComplete p T idVars _ (presIdeal_mem p T)).f r x J =
        coeffComplete p T idVars _ (presIdeal_mem p T) (x J) :=
      (kComplete_spec p T idVars _ (presIdeal_mem p T)).1 r x J
    rw [hj]
    exact RingHom.congr_fun (s4e_coeff_face p T ι I hi hI) (x J)
  · have hn : ∀ J : Fin r ↪o Fin T.vars, K ≠ J.trans ι := fun J h ↦ hK ⟨J, h⟩
    rw [(faceComplete_spec p _ ι I hi).2 r _ K hn, (kComplete_spec p T ι I hI).2 r x K hn]

private theorem s4e_face_proj
    (hi : presIdeal p T ≤ I.comap (MvPolynomial.rename ι : Pₚ[T.vars] →ₐ[Sp p] Pₚ[e])) (m : ℕ) :
    toHPrecComplex p (presIdeal p T) m ≫ faceHPrec p (presIdeal p T) ι I m hi =
      faceComplete p (presIdeal p T) ι I hi ≫ toHPrecComplex p I m := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ funext fun K ↦ ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, toHPrecComplex_apply p I]
  by_cases hK : ∃ J : Fin r ↪o Fin T.vars, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [(faceHPrec_spec p _ ι I m hi).1, toHPrecComplex_apply,
      (faceComplete_spec p _ ι I hi).1, envelopeCompleteMap_proj]
  · have hn : ∀ J : Fin r ↪o Fin T.vars, K ≠ J.trans ι := fun J h ↦ hK ⟨J, h⟩
    rw [(faceHPrec_spec p _ ι I m hi).2 r _ K hn, (faceComplete_spec p _ ι I hi).2 r x K hn,
      map_zero]

private theorem s4e_jHPrec_face
    (hi : presIdeal p T ≤ I.comap (MvPolynomial.rename ι : Pₚ[T.vars] →ₐ[Sp p] Pₚ[e]))
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) (m : ℕ) :
    jHPrec p T idVars (presIdeal p T) m (presIdeal_mem p T) ≫
      faceHPrec p (presIdeal p T) ι I m hi = jHPrec p T ι I m hI := by
  rw [jHPrec, jHPrec, Category.assoc, s4e_face_proj, ← Category.assoc,
    s4e_j_face p T ι I hi hI]

end FaceSection

/-- Paper: Complete Lemma A.4.1.10, p. 509. Consequently the face inclusion of the presentation at `R` into
the graph of `f`, which induces the identity on the last algebra `R`, acts by a
quasi-isomorphism on the graph complexes `J_p`. -/
theorem quasiIso_faceComplete_target :
    IsIso ((overAp p).map (faceComplete p (presIdeal p T) (Fin.natAddOrderEmb T₁.vars)
      (graphIdeal p T₁ T f) (presIdeal_le_graph p T T₁ f))) := by
  have := quasiIso_jComplete_presentation p T
  have := quasiIso_jComplete_graph p T T₁ f
  have he := congrArg (overAp p).map (s4e_j_face p T (Fin.natAddOrderEmb T₁.vars)
    (graphIdeal p T₁ T f) (presIdeal_le_graph p T T₁ f) (graph_target_mem p T T₁ f))
  rw [Functor.map_comp] at he
  exact IsIso.of_isIso_fac_left he

/-- Paper: Complete Lemma A.4.1.10, p. 509. The same face inclusion acts by a quasi-isomorphism on the graph
complexes `J_{p,m}` for every `m`. -/
theorem quasiIso_faceHPrec_target (m : ℕ) :
    IsIso ((overApMod p m).map (faceHPrec p (presIdeal p T) (Fin.natAddOrderEmb T₁.vars)
      (graphIdeal p T₁ T f) m (presIdeal_le_graph p T T₁ f))) := by
  have := quasiIso_jHPrec_presentation p T m
  have := quasiIso_jHPrec_graph p T T₁ f m
  have he := congrArg (overApMod p m).map (s4e_jHPrec_face p T (Fin.natAddOrderEmb T₁.vars)
    (graphIdeal p T₁ T f) (presIdeal_le_graph p T T₁ f) (graph_target_mem p T T₁ f) m)
  rw [Functor.map_comp] at he
  exact IsIso.of_isIso_fac_left he

-- Lemma 4.1.9 for the graph of an arbitrary string ending at `R`, and for every face inclusion
-- inducing the identity on the last algebra, is stated as `AffineDiagram.quasiIso_jHPrec_string`,
-- `AffineDiagram.quasiIso_jComplete_string` (the completed map `L_p → J_p` of (4.1.14)) and
-- `AffineDiagram.quasiIso_faceHPrecStr_of_last` in `Sec4g` (§4.2, Definitions 4.2.2–4.2.3).

section LineSection

/-- A point of the closed fibre with values in the prime field detects the unit of
the completed divided power envelope. -/
private theorem s4e_pd_point (φ : Pₚ[e] ⧸ specialIdeal p e →+* ZMod p.val)
    (hφ : (I.map (Ideal.Quotient.mk (specialIdeal p e))).map φ ≤ ⊥) :
    Nontrivial (pAdicSystem p (reducedEnvelope p I).object).limit := by
  let E := reducedEnvelope p I
  let a := Crystalline.dpMorphismToBot
    (Crystalline.botDPRing (Pₚ[e] ⧸ specialIdeal p e)).dividedPowers φ
    (fun z hz ↦ by rw [Ideal.mem_bot.mp hz]; exact map_zero φ)
  let gOver : Crystalline.IdealPair.HomOver (Crystalline.IdealPair.Hom.ofRingHom
      (RingHom.id (Pₚ[e] ⧸ specialIdeal p e))
      ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom φ hφ, Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let ψ : E.object →+* ZMod p.val :=
    ((E.homEquiv (Crystalline.botDPRing (ZMod p.val)) a).symm gOver).val.toRingHom
  refine nontrivial_of_ne 1 0 fun h10 ↦ ?_
  have h1 := congrArg (fun z ↦ z.val 1) h10
  simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, Pi.one_apply, Pi.zero_apply] at h1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (show (1 : E.object) ∈ Ideal.span {(p.val : E.object) ^ 1} from h1)
  have hψ := congrArg ψ hc
  rw [map_mul, map_pow, map_natCast, ZMod.natCast_self, map_one, pow_one, mul_zero] at hψ
  exact zero_ne_one hψ

private theorem s4e_special_point (f : Pₚ[e] →ₐ[S] Sp p) (hf : I ≤ RingHom.ker f.toRingHom) :
    Nontrivial (pAdicSystem p (reducedEnvelope p I).object).limit := by
  have hu : ∀ s : primeToDenoms p, IsUnit (s4eChi p.val s) := by
    rintro ⟨_, n, hn, rfl⟩
    have hle : Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n} ≤
        (IsUnit.submonoid (ZMod p.val)).comap (Int.castRingHom (ZMod p.val)) := by
      refine Submonoid.closure_le.mpr fun k hk ↦ ?_
      simp only [SetLike.mem_coe, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      refine isUnit_iff_ne_zero.mpr fun hk0 ↦ hk ?_
      rwa [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk0
    have hunit := hle hn
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, eq_intCast] at hunit
    simpa only [eq_intCast, map_intCast] using hunit
  let χ : Sp p →+* ZMod p.val := IsLocalization.lift (M := primeToDenoms p) hu
  have hzero : ∀ z ∈ specialIdeal p e, χ (f z) = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hχ : χ (algebraMap S (Sp p) h) = s4eChi p.val h := IsLocalization.lift_eq hu h
    rw [map_mul, f.commutes, map_mul, hχ, s4eChi_h, mul_zero]
  refine s4e_pd_point p I (Ideal.Quotient.lift _ (χ.comp f.toRingHom) hzero) ?_
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro z hz
  rw [Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply, Ideal.Quotient.lift_mk,
    RingHom.comp_apply, RingHom.mem_ker.mp (hf hz), map_zero]

private theorem s4e_graph_line (U : FramedPresentation (Graph.identityChart 1)) :
    Nontrivial (envelopeComplete p (graphIdeal p U U (AlgHom.id S _))) := by
  let f := AlgHom.id S P[1]
  let ev : Sp p ⊗[S] P[1] →ₐ[S] Sp p := Algebra.TensorProduct.productMap
    (AlgHom.id S (Sp p)) (MvPolynomial.aeval fun _ ↦ 0)
  have := s4e_special_point p (graphIdeal p U U f)
    (ev.comp ((graphAug p U U f).restrictScalars S)) (by
      intro z hz
      have hzero : graphAug p U U f z = 0 := hz
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
        AlgHom.restrictScalars_apply, hzero, map_zero])
  obtain ⟨E, -⟩ := envelope_special p U U f
  exact (E.toRingHom.comp (completeToHPrec p (graphIdeal p U U f) 1)).domain_nontrivial

private theorem s4e_j_ne_zero [Nontrivial (envelopeComplete p I)]
    (hI : ∀ b ∈ RingHom.ker T.data.ε.toRingHom, MvPolynomial.rename ι (toSp p _ b) ∈ I) :
    jComplete p T ι I hI ≠ 0 := by
  classical
  let J : Fin 0 ↪o Fin d := OrderEmbedding.ofIsEmpty
  let K : Fin 0 ↪o Fin T.vars := OrderEmbedding.ofIsEmpty
  let x : (Fin 0 ↪o Fin d) → AdicCompletion (hIdeal R) R := fun L ↦ if L = J then 1 else 0
  have he : T.ell.f 0 x K = 1 := by
    simpa only [Matrix.det_isEmpty, one_smul, map_one] using T.ell_apply 0 J K 1
  have hj : (jComplete p T ι I hI).f 0 x (K.trans ι) = 1 := by
    exact ((kComplete_spec p T ι I hI).1 0 (T.ell.f 0 x) K).trans
      ((congrArg (coeffComplete p T ι I hI) he).trans (map_one _))
  intro hz
  rw [hz] at hj
  exact zero_ne_one hj

/-- A nonzero cycle in the first term survives extension by zero and localization. -/
private theorem s4e_cycle_nonzero {A : Type} [CommRing A] (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (x : K.X 0) (hx : x ≠ 0) (hdx : (K.d 0 1).hom x = 0) :
    ¬ Limits.IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  intro hz
  have h1 := (DerivedCategory.homologyFunctor (ModuleCat.{0} A) 0).map_isZero hz
  have h2 := h1.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) 0).app
    (K.extend ComplexShape.embeddingUpNat)).symm
  have h3 : (K.extend ComplexShape.embeddingUpNat).ExactAt (0 : ℤ) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h2
  have h4 : K.ExactAt 0 :=
    (HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat (j := 0) (j' := (0 : ℤ))
      rfl).1 h3
  have h5 := (HomologicalComplex.exactAt_iff' K 0 0 1
    (ComplexShape.prev_eq_self _ _ (by simp)) (by simp)).1 h4
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 h5 x hdx
  apply hx
  rw [← hy]
  change (K.d 0 0).hom y = 0
  rw [K.shape 0 0 (by simp)]
  rfl

private theorem s4e_of_one_ne_zero (A : Type) [CommRing A] [Algebra S A]
    (f : A →+* ZMod p.val) (hf : f (algebraMap S A h) = 0) :
    AdicCompletion.of (phIdeal p S) A 1 ≠ 0 := by
  intro hz
  have h1 := congrArg (AdicCompletion.eval (phIdeal p S) A 1) hz
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  have hk : phIdeal p S ≤ RingHom.ker (f.comp (algebraMap S A)) := by
    rw [phIdeal, Ideal.span_le]
    rintro r (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · exact hf
  have hu : f 1 = 0 := by
    refine Submodule.smul_induction_on h1 (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hr' : f (algebraMap S A r) = 0 := hk (by rwa [pow_one] at hr)
      rw [Algebra.smul_def, map_mul, hr', zero_mul]
    · rw [map_add, ha, hb, add_zero]
  exact one_ne_zero ((map_one f).symm.trans hu)

private theorem s4e_line_nonzero :
    ¬ Limits.IsZero ((overAp p).obj (Graph.identityChart 1).complex) := by
  let g := Graph.identityChart 1
  let A := AdicCompletion (hIdeal P[1]) P[1]
  let ω : g.complex.X 0 := fun _ ↦ (1 : A)
  refine s4e_cycle_nonzero (((phCompletion p).mapHomologicalComplex (.up ℕ)).obj g.complex)
    (AdicCompletion.of (phIdeal p S) (g.complex.X 0) ω) ?_ ?_
  · let ev : P[1] →ₐ[S] S := MvPolynomial.aeval fun _ ↦ 0
    let φ := (s4eChi p.val).comp ev.toRingHom
    have he : ∀ b ∈ hIdeal P[1], φ b = 0 := by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      have hφ : φ (algebraMap S P[1] h) = 0 := by
        exact (congrArg (s4eChi p.val) (ev.commutes h)).trans (s4eChi_h p.val)
      rw [map_mul, hφ, mul_zero]
    let f : A →+* ZMod p.val :=
      (Ideal.Quotient.lift _ φ he).comp (AdicCompletion.evalOneₐ (hIdeal P[1])).toRingHom
    have hf : f (algebraMap S A h) = 0 := by
      rw [IsScalarTower.algebraMap_apply S P[1] A]
      exact he (algebraMap S P[1] h) (Ideal.mem_span_singleton_self _)
    let π : g.complex.X 0 →ₗ[S] A := LinearMap.proj OrderEmbedding.ofIsEmpty
    intro hz
    apply s4e_of_one_ne_zero p A f hf
    exact (AdicCompletion.map_of (phIdeal p S) π ω).symm.trans
      ((congrArg (AdicCompletion.map (phIdeal p S) π) hz).trans (map_zero _))
  · have hd : ∀ r, g.complex.d r (r + 1) = ModuleCat.ofHom (g.differential r) := fun r ↦ by
      simp only [Chart.complex, CochainComplex.of_d]
    have hω : g.differential 0 ω = 0 := by
      funext J
      rw [g.differential_apply 0 ω J]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ht := g.jackson_mul (J a) 1 1
      rw [mul_one, map_one (g.scaling (J a)), mul_one, one_mul] at ht
      have hzero : g.jackson (J a) 1 = 0 := add_left_cancel (ht.symm.trans (add_zero _).symm)
      exact (congrArg ((-1 : S) ^ a.val • ·) hzero).trans (smul_zero _)
    have hz : (g.complex.d 0 1).hom ω = 0 := by rw [hd 0]; exact hω
    exact (AdicCompletion.map_of (phIdeal p S) (g.complex.d 0 1).hom ω).trans
      ((congrArg (AdicCompletion.of (phIdeal p S) (g.complex.X 1)) hz).trans (map_zero _))

end LineSection

/-- Paper: Complete Lemma A.4.1.10, p. 509. Joint non-vacuity on the polynomial line: the section into the
completed complex of its own presentation is a nonzero map and its source is nonzero in
`D(A_p)`. -/
theorem jComplete_witness : ∃ T : FramedPresentation (Graph.identityChart 1),
    jComplete p T (RelEmbedding.refl (α := Fin T.vars) (· ≤ ·)) (presIdeal p T) (presIdeal_mem p T) ≠ 0 ∧
      ¬ Limits.IsZero ((overAp p).obj (Graph.identityChart 1).complex) := by
  obtain ⟨U, -⟩ := FramedPresentation.exists_of_chart (Graph.identityChart 1)
  have := s4e_graph_line p U
  have := (envelopeCompleteMap p (presIdeal p U) (Fin.natAddOrderEmb U.vars).toEmbedding
    (graphIdeal p U U (AlgHom.id S _)) (presIdeal_le_graph p U U (AlgHom.id S _))).domain_nontrivial
  exact ⟨U, s4e_j_ne_zero p U _ _ (presIdeal_mem p U), s4e_line_nonzero p⟩

end LastVertex

/-! ### Proposition 4.1.10: the chosen and the primewise graph maps -/

section PrimeComparison

variable (p : Nat.Primes)

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂}
  (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂) (f : R₁ →ₐ[S] R₂)

section JointCompletion

open RingTheory.Sequence ADII.Scholze
open scoped Pointwise
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "HC" => Functor.mapHomologicalComplex ADII.ToricPresentation.hCompletion (ComplexShape.up ℕ)
local notation "PC" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "JC" => Functor.mapHomologicalComplex (phCompletion p) (ComplexShape.up ℕ)
local notation "resP" => ModuleCat.restrictScalars (algebraMap S Sh)
local notation "resJ" => ModuleCat.restrictScalars (algebraMap S (AdicCompletion (phIdeal p S) S))

/-- Factorial shrinking retains regularity of the prime on the PD completion. -/
private theorem s4e_pd_regular {A : Type} [CommRing A] {D : Ideal A} (γ : DividedPowers D)
    (ha : IsLeftRegular (p.val : A)) : IsSMulRegular (pdSystem γ).limit p.val := by
  let F : System A := ⟨γ.pdFiltration, γ.pdFiltration_antitone⟩
  have hr := F.factorial.regular (p.val : A) ha (F.factorial_shrinks p.val p.property.pos)
  rw [map_natCast] at hr
  exact isLeftRegular_natCast.mp (show IsLeftRegular (p.val : F.factorial.limit) from hr)

/-- The classical envelope of the reduction is the special fibre from Part I at level one.
Its embedding into the rationalized polynomial algebra detects multiplication by p. -/
private theorem s4e_classical_regular :
    IsLeftRegular (p.val : T₂.data.classicalEnvelope.object) := by
  let V : ADII.Presentation P[T₂.vars] R₂ :=
    { toAmbient := T₂.data.toAmbient
      indSmooth := ObjectProperty.le_ind (fun A : CommAlgCat S ↦ Algebra.Smooth S A) _
        (inferInstance : Algebra.Smooth S P[T₂.vars])
      smooth := T₂.data.smooth
      ε := T₂.data.ε
      onto := T₂.data.onto }
  obtain ⟨ψ, hinj, -⟩ := ADII.local_integral_fiber_embedding V
    ⟨T₂.vars, ⟨AlgEquiv.refl⟩⟩
  have hr : IsLeftRegular (p.val : V.C) := by
    have hu : IsUnit (ψ (p.val : V.C)) := by
      rw [map_natCast, ← map_natCast (algebraMap ℚ _)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _
    intro x y he
    apply hinj
    exact hu.isRegular.left (((map_mul ψ _ _).symm.trans (congrArg ψ he)).trans (map_mul ψ _ _))
  let prop (J : Ideal P[T₂.vars]) := IsLeftRegular (p.val :
    (ordinaryEnvelope (Crystalline.botDPRing (P[T₂.vars] ⧸ J)) (RingHom.id _)
      (V.J.map (Ideal.Quotient.mk J)) ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)).object)
  have hl : prop (Ideal.span {algebraMap S P[T₂.vars] h} ^ 1) := hr
  rw [pow_one] at hl
  exact hl

private theorem s4e_target_pair (n : ℕ) :
    IsWeaklyRegular (T₂.complex.X n) [h, (p.val : S)] := by
  let M := T₂.data.completedModule
  have hh : IsSMulRegular M h :=
    (isSMulRegular_algebraMap_iff P[T₂.vars]).mp (T₂.data.completed_regular T₂.regular)
  obtain ⟨ρ, -, hk, -⟩ := T₂.data.completed_special T₂.regular
  have hp := s4e_pd_regular p T₂.data.classicalEnvelope.object.dividedPowers
    (s4e_classical_regular p T₂)
  have div (x y : M) (he : h • y = (p.val : S) • x) : ∃ z : M, x = h • z := by
    have hu : ρ (h • y) = 0 := (hk _).mpr ⟨y, (IsScalarTower.algebraMap_smul P[T₂.vars] h y).symm⟩
    rw [he, Nat.cast_smul_eq_nsmul, map_nsmul] at hu
    obtain ⟨z, hz⟩ := (hk x).mp (hp (hu.trans (smul_zero _).symm))
    exact ⟨z, hz.trans (IsScalarTower.algebraMap_smul P[T₂.vars] h z)⟩
  suffices IsWeaklyRegular ((Fin n ↪o Fin T₂.vars) → M) [h, (p.val : S)] from this
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, TauCeti.isSMulRegular_quotSMulTop_iff]
  refine ⟨IsSMulRegular.pi fun _ ↦ hh, fun x y he ↦ ?_⟩
  choose z hz using fun j ↦ div (x j) (y j) (congrFun he j)
  exact ⟨z, Submodule.mem_top, (funext hz).symm⟩

private theorem s4e_chart_pair (g₂ : Chart S R₂ d₂) (n : ℕ) :
    IsWeaklyRegular (g₂.complex.X n) [h, (p.val : S)] := by
  let H := AdicCompletion (hIdeal R₂) R₂
  have := g₂.smooth
  have : IsNoetherianRing R₂ := Algebra.FiniteType.isNoetherianRing S R₂
  have : Module.Flat S H := Module.Flat.trans S R₂ H
  have hr : IsWeaklyRegular H [h, (p.val : S)] :=
    (isWeaklyRegular_map_algebraMap_iff H H _).mp (FramedCompletion.base_regular p).of_flat
  suffices IsWeaklyRegular ((Fin n ↪o Fin d₂) → H) [h, (p.val : S)] from this
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff] at hr ⊢
  refine ⟨IsSMulRegular.pi fun _ ↦ hr.1, fun x y he ↦ ?_⟩
  choose z _ hz using fun j ↦ hr.2 (x j) (y j) (congrFun he j)
  exact ⟨z, Submodule.mem_top, funext hz⟩

variable {M N : ModuleCat.{0} S}

private theorem s4e_mod_regular (hr : IsWeaklyRegular M [h, (p.val : S)]) (n : ℕ) :
    IsSMulRegular (M ⧸ (Ih ^ n • ⊤ : Submodule S M)) (p.val : S) := by
  suffices IsSMulRegular (M ⧸ (Ideal.span {h} ^ n • ⊤ : Submodule S M)) (p.val : S) from this
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow n 1

private theorem s4e_hat_regular (hr : IsWeaklyRegular M [h, (p.val : S)]) :
    IsSMulRegular (AdicCompletion Ih M) (p.val : Sh) := by
  have h₁ := AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient (s4e_mod_regular p hr)
  simpa only [map_natCast] using (isSMulRegular_algebraMap_iff Sh).mpr h₁

/-- First complete at h, then at p over the completed base. Regularity modulo each h-power
identifies the result with joint completion, compatibly with the original coefficients. -/
private theorem s4e_double (hr : IsWeaklyRegular M [h, (p.val : S)])
    (J : Ideal Sh) (hJ : (Ideal.span {(p.val : S)}).map (algebraMap S Sh) = J) :
    ∃ e : AdicCompletion (phIdeal p S) M ≃ₗ[S] AdicCompletion J (AdicCompletion Ih M),
      ∀ x : M, e (AdicCompletion.of _ _ x) = AdicCompletion.of J _ (AdicCompletion.of Ih M x) := by
  subst J
  rw [phIdeal, Algebra.algebraMap_self_apply, Ideal.span_insert]
  let u := AdicCompletion.iteratedEquivSup M (s4e_mod_regular p hr)
  refine ⟨u.symm.trans (AdicCompletion.mapAlgebraMapLinearEquiv _ Sh _), fun x ↦ ?_⟩
  have hu : u (AdicCompletion.of (Ideal.span {(p.val : S)}) _ (AdicCompletion.of Ih M x)) =
      AdicCompletion.of _ M x := by
    rw [AdicCompletion.iteratedEquivSup_apply, AdicCompletion.iteratedToSup_of_of]
  exact (congrArg (AdicCompletion.mapAlgebraMapLinearEquiv _ Sh _)
    (u.symm_apply_eq.mpr hu.symm)).trans (AdicCompletion.mapAlgebraMapLinearEquiv_of _ _ _ _)

local notation "Jp" => Ideal.span (Set.singleton (p.val : Sh))
local notation "iter" => ADII.ToricPresentation.hCompletion ⋙ modulePrimeCompletion p

private def s4e_equiv (hr : IsWeaklyRegular M [h, (p.val : S)]) :
    AdicCompletion (phIdeal p S) M ≃ₗ[S] AdicCompletion Jp (AdicCompletion Ih M) :=
  (s4e_double p hr Jp (by rw [Ideal.map_span, Set.image_singleton, map_natCast]; rfl)).choose

private theorem s4e_equiv_of (hr : IsWeaklyRegular M [h, (p.val : S)]) (x : M) :
    s4e_equiv p hr (AdicCompletion.of _ _ x) =
      AdicCompletion.of Jp _ (AdicCompletion.of Ih M x) :=
  (s4e_double p hr Jp (by rw [Ideal.map_span, Set.image_singleton, map_natCast]; rfl)).choose_spec x

private def s4e_compare (hr : IsWeaklyRegular M [h, (p.val : S)]) :
    (resJ).obj ((phCompletion p).obj M) ⟶ (resP).obj ((iter).obj M) :=
  ModuleCat.ofHom (X := (resJ).obj ((phCompletion p).obj M)) (Y := (resP).obj ((iter).obj M))
    { toFun := s4e_equiv p hr
      map_add' := map_add (s4e_equiv p hr)
      map_smul' := fun r x ↦
        (congrArg (s4e_equiv p hr) (IsScalarTower.algebraMap_smul
          (M := AdicCompletion (phIdeal p S) M) (AdicCompletion (phIdeal p S) S) r x)).trans
            (((s4e_equiv p hr).map_smul r x).trans
            (IsScalarTower.algebraMap_smul (M := AdicCompletion Jp (AdicCompletion Ih M))
              Sh r (s4e_equiv p hr x)).symm) }

/-- Both maps on the completions agree on the dense image of the original module. -/
private theorem s4e_compare_natural (f : M ⟶ N)
    (hm : IsWeaklyRegular M [h, (p.val : S)]) (hn : IsWeaklyRegular N [h, (p.val : S)]) :
    (resJ).map ((phCompletion p).map f) ≫ s4e_compare p hn =
      s4e_compare p hm ≫ (resP).map ((iter).map f) := by
  let F := (AdicCompletion.map (phIdeal p S) f.hom).restrictScalars S
  let G := ((AdicCompletion.map Jp (AdicCompletion.map Ih f.hom)).restrictScalars Sh).restrictScalars S
  have hfg := (phIdeal p S).fg_of_isNoetherianRing
  have : IsAdicComplete (phIdeal p S) (AdicCompletion (phIdeal p S) N) :=
    AdicCompletion.isAdicComplete hfg
  have : IsAdicComplete (phIdeal p S) (AdicCompletion Jp (AdicCompletion Ih N)) :=
    IsAdicComplete.of_linearEquiv (s4e_equiv p hn)
  have hnat := AdicCompletion.linearMap_ext_of hfg ((s4e_equiv p hn).toLinearMap.comp F)
    (G.comp (s4e_equiv p hm).toLinearMap) (fun x ↦ by
      have hF := AdicCompletion.map_of (phIdeal p S) f.hom x
      have hG := (AdicCompletion.map_of Jp (AdicCompletion.map Ih f.hom)
        (AdicCompletion.of Ih M x)).trans
          (congrArg (AdicCompletion.of Jp _) (AdicCompletion.map_of Ih f.hom x))
      exact ((congrArg (s4e_equiv p hn) hF).trans (s4e_equiv_of p hn (f.hom x))).trans
        ((congrArg G (s4e_equiv_of p hm x)).trans hG).symm)
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun hnat x)

local notation "jointC" => JC ⋙ Functor.mapHomologicalComplex resJ (ComplexShape.up ℕ)
local notation "iterC" => HC ⋙ PC ⋙ Functor.mapHomologicalComplex resP (ComplexShape.up ℕ)

private def s4e_comparison (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hK : ∀ n, IsWeaklyRegular (K.X n) [h, (p.val : S)]) :
    (jointC).obj K ⟶ (iterC).obj K where
  f i := s4e_compare p (hK i)
  comm' i j _ := (s4e_compare_natural p (K.d i j) (hK i) (hK j)).symm

private theorem s4e_comparison_iso (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hK : ∀ n, IsWeaklyRegular (K.X n) [h, (p.val : S)]) :
    IsIso (s4e_comparison p K hK) := by
  have hc (i : ℕ) : IsIso ((s4e_comparison p K hK).f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (s4e_equiv p (hK i)).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Check the quasi-isomorphism after restriction of scalars to S. The iterated model
allows us to use preservation of quasi-isomorphisms under principal completion. -/
private theorem s4e_joint_quasiIso {K L : CochainComplex (ModuleCat.{0} S) ℕ} (f : K ⟶ L)
    (hK : ∀ n, IsWeaklyRegular (K.X n) [h, (p.val : S)])
    (hL : ∀ n, IsWeaklyRegular (L.X n) [h, (p.val : S)])
    (hf : IsIso (overHat.map f)) : IsIso ((overAp p).map f) := by
  have hh : QuasiIso ((HC).map f) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
      ((DerivedCategory.isIso_Q_map_iff_quasiIso (φ := _)).mp hf)
  have hp := AffineCompletion.quasiIso p ((HC).map f)
    (fun n ↦ s4e_hat_regular p (hK n)) (fun n ↦ s4e_hat_regular p (hL n)) hh
  have hi : QuasiIso ((iterC).map f) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (resP)).mpr hp
  have hu := s4e_comparison_iso p K hK
  have hv := s4e_comparison_iso p L hL
  have hs : (jointC).map f ≫ s4e_comparison p L hL = s4e_comparison p K hK ≫ (iterC).map f :=
    HomologicalComplex.hom_ext _ _ fun i ↦ s4e_compare_natural p (f.f i) (hK i) (hL i)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso (φ :=
    HomologicalComplex.extendMap ((JC).map f) ComplexShape.embeddingUpNat)).mpr
  apply (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology ((JC).map f) (resJ)).mp
  suffices QuasiIso ((jointC).map f) from this
  rw [← quasiIso_iff_comp_right _ (s4e_comparison p L hL), hs]
  infer_instance

end JointCompletion

/-- Paper: Complete Proposition A.4.1.11, p. 510. The target comparison `j₂` of Proposition 3.4.6 remains
invertible after `(p, h)`-completion. -/
theorem isIso_overAp_j : IsIso ((overAp p).map T₂.j) := by
  exact s4e_joint_quasiIso p T₂.j (s4e_chart_pair p g₂) (s4e_target_pair p T₂) T₂.isIso_j

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.16). The `(p, h)`-completion `(f*_int)_p` of the
integral pullback (3.4.13), `j₂⁻¹ k₂ J(Φ) ℓ₁`, for a parameter lift `l` into a framed presentation
`U` of `R₂` at the same chart.
Deviation: the derived `(p, h)`-completion of the morphism `f*_int` of `D(Ŝ)` is computed on the
representing roof by termwise completion, as for `overAp`. -/
@[expose] def completedPullback (U : FramedPresentation g₂)
    (l : ParameterLift T₁.toPolynomialPresentation U.toPolynomialPresentation f) :
    (overAp p).obj g₁.complex ⟶ (overAp p).obj g₂.complex :=
  letI := isIso_overAp_j p U
  (overAp p).map (T₁.ell ≫ l.map ≫ U.k) ≫ inv ((overAp p).map U.j)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.15). The source endpoint `j₁^E`: the section
determined by the étale coordinates on `R₁` followed by the inclusion of its presentation in the
graph. -/
@[expose] def sourceEndpoint : g₁.complex ⟶ completeComplex p (graphIdeal p T₁ T₂ f) :=
  jComplete p T₁ (Fin.castAddOrderEmb T₂.vars) (graphIdeal p T₁ T₂ f) (graph_source_mem p T₂ T₁ f)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.15). The target endpoint `j₂^E`. -/
@[expose] def targetEndpoint : g₂.complex ⟶ completeComplex p (graphIdeal p T₁ T₂ f) :=
  jComplete p T₂ (Fin.natAddOrderEmb T₁.vars) (graphIdeal p T₁ T₂ f) (graph_target_mem p T₂ T₁ f)

/-- Paper: Complete Proposition A.4.1.11, p. 510. By Lemma 4.1.9 the target section `j₂^E` is invertible in
`D(A_p)`. -/
theorem isIso_targetEndpoint : IsIso ((overAp p).map (targetEndpoint p T₁ T₂ f)) :=
  quasiIso_jComplete_graph p T₂ T₁ f

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.16). In `D(A_p)`,
`(f*_int)_p = (j₂^E)⁻¹ j₁^E : (L₁)_p → (L₂)_p`, for every framed presentation `T₁'` of `R₁`
at `g₁`, every framed presentation `U` of `R₂` at `g₂`, and every parameter lift `l`
representing `f*_int`. With `R₁ = R₂` and `f` the identity this includes the change of
étale coordinates. -/
theorem completedPullback_eq (T₁' : FramedPresentation g₁) (U : FramedPresentation g₂)
    (l : ParameterLift T₁'.toPolynomialPresentation U.toPolynomialPresentation f) :
    letI := isIso_targetEndpoint p T₁ T₂ f
    completedPullback p T₁' f U l =
      (overAp p).map (sourceEndpoint p T₁ T₂ f) ≫ inv ((overAp p).map (targetEndpoint p T₁ T₂ f)) := by
  sorry

/-! ### Detecting equality of maps out of a jointly completed chart

Compare scalar extension with joint completion by their effect modulo the regular pair.
The transpose argument of ToricNerve applies here with density modulo both parameters. -/

section Detection

open ADII.Scholze HomologicalComplex RingTheory.Sequence
open scoped Pointwise
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "upN" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Ih" => Ideal.span (Set.singleton h)

section Transpose
open ModuleCat ADII.Scholze.PrimeAction
variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (t a : R)
local notation "ExtB" => extendScalars f
local notation "inclB" => Adjunction.unit (extendRestrictScalarsAdj f)

private theorem s4e_regular_extend (hf : f.Flat) (M : ModuleCat.{0} R) (hM : PairRegular t a M) :
    PairRegular (f t) (f a) ((ExtB).obj M) := by
  let := f.toAlgebra
  have : Module.Flat R A := hf
  have hr : IsWeaklyRegular M [t, a] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
      TauCeti.isSMulRegular_quotSMulTop_iff]
    refine ⟨hM.regular, fun x y he => ?_⟩
    obtain ⟨z, hz⟩ := hM.cancel x y he.symm
    exact ⟨z, Submodule.mem_top, hz.symm⟩
  have he : IsWeaklyRegular (A ⊗[R] M) [f t, f a] :=
    hr.of_flat_of_isBaseChange (TensorProduct.isBaseChange R M A)
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff] at he
  refine ⟨he.1, fun x y h => ?_⟩
  obtain ⟨z, _, hz⟩ := he.2 x y h.symm
  exact ⟨z, hz.symm⟩

private def s4e_inc (M : ModuleCat.{0} R) (m : M) : (ExtB).obj M :=
  (inclB).app M m

private theorem s4e_inc_add (M : ModuleCat.{0} R) (x y : M) :
    s4e_inc f M (x + y) = s4e_inc f M x + s4e_inc f M y := map_add ((inclB).app M).hom x y

private theorem s4e_inc_smul (M : ModuleCat.{0} R) (s : R) (x : M) :
    s4e_inc f M (s • x) = f s • s4e_inc f M x := map_smul ((inclB).app M).hom s x

private theorem s4e_dense_extend (hd : ∀ y : A, ∃ x b c, y = f x + (f t * b + f a * c))
    (M : ModuleCat.{0} R) (x : (ExtB).obj M) :
    ∃ (y : M) (b c : (ExtB).obj M), x = s4e_inc f M y + (f t • b + f a • c) := by
  let := f.toAlgebra
  induction (show A ⊗[R] M from x) using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨s, b, c, rfl⟩ := hd r
    refine ⟨s • m, b ⊗ₜ[R] m, c ⊗ₜ[R] m, ?_⟩
    change (f s + (f t * b + f a * c)) ⊗ₜ[R] m =
      (1 : A) ⊗ₜ[R] (s • m) + (f t • (b ⊗ₜ[R] m) + f a • (c ⊗ₜ[R] m))
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨m, b, c, hb⟩ := hx
    obtain ⟨n, u, v, hc⟩ := hy
    refine ⟨m+n, b+u, c+v,?_⟩
    erw [s4e_inc_add, smul_add, smul_add, hb, hc]
    abel

/-- If the adjoint is a comparison modulo the pair, so is the map from scalar extension. -/
private theorem s4e_transpose_pair (hf : f.Flat) (hd : ∀ y : A, ∃ x b c, y = f x + (f t * b + f a * c))
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} A} (g : (ExtB).obj M ⟶ N)
    (h : PairComparison t a ((extendRestrictScalarsAdj f).homEquiv M N g)) :
    PairComparison (f t) (f a) g := by
  refine ⟨s4e_regular_extend f t a hf M h.source, ⟨h.target.regular, h.target.cancel⟩, ?_, ?_⟩
  · intro y
    obtain ⟨x, b, c, e⟩ := h.lift y
    exact ⟨(inclB).app M x, b, c, e⟩
  · intro x b c e
    obtain ⟨m, z, w, rfl⟩ := s4e_dense_extend f t a hd M x
    have he : g (s4e_inc f M m) = f t • (b - g z) + f a • (c - g w) := by
      erw [map_add, map_add, map_smul, map_smul] at e
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← e, add_sub_cancel_right]
    obtain ⟨u, v, hm⟩ := h.reflect m (b - g z) (c - g w) he
    refine ⟨s4e_inc f M u + z, s4e_inc f M v + w, ?_⟩
    rw [hm, s4e_inc_add, s4e_inc_smul, s4e_inc_smul, smul_add, smul_add, add_add_add_comm]

end Transpose

variable (I : Ideal S)
local notation "B" => AdicCompletion I S
local notation "Res" => ModuleCat.restrictScalars (algebraMap S B)
local notation "E" => ModuleCat.extendScalars (algebraMap S B)
local notation "Qb" => Functor.comp
  (ComplexShape.Embedding.extendFunctor emb (ModuleCat B)) DerivedCategory.Q

private def s4e_baseCompletion : ModuleCat.{0} S ⥤ ModuleCat.{0} B where
  obj M := ModuleCat.of _ (AdicCompletion I M)
  map f := ModuleCat.ofHom (AdicCompletion.map I f.hom)
  map_id M := congrArg ModuleCat.ofHom (AdicCompletion.map_id I M)
  map_comp f g := congrArg ModuleCat.ofHom (AdicCompletion.map_comp I f.hom g.hom).symm

private instance s4e_baseZero : (s4e_baseCompletion I).PreservesZeroMorphisms where
  map_zero X Y := congrArg ModuleCat.ofHom (map_zero (AdicCompletion.map I (M := X) (N := Y)))

local notation "F" => Functor.mapHomologicalComplex (s4e_baseCompletion I) upN
local notation "FI" => F ⋙ Qb

private def s4e_underlying (M : ModuleCat.{0} S) :
    (ToricNerve.complete I).obj M ⟶ (Res).obj ((s4e_baseCompletion I).obj M) :=
  ModuleCat.ofHom (X := (ToricNerve.complete I).obj M) (Y := (Res).obj ((s4e_baseCompletion I).obj M))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul (M := AdicCompletion I M) B r x).symm }

private theorem s4e_derived_complete (K : CochainComplex (ModuleCat.{0} S) ℕ) :
    _root_.IsDerivedComplete (I.map (algebraMap S B)) ((FI).obj K) := by
  refine FramedCompletion.derived_of_terms (I.map (algebraMap S B)) ((F).obj K) fun n ↦ ?_
  have hc : IsAdicComplete (I.map (algebraMap S B)) (AdicCompletion I (K.X n)) :=
    (IsAdicComplete.map_algebraMap_iff I («S» := B) (AdicCompletion I (K.X n))).mpr
      (AdicCompletion.isAdicComplete I.fg_of_isNoetherianRing)
  exact hc

private theorem s4e_pair_complete {M : ModuleCat.{0} S} {t a : S}
    (hr : IsWeaklyRegular M [t, a]) (ha : IsSMulRegular M a)
    (hc : IsAdicComplete (Ideal.span {t}) M) :
    PrimeAction.PairRegular t a ((ToricNerve.complete (Ideal.span {t, a})).obj M) := by
  have hs : Ideal.span {t, a} = Ideal.span {a} ⊔ Ideal.span {t} := by
    rw [Ideal.span_insert, sup_comm]
  rw [hs]
  let e := (AdicCompletion.congr (Ideal.span {a})
    (AdicCompletion.ofLinearEquiv (Ideal.span {t}) M)).restrictScalars S
  have hp (n : ℕ) : IsSMulRegular (M ⧸ (Ideal.span {t} ^ n • ⊤ : Submodule S M)) a := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow n 1
  let u := e.trans (AdicCompletion.iteratedEquivSup M hp)
  exact ToricNerve.regular_iso t a u.toModuleIso.symm (FramedCompletion.completed_pair_regular hr ha)

private def s4e_coreUnit : 𝟭 (ModuleCat.{0} S) ⟶ s4e_baseCompletion I ⋙ Res where
  app M := (ToricNerve.unit I).app M ≫ s4e_underlying I M
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (AdicCompletion.map_of I f.hom x).symm)

private def s4e_baseUnit : E ⟶ s4e_baseCompletion I where
  app M := ((ModuleCat.extendRestrictScalarsAdj (algebraMap S B)).homEquiv M
    ((s4e_baseCompletion I).obj M)).symm ((s4e_coreUnit I).app M)
  naturality M N f :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap S B)).homEquiv_naturality_right_square f
      ((s4e_coreUnit I).app N) ((s4e_coreUnit I).app M) ((s4e_baseCompletion I).map f)
      ((s4e_coreUnit I).naturality f)

private theorem s4e_dense_pair {t a : S} (hI : I = Ideal.span {t, a}) (y : B) :
    ∃ x b c, y = algebraMap S B x + (algebraMap S B t * b + algebraMap S B a * c) := by
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow I.fg_of_isNoetherianRing 1 y
  have hm : I.map (algebraMap S B) =
      Ideal.span {algebraMap S B t} ⊔ Ideal.span {algebraMap S B a} := by
    exact (congrArg (Ideal.map (algebraMap S B)) hI).trans (by
      rw [Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
        Set.image_singleton, Set.image_singleton])
  rw [pow_one, hm] at hx
  obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hc
  exact ⟨x, b, c, sub_eq_iff_eq_add'.mp he.symm⟩

private theorem s4e_baseUnit_pair {t a : S} (hI : I = Ideal.span {t, a})
    (M : ModuleCat.{0} S) (hr : IsWeaklyRegular M [t, a]) (ha : IsSMulRegular M a)
    (hc : IsAdicComplete (Ideal.span {t}) M) :
    PrimeAction.PairComparison (algebraMap S B t) (algebraMap S B a) ((s4e_baseUnit I).app M) := by
  refine s4e_transpose_pair _ _ _
    (RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian I))
    (s4e_dense_pair I hI) (M := M) (N := (s4e_baseCompletion I).obj M) _ ?_
  have he : (ModuleCat.extendRestrictScalarsAdj (algebraMap S B)).homEquiv M _
      ((s4e_baseUnit I).app M) = (s4e_coreUnit I).app M := Equiv.apply_symm_apply _ _
  rw [he]
  have hi : IsIso (s4e_underlying I M) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  refine ToricNerve.pair_post t a ((ToricNerve.unit I).app M) (asIso (s4e_underlying I M)) ?_
  subst I
  exact ToricNerve.unit_pair t a M (FramedCompletion.unit_comparison hr ha).source
    (s4e_pair_complete hr ha hc)

/-- The target is derived complete. Thus it suffices to test on the scalar extension
of the original source complex by the universal property of joint completion. -/
private theorem s4e_baseUnit_inj {t a : S} (hI : I = Ideal.span {t, a})
    {K L : CochainComplex (ModuleCat.{0} S) ℕ}
    (hr : ∀ n, IsWeaklyRegular (K.X n) [t, a]) (ha : ∀ n, IsSMulRegular (K.X n) a)
    (hc : ∀ n, IsAdicComplete (Ideal.span {t}) (K.X n))
    {x y : (FI).obj K ⟶ (FI).obj L}
    (he : (Qb).map (((s4e_baseUnit I).mapHomologicalComplex upN).app K) ≫ x =
      (Qb).map (((s4e_baseUnit I).mapHomologicalComplex upN).app K) ≫ y) : x = y := by
  have hL := s4e_derived_complete I L
  have hm : I.map (algebraMap S B) = Ideal.span {algebraMap S B t, algebraMap S B a} := by
    exact (congrArg (Ideal.map (algebraMap S B)) hI).trans (by
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton])
  rw [hm] at hL
  exact (PrimeAction.universal_joint _ _ (((s4e_baseUnit I).mapHomologicalComplex upN).app K)
    (fun n ↦ s4e_baseUnit_pair I hI _ (hr n) (ha n) (hc n)) _ hL).injective he

private theorem s4e_complete_pi_of {ι : Type} [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)] (hm : ∀ i, IsAdicComplete Ih (M i)) : IsAdicComplete Ih (∀ i, M i) := by
  classical
  let := Fintype.ofFinite ι
  let e₀ := AdicCompletion.piEquivOfFintype Ih M
  have he (x : ∀ i, M i) (i : ι) : e₀ (AdicCompletion.of Ih (∀ i, M i) x) i =
      AdicCompletion.of Ih (M i) (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of Ih (LinearMap.proj i : (∀ i, M i) →ₗ[S] M i) x
  apply (AdicCompletion.of_bijective_iff (I := Ih) (M := ∀ i, M i)).1
  constructor
  · intro x y hxy
    funext i
    apply ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).1
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i ↦
      ((AdicCompletion.of_bijective_iff (I := Ih) (M := M i)).2 (hm i)).2 (e₀ y i)
    exact ⟨x, e₀.injective (funext fun i ↦ (he x i).trans (hx i))⟩

private theorem s4e_chart_complete (g₂ : Chart S R₂ d₂) (n : ℕ) :
    IsAdicComplete Ih (g₂.complex.X n) := by
  refine s4e_complete_pi_of (fun _ : Fin n ↪o Fin d₂ ↦ AdicCompletion (hIdeal R₂) R₂) fun _ ↦ ?_
  have hI : Ideal.map (algebraMap S R₂) Ih = hIdeal R₂ := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  refine (IsAdicComplete.map_algebraMap_iff Ih («S» := R₂) (AdicCompletion (hIdeal R₂) R₂)).mp ?_
  rw [hI]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem s4e_chart_prime (g₂ : Chart S R₂ d₂) (n : ℕ) :
    IsSMulRegular (g₂.complex.X n) (p.val : S) := by
  let H := AdicCompletion (hIdeal R₂) R₂
  have := g₂.smooth
  have : IsNoetherianRing R₂ := Algebra.FiniteType.isNoetherianRing S R₂
  have : Module.Flat S H := Module.Flat.trans S R₂ H
  have hp : IsSMulRegular H (p.val : S) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero
      (Nat.cast_ne_zero.mpr p.property.ne_zero))
  suffices IsSMulRegular ((Fin n ↪o Fin d₂) → H) (p.val : S) from this
  exact IsSMulRegular.pi fun _ ↦ hp

end Detection

/-! ### Transporting commutative squares of roofs

Restrict from the h-completed base, using completeness of the bottom right chart.
Then extend scalars to the jointly completed base and test on the top left chart. -/

section RoofTransport

open HomologicalComplex CategoryTheory.Limits
local notation "upN" => ComplexShape.up ℕ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Qn(" A ")" => Functor.comp
  (ComplexShape.Embedding.extendFunctor emb (ModuleCat A)) DerivedCategory.Q

/-- An exact change of scalars commutes with extension by zero and localization. -/
private def s4e_exchange {A B : Type} [CommRing A] [CommRing B]
    (H : ModuleCat.{0} A ⥤ ModuleCat.{0} B) [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (Qn(A) ⋙ H.mapDerivedCategory) ≅ (H.mapHomologicalComplex upN ⋙ Qn(B)) :=
  NatIso.ofComponents (fun K ↦
    H.mapDerivedCategoryFactors.app (K.extend emb) ≪≫
      DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso H K emb).symm) (by
    intro K L v
    let Q := DerivedCategory.Q (C := ModuleCat.{0} B)
    suffices H.mapDerivedCategory.map (DerivedCategory.Q.map (extendMap v emb)) ≫
        H.mapDerivedCategoryFactors.hom.app (L.extend emb) ≫
          Q.map (mapHomologicalComplexExtendIso H L emb).inv =
        (H.mapDerivedCategoryFactors.hom.app (K.extend emb) ≫
          Q.map (mapHomologicalComplexExtendIso H K emb).inv) ≫
          Q.map (extendMap ((H.mapHomologicalComplex upN).map v) emb) from this
    rw [← Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality, Category.assoc,
      Category.assoc, ← Q.map_comp, ← Q.map_comp, mapHomologicalComplexExtendIso_inv_naturality])

section Squares

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D']
    (F G : C ⥤ D) (η : F ⟶ G) {X Y X' Y' Z Z' : C} (a : X ⟶ Z) (j : Y ⟶ Z)
    (v : X ⟶ X') (u : Y ⟶ Y') (b : X' ⟶ Z') (k : Y' ⟶ Z')

/-- The two horizontal arrows are roofs with denominators j and k. -/
private def s4e_square [IsIso (F.map j)] [IsIso (F.map k)] : Prop :=
  (F.map a ≫ inv (F.map j)) ≫ F.map u = F.map v ≫ F.map b ≫ inv (F.map k)

private theorem s4e_square_map [IsIso (F.map j)] [IsIso (F.map k)] (H : D ⥤ D')
    [IsIso ((F ⋙ H).map j)] [IsIso ((F ⋙ H).map k)]
    (hs : s4e_square F a j v u b k) : s4e_square (F ⋙ H) a j v u b k := by
  dsimp only [s4e_square] at hs ⊢
  simpa only [Functor.comp_map, Functor.map_comp, Functor.map_inv] using congrArg H.map hs

@[reassoc] private theorem s4e_inv_nat [IsIso (F.map j)] [IsIso (G.map j)] :
    inv (F.map j) ≫ η.app Y = η.app Z ≫ inv (G.map j) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, η.naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

private theorem s4e_square_nat [IsIso (F.map j)] [IsIso (F.map k)]
    [IsIso (G.map j)] [IsIso (G.map k)] :
    (((F.map a ≫ inv (F.map j)) ≫ F.map u) ≫ η.app Y' =
      (F.map v ≫ F.map b ≫ inv (F.map k)) ≫ η.app Y') ↔
    (η.app X ≫ (G.map a ≫ inv (G.map j)) ≫ G.map u =
      η.app X ≫ G.map v ≫ G.map b ≫ inv (G.map k)) := by
  simp only [Category.assoc, η.naturality, η.naturality_assoc,
    s4e_inv_nat_assoc F G η j, s4e_inv_nat F G η k]

private theorem s4e_square_back [IsIso (F.map j)] [IsIso (F.map k)]
    [IsIso (G.map j)] [IsIso (G.map k)] (hm : Mono (η.app Y'))
    (hs : s4e_square G a j v u b k) : s4e_square F a j v u b k :=
  (cancel_mono (η.app Y')).mp ((s4e_square_nat F G η a j v u b k).mpr
    (congrArg (η.app X ≫ ·) hs))

private theorem s4e_square_fwd [IsIso (F.map j)] [IsIso (F.map k)]
    [IsIso (G.map j)] [IsIso (G.map k)]
    (hi : ∀ x y : G.obj X ⟶ G.obj Y', η.app X ≫ x = η.app X ≫ y → x = y)
    (hs : s4e_square F a j v u b k) : s4e_square G a j v u b k :=
  hi _ _ ((s4e_square_nat F G η a j v u b k).mp (congrArg (· ≫ η.app Y') hs))

end Squares

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "QS" => Qn(S)
local notation "Sh" => AdicCompletion Ih S
local notation "Rh" => ModuleCat.restrictScalars (algebraMap S Sh)
local notation "hC" => Functor.mapHomologicalComplex (s4e_baseCompletion Ih) upN
local notation "Cp(" I ")" => Functor.mapHomologicalComplex (s4e_baseCompletion I) upN ⋙
  Qn(AdicCompletion I S)
local notation "CS" => CochainComplex (ModuleCat S) ℕ

private def s4e_hatUnit : QS ⟶ (Cp(Ih) ⋙ (Rh).mapDerivedCategory) :=
  Functor.whiskerRight ((s4e_coreUnit Ih).mapHomologicalComplex upN) (QS) ≫
    Functor.whiskerLeft (hC) (s4e_exchange Rh).inv

private theorem s4e_hatUnit_iso (K : CS) (hc : ∀ n, IsAdicComplete Ih (K.X n)) :
    IsIso (s4e_hatUnit.app K) := by
  let m := ((s4e_coreUnit Ih).mapHomologicalComplex upN).app K
  have h (i : ℕ) : IsIso (m.f i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ((AdicCompletion.of_bijective_iff (I := Ih) (M := K.X i)).mpr (hc i))
  have : IsIso m := HomologicalComplex.Hom.isIso_of_components _
  suffices IsIso ((QS).map m ≫ (s4e_exchange Rh).inv.app ((hC).obj K)) from this
  infer_instance

variable {X Y X' Y' Z Z' : CS} (a : X ⟶ Z) (j : Y ⟶ Z)
    (v : X ⟶ X') (u : Y ⟶ Y') (b : X' ⟶ Z') (k : Y' ⟶ Z')

private theorem s4e_square_underlying [IsIso ((QS).map j)] [IsIso ((QS).map k)]
    [IsIso ((Cp(Ih)).map j)] [IsIso ((Cp(Ih)).map k)]
    (hc : ∀ n, IsAdicComplete Ih (Y'.X n))
    (hs : s4e_square (Cp(Ih)) a j v u b k) : s4e_square (QS) a j v u b k := by
  have := s4e_hatUnit_iso Y' hc
  have : IsIso ((Cp(Ih) ⋙ (Rh).mapDerivedCategory).map j) :=
    (Rh).mapDerivedCategory.map_isIso ((Cp(Ih)).map j)
  have : IsIso ((Cp(Ih) ⋙ (Rh).mapDerivedCategory).map k) :=
    (Rh).mapDerivedCategory.map_isIso ((Cp(Ih)).map k)
  exact s4e_square_back _ _ s4e_hatUnit a j v u b k (by infer_instance)
    (s4e_square_map _ a j v u b k (Rh).mapDerivedCategory hs)

section Joint
open RingTheory.Sequence
variable (I : Ideal S)
local notation "B" => AdicCompletion I S
local notation "E" => ModuleCat.extendScalars (algebraMap S B)

private theorem s4e_square_complete [IsIso ((QS).map j)] [IsIso ((QS).map k)]
    [IsIso ((Cp(I)).map j)] [IsIso ((Cp(I)).map k)] {t r : S} (hI : I = Ideal.span {t, r})
    (hr : ∀ n, IsWeaklyRegular (X.X n) [t, r]) (ha : ∀ n, IsSMulRegular (X.X n) r)
    (hc : ∀ n, IsAdicComplete (Ideal.span {t}) (X.X n))
    (hs : s4e_square (QS) a j v u b k) : s4e_square (Cp(I)) a j v u b k := by
  let hf : (algebraMap S B).Flat := RingHom.flat_algebraMap_iff.mpr
    (AdicCompletion.flat_of_isNoetherian I)
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (E).Additive := (ModuleCat.extendRestrictScalarsAdj (algebraMap S B)).left_adjoint_additive
  have : IsIso ((QS ⋙ (E).mapDerivedCategory).map j) := (E).mapDerivedCategory.map_isIso ((QS).map j)
  have : IsIso ((QS ⋙ (E).mapDerivedCategory).map k) := (E).mapDerivedCategory.map_isIso ((QS).map k)
  let η : (QS ⋙ (E).mapDerivedCategory) ⟶ Cp(I) :=
    (s4e_exchange E).hom ≫
      Functor.whiskerRight ((s4e_baseUnit I).mapHomologicalComplex upN) (Qn(B))
  refine s4e_square_fwd _ _ η a j v u b k ?_
    (s4e_square_map _ a j v u b k (E).mapDerivedCategory hs)
  intro x y he
  apply s4e_baseUnit_inj I hI hr ha hc
  apply (cancel_epi ((s4e_exchange E).hom.app X)).mp
  rw [← Category.assoc, ← Category.assoc]
  exact he

end Joint

private theorem s4e_Q_iso {K L : CS} (m : K ⟶ L) (hm : QuasiIso m) :
    IsIso ((QS).map m) := by
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap m emb)).mpr
    ((quasiIso_extendMap_iff m emb).mpr hm)

/-- Transfer an equality over the h-completed base between two composites of roofs
and restrictions. Only the two outside vertices need to be chart complexes. -/
private theorem s4e_square_transfer (g₁ : Chart S R₁ d₁) (g₂ : Chart S R₂ d₂)
    {U V W Z : CS} (a : g₁.complex ⟶ W) (j : U ⟶ W) (v : g₁.complex ⟶ V)
    (u : U ⟶ g₂.complex) (b : V ⟶ Z) (k : g₂.complex ⟶ Z)
    [IsIso (overHat.map j)] [IsIso (overHat.map k)]
    [IsIso ((overAp p).map j)] [IsIso ((overAp p).map k)]
    (hj : QuasiIso j) (hk : QuasiIso k)
    (hs : s4e_square overHat a j v u b k) : s4e_square (overAp p) a j v u b k := by
  have := s4e_Q_iso j hj
  have := s4e_Q_iso k hk
  have : IsIso ((Cp(Ih)).map j) := inferInstanceAs (IsIso (overHat.map j))
  have : IsIso ((Cp(Ih)).map k) := inferInstanceAs (IsIso (overHat.map k))
  have : IsIso ((Cp(phIdeal p S)).map j) := inferInstanceAs (IsIso ((overAp p).map j))
  have : IsIso ((Cp(phIdeal p S)).map k) := inferInstanceAs (IsIso ((overAp p).map k))
  have hI : phIdeal p S = Ideal.span {h, (p.val : S)} := by
    rw [phIdeal, Algebra.algebraMap_self_apply, Set.pair_comm]
  exact s4e_square_complete a j v u b k _ hI (s4e_chart_pair p g₁) (s4e_chart_prime p g₁)
    (s4e_chart_complete g₁) (s4e_square_underlying a j v u b k (s4e_chart_complete g₂) hs)

private theorem s4e_pullback_transfer {R₃ R₄ : Type} [CommRing R₃] [Algebra S R₃]
    [CommRing R₄] [Algebra S R₄] {d₃ d₄ : ℕ} {g₃ : Chart S R₃ d₃} {g₄ : Chart S R₄ d₄}
    (U : FramedPresentation g₂) (l : ParameterLift T₁.toPolynomialPresentation U.toPolynomialPresentation f)
    (f' : R₃ →ₐ[S] R₄) (T' : FramedPresentation g₃) (U' : FramedPresentation g₄)
    (l' : ParameterLift T'.toPolynomialPresentation U'.toPolynomialPresentation f')
    (v : g₁.complex ⟶ g₃.complex) (u : g₂.complex ⟶ g₄.complex)
    (hs : T₁.pullback U l ≫ overHat.map u = overHat.map v ≫ T'.pullback U' l') :
    completedPullback p T₁ f U l ≫ (overAp p).map u =
      (overAp p).map v ≫ completedPullback p T' f' U' l' := by
  have := U.isIso_j
  have := U'.isIso_j
  have := isIso_overAp_j p U
  have := isIso_overAp_j p U'
  exact s4e_square_transfer p g₁ g₄ (T₁.ell ≫ l.map ≫ U.k) U.j v u
    (T'.ell ≫ l'.map ≫ U'.k) U'.j U.quasiIso_j U'.quasiIso_j hs

private theorem s4e_chart_square {X Y X' Y' : AffineChart} (φ : X.ring →ₐ[S] Y.ring)
    (ψ : X'.ring →ₐ[S] Y'.ring) (w : X.ring →ₐ[S] X'.ring) (z : Y.ring →ₐ[S] Y'.ring)
    (he : ψ.comp w = z.comp φ)
    {α : X.object ⟶ Y.object} {β : X'.object ⟶ Y'.object}
    {v : X.object ⟶ X'.object} {u : Y.object ⟶ Y'.object}
    (hα : AffineChart.map (X := X) (Y := Y) φ = α)
    (hβ : AffineChart.map (X := X') (Y := Y') ψ = β)
    (hv : AffineChart.map (X := X) (Y := X') w = v)
    (hu : AffineChart.map (X := Y) (Y := Y') z = u) : α ≫ u = v ≫ β := by
  rw [← hα, ← hβ, ← hv, ← hu, ← AffineChart.map_comp, ← AffineChart.map_comp, he]

end RoofTransport

/-- Paper: Complete Proposition A.4.1.11, p. 510. "The comparisons commute with inherited étale
restriction": for étale maps `u₁ : R₁ → R₁'`, `u₂ : R₂ → R₂'` and `f' : R₁' → R₂'` with
`f' ∘ u₁ = u₂ ∘ f`, the `(p, h)`-completed pullbacks of `f` at the charts `g₁, g₂` and of `f'` at
the inherited charts `u₁ ∘ g₁, u₂ ∘ g₂` (Definition A.3.5.4) commute with the restrictions
`ρ_{u₁}`, `ρ_{u₂}` (A.3.5.2): `(f*_int)_p ≫ (ρ_{u₂})_p = (ρ_{u₁})_p ≫ (f'*_int)_p` in `D(A_p)`.
The two pullbacks are computed from independently chosen framed presentations and parameter
lifts, which is allowed since `completedPullback` does not depend on them
(`completedPullback_eq`). -/
theorem completedPullback_restriction {R₁' R₂' : Type} [CommRing R₁'] [Algebra S R₁']
    [CommRing R₂'] [Algebra S R₂'] (u₁ : R₁ →ₐ[S] R₁') (hu₁ : u₁.toRingHom.Etale)
    (u₂ : R₂ →ₐ[S] R₂') (hu₂ : u₂.toRingHom.Etale) (f' : R₁' →ₐ[S] R₂')
    (hf : f'.comp u₁ = u₂.comp f) (U : FramedPresentation g₂)
    (l : ParameterLift T₁.toPolynomialPresentation U.toPolynomialPresentation f)
    (T₁' : FramedPresentation (g₁.inherit u₁ hu₁)) (U' : FramedPresentation (g₂.inherit u₂ hu₂))
    (l' : ParameterLift T₁'.toPolynomialPresentation U'.toPolynomialPresentation f') :
    completedPullback p T₁ f U l ≫ (overAp p).map (g₂.restriction u₂ hu₂) =
      (overAp p).map (g₁.restriction u₁ hu₁) ≫ completedPullback p T₁' f' U' l' := by
  let X : AffineChart := ⟨CommAlgCat.of S R₁, d₁, g₁⟩
  let Y : AffineChart := ⟨CommAlgCat.of S R₂, d₂, g₂⟩
  let X' : AffineChart := ⟨CommAlgCat.of S R₁', d₁, g₁.inherit u₁ hu₁⟩
  let Y' : AffineChart := ⟨CommAlgCat.of S R₂', d₂, g₂.inherit u₂ hu₂⟩
  exact s4e_pullback_transfer p T₁ f U l f' T₁' U' l'
    (g₁.restriction u₁ hu₁) (g₂.restriction u₂ hu₂)
    (s4e_chart_square (X := X) (Y := Y) (X' := X') (Y' := Y') f f' u₁ u₂ hf
      (AffineChart.map_of_lift (X := X) (Y := Y) f T₁ U l)
      (AffineChart.map_of_lift (X := X') (Y := Y') f' T₁' U' l')
      (AffineChart.map_eq_restriction (R := CommAlgCat.of S R₁) (R' := CommAlgCat.of S R₁') g₁ u₁ hu₁)
      (AffineChart.map_eq_restriction (R := CommAlgCat.of S R₂) (R' := CommAlgCat.of S R₂') g₂ u₂ hu₂))

section IdentityLift

open scoped Classical

private def s4e_idLift (T : PolynomialPresentation R₁) : ParameterLift T T (AlgHom.id S R₁) :=
  ⟨Function.Embedding.refl _, by
    rw [show ⇑(Function.Embedding.refl (Fin T.vars)) = id from rfl, MvPolynomial.rename_id,
      AlgHom.comp_id, AlgHom.id_comp]⟩

private theorem s4e_map_id {A : Type} [CommRing A] [Algebra S A] {J : Ideal A}
    (φ : A →ₐ[S] A) (hφ : J ≤ J.comap φ) (he : φ = AlgHom.id S A) (b : AdicCompletion J A) :
    AdicCompletion.mapₐ φ hφ b = b := by
  subst he
  rw [AdicCompletion.mapₐ_id, AlgHom.id_apply]

private theorem s4e_id_map (T : PolynomialPresentation R₁) : (s4e_idLift T).map = 𝟙 _ := by
  have hΦ (b : AdicCompletion T.ordinaryIdeal P[T.vars]) : (s4e_idLift T).ordinaryMap b = b :=
    s4e_map_id _ _ MvPolynomial.rename_id b
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  let A := AdicCompletion T.ordinaryIdeal P[T.vars]
  have key (φ : ((Fin r ↪o Fin T.vars) → A) →ₗ[S] ((Fin r ↪o Fin T.vars) → A))
      (hφ : ∀ J b, φ (fun K ↦ if K = J then b else 0) = fun K ↦ if K = J then b else 0) :
      φ = LinearMap.id := by
    refine LinearMap.pi_ext fun J b ↦ ?_
    have hs : (Pi.single J b : (Fin r ↪o Fin T.vars) → A) = fun K ↦ if K = J then b else 0 := by
      funext K
      rw [Pi.single_apply]
    rw [LinearMap.id_apply, hs]
    exact hφ J b
  refine key ((s4e_idLift T).map.f r).hom fun J b ↦ ?_
  exact (funext fun I ↦ (s4e_idLift T).map_apply r J I b).trans
    ((congrArg (wedgeForm J) (hΦ b)).trans (wedgeForm_orderEmb J b))

end IdentityLift

/-- Paper: Complete Proposition A.4.1.11, p. 510. Joint non-vacuity on the polynomial line: for the identity
map there is a parameter lift (e.g. the identity lift) for which the completed pullback is the
identity, and the source endpoint is a nonzero map. -/
theorem completedPullback_witness :
    ∃ (T : FramedPresentation (Graph.identityChart 1))
      (l : ParameterLift T.toPolynomialPresentation T.toPolynomialPresentation (AlgHom.id S _)),
      completedPullback p T (AlgHom.id S _) T l = 𝟙 _ ∧
        sourceEndpoint p T T (AlgHom.id S _) ≠ 0 ∧
        ¬ Limits.IsZero ((overAp p).obj (Graph.identityChart 1).complex) := by
  obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart (Graph.identityChart 1)
  have := s4e_graph_line p T
  refine ⟨T, s4e_idLift T.toPolynomialPresentation, ?_,
    s4e_j_ne_zero p T _ _ (graph_source_mem p T T (AlgHom.id S _)), s4e_line_nonzero p⟩
  rw [completedPullback, s4e_id_map, Category.id_comp, ← FramedPresentation.j]
  exact @IsIso.hom_inv_id _ _ _ _ _ (isIso_overAp_j p T)

end PrimeComparison

end Masullo.ADI.Primewise
