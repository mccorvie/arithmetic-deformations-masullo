module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Completion_Imports

/-!
# Completed base change of differential forms

Complete, Theorem II.3.8.3.1, pp. 211–212 (TeX 17346–17385).

For ring maps `k → S` and `k → R` and an ideal `I` of `S`, the completed base change
`(S ⊗[k] ⋀^j Ω_{R/k})^` is identified with the compatible systems of relative `j`-forms on the
algebras `S/I^(n+1) ⊗[k] R`. Forms relative to `S` and to `S/I^(n+1)` agree on such algebras.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped TensorProduct

universe u

section Base

variable {k k₁ T : Type u} [CommRing k] [CommRing k₁] [CommRing T] [Algebra k k₁] [Algebra k T]
  [Algebra k₁ T] (j : ℕ)

private theorem map_bijective [IsScalarTower k k₁ T] (h : Function.Surjective (algebraMap k k₁)) :
    Function.Bijective (KaehlerDifferential.map k k₁ T T) := by
  refine ⟨?_, KaehlerDifferential.map_surjective _ _ _⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map k k₁ T x).mp hx
  have := KaehlerDifferential.subsingleton_of_surjective k k₁ h
  rw [Subsingleton.elim y 0, map_zero]

/-- Relative forms do not change when the base is replaced by a quotient through which it acts. -/
def formsBaseEquiv [IsScalarTower k k₁ T] (h : Function.Surjective (algebraMap k k₁)) :
    ⋀[T]^j (KaehlerDifferential k T) ≃ₗ[T] ⋀[T]^j (KaehlerDifferential k₁ T) :=
  LinearEquiv.ofBijective (exteriorPower.map j (KaehlerDifferential.map k k₁ T T))
    (exteriorPower.map_bijective (map_bijective h))

theorem formsBaseEquiv_ιMulti [IsScalarTower k k₁ T] (h : Function.Surjective (algebraMap k k₁))
    (v : Fin j → T) :
    formsBaseEquiv j h (exteriorPower.ιMulti T j (fun i => KaehlerDifferential.D k T (v i))) =
      exteriorPower.ιMulti T j (fun i => KaehlerDifferential.D k₁ T (v i)) := by
  refine (exteriorPower.map_apply_ιMulti _ _).trans (congrArg _ (funext fun i => ?_))
  exact KaehlerDifferential.map_D k k₁ T T (v i)

end Base

section Change

variable {k S R T : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing T] [Algebra k S]
  [Algebra k R] [Algebra k T] [Algebra S T] (j : ℕ)

private def changeAux [IsScalarTower k S T] [Algebra R T] [IsScalarTower k R T] :
    ⋀[R]^j (KaehlerDifferential k R) →ₗ[R] ⋀[T]^j (KaehlerDifferential S T) :=
  IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k S R T) j

variable (S) in
/-- Pullback of forms along a map of algebras over a change of base `k → S`. -/
def changeForms [IsScalarTower k S T] (ρ : R →ₐ[k] T) :
    ⋀[R]^j (KaehlerDifferential k R) →ₗ[k] ⋀[T]^j (KaehlerDifferential S T) :=
  letI := ρ.toRingHom.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  (changeAux j).restrictScalars k

theorem changeForms_smul [IsScalarTower k S T] (ρ : R →ₐ[k] T) (t : R)
    (x : ⋀[R]^j (KaehlerDifferential k R)) :
    changeForms S j ρ (t • x) = ρ t • changeForms S j ρ x := by
  let := ρ.toRingHom.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  exact ((changeAux (S := S) (T := T) j).map_smul t x).trans
    (IsScalarTower.algebraMap_smul T t _).symm

theorem changeForms_ιMulti [IsScalarTower k S T] (ρ : R →ₐ[k] T) (v : Fin j → R) :
    changeForms S j ρ (exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))) =
      exteriorPower.ιMulti T j (fun i => KaehlerDifferential.D S T (ρ (v i))) := by
  let := ρ.toRingHom.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  refine (IsLocalization.exteriorPowerMap_ιMulti _ _ _ _).trans (congrArg _ (funext fun i => ?_))
  exact KaehlerDifferential.map_D k S R T (v i)

/-- Pulling back first over `S` or first over `k` gives the same forms. -/
theorem changeForms_comp [IsScalarTower k S T] {R' T' : Type u} [CommRing R'] [CommRing T']
    [Algebra k R'] [Algebra k T'] [Algebra S T'] [IsScalarTower k S T']
    (ρ : R →ₐ[k] T) (ρ' : R' →ₐ[k] T') (a : R →ₐ[k] R')
    (b : T →ₐ[S] T') (h : ∀ r, b (ρ r) = ρ' (a r)) (x : ⋀[R]^j (KaehlerDifferential k R)) :
    pullForms b j (changeForms S j ρ x) = changeForms S j ρ' (pullForms a j x) := by
  have key : (pullForms b j).toAddMonoidHom.comp (changeForms S j ρ).toAddMonoidHom =
      (changeForms S j ρ').toAddMonoidHom.comp (pullForms a j).toAddMonoidHom := by
    apply forms_ext
    intro t v
    change pullForms b j (changeForms S j ρ _) = changeForms S j ρ' (pullForms a j _)
    rw [changeForms_smul, changeForms_ιMulti, pullForms_smul, pullForms_apply, pullForms_smul,
      pullForms_apply, changeForms_smul, changeForms_ιMulti, h]
    simp only [h]
  exact DFunLike.congr_fun key x

end Change

section Level

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] (I : Ideal S)
  (R : Type u) [CommRing R] [Algebra k R] (j : ℕ)

local notation "F" X:arg => ⋀[X]^j (KaehlerDifferential k X)

/-- The base change of `R` to a quotient of `S`, as an algebra over `S`. -/
@[expose] def levelRing : CommAlgCat.{u} S := CommAlgCat.of S ((S ⧸ I) ⊗[k] R)

/-- The map from `R` to its base change. -/
@[expose] def levelInclusion : R →ₐ[k] (S ⧸ I) ⊗[k] R := Algebra.TensorProduct.includeRight

variable {R} in
/-- Base change of an algebra map. -/
@[expose] def levelMap {R' : Type u} [CommRing R'] [Algebra k R'] (ρ : R →ₐ[k] R') :
    (S ⧸ I) ⊗[k] R →ₐ[S] (S ⧸ I) ⊗[k] R' :=
  Algebra.TensorProduct.map (AlgHom.id S (S ⧸ I)) ρ

variable {I} in
/-- Reduction between base changes to two quotients. -/
@[expose] def levelReduce {K : Ideal S} (h : I ≤ K) : (S ⧸ I) ⊗[k] R →ₐ[S] (S ⧸ K) ⊗[k] R :=
  Algebra.TensorProduct.map (Ideal.Quotient.factorₐ S h) (AlgHom.id k R)

/-- The map from the base change of the forms to the forms on the base change. -/
def levelComparison : S ⊗[k] F R →ₗ[S]
    ⋀[(S ⧸ I) ⊗[k] R]^j (KaehlerDifferential S ((S ⧸ I) ⊗[k] R)) :=
  (changeForms S j (levelInclusion (k := k) I R)).liftBaseChange S

theorem levelComparison_tmul (s : S) (x : F R) :
    levelComparison I R j (s ⊗ₜ x) = s • changeForms S j (levelInclusion (k := k) I R) x := by
  exact LinearMap.liftBaseChange_tmul S (changeForms S j (levelInclusion (k := k) I R)) s x

/-- After replacing the base `S` by `S/I`, the comparison is base change along `S → S/I`. -/
private theorem comparison_isBaseChange :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module S M) (_ : Module (S ⧸ I) M)
      (_ : IsScalarTower S (S ⧸ I) M)
      (e : (⋀[(S ⧸ I) ⊗[k] R]^j (KaehlerDifferential S ((S ⧸ I) ⊗[k] R))) ≃ₗ[S] M),
      IsBaseChange (S ⧸ I) (e.toLinearMap ∘ₗ levelComparison (k := k) I R j) := by
  let T := (S ⧸ I) ⊗[k] R
  have hs : Function.Surjective (algebraMap S (S ⧸ I)) := Ideal.Quotient.mk_surjective
  let e : (⋀[T]^j (KaehlerDifferential S T)) ≃ₗ[S] (⋀[T]^j (KaehlerDifferential (S ⧸ I) T)) :=
    (formsBaseEquiv (k := S) (k₁ := S ⧸ I) (T := T) j hs).restrictScalars S
  refine ⟨⋀[T]^j (KaehlerDifferential (S ⧸ I) T), inferInstance, inferInstance, inferInstance,
    inferInstance, e, ?_⟩
  let := (levelInclusion (k := k) I R).toRingHom.toAlgebra
  have : IsScalarTower k R T :=
    IsScalarTower.of_algebraMap_eq fun a => ((levelInclusion (k := k) I R).commutes a).symm
  have hp : Algebra.IsPushout k (S ⧸ I) R T := ⟨TensorProduct.isBaseChange k R (S ⧸ I)⟩
  have hb := (KaehlerDifferential.isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := k) (A' := S ⧸ I) (B := R) (B' := T)
    (IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k (S ⧸ I) R T))
    (IsLocalization.exteriorPowerMap_ιMulti T (KaehlerDifferential.map k (S ⧸ I) R T))).1 j
  refine IsBaseChange.of_comp (TensorProduct.isBaseChange k (F R) S) ?_
  convert hb using 1
  apply LinearMap.toAddMonoidHom_injective
  apply forms_ext
  intro t v
  change e (levelComparison (k := k) I R j (1 ⊗ₜ _)) = IsLocalization.exteriorPowerMap T
    (KaehlerDifferential.map k (S ⧸ I) R T) j (t • _)
  rw [levelComparison_tmul, one_smul, changeForms_smul, changeForms_ιMulti]
  refine ((formsBaseEquiv (k := S) (k₁ := S ⧸ I) (T := T) j hs).map_smul
    (levelInclusion (k := k) I R t) _).trans ?_
  refine Eq.trans ?_ ((IsLocalization.exteriorPowerMap T
    (KaehlerDifferential.map k (S ⧸ I) R T) j).map_smul t _).symm
  rw [formsBaseEquiv_ιMulti, IsLocalization.exteriorPowerMap_ιMulti]
  simp only [KaehlerDifferential.map_D]
  exact IsScalarTower.algebraMap_smul T t _

theorem levelComparison_surjective : Function.Surjective (levelComparison (k := k) I R j) := by
  obtain ⟨M, _, _, _, _, e, he⟩ := comparison_isBaseChange (k := k) I R j
  intro y
  obtain ⟨z, hz⟩ := he.equiv.surjective (e y)
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective S (S ⊗[k] F R) (S ⧸ I)
    Ideal.Quotient.mk_surjective z
  refine ⟨x, e.injective (Eq.trans ?_ hz)⟩
  exact ((he.equiv_tmul 1 x).trans (one_smul _ _)).symm

theorem levelComparison_ker : LinearMap.ker (levelComparison (k := k) I R j) =
    I • (⊤ : Submodule S (S ⊗[k] F R)) := by
  obtain ⟨M, _, _, _, _, e, he⟩ := comparison_isBaseChange (k := k) I R j
  have hq := Crystalline.isBaseChange_mkQ_smulTop I (S ⊗[k] F R)
  let E := he.equiv.symm ≪≫ₗ hq.equiv
  have hE (x : S ⊗[k] F R) : E (e (levelComparison I R j x)) =
      (I • (⊤ : Submodule S (S ⊗[k] F R))).mkQ x := by
    change hq.equiv (he.equiv.symm ((e.toLinearMap ∘ₗ levelComparison I R j) x)) = _
    rw [he.equiv_symm_apply, hq.equiv_tmul, one_smul]
  ext x
  rw [LinearMap.mem_ker, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hE,
    E.map_eq_zero_iff, e.map_eq_zero_iff]

variable {R} in
theorem levelComparison_natural {R' : Type u} [CommRing R'] [Algebra k R'] (ρ : R →ₐ[k] R')
    (x : S ⊗[k] F R) : pullForms (levelMap I ρ) j (levelComparison I R j x) =
      levelComparison I R' j ((pullForms ρ j).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, levelComparison_tmul, levelComparison_tmul, map_smul]
    refine congrArg (s • ·) (changeForms_comp j _ _ ρ (levelMap I ρ) (fun r => ?_) x)
    exact Algebra.TensorProduct.map_tmul _ _ _ _

theorem levelComparison_reduce {K : Ideal S} (h : I ≤ K) (x : S ⊗[k] F R) :
    pullForms (levelReduce R h) j (levelComparison I R j x) = levelComparison K R j x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul s x =>
    rw [levelComparison_tmul, levelComparison_tmul, map_smul]
    refine congrArg (s • ·) ((changeForms_comp j (levelInclusion (k := k) I R)
      (levelInclusion (k := k) K R) (AlgHom.id k R) (levelReduce R h) (fun r => ?_) x).trans ?_)
    · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      rw [map_one]
      rfl
    · rw [pullForms_id]
      rfl

end Level

section Limit

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] (I : Ideal S)
  (R : Type u) [CommRing R] [Algebra k R] (j : ℕ)

local notation "F" X:arg => ⋀[X]^j (KaehlerDifferential k X)
local notation "M" => S ⊗[k] F R

/-- Compatible systems of relative `j`-forms on the algebras `S/I^(n+1) ⊗[k] R`. -/
@[expose] def formSystems : Submodule S (∀ n : ℕ, ⋀[(S ⧸ I ^ (n + 1)) ⊗[k] R]^j
    (KaehlerDifferential S ((S ⧸ I ^ (n + 1)) ⊗[k] R))) where
  carrier := {s | ∀ n, pullForms (levelReduce R (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) j
    (s (n + 1)) = s n}
  add_mem' hs ht n := by rw [Pi.add_apply, map_add, hs n, ht n, Pi.add_apply]
  zero_mem' n := by rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  smul_mem' c s hs n := by rw [Pi.smul_apply, map_smul, hs n, Pi.smul_apply]

private theorem transition_self {A : Type u} [CommRing A] (K : Ideal A) (N : Type u)
    [AddCommGroup N] [Module A N] (m : ℕ) (x : N ⧸ (K ^ m • ⊤ : Submodule A N)) :
    AdicCompletion.transitionMap K N (le_refl m) x = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

private theorem transition_trans {A : Type u} [CommRing A] (K : Ideal A) (N : Type u)
    [AddCommGroup N] [Module A N] {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n)
    (x : N ⧸ (K ^ n • ⊤ : Submodule A N)) :
    AdicCompletion.transitionMap K N h (AdicCompletion.transitionMap K N h' x) =
      AdicCompletion.transitionMap K N (h.trans h') x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Reduction of the completed base change to one precision. -/
private def reduceAt (n : ℕ) : (M ⧸ (I ^ (n + 1) • ⊤ : Submodule S M)) ≃ₗ[S]
    ⋀[(S ⧸ I ^ (n + 1)) ⊗[k] R]^j (KaehlerDifferential S ((S ⧸ I ^ (n + 1)) ⊗[k] R)) :=
  (Submodule.quotEquivOfEq _ _ (levelComparison_ker (k := k) (I ^ (n + 1)) R j).symm) ≪≫ₗ
    (levelComparison (I ^ (n + 1)) R j).quotKerEquivOfSurjective (levelComparison_surjective _ R j)

private theorem reduceAt_mk (n : ℕ) (x : M) :
    reduceAt I R j n (Submodule.Quotient.mk x) = levelComparison (I ^ (n + 1)) R j x := rfl

private theorem reduceAt_transition (n : ℕ) (x : M ⧸ (I ^ (n + 1 + 1) • ⊤ : Submodule S M)) :
    pullForms (levelReduce R (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) j
      (reduceAt I R j (n + 1) x) =
        reduceAt I R j n (AdicCompletion.transitionMap I M (Nat.le_succ (n + 1)) x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact levelComparison_reduce _ R j _ x

private def toSystems : AdicCompletion I M →ₗ[S] formSystems (k := k) I R j where
  toFun x := ⟨fun n => reduceAt I R j n (AdicCompletion.eval I M (n + 1) x), fun n => by
    refine (reduceAt_transition I R j n _).trans (congrArg (reduceAt I R j n) ?_)
    exact AdicCompletion.transitionMap_comp_eval_apply I M (Nat.le_succ (n + 1)) x⟩
  map_add' x y := Subtype.ext (funext fun n => by
    change reduceAt I R j n (AdicCompletion.eval I M (n + 1) (x + y)) = _
    rw [map_add, map_add]
    rfl)
  map_smul' c x := Subtype.ext (funext fun n => by
    change reduceAt I R j n (AdicCompletion.eval I M (n + 1) (c • x)) = _
    rw [map_smul, map_smul]
    rfl)

private theorem toSystems_bijective : Function.Bijective (toSystems (k := k) I R j) := by
  constructor
  · intro x y h
    apply AdicCompletion.ext
    intro n
    cases n with
    | zero =>
      have : Subsingleton (M ⧸ (I ^ 0 • ⊤ : Submodule S M)) := by
        rw [Submodule.Quotient.subsingleton_iff, pow_zero, Ideal.one_eq_top,
          Submodule.top_smul]
      exact Subsingleton.elim _ _
    | succ n =>
      exact (reduceAt I R j n).injective
        (congrArg (fun z : formSystems (k := k) I R j => z.val n) h)
  · intro s
    let a : ∀ n, M ⧸ (I ^ n • ⊤ : Submodule S M)
      | 0 => 0
      | n + 1 => (reduceAt I R j n).symm (s.val n)
    have ha (n : ℕ) : AdicCompletion.transitionMap I M (Nat.le_succ n) (a (n + 1)) = a n := by
      cases n with
      | zero =>
        have : Subsingleton (M ⧸ (I ^ 0 • ⊤ : Submodule S M)) := by
          rw [Submodule.Quotient.subsingleton_iff, pow_zero, Ideal.one_eq_top,
            Submodule.top_smul]
        exact Subsingleton.elim _ _
      | succ n =>
        apply (reduceAt I R j n).injective
        rw [← reduceAt_transition]
        change pullForms (levelReduce (k := k) R (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))) j
            (reduceAt I R j (n + 1) ((reduceAt I R j (n + 1)).symm _)) =
          reduceAt I R j n ((reduceAt I R j n).symm _)
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact s.property n
    have hc {m n : ℕ} (h : m ≤ n) : AdicCompletion.transitionMap I M h (a n) = a m := by
      induction n, h using Nat.le_induction with
      | base => exact transition_self I M m (a m)
      | succ n h ih =>
        rw [← ih, ← ha n]
        exact (transition_trans I M h (Nat.le_succ n) (a (n + 1))).symm
    refine ⟨⟨a, fun h => hc h⟩, Subtype.ext (funext fun n => ?_)⟩
    exact (reduceAt I R j n).apply_symm_apply _

/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. The completed base change of `⋀^j Ω_{R/k}`
along `k → S` is the module of compatible systems of relative `j`-forms on the reductions of the
base change of `R`. -/
def completedFormsEquiv : AdicCompletion I M ≃ₗ[S] formSystems (k := k) I R j :=
  LinearEquiv.ofBijective (toSystems I R j) (toSystems_bijective I R j)

private theorem completedFormsEquiv_val (x : AdicCompletion I M) (n : ℕ) :
    (completedFormsEquiv I R j x).val n = reduceAt I R j n (x.val (n + 1)) := rfl

/-- On the class of `s ⊗ x` the system is `s` times the pullback of `x`. -/
theorem completedFormsEquiv_of (x : M) (n : ℕ) :
    (completedFormsEquiv I R j (AdicCompletion.of I M x)).val n =
      levelComparison (I ^ (n + 1)) R j x := by rfl

variable {R} in
/-- At every precision `restrict` is the base change of the pullback of forms. -/
theorem restrict_val {R' : Type u} [CommRing R'] [Algebra k R'] (ρ : R →ₐ[k] R') (hI : I.FG)
    (x : AdicCompletion I M) (n : ℕ) (y : M)
    (hy : AdicCompletion.eval I M n x = Submodule.Quotient.mk y) :
    AdicCompletion.eval I (S ⊗[k] F R') n (restrict ρ j I x) =
      Submodule.Quotient.mk ((pullForms ρ j).baseChange S y) := by
  have hof (z : M) : restrict ρ j I (AdicCompletion.of I M z) =
      AdicCompletion.of I _ ((pullForms ρ j).baseChange S z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul s w =>
      have e : s ⊗ₜ[k] w = s • ((1 : S) ⊗ₜ[k] w) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, map_smul, map_smul, restrict_apply, LinearMap.baseChange_tmul]
  have hk : x - AdicCompletion.of I M y ∈ I ^ n • (⊤ : Submodule S (AdicCompletion I M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, hy]
    exact sub_self _
  have hk' : restrict ρ j I (x - AdicCompletion.of I M y) ∈
      I ^ n • (⊤ : Submodule S (AdicCompletion I (S ⊗[k] F R'))) := by
    have := Submodule.mem_map_of_mem (f := restrict ρ j I) hk
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  have := AdicCompletion.pow_smul_top_le_ker_eval (I := I) n hk'
  rw [LinearMap.mem_ker, map_sub, hof, map_sub, sub_eq_zero] at this
  exact this

variable {R} in
/-- Paper: Complete Theorem II.3.8.3.1, pp. 211–212. Restriction of completed forms is pullback
at every precision. -/
theorem completedFormsEquiv_restrict {R' : Type u} [CommRing R'] [Algebra k R'] (ρ : R →ₐ[k] R')
    (hI : I.FG) (x : AdicCompletion I M) (n : ℕ) :
    (completedFormsEquiv I R' j (restrict ρ j I x)).val n =
      pullForms (levelMap (I ^ (n + 1)) ρ) j ((completedFormsEquiv I R j x).val n) := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I M (n + 1) x)
  have h₁ : (completedFormsEquiv I R j x).val n = levelComparison (I ^ (n + 1)) R j y :=
    congrArg (reduceAt I R j n) hy.symm
  rw [h₁, levelComparison_natural, completedFormsEquiv_val]
  exact (congrArg (reduceAt I R' j n) (restrict_val I j ρ hI x (n + 1) y hy.symm)).trans
    (reduceAt_mk I R' j n _)

end Limit

end Masullo.Foundations.PrismaticSite.ContinuousForms
