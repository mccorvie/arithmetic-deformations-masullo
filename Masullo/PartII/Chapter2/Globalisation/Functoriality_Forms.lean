module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Reindex
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_StairMap
public import Masullo.PartII.Chapter2.Globalisation.Forms

/-! # From the PD nerve to the de Rham complex

The last-slot staircase is canonical. Its formula on words gives naturality
even for maps which identify several generators.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory Crystalline DividedPowers HomologicalComplex exteriorPower
open ADIV ADIV.PrimeComparison.Poincare
open scoped Classical TensorProduct Simplicial
attribute [local instance] dpMorphismRingHomClass ADIV.AllOrders.Presentation.pdLimitAlgebra

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable (V : Presentation (A ⧸ G.I))
local notation "E(" V "," n ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V n)
local notation "T(" V "," n ")" => Masullo.System.limit
  (ADIV.AllOrders.Presentation.pdLevels (chart (G := G) V n))

open SimplexCategory
open ADIV.PrimeComparison.CrystallineTower.Finite (formsMap formsMap_wedge formsFunctor)
local notation "K" => CategoryTheory.Functor.obj algebraCochains (CategoryTheory.Functor.obj (diagram G) V)
local notation "DR" => KaehlerDifferential.deRhamComplex B (SmoothAlgebra.ring (Presentation.R V))
local notation "Ω" q:arg => (⋀[B]^(q) ((Presentation.V V) →₀ B))
local notation "C" => fun k => column (partialLast V k) (partial_comm V k)
local notation "r" => fun k => AlgHom.toLinearMap (reindex (𝟙 V) (σ (Fin.last k)))
local notation:max "F" a:arg => walk (r) (partialLast V) (partial_comm V) a
local notation "u₀" => ιMulti B 0 (Fin.elim0 : Fin 0 → (Presentation.V V) →₀ B)
local notation "d₀" => KaehlerDifferential.D B (SmoothAlgebra.ring (Presentation.R V))
local notation "Wrd" q:arg w:arg =>
  ιMulti B q (fun k => Finsupp.single (w k) (1 : B))

open AlgebraicTopology

/-- Coordinates for the actual alternating cochains. -/
@[expose] public def coordinates (n : ℕ) : (K).X n ≃ₗ[B] T(V,n) :=
  (CommAlgCat.algEquivOfIso (coord V ⦋n⦌)).toLinearEquiv

/-- The effect of a map of simplices in coordinates. -/
public theorem simplex_coord {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (x : (K).X n) :
    coordinates V m ((((diagram G).obj V).map θ).hom x) =
      reindex (𝟙 V) θ (coordinates V n x) := by
  have h := reindex_coord (𝟙 V) θ x
  rw [(diagram G).map_id] at h
  exact h.symm

/-- The effect of a change of generators in coordinates. -/
public theorem labels_coord {V W : Presentation (A ⧸ G.I)} (g : V ⟶ W)
    (n : ℕ) (x : (algebraCochains.obj ((diagram G).obj V)).X n) :
    coordinates W n ((((diagram G).map g).app ⦋n⦌).hom x) =
      reindex g (𝟙 ⦋n⦌) (coordinates V n x) := by
  have h := reindex_coord g (𝟙 ⦋n⦌) x
  rw [((diagram G).obj W).map_id] at h
  exact h.symm

private theorem differential (n : ℕ) (x : (K).X n) :
    coordinates V (n+1) ((K).d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • reindex (𝟙 V) (δ i) (coordinates V n x) := by
  let X := cosimplicialModule.obj ((diagram G).obj V)
  have hv (v : X.obj ⦋n⦌) : (AlternatingCofaceMapComplex.objD X n).hom v =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val • X.δ k v := by
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have hd : (K).d n (n+1) x = ∑ k : Fin (n+2), (-1 : ℤ)^k.val • X.δ k x := by
    change (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x = _
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d]
    exact hv x
  erw [hd, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans
    (congrArg ((-1 : ℤ)^i.val • ·) (simplex_coord V (δ i) x))

private def evaluate := (column_eval V).choose

private theorem comparison_exists :
    ∃ g : K ⟶ DR, QuasiIso g ∧ ∀ n x,
      g.f n x = F (evaluate V) n n 0 (Nat.zero_add n) (coordinates V n x ⊗ₜ[B] u₀) := by
  refine stair_map (M := fun k => T(V,k))
    (fun n i => (reindex (𝟙 V) (δ (n := n) i)).toLinearMap) (r)
    (coordinates V) (partialLast V) (partial_comm V) (evaluate V)
    ?_ ?_ ?_ (differential V) ?_ (last_constants V) ?_ (last_primitive V)
    (column_eval V).choose_spec.1
  · intro n x
    simp only [AlgHom.toLinearMap_apply, reindex_comp, Category.id_comp, δ_comp_σ_self, reindex_id]
  · intro n i x
    have h := δ_comp_σ_of_le (i := i.castSucc) (j := Fin.last n)
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
    rw [Fin.succ_last] at h
    simp only [AlgHom.toLinearMap_apply, reindex_comp, h]
  · intro n i x
    have h := δ_comp_δ (i := i) (j := Fin.last (n+1)) (Fin.le_last _)
    rw [Fin.succ_last] at h
    simp only [AlgHom.toLinearMap_apply, reindex_comp, h]
  · intro n i j x
    apply partial_simplex
    intro k
    exact Fin.succAbove_eq_last_iff (Fin.castSucc_ne_last i)
  · intro n x
    simp only [AlgHom.toLinearMap_apply, reindex_comp, Category.id_comp,
      δ_comp_σ_succ' (show Fin.last (n+1) = (Fin.last n).succ from rfl), reindex_id]

/-- The cochain-level comparison with ordinary forms. -/
public def toForms : K ⟶ DR := (comparison_exists V).choose

/-- The comparison induces an isomorphism on cohomology. -/
public theorem toForms_quasiIso : QuasiIso (toForms V) := (comparison_exists V).choose_spec.1


/-- One step of the staircase on coefficients. -/
@[expose] public def differentiate (n : ℕ) (i : V.V) : T(V,n+1) →ₗ[B] T(V,n) :=
  ((r) n).comp (partialLast V (n+1) i)

private def word (t n q : ℕ) (h : q+n = t) (w : Fin q → V.V) : T(V,n) →ₗ[B] (DR).X t :=
  (F (evaluate V) t n q h).comp ((TensorProduct.mk B T(V,n) (Ω q)).flip (Wrd q w))

private theorem word_zero (q : ℕ) (w : Fin q → V.V) (x : T(V,0)) :
    word V q 0 q rfl w x = aug V x • ιMulti V.R.ring q (fun k => d₀ (w k).val) := by
  refine (walk_zero (r) (partialLast V) (partial_comm V) (evaluate V) q (x ⊗ₜ[B] Wrd q w)).trans ?_
  exact (column_eval V).choose_spec.2 q x w

private theorem word_step (t n q : ℕ) (h : q+(n+1) = t) (w : Fin q → V.V) (x : T(V,n+1)) :
    word V t (n+1) q h w x =
      ∑ i : V.V, word V t n (q+1) (by omega) (Fin.cons i w) (differentiate V n i x) := by
  refine (walk_step (r) (partialLast V) (partial_comm V) (evaluate V) t n q h
    (x ⊗ₜ[B] Wrd q w)).trans ?_
  rw [slotD_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.rTensor_tmul, wedgeLeft_ιMulti]
  have he : (Fin.cons (Finsupp.single i (1 : B)) (fun k => Finsupp.single (w k) (1 : B)) :
      Fin (q+1) → V.V →₀ B) =
      fun k => Finsupp.single ((Fin.cons i w : Fin (q+1) → V.V) k) (1 : B) := by
    funext k
    cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  rw [he]
  rfl

/-- The map expressed on the completed PD rings themselves. -/
public def value (n : ℕ) : T(V,n) →ₗ[B] (DR).X n :=
  word V n n 0 (Nat.zero_add n) Fin.elim0

/-- Formula of the comparison on alternating cochains. -/
public theorem toForms_apply (n : ℕ) (x : (K).X n) :
    (toForms V).f n x = value V n (coordinates V n x) := by
  refine ((comparison_exists V).choose_spec.2 n x).trans ?_
  have h : (Fin.elim0 : Fin 0 → V.V →₀ B) =
      fun k : Fin 0 => Finsupp.single (Fin.elim0 k : V.V) (1 : B) := funext (fun k => Fin.elim0 k)
  rw [h]
  rfl

/-- In degree zero the comparison is the ordinary augmentation. -/
public theorem value_zero (x : T(V,0)) :
    zeroEquiv V.R.ring Ω[V.R.ring⁄B] (value V 0 x) = aug V x := by
  unfold value
  erw [word_zero, map_smul, zeroEquiv_ιMulti, smul_eq_mul, mul_one]


section Naturality

variable {V} {U : Presentation (A ⧸ G.I)} (g : V ⟶ U)

private theorem diff_natural (n : ℕ) (j : U.V) (x : T(V,n+1)) :
    differentiate U n j (reindex g (𝟙 ⦋n+1⦌) x) =
    ∑ i : V.V, if relabel g i = j then reindex g (𝟙 ⦋n⦌) (differentiate V n i x) else 0 := by
  simp only [differentiate, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [partial_reindex _ _ (fun k => Iff.rfl), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [reindex_comp, reindex_comp, Category.comp_id, Category.id_comp, Category.comp_id,
      Category.id_comp]
  · exact map_zero _

private theorem word_natural (t n q : ℕ) (h : q+n = t) (w : Fin q → V.V) (x : T(V,n)) :
    word U t n q h (relabel g ∘ w) (reindex g (𝟙 ⦋n⦌) x) =
      (formsMap (SmoothAlgebra.map g.base)).f t (word V t n q h w x) := by
  induction n generalizing q with
  | zero =>
    rw [Nat.add_zero] at h
    subst t
    erw [word_zero, word_zero, aug_natural]
    let z : Fin (q+1) → V.R.ring := Fin.cons (aug V x) (fun k => (w k).val)
    have he := formsMap_wedge (SmoothAlgebra.map g.base) z
    simp only [ADIV.PrimeComparison.CrystallineTower.Finite.wedge, z, Function.comp_apply,
      Fin.cons_zero, Fin.cons_succ] at he
    exact he.symm
  | succ n ih =>
    rw [word_step, word_step V, map_sum]
    simp only [diff_natural g, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (relabel g i)]
    · have he : (Fin.cons (relabel g i) (relabel g ∘ w) : Fin (q+1) → U.V) =
          relabel g ∘ Fin.cons i w := by
        funext k
        cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
      rw [ite_eq_left rfl, he]
      exact ih (q+1) (by omega) _ _
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), map_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

/-- The explicit PD comparison commutes strictly with pullback of differential forms. -/
public theorem toForms_natural :
    algebraCochains.map ((diagram G).map g) ≫ toForms U =
      toForms V ≫ (formsFunctor B).map ((SmoothAlgebra.toAlgebra B).map g.base) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (toForms U).f n ((((diagram G).map g).app ⦋n⦌).hom x) =
    (formsMap (SmoothAlgebra.map g.base)).f n ((toForms V).f n x)
  erw [toForms_apply U, toForms_apply V, labels_coord]
  have h := word_natural g n n 0 (Nat.zero_add _) Fin.elim0 (coordinates V n x)
  rw [show relabel g ∘ (Fin.elim0 : Fin 0 → V.V) = Fin.elim0 from funext (fun k => Fin.elim0 k)] at h
  exact h

end Naturality

local notation "ExtAlg" => ExteriorAlgebra (SmoothAlgebra.ring (Presentation.R V))
    Ω[SmoothAlgebra.ring (Presentation.R V)⁄B]

/-- Forget the degree of a differential form. -/
@[expose] public def ambient (n : ℕ) : (DR).X n →+ ExtAlg :=
  (⋀[V.R.ring]^n Ω[V.R.ring⁄B]).subtype.toAddMonoidHom

/-- The coordinate one-forms in the exterior algebra. -/
@[expose] public def oneForm (i : V.V) : ExtAlg := ExteriorAlgebra.ι V.R.ring (d₀ i.val)

private theorem word_empty (q : ℕ) (w : Fin q → V.V) (x : T(V,0)) :
    ambient V q (word V q 0 q rfl w x) =
      algebraMap V.R.ring (ExtAlg) (aug V x) *
        ExteriorAlgebra.ιMulti V.R.ring q (fun k => d₀ (w k).val) := by
  rw [word_zero, ← Algebra.smul_def]
  rfl

/-- Coefficients of forms of degree zero. -/
public theorem ambient_zero (x : T(V,0)) :
    ambient V 0 (value V 0 x) = algebraMap V.R.ring (ExtAlg) (aug V x) := by
  unfold value
  rw [word_empty, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private theorem prepend (q : ℕ) (w : Fin q → V.V) (i : V.V) :
    ExteriorAlgebra.ιMulti V.R.ring (q+1)
      (fun k => d₀ ((Fin.cons i w : Fin (q+1) → V.V) k).val) =
    oneForm V i * ExteriorAlgebra.ιMulti V.R.ring q (fun k => d₀ (w k).val) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  congr 1

private theorem word_factor (t n q : ℕ) (h : q+n = t) (w : Fin q → V.V) (x : T(V,n)) :
    ambient V t (word V t n q h w x) =
      ambient V n (value V n x) * ExteriorAlgebra.ιMulti V.R.ring q (fun k => d₀ (w k).val) := by
  induction n generalizing t q with
  | zero =>
    rw [Nat.add_zero] at h
    subst t
    rw [ambient_zero]
    exact word_empty V _ _ _
  | succ n ih =>
    rw [word_step, map_sum]
    unfold value
    rw [word_step, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih t (q+1) (by omega), ih (n+1) (0+1) (by omega), prepend, prepend,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, mul_assoc]

/-- Apply the last partial derivatives and append the corresponding exact one-forms. -/
public theorem ambient_succ (n : ℕ) (x : T(V,n+1)) :
    ambient V (n+1) (value V (n+1) x) =
      ∑ i : V.V, ambient V n (value V n (differentiate V n i x)) * oneForm V i := by
  unfold value
  rw [word_step, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [word_factor, prepend, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

end Masullo.PartII.Chapter2.FactorialNerve
