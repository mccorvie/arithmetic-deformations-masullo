module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Coefficients
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre

/-! Normalization removes the monomials that miss an edge. Under subdivision
a coefficient is read by merging the corresponding exponent blocks. This
identifies the normalized alternating differential with the signed cut map. -/

noncomputable section
namespace Masullo.ADIII.HTCuts
open CategoryTheory SimplexCategory MvPolynomial Masullo.ADII.Scholze
open scoped Simplicial
variable {K : Type} [CommRing K] {l m n : ℕ}
local notation "W" k => Fin (k) → Letter l
local notation "Idx" k => Fin (k) × Fin l
local notation "E" k => (Fin (k) × Fin l) →₀ ℕ
local notation "P" k => MvPolynomial (Fin (k) × Fin l) K

private def covers (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin n) (j : Fin m) : Prop :=
  f.toOrderHom i.castSucc ≤ j.castSucc ∧ j.castSucc < f.toOrderHom i.succ

private theorem covers_σ (k : Fin (n+1)) (i : Fin (n+1)) (j : Fin n) :
    covers (σ k) i j ↔ i = k.succAbove j := by
  change k.predAbove i.castSucc ≤ j.castSucc ∧ j.castSucc < k.predAbove i.succ ↔ _
  simp only [Fin.predAbove, Fin.succAbove, Fin.ext_iff, Fin.le_def, Fin.lt_def,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.coe_castPred, Fin.val_pred, Fin.val_succ, Fin.val_castSucc] <;> omega

private theorem covers_δ (k : Fin n) (i : Fin n) (j : Fin (n+1)) :
    covers (δ k.succ.castSucc) i j ↔ i = k.predAbove j := by
  change k.succ.castSucc.succAbove i.castSucc ≤ j.castSucc ∧
    j.castSucc < k.succ.castSucc.succAbove i.succ ↔ _
  simp only [Fin.predAbove, Fin.succAbove, Fin.ext_iff, Fin.le_def, Fin.lt_def,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.coe_castPred, Fin.val_pred, Fin.val_succ, Fin.val_castSucc] <;> omega

private instance coversDecidable (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin n) (j : Fin m) :
    Decidable (covers f i j) := by unfold covers; infer_instance

private def subdiv (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Idx n) : P m :=
  ∑ j : Fin m, if covers f i.1 j then X (j,i.2) else 0

open Classical in
private theorem partial_subdiv (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Idx n) (j : Idx m) :
    pderiv j (subdiv f i : P m) =
      if (covers f i.1 j.1 ∧ i.2 = j.2) then 1 else 0 := by
  classical
  rw [subdiv, map_sum, Finset.sum_eq_single j.1]
  · rcases j with ⟨j,b⟩
    simp only [apply_ite (pderiv (j,b)), map_zero, pderiv_X, Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | tauto
  · intro k _ hk
    split
    · exact pderiv_X_of_ne (fun h => hk (congrArg Prod.fst h))
    · exact map_zero _
  · simp

private theorem read_subdiv (f : ⦋n⦌ ⟶ ⦋m⦌) (φ : Fin m → Fin n)
    (hφ : ∀ i j, covers f i j ↔ i = φ j) (p : P n) (a : E m) :
    readCoeff (aeval (subdiv (K := K) f) p) a = readCoeff p (a.mapDomain (edges φ)) := by
  refine readCoeff_subst _ _ ?_ ?_ _ _
  · intro i
    rw [subdiv, map_sum]
    exact Finset.sum_eq_zero fun j _ => by split <;> simp
  · rintro ⟨j,b⟩ ⟨i,c⟩
    rw [partial_subdiv, pderiv_X, Pi.single_apply]
    simp only [edges_apply, Prod.mk.injEq, hφ]
    split <;> simp_all

private theorem read_missing (f : ⦋n⦌ ⟶ ⦋m⦌) (j : Fin m) (h : ∀ i, ¬covers f i j)
    (p : P n) (w : W m) :
    readCoeff (aeval (subdiv (K := K) f) p) (pack w) = 0 := by
  obtain ⟨b,hb⟩ := (pack_range (pack w)).mp (Set.mem_range_self w) j
  refine readCoeff_missing _ (j,b) ?_ _ _ hb
  intro i
  rw [partial_subdiv, ite_eq_right (fun e => h i.1 e.1)]

variable {A : Type} [CommRing A] {π : A} {Q : ℕ} {U : HodgeTateBar A π Q l}
local notation "Kloc" => Localization.Away π
local notation "V" => (Functor.obj (RelativeAlgebra.modules A) (HodgeTateBar.bar U))

private structure Coordinates (U : HodgeTateBar A π Q l) where
  b : ∀ n : ℕ, Module.Basis (E n) A (U.bar.obj ⦋n⦌)
  inj : Function.Injective (algebraMap A Kloc)
  read : ∀ (n : ℕ) (x : U.bar.obj ⦋n⦌) (a : E n),
    readCoeff (U.embed ⦋n⦌ x) a = algebraMap A Kloc ((b n).repr x a)

variable (c : Coordinates U)

private theorem repr_map (f : ⦋n⦌ ⟶ ⦋m⦌) (φ : Fin m → Fin n)
    (hφ : ∀ i j, covers f i j ↔ i = φ j) (x : U.bar.obj ⦋n⦌) (a : E m) :
    (c.b m).repr (U.bar.map f x) a = (c.b n).repr x (a.mapDomain (edges φ)) := by
  apply c.inj
  rw [← c.read, ← c.read, U.subdivision]
  exact read_subdiv f φ hφ (U.embed ⦋n⦌ x) a

private theorem repr_end (f : ⦋n⦌ ⟶ ⦋m⦌) (j : Fin m) (h : ∀ i, ¬covers f i j)
    (x : U.bar.obj ⦋n⦌) (w : W m) :
    (c.b m).repr (U.bar.map f x) (pack w) = 0 := by
  apply c.inj
  rw [← c.read, map_zero, U.subdivision]
  exact read_missing f j h (U.embed ⦋n⦌ x) w

private theorem skip_range (i : Fin (n+1)) (a : E (n+1)) :
    a ∈ Set.range (Finsupp.mapDomain (edges i.succAbove)) ↔ ∀ j, a (i,j) = 0 := by
  have hi : Function.Injective (edges (l := l) i.succAbove) := by
    rintro ⟨j,b⟩ ⟨k,c⟩ h
    simp only [edges_apply, Prod.mk.injEq] at h
    exact Prod.ext (Fin.succAbove_right_injective h.1) h.2
  rw [Finsupp.mem_range_mapDomain_iff _ hi]
  constructor
  · intro h j
    exact h _ fun ⟨k,hk⟩ => Fin.succAbove_ne i k.1 (congrArg Prod.fst ((edges_apply _ _).symm.trans hk))
  · rintro h ⟨k,b⟩ hk
    by_cases he : k = i
    · exact he.symm ▸ h b
    obtain ⟨j,rfl⟩ := (show k ∈ Set.range i.succAbove by rw [Fin.range_succAbove]; exact he)
    exact (hk ⟨(j,b),edges_apply _ _⟩).elim

private theorem basis_normalized (w : W n) :
    c.b n (pack w) ∈ RelativeTotal.term V n := by
  cases n with
  | zero => trivial
  | succ n =>
    apply (RelativeTotal.mem_term V n _).mpr
    intro i
    change U.bar.map (σ i) (c.b _ _) = 0
    apply (c.b n).repr.injective
    ext a
    rw [repr_map c _ _ (covers_σ i), Module.Basis.repr_self_apply, map_zero, Finsupp.zero_apply]
    apply ite_eq_right
    intro h
    have ha : pack w ∈ Set.range (Finsupp.mapDomain (edges i.succAbove)) := ⟨a,h.symm⟩
    obtain ⟨j,hj⟩ := (pack_range (pack w)).mp (Set.mem_range_self w) i
    exact hj ((skip_range i _).mp ha j)

private theorem normalized_support (x : RelativeTotal.term V n) (a : E n)
    (ha : (c.b n).repr x.val a ≠ 0) : a ∈ Set.range pack := by
  apply (pack_range a).mpr
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    by_contra! h
    obtain ⟨b,rfl⟩ := (skip_range i a).mpr h
    have hx : U.bar.map (σ i) x.val = 0 := (RelativeTotal.mem_term V n x.val).mp x.property i
    apply ha
    erw [← repr_map c _ _ (covers_σ i) x.val b, hx, map_zero, Finsupp.zero_apply]

include c in
private theorem word_basis (n : ℕ) :
    ∃ b : Module.Basis (W n) A (RelativeTotal.term V n),
      (∀ w, (b w).val = c.b n (pack w)) ∧
      ∀ (x : RelativeTotal.term V n) w, b.repr x w = (c.b n).repr x.val (pack w) := by
  classical
  let v := fun w : W n => (⟨c.b n (pack w),basis_normalized c w⟩ : RelativeTotal.term V n)
  let S := RelativeTotal.term V n
  have hi : LinearIndependent A v :=
    LinearIndependent.of_comp S.subtype ((c.b n).linearIndependent.comp pack pack_injective)
  have hs : ⊤ ≤ Submodule.span A (Set.range v) := by
    intro x _
    let L := Submodule.span A (Set.range v)
    suffices h : x.val ∈ L.map S.subtype by
      obtain ⟨y,hy,he⟩ := h
      exact (show y = x from Subtype.ext he) ▸ hy
    rw [← (c.b n).linearCombination_repr x.val, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨w,rfl⟩ := normalized_support c x a (Finsupp.mem_support_iff.mp ha)
    exact Submodule.smul_mem _ _ ⟨v w, Submodule.subset_span (Set.mem_range_self w), rfl⟩
  let b := Module.Basis.mk hi hs
  have hb (w : W n) : (b w).val = c.b n (pack w) := by
    rw [show b w = v w from Module.Basis.mk_apply _ _ _]
  refine ⟨b,hb,?_⟩
  apply b.repr_apply_eq (fun x w => (c.b n).repr x.val (pack w))
  · intro x y
    funext w
    erw [Submodule.coe_add, (c.b n).repr.map_add, Finsupp.add_apply]
    rfl
  · intro r x
    funext w
    erw [Submodule.coe_smul_of_tower, (c.b n).repr.map_smul, Finsupp.coe_smul, Pi.smul_apply]
  · intro w
    funext v
    simp only [hb, Module.Basis.repr_self_apply, Finsupp.single_apply, pack_injective.eq_iff]

private theorem coface_sum (x : U.bar.obj ⦋n⦌) (w : W (n+1)) :
    (c.b (n+1)).repr (∑ i : Fin (n+2), (-1 : ℤ)^i.val • U.bar.map (δ i) x) (pack w) =
      -cut (fun v => (c.b n).repr x (pack v)) w := by
  have h₀ (i : Fin n) : ¬covers (δ (0 : Fin (n+2))) i 0 := by
    simp [covers, δ]
  have h₁ (i : Fin n) : ¬covers (δ (Fin.last (n+1))) i (Fin.last n) := by
    simp [covers, δ, Fin.lt_def]
  rw [map_sum, Finsupp.finsetSum_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Fin.castSucc_zero,
    repr_end c _ _ h₀ x w, repr_end c _ _ h₁ x w, smul_zero, add_zero, zero_add,
    repr_map c _ _ (covers_δ _) x]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (internal_sum ((c.b n).repr x) w)

/-- Paper: Complete III.4.4.1.1, p. 338. In the normalized terms the
nonconstant words give a basis, and each split has coefficient one. -/
public theorem normalized_basis (U : HodgeTateBar A π Q l)
    (inj : Function.Injective (algebraMap A Kloc))
    (hf : ∀ k : ℕ, IsUnit (k.factorial : Kloc))
    (b : ∀ n : ℕ, Module.Basis (E n) A (U.bar.obj ⦋n⦌))
    (hb : ∀ n a, U.embed ⦋n⦌ (b n a) = monomial a
      (∏ i ∈ a.support, Ring.inverse ((a i).factorial : Kloc))) :
    let N := (RelativeAlgebra.cochains A).obj U.bar
    let inc := (RelativeTotal.inclusion A).app ((RelativeAlgebra.modules A).obj U.bar)
    ∃ v : ∀ n, Module.Basis (Fin n → Letter l) A (N.X n),
      (∀ n (I : Fin n ↪o Fin l), U.embed ⦋n⦌ (inc.f n (v n (atom ∘ I))) =
        ∏ k, X (k,I k)) ∧
      ∀ n (x : N.X n) w, (v (n+1)).repr (N.d n (n+1) x) w = -cut ((v n).repr x) w := by
  let V₀ := (RelativeAlgebra.modules A).obj U.bar
  let c : Coordinates U := ⟨b,inj,fun n => readCoeff_basis (b n)
    (U.embed ⦋n⦌).toLinearMap (hb n) hf⟩
  choose v hv hr using word_basis c
  refine ⟨v,?_,?_⟩
  · intro n I
    change U.embed ⦋n⦌ (((RelativeTotal.inclusion A).app V₀).f n (v n (atom ∘ I))) = _
    rw [RelativeTotal.inclusion_val, hv]
    exact (hb n _).trans (monomial_ordered I)
  · intro n x w
    change RelativeTotal.term V₀ n at x
    change (v (n+1)).repr ((RelativeTotal.normalized V₀).d n (n+1) x) w = -cut ((v n).repr x) w
    erw [RelativeTotal.normalized_d, hr]
    change (c.b _).repr (RelativeTotal.step V₀ n x).val (pack w) = _
    erw [RelativeTotal.step_val, show ⇑((v n).repr x) = _ from funext (hr n x)]
    exact coface_sum c x.val w

end Masullo.ADIII.HTCuts
