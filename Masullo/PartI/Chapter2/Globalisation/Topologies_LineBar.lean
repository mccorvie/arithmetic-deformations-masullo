module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Polynomials
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Masullo.PartI.Chapter1.TaylorModel.TangentNerve.Quotient
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.ChartClasses.Normalization

/-! # Polynomial cochains of the additive line

Complete Proposition I.2.3.3.2, pp. 66–67. Vertex selections are represented
by oriented differences, and normalization uses algebraic codegeneracies. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent.Bar
open CategoryTheory Limits AlgebraicTopology HomologicalComplex MvPolynomial
open Masullo.ADII.Hab.AdditiveBar
open Masullo.ADII.Hab.TangentNerve (path path_zero path_step path_diff diff)
open scoped Simplicial

section Polynomial
variable (R : Type) [CommRing R]
local notation "P[" n "]" => MvPolynomial (Fin n) R

/-- Oriented differences between arbitrary vertices of the bar nerve. -/
@[expose] def edge {n : ℕ} (a b : Fin (n+1)) : P[n] :=
  path 0 X b - path 0 X a

theorem edge_self {n : ℕ} (a : Fin (n+1)) : edge R a a = 0 := sub_self _

theorem edge_trans {n : ℕ} (a b c : Fin (n+1)) : edge R a b + edge R b c = edge R a c := by
  simp only [edge]; abel

theorem edge_adjacent {n : ℕ} (i : Fin n) : edge R i.castSucc i.succ = X i := by
  rw [edge, path_step, add_sub_cancel_left]

/-- Vertex selections act by summing the intervening increments. -/
@[expose] def select {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) : P[n] →ₐ[R] P[m] :=
  aeval fun i => edge R (α i.castSucc) (α i.succ)

theorem select_X {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (i : Fin n) :
    select R α (X i) = edge R (α i.castSucc) (α i.succ) := aeval_X _ _

theorem select_C {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (a : R) :
    select R α (C a) = C a := by rw [select, aeval_C, MvPolynomial.algebraMap_eq]

theorem select_edge {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (a b : Fin (n+1)) :
    select R α (edge R a b) = edge R (α a) (α b) := by
  have h (a : Fin (n+1)) : select R α (path 0 X a) = edge R (α 0) (α a) := by
    induction a using Fin.induction with
    | zero => rw [path_zero, map_zero, edge_self]
    | succ i ih => rw [path_step, map_add, ih, select, aeval_X, edge_trans]
  rw [edge, map_sub, h, h, edge, edge, edge]
  abel

theorem select_id (n : ℕ) : select R (id : Fin (n+1) → Fin (n+1)) = AlgHom.id R _ := by
  apply algHom_ext
  intro i
  rw [select, aeval_X, id_eq, id_eq, edge_adjacent]
  rfl

theorem select_comp {n m l : ℕ} (α : Fin (n+1) → Fin (m+1)) (β : Fin (m+1) → Fin (l+1)) :
    (select R β).comp (select R α) = select R (β ∘ α) := by
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply, select_X, select_edge, select_X]
  rfl

private theorem edge_skip {n : ℕ} (i : Fin (n+2)) (j : Fin n) :
    edge R (i.succAbove j.castSucc) (i.succAbove j.succ) =
      (coface i : P[n] →ₐ[R] P[n+1]) (X j) := by
  rw [coface, aeval_X]
  split
  · rename_i h
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa only [Fin.le_def, Fin.val_castSucc] using h),
      Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega),
      Fin.succ_castSucc, edge_adjacent]
  · rename_i h
    split
    · rename_i he
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega),
        ← edge_trans R _ (j.castSucc.succ) _, edge_adjacent, Fin.succ_castSucc, edge_adjacent]
    · rename_i he
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega),
        Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
        ← Fin.succ_castSucc, edge_adjacent]

theorem select_coface {n : ℕ} (i : Fin (n+2)) : select R i.succAbove = (coface i : P[n] →ₐ[R] P[n+1]) := by
  apply algHom_ext
  intro j
  rw [select_X, edge_skip]

theorem zeroAt_select {n : ℕ} (i : Fin (n+1)) :
    zeroAt i = (rename i.succAbove).comp (select R i.predAbove) := by
  apply algHom_ext
  intro j
  rw [zeroAt, aeval_X, AlgHom.comp_apply, select_X]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, Fin.predAbove_castSucc_of_le _ _ le_rfl,
      Fin.predAbove_succ_of_le _ _ le_rfl, edge_self, map_zero]
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with hj | hj
    · have h₁ : i.predAbove j.castSucc = (j.castPred (Fin.ne_last_of_lt hj)).castSucc := by
        apply Fin.ext
        rw [Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hj.le)]
        rfl
      have h₂ : i.predAbove j.succ = (j.castPred (Fin.ne_last_of_lt hj)).succ := by
        apply Fin.ext
        rw [Fin.predAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *; omega)]
        rfl
      rw [h₁, h₂, edge_adjacent, rename_X, Fin.succAbove_of_castSucc_lt]
      · exact congrArg MvPolynomial.X (Fin.castSucc_castPred _ (Fin.ne_last_of_lt hj))
      · rw [Fin.castSucc_castPred]; exact hj
    · have h₁ : i.predAbove j.castSucc = (j.pred (Fin.ne_zero_of_lt hj)).castSucc := by
        apply Fin.ext
        rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hj)]
        rfl
      have h₂ : i.predAbove j.succ = (j.pred (Fin.ne_zero_of_lt hj)).succ := by
        rw [Fin.predAbove_succ_of_le _ _ hj.le, Fin.succ_pred]
      rw [h₁, h₂, edge_adjacent, rename_X, Fin.succAbove_of_le_castSucc]
      · rw [Fin.succ_pred]
      · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred] at *; omega

end Polynomial

section Diagram
variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]

/-- The full polynomial bar complex, constructed as a cosimplicial module. -/
@[expose] def diagram : CosimplicialObject (ModuleCat.{0} k) where
  obj a := ModuleCat.of k (MvPolynomial (Fin a.len) R)
  map f := ModuleCat.ofHom ((select R f.toOrderHom).toLinearMap.restrictScalars k)
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (select_id R a.len) x
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (DFunLike.congr_fun (select_comp R f.toOrderHom g.toOrderHom) x).symm

local notation "BC" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat k)) (diagram k R))

private theorem alt_d_apply (X : CosimplicialObject (ModuleCat.{0} k)) (n : ℕ) (x : X.obj ⦋n⦌) :
    ((alternatingCofaceMapComplex (ModuleCat k)).obj X).d n (n+1) x =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • X.δ i x := by
  have hd : ((alternatingCofaceMapComplex (ModuleCat k)).obj X).d n (n+1) =
      AlternatingCofaceMapComplex.objD X n := CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  refine (ConcreteCategory.congr_hom hd x).trans ?_
  change ((AlternatingCofaceMapComplex.objD X n).hom) x = _
  rw [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]

private theorem bar_face (n : ℕ) (i : Fin (n+2)) (x : MvPolynomial (Fin n) R) :
    (diagram k R).δ i x = coface i x := DFunLike.congr_fun (select_coface R i) x

theorem bar_d (n : ℕ) (x : MvPolynomial (Fin n) R) : (BC).d n (n+1) x = delta R n x := by
  exact (alt_d_apply k (diagram k R) n x).trans (by
    rw [delta_apply]
    exact Finset.sum_congr rfl (fun i _ => congrArg ((-1 : ℤ)^i.val • ·) (bar_face k R n i x)))

theorem bar_norm (n : ℕ) (x : MvPolynomial (Fin n) R)
    (hx : Masullo.ADII.Hab.PowerDescent.Coface.Normalized (diagram k R) n x) : x ∈ normalized R n := by
  cases n with
  | zero => exact mem_zero _
  | succ n =>
    apply (mem_normalized x).mpr
    intro i
    rw [zeroAt_select, AlgHom.comp_apply]
    have h : select R i.predAbove x = 0 := hx i
    rw [h, map_zero]

end Diagram

section Pull
variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Pull back coefficients and scale the edge variables by a fixed coefficient. -/
@[expose] def pullAlg (f : R →ₐ[k] S) (c : S) (n : ℕ) : MvPolynomial (Fin n) R →ₐ[k] MvPolynomial (Fin n) S :=
  ((aeval (fun i => C c * MvPolynomial.X i)).restrictScalars k).comp (MvPolynomial.mapAlgHom f)

theorem pullAlg_X (f : R →ₐ[k] S) (c : S) (n : ℕ) (i : Fin n) :
    pullAlg f c n (MvPolynomial.X i) = C c * MvPolynomial.X i := by
  simp only [pullAlg, AlgHom.comp_apply, mapAlgHom_apply, map_X, AlgHom.restrictScalars_apply, aeval_X]

theorem pullAlg_C (f : R →ₐ[k] S) (c : S) (n : ℕ) (a : R) : pullAlg f c n (C a) = C (f a) := by
  simp only [pullAlg, AlgHom.comp_apply, mapAlgHom_apply, map_C, AlgHom.restrictScalars_apply, aeval_C, MvPolynomial.algebraMap_eq, AlgHom.coe_toRingHom]

theorem pullAlg_edge (f : R →ₐ[k] S) (c : S) {n : ℕ} (a b : Fin (n+1)) :
    pullAlg f c n (edge R a b) = C c * edge S a b := by
  have h (a : Fin (n+1)) : pullAlg f c n (path 0 MvPolynomial.X a) = C c * path 0 MvPolynomial.X a := by
    induction a using Fin.induction with
    | zero => rw [path_zero, map_zero, path_zero, mul_zero]
    | succ i ih => rw [path_step, map_add, ih, pullAlg_X, path_step, mul_add]
  rw [edge, map_sub, h, h, edge, mul_sub]

theorem pullAlg_select (f : R →ₐ[k] S) (c : S) {n m : ℕ} (α : Fin (n+1) → Fin (m+1))
    (p : MvPolynomial (Fin n) R) : pullAlg f c m (select R α p) = select S α (pullAlg f c n p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [select_C, pullAlg_C, pullAlg_C, select_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, ha, select_X, pullAlg_edge, pullAlg_X, select_C]

/-- The pullback in all cochain degrees. -/
@[expose] def pullNat (f : R →ₐ[k] S) (c : S) : diagram k R ⟶ diagram k S where
  app a := ModuleCat.ofHom (pullAlg f c a.len).toLinearMap
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x => pullAlg_select f c g.toOrderHom x)

end Pull
end Masullo.Complete.Globalisation.LineDescent.Bar
