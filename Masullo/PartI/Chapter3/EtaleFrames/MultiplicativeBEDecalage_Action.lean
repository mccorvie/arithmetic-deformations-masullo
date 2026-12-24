module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Algebra
public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale

/-!
# Multiplicative décalage of a Barratt–Eccles algebra

Paper: Complete Theorem I.3.5.3.1, p. 102. For the multiplicative step see BMS,
Proposition 6.7 and Bhatt, Remark 5.11, p. 24. We use the divided differential
coordinates of Complete Definition A.7.6.11, p. 595. A chain of degree n lowers
cochain degree by n, so the output in these coordinates acquires a factor μ^n.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External
open Masullo.ADI.Scholze BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

/-- Regularity in every cochain degree, including negative degrees. -/
@[expose] def Regular (μ : R) (A : BEAlgebra R) : Prop :=
  ∀ i, IsSMulRegular (A.X.X i) μ

section Graded
variable {K : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Scalar multiplication retaining the degree. -/
@[expose] def scale (c : R) (z : El K) : El K := ⟨z.1, c • z.2⟩

theorem scale_one (z : El K) : scale (1 : R) z = z :=
  congrArg (Sigma.mk z.1) (one_smul R z.2)

theorem scale_mul (s t : R) (z : El K) : scale (s*t) z = scale s (scale t z) :=
  congrArg (Sigma.mk z.1) (mul_smul s t z.2)

theorem scale_comm (s t : R) (z : El K) : scale s (scale t z) = scale t (scale s z) :=
  congrArg (Sigma.mk z.1) (smul_comm s t z.2)

theorem run_scale (A : BEOperations R) (a : Op r) (s : Fin r → R) (x : Fin r → El A.X) :
    A.run a (fun i ↦ scale (s i) (x i)) = scale (∏ i, s i) (A.run a x) := by
  exact congrArg (Sigma.mk ((A.run a x).1))
    ((A.act (fun i ↦ (x i).1) a.val).map_smul_univ s (fun i ↦ (x i).2))

theorem term_scale (A : BEOperations R) (j : ℤ) (s : R) (x : El A.X) :
    A.term j (scale s x) = s • A.term j x := by
  unfold term scale
  dsimp only
  split
  · exact map_smul _ _ _
  · exact (smul_zero _).symm

private theorem run_slot (A : BEOperations R) (a : Op r) (x : Fin r → El A.X)
    (i : Fin r) (z : El A.X) (s : R) :
    A.run a (Function.update x i (scale s z)) =
      scale s (A.run a (Function.update x i z)) := by
  let t (j : Fin r) := if i = j then s else 1
  have ht : ∏ j, t j = s := by simp [t]
  have he : Function.update x i (scale s z) =
      fun j ↦ scale (t j) (Function.update x i z j) := by
    funext j
    by_cases h : i = j
    · subst j
      simp [t]
    · simp [t, h, Function.update_of_ne (Ne.symm h), scale_one]
  rw [he, run_scale, ht]

theorem sign_comm {M : Type} [AddCommGroup M] [Module R M] (e : ℤˣ) (s : R) (z : M) :
    e • s • z = s • e • z := smul_comm (e : ℤ) s z

end Graded

section Coordinates
variable (μ : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Forget the divided differential. -/
@[expose] def first (i : ℤ) : (etaObj μ K).X i →ₗ[R] K.X i where
  toFun z := z.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem first_injective (h : ∀ i, IsSMulRegular (K.X i) μ) (i : ℤ) :
    Function.Injective (first μ K i) := by
  intro x y e
  refine Subtype.ext (Prod.ext e (h (i+1) ?_))
  exact x.property.1.symm.trans ((congrArg (K.d i (i+1)) e).trans y.property.1)

theorem first_d (i : ℤ) (z : (etaObj μ K).X i) :
    first μ K (i+1) ((etaObj μ K).d i (i+1) z) = z.val.2 := by
  rw [etaObj_d]
  rfl

theorem d_first (i : ℤ) (z : (etaObj μ K).X i) :
    K.d i (i+1) (first μ K i z) = μ • first μ K (i+1) ((etaObj μ K).d i (i+1) z) := by
  rw [first_d]
  exact z.property.1

/-- The first coordinate of a graded pair. -/
@[expose] def project (z : El (etaObj μ K)) : El K := ⟨z.1, first μ K _ z.2⟩

/-- Replace a graded pair by its differential. -/
@[expose] def delta (z : El K) : El K := ⟨z.1+1, K.d _ _ z.2⟩

private theorem project_injective (h : ∀ i, IsSMulRegular (K.X i) μ) :
    Function.Injective (project μ K) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain ⟨rfl, he⟩ := Sigma.mk.inj e
  exact congrArg (Sigma.mk i) (first_injective μ K h i (eq_of_heq he))

private theorem project_scale (s : R) (z : El (etaObj μ K)) :
    project μ K (scale s z) = scale s (project μ K z) := rfl

private theorem delta_project (z : El (etaObj μ K)) :
    delta K (project μ K z) = scale μ (project μ K (delta (etaObj μ K) z)) :=
  congrArg (Sigma.mk (z.1+1)) (d_first μ K z.1 z.2)

end Coordinates

section Construction
variable (μ : R) (A : BEAlgebra R)
local notation "E" => etaObj μ A.X
local notation "π₁" => project μ A.X

/-- Signed argument contribution with the first coordinate replaced by the
second coordinate in slot i, without the extra factor μ from differentiating. -/
@[expose] def dividedInput (j : ℤ) (a : Op r) (x : Fin r → El E) (i : Fin r) : A.X.X j :=
  let e : ℤ := (∑ k, if k < i then (x k).1 else 0) - a.deg
  e.negOnePow • A.term j (A.run a (Function.update (π₁ ∘ x) i (π₁ (delta E (x i)))))

private theorem input_eq (j : ℤ) (a : Op r) (x : Fin r → El E) (i : Fin r) :
    A.inputTerm j a (π₁ ∘ x) i = μ • dividedInput μ A j a x i := by
  let e : ℤ := (∑ k, if k < i then (x k).1 else 0) - a.deg
  change e.negOnePow • A.term j (A.run a (Function.update (π₁ ∘ x) i
    (delta A.X (π₁ (x i))))) = _
  rw [delta_project, run_slot, term_scale, sign_comm]
  rfl

/-- The divided differential of an operation. The operad boundary is zero
in degree zero, and costs one power of μ in positive degrees. -/
@[expose] def second (j : ℤ) (a : Op r) (x : Fin r → El E) : A.X.X j :=
  μ^(a.deg-1) • A.firstTerm j a (π₁ ∘ x) +
    μ^a.deg • ∑ i, dividedInput μ A j a x i

private theorem boundary_factor (j : ℤ) (a : Op r) (x : Fin r → El A.X) :
    μ^a.deg • A.firstTerm j a x = μ • μ^(a.deg-1) • A.firstTerm j a x := by
  by_cases h : a.deg = 0
  · simp only [firstTerm, ite_eq_left h, smul_zero]
  · rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]

theorem d_scaled (a : Op r) (x : Fin r → El E) :
    let z := A.run a (π₁ ∘ x)
    A.X.d z.1 (z.1+1) (μ^a.deg • z.2) = μ • second μ A (z.1+1) a x := by
  dsimp only
  rw [map_smul, A.laws.differential a (π₁ ∘ x)]
  simp only [second, input_eq, ← Finset.smul_sum, smul_add]
  rw [boundary_factor μ A _ a]
  exact congrArg (_ + ·) (smul_comm _ _ _)

private theorem closed_second (h : Regular μ A) (a : Op r) (x : Fin r → El E) :
    let i := (A.run a (π₁ ∘ x)).1
    A.X.d (i+1) (i+1+1) (second μ A (i+1) a x) = 0 := by
  intro i
  apply h (i+1+1)
  dsimp only
  rw [smul_zero, ← map_smul, ← d_scaled]
  exact ConcreteCategory.congr_hom (A.X.d_comp_d i (i+1) (i+1+1)) _

private def evaluate (h : Regular μ A) (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
    (x : ∀ i, (E).X (p i)) : (E).X ((∑ i, p i) - n) :=
  let v : Fin r → El E := fun i ↦ ⟨p i,x i⟩
  let b : Op r := ⟨n,a⟩
  ⟨(μ^n • A.act p a (fun i ↦ first μ A.X _ (x i)), second μ A _ b v),
    d_scaled μ A b v, closed_second μ A h b v⟩

/-- The multilinear operations on the submodules of pairs. -/
def etaAction (h : Regular μ A) (p : Fin r → ℤ) :
    ((BE R).obj r).X n →ₗ[R] ((Π i, (E).X (p i)) →ₘₗ[R] (E).X ((∑ i, p i) - n)) where
  toFun a := by
    let b := μ^n • (A.act p a).compLinearMap (fun i ↦ first μ A.X (p i))
    exact MultilinearMap.mk' (evaluate μ A h p a)
      (fun x i u v ↦ first_injective μ A.X h _ (b.map_update_add x i u v))
      (fun x i c u ↦ first_injective μ A.X h _ (b.map_update_smul x i c u))
  map_add' a b := by
    apply MultilinearMap.ext
    intro x
    apply first_injective μ A.X h
    change μ^n • A.act p (a+b) _ = μ^n • A.act p a _ + μ^n • A.act p b _
    rw [map_add, add_apply, smul_add]
  map_smul' c a := by
    apply MultilinearMap.ext
    intro x
    apply first_injective μ A.X h
    change μ^n • A.act p (c • a) _ = c • μ^n • A.act p a _
    rw [map_smul, smul_apply, smul_comm]

private theorem liftBinary (h : Regular μ A) (p q : ℤ) (x : (E).X p) (y : (E).X q) :
    ∃ z : (E).X (p+q), first μ A.X _ z = A.mul p q (first μ A.X p x) (first μ A.X q y) := by
  let v : Fin 2 → El E := ![⟨p,x⟩,⟨q,y⟩]
  let z : El E := ⟨_, etaAction μ A h (fun i ↦ (v i).1) (identityVertex R 2).val (fun i ↦ (v i).2)⟩
  have e : π₁ z = scale (μ^0) (A.run (identityVertex R 2) (π₁ ∘ v)) := rfl
  have ev : π₁ ∘ v = ![⟨p,first μ A.X p x⟩, ⟨q,first μ A.X q y⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [pow_zero, scale_one, ev, A.laws.binary] at e
  generalize z = w at e
  obtain ⟨i,w⟩ := w
  obtain ⟨hi,hw⟩ := Sigma.mk.inj e
  change i = p+q at hi
  subst i
  exact ⟨w, eq_of_heq hw⟩

private def mulValue (h : Regular μ A) (p q : ℤ) (x : (E).X p) (y : (E).X q) : (E).X (p+q) :=
  (liftBinary μ A h p q x y).choose

private theorem mulValue_first (h : Regular μ A) (p q : ℤ) (x : (E).X p) (y : (E).X q) :
    first μ A.X _ (mulValue μ A h p q x y) = A.mul p q (first μ A.X p x) (first μ A.X q y) :=
  (liftBinary μ A h p q x y).choose_spec

/-- The lifted binary vertex as a bilinear multiplication. -/
def etaProduct (h : Regular μ A) (p q : ℤ) :
    (E).X p →ₗ[R] (E).X q →ₗ[R] (E).X (p+q) where
  toFun x :=
    { toFun y := mulValue μ A h p q x y
      map_add' y z := by
        apply first_injective μ A.X h
        simp only [mulValue_first, map_add]
      map_smul' c y := by
        apply first_injective μ A.X h
        simp only [RingHom.id_apply, map_smul, mulValue_first] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply first_injective μ A.X h
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      mulValue_first]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    apply first_injective μ A.X h
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      map_smul, mulValue_first]

/-- All coordinates of the operad action in the divided model. -/
@[expose, reducible] def etaOps (h : Regular μ A) : BEOperations R where
  X := E
  act p := etaAction μ A h p
  mul := etaProduct μ A h
  one := ⟨(A.one,0), A.laws.closed.trans (smul_zero _).symm, map_zero _⟩


private theorem project_run (h : Regular μ A) (a : Op r) (x : Fin r → El E) :
    π₁ ((etaOps μ A h).run a x) = scale (μ^a.deg) (A.run a (π₁ ∘ x)) := rfl

private theorem project_term (h : Regular μ A) (j : ℤ) (z : El E) :
    first μ A.X j ((etaOps μ A h).term j z) = A.term j (π₁ z) := by
  obtain ⟨i,z⟩ := z
  unfold term project
  by_cases e : i = j
  · subst j
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rfl
  · rw [dite_eq_right e, dite_eq_right e, map_zero]

private theorem project_boundary (h : Regular μ A) (j : ℤ) (a : Op r) (x : Fin r → El E) :
    first μ A.X j ((etaOps μ A h).firstTerm j a x) = μ^(a.deg-1) • A.firstTerm j a (π₁ ∘ x) := by
  unfold firstTerm
  split
  · rw [map_zero, smul_zero]
  · rw [project_term, project_run, term_scale]

private theorem project_input (h : Regular μ A) (j : ℤ) (a : Op r) (x : Fin r → El E)
    (i : Fin r) :
    first μ A.X j ((etaOps μ A h).inputTerm j a x i) = μ^a.deg • dividedInput μ A j a x i := by
  let e : ℤ := (∑ k, if k < i then (x k).1 else 0) - a.deg
  change first μ A.X j ((e.negOnePow : ℤ) • (etaOps μ A h).term j
    ((etaOps μ A h).run a (Function.update x i (delta E (x i))))) = _
  rw [map_zsmul, project_term, project_run, term_scale, Function.comp_update,
    smul_comm (e.negOnePow : ℤ) (μ^a.deg)]
  rfl

private theorem differential (h : Regular μ A) (a : Op r) (x : Fin r → El E) :
    let y := (etaOps μ A h).run a x
    (E).d y.1 (y.1+1) y.2 =
      (etaOps μ A h).firstTerm (y.1+1) a x + ∑ i, (etaOps μ A h).inputTerm (y.1+1) a x i := by
  intro y
  apply first_injective μ A.X h
  rw [first_d, map_add, map_sum, project_boundary]
  simp only [project_input, ← Finset.smul_sum]
  rfl

private theorem pack_degree {s : ℕ} {F : Fin s → ChainComplex (ModuleCat.{0} R) ℕ}
    (d : ∀ i, Homogeneous (F i)) : (Homogeneous.pack d).deg = ∑ i, (d i).deg := by
  induction s with
  | zero =>
    rw [Fin.sum_univ_zero]
    rfl
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg ((d 0).deg + ·) (ih (fun i ↦ d i.succ))

private theorem nested (h : Regular μ A) {k : Fin r → ℕ} (a : Op r) (d : ∀ i, Op (k i))
    (x : ∀ i, Fin (k i) → El E) :
    π₁ ((etaOps μ A h).run a (fun i ↦ (etaOps μ A h).run (d i) (x i))) =
      scale (μ^(a.deg + (Homogeneous.pack d).deg))
        (A.run a (fun i ↦ A.run (d i) (π₁ ∘ x i))) := by
  rw [project_run, pack_degree, pow_add, scale_mul, ← Finset.prod_pow_eq_pow_sum]
  simp only [Function.comp_def, project_run, run_scale]

/-- The full signed Barratt–Eccles identities on divided pairs. -/
theorem etaLaws (h : Regular μ A) : (etaOps μ A h).Laws where
  unit x := by
    apply project_injective μ A.X h
    rw [project_run]
    exact (congrArg (fun c ↦ scale c _) (pow_zero μ)).trans
      ((scale_one _).trans (A.laws.unit (π₁ x)))
  equivariant g a x := by
    apply project_injective μ A.X h
    let s := (-1 : R) ^ inversions g.symm (fun i ↦ (x i).1.natAbs)
    change π₁ _ = π₁ (scale s ((etaOps μ A h).run a (x ∘ g.symm)))
    rw [project_scale, project_run, project_run, A.laws.equivariant]
    exact scale_comm (μ^a.deg) s _
  substitute b a d x := by
    apply project_injective μ A.X h
    let s := (-1 : R) ^ crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).1.natAbs)
    change π₁ _ = π₁ (scale s ((etaOps μ A h).run a
      (fun i ↦ (etaOps μ A h).run (d i) (fun j ↦ x (b ⟨i,j⟩)))))
    rw [project_scale, project_run, nested μ A h a d (fun i j ↦ x (b ⟨i,j⟩)),
      A.laws.substitute]
    exact scale_comm (μ^(a.deg + (Homogeneous.pack d).deg)) s _
  differential := differential μ A h
  nullary := by
    apply project_injective μ A.X h
    rw [project_run, show (identityVertex R 0).deg = 0 from rfl, pow_zero, scale_one,
      show π₁ ∘ Fin.elim0 = Fin.elim0 from funext (fun i ↦ Fin.elim0 i)]
    exact A.laws.nullary
  binary p q x y := by
    apply project_injective μ A.X h
    have ev : π₁ ∘ ![⟨p,x⟩,⟨q,y⟩] = ![⟨p,first μ A.X p x⟩, ⟨q,first μ A.X q y⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [project_run, show (identityVertex R 2).deg = 0 from rfl, pow_zero, scale_one,
      ev, A.laws.binary]
    exact congrArg (Sigma.mk (p+q)) (mulValue_first μ A h p q x y).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Strict multiplicative décalage
on a termwise regular Barratt–Eccles algebra. -/
@[expose] def etaBE (h : Regular μ A) : BEAlgebra R := ⟨etaOps μ A h, etaLaws μ A h⟩

theorem etaBE_X (h : Regular μ A) : (etaBE μ A h).X = E := rfl

theorem first_act (h : Regular μ A) (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
    (x : ∀ i, (E).X (p i)) :
    first μ A.X _ ((etaBE μ A h).act p a x) =
      μ^n • A.act p a (fun i ↦ first μ A.X _ (x i)) := by rfl

theorem second_act (h : Regular μ A) (p : Fin r → ℤ) (a : ((BE R).obj r).X n)
    (x : ∀ i, (E).X (p i)) :
    ((etaBE μ A h).act p a x : (E).X _).val.2 =
      second μ A ((∑ i, p i) - n + 1) (r := r) ⟨n,a⟩ (fun i ↦ ⟨p i,x i⟩) := by rfl

theorem first_one (h : Regular μ A) : first μ A.X 0 (etaBE μ A h).one = A.one := rfl

theorem first_mul (h : Regular μ A) (p q : ℤ) (x : (E).X p) (y : (E).X q) :
    first μ A.X _ ((etaBE μ A h).mul p q x y) = A.mul p q (first μ A.X p x) (first μ A.X q y) :=
  mulValue_first μ A h p q x y

end Construction
end Masullo.Complete.EInfinity.BEDecalage
