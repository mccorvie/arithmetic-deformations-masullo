module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Shift
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Contractions which append a vertex

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). A cosimplicial module with a contraction
against the last coface has no cohomology in positive degrees. The strings in a category with a
terminal object `t` can be extended by `t`, compatibly with all the other faces.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe v w v₁ u₁

section Module
variable {R : Type v} [CommRing R] (X : CosimplicialObject (ModuleCat.{w} R))

theorem alternating_d_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (X.map (SimplexCategory.δ i)).hom x := by
  have e : ((alternatingCofaceMapComplex _).obj X).d n (n + 1) =
      AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  refine (ConcreteCategory.congr_hom e x).trans ?_
  have e' : (AlternatingCofaceMapComplex.objD X n).hom =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (X.map (SimplexCategory.δ i)).hom := by
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      CosimplicialObject.δ]
  refine (LinearMap.congr_fun e' x).trans ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

/-- Maps which split the last coface and commute with the other cofaces. -/
structure LastContraction where
  /-- The contraction. -/
  map : ∀ n : ℕ, X.obj ⦋n + 1⦌ →ₗ[R] X.obj ⦋n⦌
  /-- The last coface is split. -/
  last : ∀ n x, map n ((X.map (SimplexCategory.δ (Fin.last (n + 1)))).hom x) = x
  /-- The other cofaces commute with the contraction. -/
  other : ∀ n (i : Fin (n + 2)) x, map (n + 1) ((X.map (SimplexCategory.δ i.castSucc)).hom x) =
    (X.map (SimplexCategory.δ i)).hom (map n x)

variable {X}

private theorem sign_cancel {M : Type*} [AddCommGroup M] {a x : M} (n : ℕ)
    (h : a + (-1 : ℤ) ^ (n + 2) • x = 0) : (-1 : ℤ) ^ (n + 1) • a = x := by
  have hp : (-1 : ℤ) ^ (n + 1 + (n + 2)) = -1 := Odd.neg_one_pow ⟨n + 1, by ring⟩
  rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, ← pow_add, hp, neg_smul, one_smul, neg_neg]

/-- In positive degrees every cocycle is a boundary. -/
theorem LastContraction.boundary (h : LastContraction X) (n : ℕ) (x : X.obj ⦋n + 1⦌)
    (hx : (((alternatingCofaceMapComplex _).obj X).d (n + 1) (n + 2)).hom x = 0) :
    IsBoundary ((alternatingCofaceMapComplex _).obj X) (n + 1) x := by
  have e := (alternating_d_apply X (n + 1) x).symm.trans hx
  have e' := (congrArg (h.map (n + 1)) e).trans (map_zero _)
  rw [map_sum, Fin.sum_univ_castSucc] at e'
  have h₁ : ∑ i : Fin (n + 2), h.map (n + 1) ((-1 : ℤ) ^ i.castSucc.val •
      (X.map (SimplexCategory.δ i.castSucc)).hom x) =
        (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom (h.map n x) := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (alternating_d_apply X n _).symm
    exact (map_zsmul _ _ _).trans (congrArg ((-1 : ℤ) ^ i.val • ·) (h.other n i x))
  have h₂ : h.map (n + 1) ((-1 : ℤ) ^ (Fin.last (n + 2)).val •
      (X.map (SimplexCategory.δ (Fin.last (n + 2)))).hom x) = (-1 : ℤ) ^ (n + 2) • x :=
    (map_zsmul _ _ _).trans (congrArg ((-1 : ℤ) ^ (n + 2) • ·) (h.last (n + 1) x))
  rw [h₁, h₂] at e'
  refine ⟨(-1 : ℤ) ^ (n + 1) • h.map n x, ?_⟩
  refine (map_zsmul _ _ _).trans ?_
  exact sign_cancel n e'

/-- A cocycle in degree zero is recovered from its first coface. -/
theorem LastContraction.degree_zero (h : LastContraction X) (x : X.obj ⦋0⦌)
    (hx : (((alternatingCofaceMapComplex _).obj X).d 0 1).hom x = 0) :
    h.map 0 ((X.map (SimplexCategory.δ 0)).hom x) = x := by
  have e := (alternating_d_apply X 0 x).symm.trans hx
  rw [Fin.sum_univ_two] at e
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at e
  have e' := add_neg_eq_zero.mp e
  exact (congrArg (h.map 0) e').trans (h.last 0 x)

end Module

section Append
variable {W : Type u₁} [Category.{v₁} W] {t : W}

private theorem terminal_subsingleton {n : ℕ} (x y : WithTerminal (Fin n)) :
    Subsingleton (x ⟶ y) := by
  cases x with
  | of a =>
    cases y with
    | of b => exact inferInstanceAs (Subsingleton (a ⟶ b))
    | star => exact inferInstanceAs (Subsingleton PUnit)
  | star =>
    cases y with
    | of b => exact inferInstanceAs (Subsingleton PEmpty)
    | star => exact inferInstanceAs (Subsingleton PUnit)

private def lastObj (n : ℕ) : Fin (n + 1) → WithTerminal (Fin n) :=
  Fin.lastCases .star .of

private theorem lastObj_last (n : ℕ) : lastObj n (Fin.last n) = .star := Fin.lastCases_last

private theorem lastObj_castSucc (n : ℕ) (i : Fin n) : lastObj n i.castSucc = .of i :=
  Fin.lastCases_castSucc i

private theorem lastObj_hom {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    Nonempty (lastObj n i ⟶ lastObj n j) := by
  induction j using Fin.lastCases with
  | last =>
    rw [lastObj_last]
    exact ⟨WithTerminal.starTerminal.from _⟩
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd (lt_of_le_of_lt h (Fin.castSucc_lt_last j)) (lt_irrefl _)
    | cast i =>
      rw [lastObj_castSucc, lastObj_castSucc]
      exact ⟨homOfLE (Fin.castSucc_le_castSucc_iff.mp h)⟩

private theorem lastObj_face_last {n : ℕ} (i : Fin (n + 2)) :
    lastObj (n + 2) (i.castSucc.succAbove (Fin.last (n + 1))) = .star := by
  rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
  exact lastObj_last _

private theorem lastObj_face {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    lastObj (n + 2) (i.castSucc.succAbove j.castSucc) = .of (i.succAbove j) := by
  rw [Fin.castSucc_succAbove_castSucc]
  exact lastObj_castSucc _ _

/-- The linear order with one more element at the end, as the same order with a terminal object. -/
private def lastFunctor (n : ℕ) : Fin (n + 1) ⥤ WithTerminal (Fin n) where
  obj := lastObj n
  map h := (lastObj_hom (leOfHom h)).some
  map_id _ := (terminal_subsingleton _ _).elim _ _
  map_comp _ _ := (terminal_subsingleton _ _).elim _ _

private theorem functor_eq {C : Type*} [Category* C] {n : ℕ} {F F' : C ⥤ WithTerminal (Fin n)}
    (h : ∀ x, F.obj x = F'.obj x) : F = F' :=
  CategoryTheory.Functor.ext h fun _ _ _ => (terminal_subsingleton _ _).elim _ _

/-- A string extended by the terminal object. -/
def append {n : ℕ} (p : ∀ x : W, x ⟶ t)
    (hp : ∀ {x y : W} (f : x ⟶ y), f ≫ p y = p x) (τ : Fin (n + 1) ⥤ W) : Fin (n + 2) ⥤ W :=
  lastFunctor (n + 1) ⋙ WithTerminal.lift τ (fun i => p (τ.obj i)) fun _ _ f => hp (τ.map f)

/-- The last face of an extended string is the string. -/
theorem append_last {n : ℕ} (p : ∀ x : W, x ⟶ t)
    (hp : ∀ {x y : W} (f : x ⟶ y), f ≫ p y = p x) (τ : Fin (n + 1) ⥤ W) :
    (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.monotone.functor ⋙ append p hp τ = τ := by
  have h : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.monotone.functor ⋙
      lastFunctor (n + 1) = WithTerminal.incl := by
    refine functor_eq fun i => ?_
    have e : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i = i.castSucc :=
      Fin.succAbove_last_apply i
    exact (congrArg (lastObj (n + 1)) e).trans (lastObj_castSucc _ _)
  refine (congrArg (· ⋙ WithTerminal.lift τ (fun i => p (τ.obj i)) fun _ _ f => hp (τ.map f))
    h).trans ?_
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The other faces of an extended string are the extensions of the faces. -/
theorem append_other {n : ℕ} (p : ∀ x : W, x ⟶ t)
    (hp : ∀ {x y : W} (f : x ⟶ y), f ≫ p y = p x) (i : Fin (n + 2)) (τ : Fin (n + 2) ⥤ W) :
    (SimplexCategory.δ i.castSucc).toOrderHom.monotone.functor ⋙ append p hp τ =
      append p hp ((SimplexCategory.δ i).toOrderHom.monotone.functor ⋙ τ) := by
  let θ := (SimplexCategory.δ i).toOrderHom.monotone.functor
  have h : (SimplexCategory.δ i.castSucc).toOrderHom.monotone.functor ⋙
      lastFunctor (n + 2) = lastFunctor (n + 1) ⋙ WithTerminal.map θ := by
    refine functor_eq fun j => ?_
    change lastObj (n + 2) (i.castSucc.succAbove j) = (WithTerminal.map θ).obj (lastObj (n + 1) j)
    induction j using Fin.lastCases with
    | last =>
      exact (lastObj_face_last i).trans
        (congrArg (WithTerminal.map θ).obj (lastObj_last (n + 1))).symm
    | cast j =>
      exact (lastObj_face i j).trans
        (congrArg (WithTerminal.map θ).obj (lastObj_castSucc (n + 1) j)).symm
  refine (congrArg (· ⋙ WithTerminal.lift τ (fun i => p (τ.obj i)) fun _ _ f => hp (τ.map f))
    h).trans ?_
  change lastFunctor (n + 1) ⋙ (WithTerminal.map θ ⋙ WithTerminal.lift τ (fun i => p (τ.obj i))
      fun _ _ f => hp (τ.map f)) = lastFunctor (n + 1) ⋙ WithTerminal.lift (θ ⋙ τ)
        (fun i => p ((θ ⋙ τ).obj i)) fun _ _ f => hp ((θ ⋙ τ).map f)
  refine congrArg (lastFunctor (n + 1) ⋙ ·) ?_
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · cases x <;> rfl
  · cases x with
    | of a =>
      cases y with
      | of b => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      | star => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | star =>
      cases y with
      | of b => exact f.elim
      | star => exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The last vertex of an extended string. -/
theorem append_obj_last {n : ℕ} (p : ∀ x : W, x ⟶ t)
    (hp : ∀ {x y : W} (f : x ⟶ y), f ≫ p y = p x) (τ : Fin (n + 1) ⥤ W) :
    (append p hp τ).obj (Fin.last (n + 1)) = t :=
  congrArg (WithTerminal.lift τ (fun i => p (τ.obj i)) fun _ _ f => hp (τ.map f)).obj
    (lastObj_last (n + 1))

end Append

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
