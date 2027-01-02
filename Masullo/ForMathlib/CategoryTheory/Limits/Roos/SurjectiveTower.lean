module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.DimShift
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Roos acyclicity of countable towers with surjective transitions

Resolve a tower by the product of co-representables on its vertices
and the product on its adjacent pairs. The difference map on sections
is surjective by recursively lifting along the transitions.
-/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits Opposite

namespace SurjectiveTower
variable {B : Type} [CommRing B] (F : ℕᵒᵖ ⥤ ModuleCat.{0} B)

local notation "M(" n ")" => Functor.obj F (op n)
local notation "P" => coRep (fun n : ℕ => op n) (fun n => M(n))
local notation "T" => coRep (fun n : ℕ => op (n+1)) (fun n => M(n))

private def step (n : ℕ) : op (n+1) ⟶ op n := (homOfLE n.le_succ).op

private def diagonal : F ⟶ P where
  app k := ModuleCat.ofHom (LinearMap.pi fun i : ℕ => LinearMap.pi fun h =>
    (F.map h).hom : F.obj k →ₗ[B] ∀ i : ℕ, (k ⟶ op i) → ↑(F.obj (op i)))
  naturality k l f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => funext fun h => ?_)
    exact ConcreteCategory.congr_hom (F.map_comp f h).symm x

private theorem diagonal_inj (k : ℕᵒᵖ) : Function.Injective (diagonal F |>.app k).hom := by
  intro x y e
  have w : (F.map (𝟙 k)).hom x = (F.map (𝟙 k)).hom y :=
    congrArg (fun z : (P).obj k => z k.unop (𝟙 k)) e
  rw [F.map_id] at w
  exact w

private def difference : P ⟶ T where
  app k := ModuleCat.ofHom (LinearMap.pi fun i : ℕ => LinearMap.pi fun h =>
    evₗ (j := fun n : ℕ => op n) (M := fun n => M(n)) i (h ≫ step i) -
      (F.map (step i)).hom.comp (evₗ (j := fun n : ℕ => op n) (M := fun n => M(n)) (i+1) h) :
        (P).obj k →ₗ[B] ∀ i : ℕ, (k ⟶ op (i+1)) → ↑(F.obj (op i)))
  naturality k l f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => funext fun h => ?_)
    exact congrArg (fun g => x i g - (F.map (step i)).hom (x (i+1) (f ≫ h)))
      (Category.assoc f h (step i)).symm

private theorem diff_diagonal (k : ℕᵒᵖ) (x : F.obj k) :
    ((difference F).app k).hom (((diagonal F).app k).hom x) = 0 := by
  funext i h
  exact sub_eq_zero.mpr (ConcreteCategory.congr_hom (F.map_comp h (step i)) x)

private theorem kernel_at (k : ℕᵒᵖ) (x : (P).obj k)
    (hx : ((difference F).app k).hom x = 0) (i : ℕ) (h : k ⟶ op i) :
    (F.map h).hom (x k.unop (𝟙 k)) = x i h := by
  have e (j : ℕ) (l : k ⟶ op (j+1)) :
      (F.map (step j)).hom (x (j+1) l) = x j (l ≫ step j) :=
    (sub_eq_zero.mp (congrFun (congrFun hx j) l)).symm
  have aux (j : ℕ) (hij : i ≤ j) (u : k ⟶ op j) :
      (F.map (homOfLE hij).op).hom (x j u) = x i h := by
    induction hij with
    | refl =>
      rw [Subsingleton.elim (homOfLE (le_refl i)).op (𝟙 _), F.map_id, Subsingleton.elim u h]
      rfl
    | @step j hij ih =>
      have r : (homOfLE (Nat.le.step hij)).op = step j ≫ (homOfLE hij).op :=
        Subsingleton.elim _ _
      rw [r, F.map_comp]
      exact (congrArg (F.map (homOfLE hij).op).hom (e j u)).trans (ih _)
  exact aux k.unop (leOfHom h.unop) (𝟙 k)

private theorem solve (hF : ∀ n, Function.Surjective (F.map (step n)).hom)
    (z : ∀ i : ℕ, ↑(F.obj (op i))) :
    ∃ x : ∀ i : ℕ, ↑(F.obj (op i)), ∀ i, x i - (F.map (step i)).hom (x (i+1)) = z i := by
  choose a ha using hF
  let b (i : ℕ) (u : ↑(F.obj (op i))) := a i (u - z i)
  let x (n : ℕ) : ↑(F.obj (op n)) := Nat.rec (motive := fun i => ↑(F.obj (op i))) 0 b n
  refine ⟨x, fun i => ?_⟩
  change x i - (F.map (step i)).hom (a i (x i - z i)) = z i
  rw [ha, sub_sub_cancel]

private theorem diff_surj (hF : ∀ n, Function.Surjective (F.map (step n)).hom)
    (k : ℕᵒᵖ) : Function.Surjective ((difference F).app k).hom := by
  intro y
  let z (i : ℕ) : ↑(F.obj (op i)) := if h : i + 1 ≤ k.unop then y i (homOfLE h).op else 0
  obtain ⟨x, hx⟩ := solve F hF z
  refine ⟨fun i _ => x i, ?_⟩
  funext i u
  refine (hx i).trans ?_
  exact (dite_eq_left (leOfHom u.unop)).trans rfl

private theorem diag_cancel (p : ℕ) {x y : Cochains F p}
    (e : natₗ (diagonal F) p x = natₗ (diagonal F) p y) : x = y :=
  funext fun s => diagonal_inj F _ (congrFun e s)

private theorem diag_exact (p : ℕ) (y : Cochains (P) p) (h : natₗ (difference F) p y = 0) :
    ∃ x : Cochains F p, natₗ (diagonal F) p x = y := by
  refine ⟨fun s => y s (s.obj (Fin.last p)).unop (𝟙 _), ?_⟩
  funext s i u
  exact kernel_at F _ (y s) (congrFun h s) i u

private theorem lift_cochains (hF : ∀ n, Function.Surjective (F.map (step n)).hom)
    (p : ℕ) (y : Cochains (T) p) : ∃ x, natₗ (difference F) p x = y := by
  choose x hx using fun s : Fin (p+1) ⥤ ℕᵒᵖ => diff_surj F hF _ (y s)
  exact ⟨x, funext hx⟩

private theorem lift_zero (hF : ∀ n, Function.Surjective (F.map (step n)).hom)
    (z : Cochains (T) 0) (hz : dₗ _ 0 z = 0) :
    ∃ x : Cochains (P) 0, dₗ _ 0 x = 0 ∧ natₗ (difference F) 0 x = z := by
  obtain ⟨x, hx⟩ := solve F hF (fun i => z (ComposableArrows.mk₀ (op (i+1))) i (𝟙 _))
  refine ⟨fun _ => coRepMk fun i _ => x i, ?_, ?_⟩
  · funext σ
    refine coRep_ext fun i h => ?_
    rw [dₗ_apply, map_sum, Fin.sum_univ_two]
    dsimp only
    rw [map_zsmul, map_zsmul, evₗ_map, evₗ_map, evₗ_coRepMk, evₗ_coRepMk]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      add_neg_cancel]
    rfl
  · funext σ
    refine coRep_ext fun i h => ?_
    refine (hx i).trans ?_
    have e := congrArg (evₗ i (𝟙 (op (i+1)))) (compat_of_d _ z hz h)
    refine e.symm.trans ?_
    rw [evₗ_map, Category.comp_id]
    exact congrArg (evₗ i h) (cochain_zero_eq _ z σ).symm

private theorem lift_cycles (hF : ∀ n, Function.Surjective (F.map (step n)).hom)
    (p : ℕ) (z : Cochains (T) p) (hz : dₗ _ p z = 0) :
    ∃ x : Cochains (P) p, dₗ _ p x = 0 ∧ natₗ (difference F) p x = z := by
  cases p with
  | zero => exact lift_zero F hF z hz
  | succ p =>
    obtain ⟨c, hc⟩ := roAcyclic_coRep _ _ p z hz
    obtain ⟨y, hy⟩ := lift_cochains F hF p c
    refine ⟨dₗ _ p y, d_d_apply _ _ _, ?_⟩
    rw [← d_natₗ, hy, hc]

/-- The difference sequence gives a length-one resolution by products
of co-representable diagrams. -/
theorem vanishing (hF : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    RoAcyclic F := by
  intro p y hy
  obtain ⟨x, hx⟩ := roAcyclic_coRep _ _ p (natₗ (diagonal F) (p+1) y)
    (by rw [d_natₗ, hy, map_zero])
  have hz : dₗ _ p (natₗ (difference F) p x) = 0 := by
    rw [d_natₗ, hx]
    exact funext fun s => diff_diagonal F _ (y s)
  obtain ⟨e, he, hw⟩ := lift_cycles F hF p _ hz
  obtain ⟨c, hc⟩ := diag_exact F p (x-e) (by rw [map_sub, hw, sub_self])
  refine ⟨c, diag_cancel F _ ?_⟩
  rw [← d_natₗ, hc, map_sub, hx, he, sub_zero]

end SurjectiveTower
end Masullo.Roos
