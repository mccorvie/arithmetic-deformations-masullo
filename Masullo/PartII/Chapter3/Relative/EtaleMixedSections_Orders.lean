module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_TowerLimit
public import Mathlib.CategoryTheory.Functor.OfSequence
import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLefflerDerivedVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Quasi-isomorphisms along surjective towers of complexes
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open CategoryTheory Limits Opposite DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u
local notation "upZ" => ComplexShape.up ℤ
local notation "CAb" => CochainComplex Ab ℤ

-- As in the proof of orderLimit_unit_isIso.
private theorem naturals_acyclic (T : ℕᵒᵖ ⥤ Ab.{u})
    (h : ∀ n : ℕ, Function.Surjective (T.map (homOfLE (Nat.le_succ n)).op)) :
    (lim : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ _).rightAcyclic T := by
  apply Rlim.rightAcyclic_lim_of_isMittagLeffler
  apply Functor.isMittagLeffler_of_surjective
  suffices ∀ (n m : ℕ) (g : op m ⟶ op n), Function.Surjective (T.map g) from
    fun {i j} f => this j.unop i.unop f
  intro n m g
  have le : n ≤ m := leOfHom g.unop
  induction m, le using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim g (𝟙 _), T.map_id]
    exact Function.surjective_id
  | succ m hnm ih =>
    let f := (homOfLE hnm).op
    rw [Subsingleton.elim g ((homOfLE (Nat.le_succ m)).op ≫ f), T.map_comp]
    exact (ih f).comp (h m)

variable {K L : ℕ → CochainComplex Ab.{u} ℤ} (p : (n : ℕ) → K (n+1) ⟶ K n) (q : (n : ℕ) → L (n+1) ⟶ L n)

/-- Regard the sequence as a complex of inverse systems. -/
@[expose] def orders : CochainComplex (ℕᵒᵖ ⥤ Ab.{u}) ℤ where
  X i := Functor.ofOpSequence (X := fun n ↦ (K n).X i) (fun n ↦ (p n).f i)
  d i j := NatTrans.ofOpSequence (fun n ↦ (K n).d i j) (fun n ↦ by
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    exact (p n).comm i j)
  shape i j h := NatTrans.ext (funext fun n ↦ (K n.unop).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun n ↦ (K n.unop).d_comp_d i j k)

/-- The induced morphism of complexes of inverse systems. -/
@[expose] def ordersMap (a : ∀ n, K n ⟶ L n)
    (ha : ∀ n, p n ≫ a n = a (n+1) ≫ q n) : orders p ⟶ orders q where
  f i := NatTrans.ofOpSequence (fun n ↦ (a n).f i) (fun n ↦ by
    dsimp only [orders]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    exact HomologicalComplex.congr_hom (ha n) i)
  comm' i j _ := NatTrans.ext (funext fun n ↦ (a n.unop).comm i j)

theorem orders_bound (h : ∀ n, (K n).IsStrictlyGE 0) :
    (orders p).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦
    CategoryTheory.Functor.isZero _ (fun n ↦ (K n.unop).isZero_of_isStrictlyGE 0 i hi)

private theorem orders_acyclic (h : ∀ n i, Function.Surjective ((p n).f i)) (i : ℤ) :
    (lim : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ _).rightAcyclic ((orders p).X i) := by
  apply naturals_acyclic
  intro n
  dsimp only [orders]
  erw [Functor.ofOpSequence_map_homOfLE_succ]
  exact h n i

theorem orders_quasi (a : ∀ n, K n ⟶ L n) (ha : ∀ n, p n ≫ a n = a (n+1) ≫ q n)
    (hp : ∀ n i, Function.Surjective ((p n).f i))
    (hq : ∀ n i, Function.Surjective ((q n).f i))
    (hb : ∀ n, (K n).IsStrictlyGE 0) (hc : ∀ n, (L n).IsStrictlyGE 0)
    (h : ∀ n, QuasiIso (a n)) :
    QuasiIso ((lim.mapHomologicalComplex upZ).map (ordersMap p q a ha)) := by
  have h₀ : QuasiIso (ordersMap p q a ha) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr (fun n ↦ h n.unop)
  exact lim.quasiIso_mapHomologicalComplex_of_rightAcyclic (ordersMap p q a ha)
    ⟨0, orders_bound p hb⟩ ⟨0, orders_bound q hc⟩
    (orders_acyclic p hp) (orders_acyclic q hq)

end Masullo.PartII.Chapter3.EtaleMixed.Sections
