module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittSection
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Pointwise

/-!
# Multiplication on the period tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Evaluate the transition on lifts to full Witt vectors, for any
two levels.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)

local notation "W(" k ")" => periodTrunc p F a b k
local notation "T" => periodTower S p F a b
local notation "σ" => successor

theorem transition_truncate {j k : ℕ} (h : j ≤ k)
    (V : (objects S).FullSubcategoryᵒᵖ) (x : WittVector p (F.obj.obj V)) :
    ((T).map (homOfLE h).op).hom.app V (WittVector.truncate k x) =
      WittVector.truncate j x := by
  induction k, h using Nat.le_induction with
  | base =>
    have hw : (T).map (homOfLE (le_refl j)).op = 𝟙 ((T).obj (op j)) :=
      (congrArg (T).map (Subsingleton.elim _ (𝟙 (op j)))).trans ((T).map_id _)
    rw [hw]
    rfl
  | succ k h ih =>
    have he : (homOfLE (h.trans (Nat.le_succ k))).op =
        (homOfLE (Nat.le_succ k)).op ≫ (homOfLE h).op := Subsingleton.elim _ _
    have hk : (T).map (homOfLE k.le_succ).op = periodTruncation p F a b k :=
      Functor.ofOpSequence_map_homOfLE_succ (X := fun k => W(k)) (periodTruncation p F a b) k
    rw [he, Functor.map_comp, hk]
    change ((T).map (homOfLE h).op).hom.app V
      (TruncatedWittVector.truncate k.le_succ (WittVector.truncate (k+1) x)) = _
    rw [TruncatedWittVector.truncate_wittVector_truncate, ih]

/-- Inclusion into the tail of the period tower. -/
@[expose] def liftTower (hF : ∀ V, PerfectRing (F.obj.obj V) p) : T ⟶ σ ⋙ T where
  app n := liftOne p F a b hF n.unop
  naturality := by
    intro n m r
    ext V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p n.unop (F.obj.obj V) x
    change (liftOne p F a b hF m.unop).hom.app V
      (((T).map (homOfLE (leOfHom r.unop)).op).hom.app V (WittVector.truncate n.unop y)) =
      ((T).map (homOfLE (Nat.succ_le_succ (leOfHom r.unop))).op).hom.app V
        ((liftOne p F a b hF n.unop).hom.app V (WittVector.truncate n.unop y))
    erw [transition_truncate, liftOne_truncate, liftOne_truncate, transition_truncate]

theorem liftTower_transition (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    liftTower S p F a b hF ≫ transition T = p • 𝟙 T := by
  apply nsmul_tower
  intro k
  ext V x
  obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p k (F.obj.obj V) x
  change ((T).map (homOfLE k.le_succ).op).hom.app V
    ((liftOne p F a b hF k).hom.app V (WittVector.truncate k y)) =
      (((sheafToPresheaf (ProEtaleSite S) _).map (p • 𝟙 W(k))).app V) (WittVector.truncate k y)
  erw [liftOne_truncate, transition_truncate, map_nsmul, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, NatTrans.app_nsmul, NatTrans.id_app]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc
