module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittFirst

/-!
# The two-term Witt sequence on the pro-étale site

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Multiplication by p on a lift from length one is the injection.
Perfectness is used section by section, also over the zero ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj)

local notation "W(" k ")" => periodTrunc p F a b k
local notation "T" => periodTower S p F a b
local notation "σ" => successor


open Primitive.Trunc

private theorem truncate_square (V : (objects S).FullSubcategoryᵒᵖ)
    (x : WittVector p (F.obj.obj V)) :
    (periodTruncation p F a b 1).hom.app V (WittVector.truncate 2 x) = WittVector.truncate 1 x := by
  have ht : (T).map (homOfLE (Nat.le_succ 1)).op = periodTruncation p F a b 1 :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun k => W(k)) (periodTruncation p F a b) 1
  erw [← ht]
  exact transition_truncate S p F a b _ V x

/-- The coefficient sequence on the analytic site. -/
theorem witt_modSquare (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    ∃ w, (ShortComplex.mk (liftOne p F a b hF 1) (periodTruncation p F a b 1) w).ShortExact := by
  have hp (V : (objects S).FullSubcategoryᵒᵖ) : (p : F.obj.obj V) = 0 := by
    rw [← map_natCast (a V), ZMod.natCast_self, map_zero]
  have hz : liftOne p F a b hF 1 ≫ periodTruncation p F a b 1 = 0 := by
    ext V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p 1 (F.obj.obj V) x
    change (periodTruncation p F a b 1).hom.app V
      ((liftOne p F a b hF 1).hom.app V (WittVector.truncate 1 y)) = 0
    rw [liftOne_truncate, truncate_square]
    exact (first_zero p (hp V) _).mpr ⟨y,rfl⟩
  refine ⟨hz, short_of_sections _ (fun V => liftOne_injective p F a b hF 1 V) ?_ ?_⟩
  · intro V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p 1 (F.obj.obj V) x
    exact ⟨_,truncate_square S p F a b V y⟩
  · intro V x hx
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p 2 (F.obj.obj V) x
    change (periodTruncation p F a b 1).hom.app V (WittVector.truncate 2 y) = 0 at hx
    rw [truncate_square] at hx
    obtain ⟨z,rfl⟩ := (first_zero p (hp V) y).mp hx
    exact ⟨_,liftOne_truncate p F a b hF 1 V z⟩

theorem reduce_raise_witt (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    periodTruncation p F a b 1 ≫ liftOne p F a b hF 1 = p • 𝟙 W(2) := by
  ext V x
  obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p 2 (F.obj.obj V) x
  change (liftOne p F a b hF 1).hom.app V
    ((periodTruncation p F a b 1).hom.app V (WittVector.truncate 2 y)) =
      (((sheafToPresheaf (ProEtaleSite S) _).map (p • 𝟙 W(2))).app V) (WittVector.truncate 2 y)
  erw [truncate_square, liftOne_truncate, map_nsmul, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, NatTrans.app_nsmul, NatTrans.id_app]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
