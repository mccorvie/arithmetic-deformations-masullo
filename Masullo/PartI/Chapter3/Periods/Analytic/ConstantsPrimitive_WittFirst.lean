module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Sectionwise
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittStep

/-!
# The first quotient of the actual Witt tower

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The quotient is identified with the first given period module, keeping
the transition morphism, even on sections with trivial ring.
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

private theorem section_zero (V : (objects S).FullSubcategoryᵒᵖ)
    (h : ZMod p →+* F.obj.obj V) : (p : F.obj.obj V) = 0 := by
  rw [← map_natCast h, ZMod.natCast_self, map_zero]

theorem periodTower_first (hF : ∀ V, PerfectRing (F.obj.obj V) p) :
    exactFirst p (periodTower S p F a b) := by
  let u := liftTower S p F a b hF
  let v := start (σ ⋙ T)
  have h (k : ℕ) (V : (objects S).FullSubcategoryᵒᵖ)
      (x : WittVector p (F.obj.obj V)) :
      (v.app (op k)).hom.app V (WittVector.truncate (k+1) x) = WittVector.truncate 1 x :=
    transition_truncate S p F a b (Nat.le_add_left 1 k) V x
  have hz (k : ℕ) : u.app (op k) ≫ v.app (op k) = 0 := by
    ext V x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p k (F.obj.obj V) x
    change (v.app (op k)).hom.app V
      ((liftOne p F a b hF k).hom.app V (WittVector.truncate k y)) = 0
    rw [liftOne_truncate, h]
    exact (first_zero p (section_zero S p F V (a V)) _).mpr ⟨y,rfl⟩
  have he : ∃ w, (ShortComplex.mk u v w).ShortExact := by
    apply short_of_levels
    intro k
    refine ⟨hz k, short_of_sections _ (fun V => liftOne_injective p F a b hF k V) ?_ ?_⟩
    · intro V x
      obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p 1 (F.obj.obj V) x
      exact ⟨_,h k V y⟩
    · intro V x hx
      obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p (k+1) (F.obj.obj V) x
      change (v.app (op k)).hom.app V (WittVector.truncate (k+1) y) = 0 at hx
      rw [h] at hx
      obtain ⟨z,rfl⟩ := (first_zero p (section_zero S p F V (a V)) y).mp hx
      exact ⟨_,liftOne_truncate p F a b hF k V z⟩
  exact ⟨u,he.choose,he.choose_spec,liftTower_transition S p F a b hF⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc
