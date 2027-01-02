module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittLift

/-!
# The shifted inclusion on sheaves of period modules

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compatibility with restriction is tested on a Witt lift.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow TiltedCech

variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const Bᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)

local notation "W(" k ")" => periodTrunc p F a b k

private theorem cast_zero (V : Bᵒᵖ) (h : ZMod p →+* F.obj.obj V) :
    (p : F.obj.obj V) = 0 := by
  rw [← map_natCast h, ZMod.natCast_self, map_zero]

/-- Inclusion on the truncated period sheaves by multiplication by p
on Witt lifts. -/
def liftOne (hF : ∀ V, PerfectRing (F.obj.obj V) p) (k : ℕ) : W(k) ⟶ W(k+1) := by
  have he (V : Bᵒᵖ) := inclusion p (b.app V).hom (cast_zero p F V (a V)) k
  refine ⟨{ app := fun V => (he V).choose, naturality := ?_ }⟩
  intro V U r
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y,rfl⟩ := WittVector.truncate_surjective p k (F.obj.obj V) x
  change (he U).choose
    (TruncatedWittVector.map k (F.obj.map r).hom (WittVector.truncate k y)) =
      TruncatedWittVector.map (k+1) (F.obj.map r).hom ((he V).choose (WittVector.truncate k y))
  rw [TruncatedWittVector.map_wittVector_truncate, (he U).choose_spec.1, (he V).choose_spec.1,
    TruncatedWittVector.map_wittVector_truncate, map_nsmul (WittVector.map _)]

theorem liftOne_truncate (hF : ∀ V, PerfectRing (F.obj.obj V) p) (k : ℕ)
    (V : Bᵒᵖ) (x : WittVector p (F.obj.obj V)) :
    (liftOne p F a b hF k).hom.app V (WittVector.truncate k x) =
      WittVector.truncate (k+1) (p • x) :=
  (inclusion p (b.app V).hom (cast_zero p F V (a V)) k).choose_spec.1 x

theorem liftOne_injective (hF : ∀ V, PerfectRing (F.obj.obj V) p) (k : ℕ) (V : Bᵒᵖ) :
    Function.Injective ((liftOne p F a b hF k).hom.app V) :=
  (inclusion p (b.app V).hom (cast_zero p F V (a V)) k).choose_spec.2

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Trunc
