module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The initial end of a simplicial mapping cylinder

Separate simplices at the initial end from the identification at the other end by evaluating the pushout in sets.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory Opposite

variable {X Y : SSet.{u}} (p : X ⟶ Y)

local notation "Cyl(" p ")" => pushout ι₁ p

theorem cylinder_mono : Mono (ι₀ ≫ pushout.inl (ι₁ : X ⟶ X ⊗ Δ[1]) p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro a
  obtain ⟨⟨n⟩⟩ := a
  rw [mono_iff_injective]
  let V := (X _⦋n⦌) ⊕ (Y _⦋n⦌)
  let r : (X ⊗ Δ[1]) _⦋n⦌ ⟶ V :=
    ↾fun z => if z.2 0 = 0 then Sum.inl z.1 else Sum.inr (p.app _ z.1)
  let s : Y _⦋n⦌ ⟶ V := ↾Sum.inr
  let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
  have sq := (IsPushout.of_hasPushout (ι₁ : X ⟶ X ⊗ Δ[1]) p).map ev
  have h : ev.map ι₁ ≫ r = ev.map p ≫ s := by
    ext x
    change (if (ι₁.app _ x).2 0 = 0 then Sum.inl x else Sum.inr (p.app _ x) : V) =
      Sum.inr (p.app _ x)
    rw [ι₁_app_snd_apply,if_neg (by decide)]
  have e (x : X _⦋n⦌) :
      sq.desc r s h ((ι₀ ≫ pushout.inl ι₁ p).app (op ⦋n⦌) x) = Sum.inl x := by
    have he := ConcreteCategory.congr_hom (sq.inl_desc r s h) (ι₀.app _ x)
    exact he.trans (if_pos (e := Sum.inr (p.app _ x)) (ι₀_app_snd_apply x 0))
  intro x y hxy
  exact Sum.inl.inj ((e x).symm.trans ((congrArg (sq.desc r s h) hxy).trans (e y)))

end Masullo.Complete.EInfinity.OperatorDescent
