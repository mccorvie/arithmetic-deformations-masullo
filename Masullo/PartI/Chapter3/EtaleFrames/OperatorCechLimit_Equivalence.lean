module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Transport

/-!
# Transporting the chosen coherent limit along an equivalence

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison between the two systems of cones uses the prescribed homotopy in each degree and for every parameter.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "K" => nerve (ULift J : Type 1)
variable {A B : S × J ⥤ ChainAlgebra R}

/-- Comparison of two systems of limit cones extending an actual equivalence of diagrams. -/
structure Extension (e : Edge pt(family A) pt(family B)) (T : Total A) where
  target : Total B
  path : Δ[1] ⊗ join Δ[0] (K) ⟶ (ihom (nerve S)).obj (D₀).obj
  exact_path : Δ[1] ◁ join.inr _ _ ≫ path = cylinder e
  start : atEnd 0 _ ≫ path = T.cone
  finish : atEnd 1 _ ≫ path = target.cone
  invertible : Invertible path

theorem exists_extension (e : Edge pt(family A) pt(family B))
    (he : e.IsEquivalence) (T : Total A) : Nonempty (Extension e T) := by
  have := (D₀).property
  obtain ⟨H, hh, h₀, hi, h₁⟩ := extend_cone e he T.cone T.along
  have rel : Alike T.cone (atEnd 1 _ ≫ H) := h₀ ▸ hi.alike
  have hl (s) : IsLimitCone ((atEnd 1 _ ≫ H) ≫ evalAt s (D₀).obj) :=
    (rel.post (evalAt s (D₀).obj)).related.isLimitCone_iff.mp (T.limits s)
  exact ⟨⟨⟨_, h₁, hl⟩, H, hh, h₀, rfl, hi⟩⟩

end Masullo.Complete.EInfinity.CechLimit
