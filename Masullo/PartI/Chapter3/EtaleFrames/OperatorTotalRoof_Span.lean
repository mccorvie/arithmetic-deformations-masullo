module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Comparison

/-!
# Realization of a strict roof on the category of parameters

Paper: Complete I.3.5.3.1, pp. 102–103. The limit is taken over the complete walking span. All markings identify the original chain maps and all maps of parameters.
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


open AlgebraTotalization DiscreteResolution

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open OperatorDescent OperatorDescent.Strings AlgebraRoof.Family
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {W : Type} [Category.{0} W]

open WalkingSpan
variable {A B C : S × J ⥤ ChainAlgebra R} {K : Type 1} [SmallCategory K]
variable (P : S ⥤ K) (a : C ⟶ A) (b : C ⟶ B)
local notation "V" => CategoryTheory.Limits.span a b
local notation "δ" => derived R S J

/-- A simultaneous totalization and descent of the specified span. -/
structure Realization where
  total : Total (together (V))
  marks : CategoryTheory.Functor.curry.obj total.values ≅ (V) ⋙ (δ)
  descent : Descent P total WalkingSpan.Hom.fst WalkingSpan.Hom.snd

theorem realize_span [LocallySmall.{0} S] (hc : ∀ n : ℕ, Nonempty (Strings.Contraction P n))
    (hp : ∀ Y, ∃ X, P.obj X = Y) (hs : Stable A P) (ha : Good a) (hb : Good b) :
    Nonempty (Realization P a b) := by
  obtain ⟨T⟩ := exists_total (together (V))
  obtain ⟨e⟩ := mark (V) T
  obtain ⟨d⟩ := descend P T WalkingSpan.Hom.fst WalkingSpan.Hom.snd hc hp hs ha hb
  exact ⟨⟨T, e, d⟩⟩

theorem Realization.equation {P a b} (t : Realization (R := R) (S := S) (J := J)
    (K := K) (A := A) (B := B) (C := C) P a b) (ha : Good a) :
    (label t.total t.marks WalkingSpan.left).inv ≫ readOver t.descent.comparison ≫
      (label t.total t.marks WalkingSpan.right).hom = ratio a b ha :=
  ratio_read P t.total _ _ t.descent t.marks ha

end Rows

end Masullo.Complete.EInfinity.CechLimit
