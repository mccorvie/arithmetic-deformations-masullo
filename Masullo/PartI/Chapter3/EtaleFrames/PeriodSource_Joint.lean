module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSpan

/-!
# Joint descent for a prescribed total and its markings

Paper: Complete I.3.5.3.1, pp. 102–103. Use the given total and the given
labels when descending the triangle. Keeping both choices explicit lets
one use the same labels on additional maps into the triangle.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

open OperatorDescent OperatorDescent.Strings CechLimit.Rows
attribute [local instance] HasDerivedCategory.standard

variable {A B C : S × J ⥤ ChainAlgebra R}
variable {K : Type 1} [SmallCategory K] (P : S ⥤ K)
variable (a : C ⟶ A) (b : C ⟶ B)
local notation "V₀" => Limits.span a b
local notation "δ" => derived R S J
local notation "l" => WalkingSpan.Hom.fst
local notation "r" => WalkingSpan.Hom.snd

theorem jointWith (T : Total (together (V₀))) (m : CategoryTheory.Functor.curry.obj T.values ≅ (V₀) ⋙ δ)
    (hc : ∀ n : ℕ, Nonempty (Contraction P n)) (hp : ∀ Y, ∃ X, P.obj X = Y)
    (hs : Stable A P) (ha : Good a) (hb : Good b) :
    ∃ (d : Descent P T l r) (U : nerve K ⟶ (D₀).obj) (i : Edge pt(U) pt(d.source))
      (j : Edge pt(U) pt(d.target)),
      Joint (P := P) (a := a) (b := b) ⟨T, m, d⟩ i j ∧ i.IsEquivalence ∧ j.IsEquivalence := by
  have := (D₀).property
  have hi := move_equiv T l ha
  have hj := move_equiv T r hb
  obtain ⟨f, hf, hf₁⟩ := fraction T l r ha
  have hinv : hi.invStruct.inv.IsEquivalence :=
    Edge.InvStruct.isEquivalence ⟨move T l, hi.invStruct.invHomId, hi.invStruct.homInvId⟩
  have hA : Inverts P (row T .left) :=
    fun _ _ g hg => row_invert T .left g ((stable_iff _ P).mp hs g hg)
  have hC : Inverts P (row T .zero) :=
    fun _ _ g hg => invert_transfer hinv (nerve.edgeMk g) (hA g hg)
  have hB : Inverts P (row T .right) :=
    fun _ _ g hg => invert_transfer hj (nerve.edgeMk g) (hC g hg)
  obtain ⟨U, V, Z, i, k, j, v, w, hw⟩ := descend_triangle P hc (move T l)
    f (move T r) hf hC hA hB
  have h₀ := face_along P hw 0 f k v.d₀ w.d₀
  exact ⟨⟨f, hf, V, Z, k, h₀, reflect_arrow P hp (hf₁ hb) h₀⟩, U, i, j, ⟨v, w, hw⟩,
    reflect_arrow P hp hi (face_along P hw 2 _ i v.d₂ w.d₂),
    reflect_arrow P hp hj (face_along P hw 1 _ j v.d₁ w.d₁)⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
