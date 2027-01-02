module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_At

/-!
# The limit over a row of the simultaneous roof

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict the actual joint cone
to a row and compare it with an independently constructed limit by an
equivalence compatible with every projection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher Masullo.Complete.EInfinity CechLimit
open CAlgEndpoint SectionLimit Holim AlgebraTotalization
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S : Type 1} [SmallCategory S] {W : Type} [Category.{0} W]
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

section

open CategoryTheory.Functor
variable (V : W ⥤ S × J ⥤ ChainAlgebra R) (x : W)

private theorem pick :
    (((Rows.insertRow W S).obj x).prod (𝟭 J) ⋙ Rows.together V) = V.obj x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  change ((V.map (𝟙 x)).app a ≫ (V.obj x).map (f.1 ×ₘ 𝟙 a.2)) ≫
    (V.obj x).map (𝟙 b.1 ×ₘ f.2) = 𝟙 _ ≫ (V.obj x).map f ≫ 𝟙 _
  simp only [V.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id,
    ← (V.obj x).map_comp, prod_comp]
  rfl

private theorem family_pick :
    family (Rows.together V) ≫ (MonoidalClosed.pre (nerveMap ((Rows.insertRow W S).obj x))).app
      (D₀).obj = family (V.obj x) := by
  rw [CechLimit.family, curry_pre_app]
  exact (show _ = family (((Rows.insertRow W S).obj x).prod (𝟭 J) ⋙ Rows.together V)
    from rfl).trans (congrArg CechLimit.family (pick V x))

end

variable {V : W ⥤ S × J ⥤ ChainAlgebra R} (T : Total (Rows.together V)) (x : W)
local notation "P" => nerveMap (CategoryTheory.Functor.obj (Rows.insertRow W S) x)

/-- The original cone with the first parameter fixed. -/
@[expose] def rowTotal : Total (V.obj x) where
  cone := T.cone ≫ (MonoidalClosed.pre P).app _
  along := by rw [← Category.assoc, T.along, family_pick]
  limits s := by
    rw [Category.assoc, pre_eval]
    exact T.limits _

theorem rowTotal_functor : (rowTotal T x).functor = Rows.row T x := by
  refine (Equiv.eq_symm_apply _).mp ((apex_comp T.cone _).trans ?_)
  exact (congrArg _ T.at_apex.symm).trans (pre_app_app_ihomObj₀Equiv_symm _ _)

theorem same_total {A : S × J ⥤ ChainAlgebra R} (t u : Total A) :
    ∃ e : Edge pt(t.functor) pt(u.functor), e.IsEquivalence ∧
      ∀ k, Nonempty (e.CompStruct ((legOver u.cone u.along k).ofEq u.at_apex.symm rfl)
        ((legOver t.cone t.along k).ofEq t.at_apex.symm rfl)) := by
  have := (D₀).property
  obtain ⟨e, he, h⟩ := exists_apex_comparison t.along u.along u.entire
  refine ⟨e.ofEq t.at_apex.symm u.at_apex.symm,
    (Edge.isEquivalence_ofEq_iff _ _).mpr (he t.entire), fun k => ?_⟩
  obtain ⟨v⟩ := h k
  exact ⟨Edge.CompStruct.mk v.simplex v.d₂ v.d₀ v.d₁⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
