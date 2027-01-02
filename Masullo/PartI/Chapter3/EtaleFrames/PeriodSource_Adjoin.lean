module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Spectrum

/-!
# Adjoining the affine base to the intersection poset

The value at the new initial vertex is the original smooth ring.
Its arrows are the actual restriction maps of the affine cover.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite
open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Complete.EInfinity CechLimit

variable {I : Type} [PartialOrder I] {C : Type*} [Category* C]
variable (D : I ⥤ C) (A : C)

@[expose] def insertSupports (I : Type) [PartialOrder I] : I ⥤ WithBot I where
  obj i := i
  map f := homOfLE (WithBot.coe_le_coe.mpr (leOfHom f))

@[expose] def adjoined : WithBot I → C
| ⊥ => A
| (i : I) => D.obj i

@[expose] def adjoinedMap (u : ∀ i, A ⟶ D.obj i) {x y : WithBot I} (f : x ⟶ y) :
    adjoined D A x ⟶ adjoined D A y := by
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => exact 𝟙 A
    | coe i => exact u i
  | coe i =>
    cases y using WithBot.recBotCoe with
    | bot => exact False.elim ((WithBot.bot_lt_coe i).not_ge (leOfHom f))
    | coe j => exact D.map (homOfLE (WithBot.coe_le_coe.mp (leOfHom f)))

@[expose] def withBase (u : ∀ i, A ⟶ D.obj i) (h : ∀ {i j} (f : i ⟶ j), u i ≫ D.map f = u j) :
    WithBot I ⥤ C where
  obj := adjoined D A
  map := adjoinedMap D A u
  map_id x := by
    cases x using WithBot.recBotCoe with
    | bot => rfl
    | coe i => exact D.map_id i
  map_comp {x y z} f g := by
    cases x using WithBot.recBotCoe <;> cases y using WithBot.recBotCoe <;>
      cases z using WithBot.recBotCoe
    all_goals first
      | exact False.elim ((WithBot.bot_lt_coe _).not_ge (leOfHom f))
      | exact False.elim ((WithBot.bot_lt_coe _).not_ge (leOfHom g))
      | exact (Category.id_comp _).symm
      | exact (h (homOfLE (WithBot.coe_le_coe.mp (leOfHom g)))).symm
      | exact D.map_comp (homOfLE (WithBot.coe_le_coe.mp (leOfHom f)))
          (homOfLE (WithBot.coe_le_coe.mp (leOfHom g)))

@[expose] def initialBase (I : Type) [PartialOrder I] :
    IsInitial (⊥ : WithBot I) :=
  IsInitial.ofUniqueHom (fun _ => homOfLE bot_le) (fun _ _ => Subsingleton.elim _ _)

section

variable (E : smoothZ.FullSubcategory)
local notation "X" => Functor.obj smoothSpec (op E)
variable (V : FiniteAffines (smoothSpec.obj (op E)).obj)

/-- The diagram with original augmentation, including when the poset
of nonempty subsets is empty. -/
@[expose] def augmentedRings : WithBot V.intersections ⥤ smoothZ.FullSubcategory :=
  withBase (rings X V) E (periodRestriction E V) (fun f => Restriction.underMap E V f)

theorem augmentedRings_base (i : V.intersections) :
    (augmentedRings E V).map ((initialBase V.intersections).to ((insertSupports _).obj i)) =
      periodRestriction E V i := rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
