module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Powers

/-!
# Substitution by actual images of integral units

Paper: Complete I.3.5.3.1, pp. 102–103. The index maps are specified using the units before completion. Coincident images in the completed rings create no ambiguity for composites.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "P₀" => framePolynomial Qb F
local notation "P₁" => framePolynomial Qb G
local notation "P₂" => framePolynomial Qb H
open scoped Simplicial

/-- Images are required in the integral generators, before applying completion. -/
@[expose] def IntegralImages : Prop :=
  ∀ u ∈ F.units, Units.map f.hom.hom.toMonoidHom u ∈ G.units

theorem IntegralImages.ident : IntegralImages (𝟙 E) F F := by
  intro u hu
  exact hu

theorem IntegralImages.comp (h : IntegralImages f F G) (k : IntegralImages g G H) :
    IntegralImages (f ≫ g) F H := by
  intro u hu
  exact k _ (h _ hu)

/-- The index of the integral image, with no choice of representative. -/
@[expose] def slot (h : IntegralImages f F G) (j : Fin F.units.card) : Fin G.units.card :=
  G.units.equivFin ⟨_, h _ (F.units.equivFin.symm j).property⟩

theorem slot_id (i : Fin F.units.card) :
    slot (𝟙 E) F F (IntegralImages.ident F) i = i :=
  F.units.equivFin.apply_symm_apply i

theorem slot_unit (h : IntegralImages f F G) (j : Fin F.units.card) :
    (G.units.equivFin.symm (slot f F G h j)).val =
      Units.map f.hom.hom.toMonoidHom (F.units.equivFin.symm j).val := by
  rw [slot, Equiv.symm_apply_apply]

theorem slot_comp (h : IntegralImages f F G) (k : IntegralImages g G H) (j : Fin F.units.card) :
    slot g G H k (slot f F G h j) =
      slot (f ≫ g) F H (IntegralImages.comp f g F G H h k) j := by
  apply H.units.equivFin.symm.injective
  apply Subtype.ext
  rw [slot_unit, slot_unit, slot_unit]
  rfl

theorem slot_val (h : IntegralImages f F G) (j : Fin F.units.card) :
    (P₁).coord Qb E' (slot f F G h j) =
      ((R).map f).hom ((P₀).coord Qb E j) := by
  rw [framePolynomial_coord, framePolynomial_coord, slot_unit, integralInput_map]
  rfl

theorem slot_image (h : IntegralImages f F G) (a : HasImages c f F G t)
    (j : Fin F.units.card) :
    integralSlot Qb G t (slot f F G h j) = imageSlot c f F G t a j := by
  apply t.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [integralSlot_val, slot_val, imageSlot_val]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
