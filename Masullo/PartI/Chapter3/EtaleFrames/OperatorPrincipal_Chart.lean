module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Integral

/-!
# Marked principal charts over smooth rings

Paper: Complete I.3.5.3.1, pp. 102–103. A map of principal charts carries the chosen integral units to
the chosen units on the target. The map of the localized rings is
unique, including for empty charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

/-- One principal open and its very small frame. -/
structure Piece (R : smoothZ.FullSubcategory) where
  a : R.obj
  frame : VerySmallFrame (smoothPrincipal R a).obj

namespace Piece

/-- The localized smooth ring. -/
@[expose] def ring (X : Piece R) := smoothPrincipal R X.a

/-- The canonical ring map from the base. -/
@[expose] def base (X : Piece R) : R ⟶ X.ring := smoothPrincipalMap R X.a

theorem cancel (X : Piece R) {u v : X.ring ⟶ S} (h : X.base ≫ u = X.base ≫ v) :
    u = v := by
  apply ObjectProperty.hom_ext
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (S := Localization.Away X.a) (Submonoid.powers X.a)
  exact congrArg (fun f : R ⟶ S => f.hom.hom) h

/-- A compatible restriction of marked charts, possibly over a different base. -/
@[expose] def Over (f : R ⟶ S) (X : Piece R) (Y : Piece S) : Prop :=
  ∃ u : X.ring ⟶ Y.ring, X.base ≫ u = f ≫ Y.base ∧ IntegralImages u X.frame Y.frame

theorem ident (X : Piece R) : Over (𝟙 R) X X :=
  ⟨𝟙 _, (Category.comp_id _).trans (Category.id_comp _).symm, IntegralImages.ident X.frame⟩

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
