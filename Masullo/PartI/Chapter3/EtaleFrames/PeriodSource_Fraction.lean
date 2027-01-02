module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Underlying

/-!
# An augmented fraction in the algebra category

The comparison edge is the composite with the inverse of a specified
equivalence. Its marking comes from the original simultaneous limit.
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

attribute [local instance] HasDerivedCategory.standard

open OperatorSingleton CechLimit.Rows
variable {V : W ⥤ S × J ⥤ ChainAlgebra R}
variable (T : Total (together V))
local notation "δ" => derived R S J
variable {x y z w : W} (u : w ⟶ y) (a : x ⟶ y) (b : x ⟶ z)

theorem augmented_fraction (m : CategoryTheory.Functor.curry.obj T.values ≅ V ⋙ δ)
    (ha : Good (V.map a)) :
    ∃ (d : Edge pt(row T y) pt(row T z)) (e : Edge pt(row T w) pt(row T z)),
      homMk (move T a) ≫ homMk d = homMk (move T b) ∧
      Nonempty ((move T u).CompStruct d e) ∧
      (label T m w).inv ≫ readOver e ≫ (label T m z).hom =
        (δ).map (V.map u) ≫ ratio (V.map a) (V.map b) ha := by
  have := (D₀).property
  obtain ⟨d, hd, -⟩ := fraction T a b ha
  let v := (move T u).compStruct d
  let e := (move T u).comp d
  refine ⟨d, e, hd, ⟨v⟩, ?_⟩
  have he : readOver e = readOver (move T u) ≫ readOver d := by
    let H := (CategoryTheory.Functor.whiskeringRight S _ _).obj (AlgebraRoof.forget R)
    exact (congrArg H.map (read_triangle _ _ _ (homMk_comp_homMk v)).symm).trans
      (H.map_comp _ _)
  have hu : (label T m w).inv ≫ readOver (move T u) =
      (δ).map (V.map u) ≫ (label T m y).inv := by
    apply (cancel_mono (label T m y).hom).mp
    rw [Category.assoc, label_move, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [he, Category.assoc, ← Category.assoc (label T m w).inv, hu,
    Category.assoc, ratio_eq _ _ ha (fraction_mark T m a b d hd)]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
