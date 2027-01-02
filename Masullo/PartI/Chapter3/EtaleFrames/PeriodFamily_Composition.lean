module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Arrows
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Division

/-!
# Composition in the category of diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison followed by the inclusion recovers the given natural transformation in the homotopy category of the entire diagram.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [SmallCategory C]

variable {R : CommRingCat.{0}} {U A B : C ⥤ ChainAlgebra R}

theorem action_arrow (f : U ⟶ A) :
    Arrow.mk ((read (actions (OperatorRealization.algebras R) C)).map f) =
      Arrow.mk (homMk (leg f)) :=
  SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((nerve.edgeMk f).map (actions (OperatorRealization.algebras R) C)).toTruncated
    (leg f).toTruncated (action_edge (OperatorRealization.algebras R) f)

theorem leg_comp (f : U ⟶ A) (g : A ⟶ B) :
    homMk (leg (f ≫ g)) = homMk (leg f) ≫ homMk (leg g) := by
  obtain ⟨a,b,hf⟩ := (Arrow.mk_eq_mk_iff _ _).mp (action_arrow f)
  obtain ⟨_,c,hg⟩ := (Arrow.mk_eq_mk_iff _ _).mp (action_arrow g)
  obtain ⟨_,_,hfg⟩ := (Arrow.mk_eq_mk_iff _ _).mp (action_arrow (f ≫ g))
  have eq := (read (actions (OperatorRealization.algebras R) C)).map_comp f g
  rw [hf,hg,hfg] at eq
  apply (cancel_mono (eqToHom c.symm)).mp
  apply (cancel_epi (eqToHom a)).mp
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using eq

open Levels

theorem recover (μ : R) (f : A ⟶ B)
    (hp : ∀ c, (source μ (f.app c)).Positive) (h : ∀ c, Ready μ (B.obj c))
    (hl : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (Levels.forget μ (f.app c) (hp c)))) :
    homMk (divide μ f hp h hl) ≫ homMk (leg (back μ h)) = homMk (leg f) := by
  have := (TotalLoc.derivedAlgebras R).property
  have := (leg_equiv (left μ f hp) hl).isIso_homotopyCategoryHomMk
  apply (cancel_epi (homMk (leg (left μ f hp)))).mp
  erw [divide, comparison_class (left μ f hp) (right μ f hp h) hl,
    ← Category.assoc, roof_left, ← leg_comp, square, leg_comp]

end Masullo.Complete.EInfinity.AlgebraRoof.Family
