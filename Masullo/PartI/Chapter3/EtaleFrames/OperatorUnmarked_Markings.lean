module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Square

/-!
# Passing from coherent arrows to ordinary arrows

Paper: Complete I.3.5.3.1, pp. 102–103. Reading the universal arrow on a family of arrows agrees with evaluating the original transformation. The calculation is made on natural transformations and is compatible with every change of parameter category.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent.Strings

open CategoryTheory SSet SSet.HomotopyCategory OperatorSingleton
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open scoped Simplicial

local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {Q : SSet.{1}}
local notation "Ar" => Functor.obj (ihom Δ[1]) Q

open Masullo.ADII.Affine.DerivedPilot (intoNerve)
open AlgebraRoof.Family

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
local notation "eval₀" => mapHomotopyCategory (𝟙 (Ar) ≫ evalAt v₀ Q)
local notation "eval₁" => mapHomotopyCategory (𝟙 (Ar) ≫ evalAt v₁ Q)

/-- Apply the homotopy category functor to an entire parametrized edge. -/
@[expose] def readMap {F G : nerve C ⟶ Q} (e : Edge pt(F) pt(G)) : OperatorSingleton.read F ⟶ OperatorSingleton.read G :=
  Functor.whiskerLeft (intoNerve C) (CAlgEndpoint.transform e)

/-- Evaluate the universal arrow on a diagram in the arrow quasicategory. -/
@[expose] def ordinaryArrow (t : nerve C ⟶ (ihom Δ[1]).obj Q) :
    Arrow (C ⥤ Q.HomotopyCategory) :=
  Arrow.mk (Functor.whiskerLeft (OperatorSingleton.read t) (universalArrow Q))

theorem ordinaryArrow_pre (P : C ⥤ D) (t : nerve D ⟶ (ihom Δ[1]).obj Q) :
    ordinaryArrow (nerveMap P ≫ t) =
      ((Functor.whiskeringLeft C D Q.HomotopyCategory).obj P).mapArrow.obj (ordinaryArrow t) := by
  rw [ordinaryArrow, read_pre]
  rfl

theorem ordinaryArrow_eq {F G : nerve C ⟶ Q} (e : Edge pt(F) pt(G)) :
    ordinaryArrow (arrows e) = Arrow.mk (readMap e) := by
  have l : OperatorSingleton.read (arrows e) ⋙ eval₀ = OperatorSingleton.read F := by
    rw [← read_post, Category.id_comp, arrows_source]
  have r : OperatorSingleton.read (arrows e) ⋙ eval₁ = OperatorSingleton.read G := by
    rw [← read_post, Category.id_comp, arrows_target]
  refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨l, r, ?_⟩
  ext x
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  have h : Arrow.mk ((Functor.whiskerLeft (OperatorSingleton.read (arrows e)) (universalArrow Q)).app x) =
      Arrow.mk ((readMap e).app x) := by
    erw [readMap, universalArrow, Functor.whiskerLeft_app, Functor.whiskerLeft_app,
      CAlgEndpoint.transform_app, CAlgEndpoint.transform_app]
    exact SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      (CAlgEndpoint.component (tautological Q) ((arrows e).app _ (nerveEquiv.symm x))).toTruncated
      (CAlgEndpoint.component e (nerveEquiv.symm x)).toTruncated (universal_component e _)
  obtain ⟨_, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact he


end Masullo.Complete.EInfinity.OperatorDescent.Strings
