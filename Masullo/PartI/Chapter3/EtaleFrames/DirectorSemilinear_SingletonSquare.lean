module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SingletonEvaluation

/-!
# Compatibility with the prescribed weight comparison in the derived category
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

open AlgebraicTopology Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open scoped Simplicial

local notation "Res" t:max => ModuleCat.restrictScalars t
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Alt" T:max => alternatingCofaceMapComplex (ModuleCat T : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "pt" => FintypeCat.of (Fin 1)
local notation "σ" T:max => single (ModuleCat T : Type 1) (ComplexShape.up ℤ) 0
local notation "Δ" => SimplexCategory

attribute [local instance] HasDerivedCategory.standard FintypeCat.fintype
open DerivedCategory (Q)

variable {R S : CommRingCat.{0}} (φ : R →+* S)
variable {X : Δ ⥤ ModuleCat.{0} R} {Y : Δ ⥤ ModuleCat.{0} S} (u : X ⟶ Y ⋙ Res φ)

variable (o : Orders) (I : FintypeCat.{0}) [Unique I]

/-- The evaluation using the exact inverse chosen for these weights. -/
@[expose] def chosen (R : CommRingCat.{0}) (Z : Δ ⥤ ModuleCat.{0} R) :
    (total (cellWeight R (o I))).obj (Z ⋙ σ R) ⟶ ((Alt R).obj Z).extend ι :=
  (precomp ((diagram R o).simplexEquiv I inferInstance).inv).app (Z ⋙ σ R) ≫
    (singletonDiscreteIso R).inv.app Z

theorem chosen_eq (Z : Δ ⥤ ModuleCat.{0} R) {C : Type*} [Category* C]
    (F : CochainComplex (ModuleCat.{0} R) ℤ ⥤ C)
    (hF : ∀ {A A'} (f : A ⟶ A'), QuasiIso f → IsIso (F.map f)) :
    F.map (chosen o I R Z) = F.map (evaluate (o I) Z) := by
  erw [chosen, evaluate, F.map_comp, F.map_comp, precomp_singleton R o I (Z ⋙ σ R) F hF]

theorem chosen_square (v : X ⋙ σ R ⟶ (Y ⋙ σ S) ⋙ UC φ)
    (h : ∀ b, (v.app b).f 0 = u.app b) :
    Q.map (transport φ (o I) v ≫ (UC φ).map (chosen o I S Y)) =
      Q.map (chosen o I R X ≫ alternating φ u) := by
  have hs : Q.map ((UC φ).map (chosen o I S Y)) = Q.map ((UC φ).map (evaluate (o I) Y)) := by
    refine chosen_eq (R := S) o I Y ((UC φ) ⋙ Q) ?_
    intro A B f hf
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    exact (quasiIso_map_iff_of_preservesHomology f (Res φ)).mpr hf
  have hr : Q.map (chosen o I R X) = Q.map (evaluate (o I) X) :=
    chosen_eq (R := R) o I X Q fun f hf => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  rw [Q.map_comp, Q.map_comp, hs, hr, ← Q.map_comp, ← Q.map_comp, evaluate_transport φ u (o I) v h]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
