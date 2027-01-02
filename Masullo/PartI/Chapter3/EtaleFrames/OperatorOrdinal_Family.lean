module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Derived

/-!
# The algebra diagram and its realization

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Read the coherent weighted totalization in its homotopy category. Check the actual objects and arrows and compare with the algebra-valued total family.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Scholze
open SSet CAlgEndpoint SectionLimit AlgebraTotalization Holim Holim.OrdinalResolution
open scoped Simplicial

open Masullo.ADIV.PrimeComparison RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.ChartSite TauCeti Opposite
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor M)
local notation "W" => RelativeAlgebra.functor R
local notation "E" => ChainAlgebra.evaluation (RS)


local notation "T" => RelativeTower.universal R
local notation "C₀" => (Functor.const Δ : Alg ⥤ S)
local notation "D₀" => (TotalLoc.derivedAlgebras RS)
local notation "D" => (ULift.downFunctor : (ULift Δ : Type 1) ⥤ Δ)
local notation "u" => (TotalLoc.underlying RS)
local notation "r" => realize R

open DerivedCategory

local notation "A₀" => (OperatorSingleton.realize RS)
local notation "U₀" => (AlgebraRoof.forget RS)
local notation "ε₀" => OperatorSingleton.forgetIso (RS)
local notation "a₀" => RelativeAlgebra.toAlternating R
local notation "pt" => FintypeCat.of (Fin 1)

variable (R)

theorem diagram_weighted :
    CAlgEndpoint.diagram (r) = algebras R := by
  refine CategoryTheory.Functor.ext
    (fun Z => congrArg (fun x => SSet.HomotopyCategory.mk
      ((OperatorRealization.algebras (RS)).app _ x))
        (show (weighted R).app (op ⦋0⦌) (nerveEquiv.symm Z) =
          nerveEquiv.symm ((W).obj Z) from ComposableArrows.ext₀ rfl)) fun X Y f => ?_
  have h : Arrow.mk ((CAlgEndpoint.diagram (r)).map f) =
      Arrow.mk ((algebras R).map f) :=
    SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((nerve.edgeMk f).map (r)).toTruncated
      ((nerve.edgeMk ((W).map f)).map (OperatorRealization.algebras (RS))).toTruncated (by
        change (r).app _ (nerve.edgeMk f).edge =
          (OperatorRealization.algebras (RS)).app _ (nerve.edgeMk ((W).map f)).edge
        exact congrArg (fun z => (OperatorRealization.algebras (RS)).app (op ⦋1⦌) z)
          (ComposableArrows.mk₁_hom (ComposableArrows.mk₁ f ⋙ W)).symm)
  obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact h'

theorem realization_algebra :
    Nonempty (algebras R ≅ CAlgEndpoint.diagram (T).functor) := by
  have := (D₀).property
  obtain ⟨a, ha⟩ := alike_iff_exists.mp (compare_total R)
  rw [← diagram_weighted]
  exact ⟨CAlgEndpoint.diagramIso a ha⟩

end Masullo.Complete.EInfinity.OperatorOrdinal
