module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Cone

/-!
# Detecting total equivalences after simultaneous replacement

Paper: Complete I.3.5.3.1, pp. 102–103. The cone comparison
identifies the total-cochain test on two bounded below complexes of injective diagrams
with the ordinary degreewise limit test.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))

attribute [local instance] additive

variable {K T : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ} (φ : K ⟶ T)

theorem diagramCone_square :
    ((L).mapHomologicalComplex Z).map φ ≫ RowLimit.coneMap T.asFunctor (diagramCone T) =
    RowLimit.coneMap K.asFunctor (diagramCone K) ≫
      System.limMap (System.homOfNatTrans ((Sep).map φ)) := by
  refine cone_natural ((Sep).map φ) (diagramCone K) (diagramCone T)
    (((L).mapHomologicalComplex Z).map φ) ?_
  intro j
  ext n : 1
  exact limMap_π (φ.f n) j

/-- A complex bounded below by zero with injective terms. -/
@[expose] def Resolved (E : CochainComplex (J ⥤ M) ℤ) : Prop :=
  E.IsStrictlyGE 0 ∧ ∀ n, Injective (E.X n)

theorem resolved_iff (h : Resolved K) (k : Resolved T) :
    QuasiIso ((totalFunctor R J).map ((Sep).map φ)) ↔
      QuasiIso (((L).mapHomologicalComplex Z).map φ) := by
  have := diagramCone_quasi K h.2 0 h.1
  have := diagramCone_quasi T k.2 0 k.1
  refine (CechLimit.strict_iff (R := CommRingCat.of R) ((Sep).map φ)).trans ?_
  exact (quasiIso_iff_comp_left (RowLimit.coneMap K.asFunctor (diagramCone K))
    (System.limMap (System.homOfNatTrans ((Sep).map φ)))).symm.trans
    ((iff_of_eq (congrArg (fun z => QuasiIso z) (diagramCone_square φ).symm)).trans
      (quasiIso_iff_comp_right _ (RowLimit.coneMap T.asFunctor (diagramCone T))))

end Detection

end Masullo.Complete.EInfinity.Holim
