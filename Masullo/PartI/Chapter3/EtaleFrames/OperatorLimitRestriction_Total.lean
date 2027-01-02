module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Criterion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison

/-!
# Restriction maps on totalizations of strict diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the unbounded derived limit and its
restriction directly on representatives.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R

/-- Totalization in the large universe, through the homotopy category. -/
@[expose] def total (I : Type) [SmallCategory I] : CochainComplex (I ⥤ N) ℤ ⥤ DerivedCategory N :=
  q(I) ⋙ Qh ⋙ T(I)

/-- Passage to the Verdier localization directly. -/
def totalIso (I : Type) [SmallCategory I] : total R I ≅ Q ⋙ T(I) :=
  Functor.isoWhiskerRight (quotientCompQhIso (I ⥤ N)) (T(I))

/-- Precomposition of a strict diagram. -/
@[expose] def along (w : J ⥤ I) :
    CochainComplex (I ⥤ N) ℤ ⥤ CochainComplex (J ⥤ N) ℤ :=
  (pre(w)).mapHomologicalComplex Z

/-- The ordinary limit in each cochain degree. -/
@[expose] def ordinary (I : Type) [SmallCategory I] :
    CochainComplex (I ⥤ N) ℤ ⥤ CochainComplex N ℤ :=
  (lim : (I ⥤ N) ⥤ N).mapHomologicalComplex Z

/-- Localization of complexes with values in large modules. -/
@[expose] def localize : CochainComplex N ℤ ⥤ DerivedCategory N :=
  HomotopyCategory.quotient N Z ⋙ Qh

/-- From the pointwise limit to the derived one. -/
@[expose] def unit (K : CochainComplex (I ⥤ N) ℤ) :
    (localize R).obj ((ordinary R I).obj K) ⟶ (total R I).obj K :=
  limitUnitAt R ((q(I)).obj K)

/-- The derived restriction with its target expressed as a strict diagram. -/
@[expose] def pull (w : J ⥤ I) (K : CochainComplex (I ⥤ N) ℤ) :
    (total R I).obj K ⟶ (total R J).obj ((along R w).obj K) :=
  (coverDerivedLimitPull R w).app (Qh.obj ((q(I)).obj K)) ≫
    (T(J)).map ((pre(w)).mapDerivedCategoryFactorsh.hom.app ((q(I)).obj K))

theorem pull_iff (w : J ⥤ I) (K : CochainComplex (I ⥤ N) ℤ) :
    IsIso (pull R w K) ↔ IsIso ((coverDerivedLimitPull R w).app (Q.obj K)) := by
  unfold pull
  refine (isIso_comp_right_iff ((coverDerivedLimitPull R w).app (Qh.obj ((q(I)).obj K)))
    ((T(J)).map ((pre(w)).mapDerivedCategoryFactorsh.hom.app ((q(I)).obj K)))).trans ?_
  exact Holim.Detection.move_test (𝟭 _) ((coverDerivedLimitPull R w).naturality
    ((quotientCompQhIso (I ⥤ N)).hom.app K)).symm
    (by infer_instance) (by infer_instance)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
