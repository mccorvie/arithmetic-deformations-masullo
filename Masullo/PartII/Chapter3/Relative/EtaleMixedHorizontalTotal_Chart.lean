module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalTotal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisNerve
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! # The horizontal projection on a mixed chart

Use the presentation of `CrisNerve` at fixed base order. The total and its
projection are formed over the small modules first. The comparison to the
two-order quotients uses the universe lift on complexes.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.HorizontalTotal

open CategoryTheory Limits Opposite AffineCris AlgebraicTopology
open Masullo.PartII.Chapter2 SpecialDiagonal AlgebraicGeometry

universe u
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ModuleCat.hasLimitsOfShape

section

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {P : Type u} [CommRing P] [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R)

/-- The copied levels of the presentation recover the evaluated regular
module after lifting the underlying rings to the sheaf universe. -/
@[expose] def liftedRingsIso (hπ : Function.Surjective π) :
    (HorizontalForms.levels π hπ ⋙ VerticalForms.rings S) ⋙ ModuleCat.uliftFunctor.{u+1} A ≅
      (evaluate (nerve S π hπ)).obj (structureModule S).sheaf :=
  let e := (exists_nerve S π hπ).choose.isoCopyObj
    (fun i ↦ level S π hπ i.1.len i.2.unop) (nerveIsoLevel S π hπ)
  Functor.isoWhiskerRight e.symm (VerticalForms.rings S ⋙ ModuleCat.uliftFunctor.{u+1} A)

/-- The lift commutes with precision limits and alternating cofaces.
This is the comparison used in `EtaleMixedHorizontalForms_Levels`. -/
@[expose] def liftCechIso (T : Idx ⥤ ModuleCat.{u} A) :
    ((ModuleCat.uliftFunctor.{u+1} A).mapHomologicalComplex upN).obj
      ((cechAlexander _).obj T) ≅
    (cechAlexander _).obj (T ⋙ ModuleCat.uliftFunctor.{u+1} A) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} A
  have : PreservesLimitsOfSize.{0,0} F := preservesSmallestLimits_of_preservesLimits F
  exact (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app
    (Functor.curry.obj T ⋙ lim) ≪≫
    (alternatingCofaceMapComplex _).mapIso
      (Functor.isoWhiskerLeft (Functor.curry.obj T) (preservesLimitNatIso F))

end

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]
  (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)

attribute [local instance] CrisNerve.finiteType
local notation "Dn" => truncation (baseEnvelope M.base a.len) n
local notation "present" => CrisNerve.present M a n
local notation "surj" => CrisNerve.present_surjective M a n
local notation "N" => HorizontalForms.levels present surj
local notation "Rings" => VerticalForms.rings (CrisNerve.base M a n)

/-- Paper: Complete II.3.5.2.2, p. 189. The lifted target of evaluation
identifies with the Čech complex of the two-order mixed quotients. -/
@[expose] def chartCechIso :
    ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex upN).obj
      ((cechAlexander _).obj (N ⋙ Rings)) ≅
    (cechAlexander _).obj (CrisNerve.modules M a n) :=
  (liftCechIso (N ⋙ Rings) ≪≫
    (cechAlexander _).mapIso (liftedRingsIso present surj)) ≪≫
    (CrisNerve.complexIso M a n).symm

/-- Comparing through the two-order quotients or directly through the nerve
gives the same map to the complex of sections. -/
theorem chartCechIso_comp :
    (chartCechIso M a n).hom ≫ (CrisNerve.complexIso M a n).hom =
      (liftCechIso (N ⋙ Rings)).hom ≫ (cechAlexander _).map (liftedRingsIso present surj).hom := by
  apply (CrisNerve.complexIso M a n).eq_comp_inv.mp
  rfl

/-- The lifted form-degree-zero column as the complex of mixed quotients. -/
@[expose] def chartZeroIso :
    ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex upN).obj ((bicomplex N).X 0) ≅
      (cechAlexander _).obj (CrisNerve.modules M a n) :=
  ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex upN).mapIso (zeroComplexIso N) ≪≫
    chartCechIso M a n

/-- Paper: Complete II.3.5.2.2, p. 189. Projection to the actual complex
of two-order quotients at base order n. -/
@[expose] def chartProjection :
    ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex upN).obj
      ((totalAlexander _).obj (K N)) ⟶ (cechAlexander _).obj (CrisNerve.modules M a n) :=
  ((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex upN).map (projection N) ≫
    (chartCechIso M a n).hom

/-- The horizontal comparison remains a quasi-isomorphism after the lift
and the change to the two-order model. -/
theorem chartProjection_quasiIso : QuasiIso (chartProjection M a n) := by
  have := projection_quasiIso present surj
  exact quasiIso_comp
    (((ModuleCat.uliftFunctor.{u+1} Dn).mapHomologicalComplex upN).map (projection N))
    (chartCechIso M a n).hom

end Masullo.PartII.Chapter3.EtaleMixed.HorizontalTotal
