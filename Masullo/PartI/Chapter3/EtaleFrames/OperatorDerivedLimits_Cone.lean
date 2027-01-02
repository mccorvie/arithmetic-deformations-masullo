module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Naturality
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.DimShift

/-!
# The cone of degreewise limits

Paper: Complete I.3.5.3.1, pp. 102–103. Take the actual limits of the terms of a
complex in the functor category.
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

theorem additive : (L).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

attribute [local instance] additive
variable (K : CochainComplex (J ⥤ ModuleCat.{0} R) ℤ)

/-- The cone with vertex the termwise limit complex. -/
@[expose] def diagramCone : Cone K.asFunctor where
  pt := ((L).mapHomologicalComplex Z).obj K
  π :=
    { app := fun j =>
        { f := fun n => limit.π (K.X n) j
          comm' := fun n m _ => (limMap_π (K.d n m) j).symm }
      naturality := by
        intro i j f
        ext n : 1
        exact (Category.id_comp _).trans (limit.w (K.X n) f).symm }

/-- This cone is limiting already in complexes. -/
def diagramConeLimit : IsLimit (diagramCone K) :=
  HomologicalComplex.isLimitOfEval _ _ (fun i => limit.isLimit (K.X i))

theorem diagramCone_quasi (h : ∀ n, Injective (K.X n)) (b : ℤ)
    (hb : K.IsStrictlyGE b) :
    QuasiIso (RowLimit.coneMap K.asFunctor (diagramCone K)) := by
  apply RowLimit.coneMap_quasiIso _ _ (diagramConeLimit K) _ b
  · intro d hd j
    exact (Functor.isZero_iff _).mp ((CochainComplex.isStrictlyGE_iff _ _).mp hb d hd) j
  · intro d
    exact roAcyclic_injective (K.X d)

end Detection

end Masullo.Complete.EInfinity.Holim
