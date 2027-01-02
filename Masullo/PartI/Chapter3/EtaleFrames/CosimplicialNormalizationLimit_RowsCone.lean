module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsDescent
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Strict cones as coherent cochains

Paper: Complete I.2.1.2.1, pp. 55–56. The map to the coherent limit has prescribed
values on every vertex and vanishes on positive strings.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

open Limits
variable (C : Cone F)
local notation "E" m:max => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) m

/-- The degreewise map to the ordinary limit. -/
def rowLift (m : ℤ) : C.pt.X m ⟶ limit (G m) := limit.lift _ ((E m).mapCone C)

theorem rowLift_π (m : ℤ) (i : J) :
    rowLift F C m ≫ limit.π (G m) i = (C.π.app i).f m :=
  limit.lift_π ((E m).mapCone C) i

theorem rowLift_iso (h : IsLimit C) (m : ℤ) : IsIso (rowLift F C m) :=
  ((limit.isLimit (G m)).nonempty_isLimit_iff_isIso_lift).mp
    ⟨isLimitOfPreserves (E m) h⟩

/-- The linear map to vertex-supported cochains. -/
def coneLinear (m : ℤ) : C.pt.X m →ₗ[R] (P).total m :=
  (vertexMap F m).comp (rowLift F C m).hom

theorem coneLinear_apply (m : ℤ) (x : C.pt.X m) :
    coneLinear F C m x = vertices F m ((rowLift F C m).hom x) := by
  exact vertexMap_apply F _

theorem coneLinear_eval (m : ℤ) (x : C.pt.X m) (i : J) :
    (P).evalHom i m (coneLinear F C m x) = ((C.π.app i).f m).hom x := by
  rw [coneLinear_apply, vertices_eval]
  exact ConcreteCategory.congr_hom (rowLift_π F C m i) x

theorem coneLinear_comm (m : ℤ) (x : C.pt.X m) :
    (P).diffHom m (coneLinear F C m x) =
      coneLinear F C (m+1) ((C.pt.d m (m+1)).hom x) := by
  refine eval_ext F _ _ ?_ ?_ fun i => ?_
  · rw [coneLinear_apply]
    exact vertices_diff_above F _
  · rw [coneLinear_apply]
    exact vertices_above F _
  · have h := ConcreteCategory.congr_hom ((P).evalAt i |>.comm m (m+1)) (coneLinear F C m x)
    rw [System.lim_d] at h
    refine Eq.trans h.symm ?_
    change ((F.obj i).d m (m+1)).hom ((P).evalHom i m (coneLinear F C m x)) = _
    erw [coneLinear_eval, coneLinear_eval]
    exact ConcreteCategory.congr_hom ((C.π.app i).comm m (m+1)) x

/-- The comparison from a strict cone to total cochains. -/
def coneMap : C.pt ⟶ (P).lim where
  f m := ModuleCat.ofHom (coneLinear F C m)
  comm' m n e := by
    obtain rfl : m+1 = n := e
    rw [System.lim_d]
    exact ModuleCat.hom_ext (LinearMap.ext (coneLinear_comm F C m))

theorem coneMap_f (m : ℤ) (x : C.pt.X m) :
    ((coneMap F C).f m).hom x = coneLinear F C m x := by rfl

theorem coneMap_eval (i : J) :
    coneMap F C ≫ (P).evalAt i = C.π.app i := by
  ext m : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x => coneLinear_eval F C m x i)

end Masullo.Complete.EInfinity.Holim.RowLimit
