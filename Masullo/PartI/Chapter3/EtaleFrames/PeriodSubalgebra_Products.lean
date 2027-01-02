module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Renaming

/-!
# Restriction of the external product

Paper: Complete I.3.5.3.1, pp. 102–103. The product of disjointly indexed terms is taken in the given chain algebra.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

namespace Family

variable (M : Family A)

/-- Stability under the nullary and binary operations. -/
structure Closed : Prop where
  unit : A.unit ∈ M.term i0 0
  mul (I J : FintypeCat.{0}) (p q : ℤ) (x : M.term I p) (y : M.term J q) :
    A.mul I J p q x.val y.val ∈ M.term joinI(I,J) (p+q)

/-- Restricted external products. -/
@[expose] def operations (hp : M.Positive) (h : M.Closed) : ExternalProduct R where
  toInjectionDiagram := M.diagram hp
  unit := ⟨A.unit,h.unit⟩
  mul I J p q :=
    { toFun x := ((A.mul I J p q x.val).comp (M.term J q).subtype).codRestrict _
        (h.mul I J p q x)
      map_add' x y := LinearMap.ext fun z => Subtype.ext
        (DFunLike.congr_fun (map_add (A.mul I J p q) x.val y.val) z.val)
      map_smul' t x := LinearMap.ext fun y => Subtype.ext
        (DFunLike.congr_fun (map_smul (A.mul I J p q) t x.val) y.val) }

theorem heq {I : FintypeCat.{0}} {p q : ℤ} (e : p = q)
    {x : (M.level I).X p} {y : (M.level I).X q}
    (h : HEq ((M.incl I).f p x) ((M.incl I).f q y)) : HEq x y := by
  subst q
  exact heq_of_eq (M.injective I p (eq_of_heq h))

theorem incl_cast {I : FintypeCat.{0}} {p q : ℤ} (e : p = q)
    (x : (M.level I).X p) : (M.incl I).f q (((M.level I).XIsoOfEq e).hom x) =
      ((A.level I).XIsoOfEq e).hom ((M.incl I).f p x) := by
  subst q
  rfl

end Family

end Masullo.Complete.EInfinity.Levels
