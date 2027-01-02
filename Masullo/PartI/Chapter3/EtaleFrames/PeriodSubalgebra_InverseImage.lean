module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Maps

/-!
# Inverse images of subalgebras

Paper: Complete I.3.5.3.1, pp. 102–103. Define the inverse image by the actual map in each degree, retaining the map back to the target subalgebra.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

namespace Family

variable (N : Family B) (f : A ⟶ B)

/-- Pointwise inverse image of the prescribed subcomplexes. -/
@[expose] def comap : Family A where
  term I i := (N.term I i).comap ((f.app I).f i).hom
  d_mem I i j x := by
    change ((f.app I).f j).hom (((A.level I).d i j).hom x.val) ∈ N.term I j
    have e : ((f.app I).f j).hom (((A.level I).d i j).hom x.val) =
        ((B.level I).d i j).hom (((f.app I).f i).hom x.val) :=
      ConcreteCategory.congr_hom ((f.app I).comm i j).symm x.val
    rw [e]
    exact N.d_mem I i j ⟨_,x.property⟩
  rename_mem {I J} u i x := by
    change ((f.app J).f i).hom (((A.rename u).f i).hom x.val) ∈ N.term J i
    have e : ((f.app J).f i).hom (((A.rename u).f i).hom x.val) =
        ((B.rename u).f i).hom (((f.app I).f i).hom x.val) :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (f.natural u) i) x.val
    rw [e]
    exact N.rename_mem u i ⟨_,x.property⟩

theorem comap_mem (I : FintypeCat.{0}) (i : ℤ) (x : (A.level I).X i) :
    x ∈ (N.comap f).term I i ↔ ((f.app I).f i).hom x ∈ N.term I i := Iff.rfl

theorem comap_closed (h : N.Closed) : (N.comap f).Closed where
  unit := by
    rw [comap_mem]
    exact (show ((f.app i0).f 0).hom A.unit = B.unit from f.unit).symm ▸ h.unit
  mul I J p q x y := by
    rw [comap_mem]
    have e : ((f.app joinI(I,J)).f (p+q)).hom (A.mul I J p q x.val y.val) =
        B.mul I J p q (((f.app I).f p).hom x.val) (((f.app J).f q).hom y.val) :=
      f.mul I J p q x.val y.val
    rw [e]
    exact h.mul I J p q ⟨_,x.property⟩ ⟨_,y.property⟩

theorem comap_maps : (N.comap f).Maps N f := fun _ _ x => x.property

end Family

end Masullo.Complete.EInfinity.Levels
