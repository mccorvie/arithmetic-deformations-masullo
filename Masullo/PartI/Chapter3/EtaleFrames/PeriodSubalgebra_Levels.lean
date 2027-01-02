module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras

/-!
# Subcomplexes of positive injection diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Use actual submodules in the levels, before applying the injection bar construction.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

/-- Submodules at all levels, stable under differential and injection maps. -/
structure Family (A : ChainAlgebra R) where
  term (I : FintypeCat.{0}) (n : ℤ) : Submodule R ((A.level I).X n)
  d_mem (I : FintypeCat.{0}) (i j : ℤ) (x : term I i) :
    ((A.level I).d i j).hom x.val ∈ term I j
  rename_mem {I J : FintypeCat.{0}} (u : I ↪ J) (i : ℤ) (x : term I i) :
    ((A.rename u).f i).hom x.val ∈ term J i

namespace Family

variable (M : Family A)

/-- The subcomplex at I, with the restricted differential. -/
@[expose] def level (I : FintypeCat.{0}) : CochainComplex (ModuleCat.{0} R) ℤ where
  X i := ModuleCat.of R (M.term I i)
  d i j := ModuleCat.ofHom ((((A.level I).d i j).hom.comp (M.term I i).subtype).codRestrict _
    (M.d_mem I i j))
  shape i j h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((A.level I).shape i j h) x.val
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((A.level I).d_comp_d i j k) x.val

/-- Inclusion into the given complex. -/
@[expose] def incl (I : FintypeCat.{0}) : M.level I ⟶ A.level I where
  f i := ModuleCat.ofHom (M.term I i).subtype
  comm' _ _ _ := rfl

theorem injective (I : FintypeCat.{0}) (i : ℤ) :
    Function.Injective ((M.incl I).f i).hom := Subtype.val_injective

theorem cancel (I : FintypeCat.{0}) {C : CochainComplex (ModuleCat.{0} R) ℤ}
    {f g : C ⟶ M.level I} (h : f ≫ M.incl I = g ≫ M.incl I) : f = g := by
  ext i x
  exact M.injective I i (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h i) x)

end Family

end Masullo.Complete.EInfinity.Levels
