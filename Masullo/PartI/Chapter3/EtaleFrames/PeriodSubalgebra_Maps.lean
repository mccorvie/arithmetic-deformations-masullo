module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Subalgebra

/-!
# Functoriality on the subcomplexes

Paper: Complete I.3.5.3.1, pp. 102–103. Commutativity with the inclusions determines a strict algebra map uniquely.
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

variable (N : Family B) (f : A ⟶ B)

/-- The given algebra morphism sends the submodules into one another. -/
@[expose] def Maps : Prop :=
  ∀ (I : FintypeCat.{0}) (i : ℤ) (x : M.term I i),
    ((f.app I).f i).hom x.val ∈ N.term I i

/-- Restrict a level map. -/
@[expose] def restrict (hm : M.Maps N f) (I : FintypeCat.{0}) :
    M.level I ⟶ N.level I where
  f i := ModuleCat.ofHom ((((f.app I).f i).hom.comp (M.term I i).subtype).codRestrict _
    (hm I i))
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((f.app I).comm i j) x.val

theorem restrict_incl (hm : M.Maps N f) (I : FintypeCat.{0}) :
    M.restrict N f hm I ≫ N.incl I = M.incl I ≫ f.app I := rfl

/-- Strict map of subalgebras. -/
@[expose] def map (hm : M.Maps N f)
    (hp : M.Positive) (hq : N.Positive) (h : M.Closed) (k : N.Closed) :
    M.algebra hp h ⟶ N.algebra hq k where
  app := M.restrict N f hm
  natural {I J} u := by
    apply N.cancel J
    change M.rename u ≫ M.restrict N f hm J ≫ N.incl J =
      M.restrict N f hm I ≫ N.rename u ≫ N.incl J
    rw [restrict_incl, rename_incl, ← Category.assoc, rename_incl, Category.assoc,
      f.natural, ← Category.assoc (M.restrict _ _ _ _), restrict_incl, Category.assoc]
  unit := Subtype.ext f.unit
  mul I J p q x y := Subtype.ext (f.mul I J p q x.val y.val)

theorem map_inclusion (hm : M.Maps N f)
    (hp : M.Positive) (hq : N.Positive) (h : M.Closed) (k : N.Closed) :
    M.map N f hm hp hq h k ≫ N.inclusion hq k = M.inclusion hp h ≫ f := rfl

end Family

end Masullo.Complete.EInfinity.Levels
