module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_InverseImage

/-!
# Squares on the integral sources

Paper: Complete I.3.5.3.1, pp. 102–103. Functoriality for squares of algebra homomorphisms, including the square on the lifted maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

namespace Family

variable {C D : ChainAlgebra R} (N : Family B) (P : Family D)
  (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D)

theorem comap_natural (e : f ≫ b = a ≫ g) (h : N.Maps P b) :
    (N.comap f).Maps (P.comap g) a := by
  intro I n x
  rw [comap_mem]
  have he : ((g.app I).f n).hom (((a.app I).f n).hom x.val) =
      ((b.app I).f n).hom (((f.app I).f n).hom x.val) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (congrArg (fun t : A ⟶ D => t.app I) e.symm) n) x.val
  rw [he]
  exact h I n ⟨_,x.property⟩

theorem comap_square (e : f ≫ b = a ≫ g) (h : N.Maps P b)
    (hp : N.Positive) (hq : P.Positive) (hn : N.Closed) (hk : P.Closed)
    (hf : (N.comap f).Positive) (hg : (P.comap g).Positive) :
    (N.comap f).map N f (N.comap_maps f) hf hp (N.comap_closed f hn) hn ≫
        N.map P b h hp hq hn hk =
      (N.comap f).map (P.comap g) a (N.comap_natural P f g a b e h)
          hf hg (N.comap_closed f hn) (P.comap_closed g hk) ≫
        (P.comap g).map P g (P.comap_maps g) hg hq (P.comap_closed g hk) hk := by
  apply P.cancel_inclusion hq hk
  rw [Category.assoc, map_inclusion, ← Category.assoc, map_inclusion, Category.assoc,
    e]
  conv_rhs =>
    rw [Category.assoc, map_inclusion, ← Category.assoc, map_inclusion, Category.assoc]

end Family

end Masullo.Complete.EInfinity.Levels
