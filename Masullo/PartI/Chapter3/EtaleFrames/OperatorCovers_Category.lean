module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Refinement

/-!
# The category of marked principal covers

Paper: Complete I.3.5.3.1, pp. 102–103. The selected refinement indices compose strictly. In particular
the maps on iterated intersections will have their actual simplicial
structure maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
namespace Atlas
variable {X Y Z : Atlas}

instance : SmallCategory Atlas where
  Hom := Change
  id := ident
  comp := compose
  id_comp f := Change.ext (Category.id_comp f.ring) rfl
  comp_id f := Change.ext (Category.comp_id f.ring) rfl
  assoc f g h := Change.ext (Category.assoc f.ring g.ring h.ring) rfl

theorem ext {f g : X ⟶ Y} (h : f.ring = g.ring) (k : ∀ i, f.pick i = g.pick i) :
    f = g := Change.ext h (funext k)

theorem comp_ring (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).ring = f.ring ≫ g.ring := rfl

theorem comp_pick (f : X ⟶ Y) (g : Y ⟶ Z) (i : Z.cover.ι) :
    (f ≫ g).pick i = f.pick (g.pick i) := rfl

/-- A convenient choice of cover and markings over any smooth base. -/
@[expose] def select (R : smoothZ.FullSubcategory) : Atlas := ⟨R, Cover.initialChoice R⟩

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
