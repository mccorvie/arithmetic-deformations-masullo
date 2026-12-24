module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Specified

/-! # Local comparison and descent for completed crystals

Complete Theorem I.3.4.2.1 and Proposition I.3.4.3.1, pp. 92–98.

* `EtaleDescent.throughOpen_effective` compares the localized diagram
  with the enlarged presentation at both finite precisions.
* `descentAt` identifies systems on all tests with the affine étale
  chart systems. The pullbacks in `GlobalPull` use this equivalence.
* `EtaleDescent.Geometric.Family.equivalence` uses coefficients with
  descent coactions on affine refinements lifted to the finite stages.
  The identity covers recover the systems on the original members.
  `Geometric.FramedFamily.glue` uses the corresponding framed descriptions.
  `Geometric.Family.Comparisons.glueCrystals` also keeps track of
  prescribed maps between the tests of different members.

The cover datum includes the coefficients on the lifts and their
comparison maps. Constructing them starting just with connections and
isomorphisms on geometric double overlaps is a separate question.
-/
