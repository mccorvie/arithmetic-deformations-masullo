module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Rows

/-!
# The maps between rows after totalization

Paper: Complete I.3.5.3.1, pp. 102–103. Both a change of parameter and a change of row act by honest chain maps. Test the latter on each cosimplicial term.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R


open AlgebraTotalization DiscreteResolution

open OperatorSingleton
attribute [local instance] HasDerivedCategory.standard

namespace Rows

open CategoryTheory.Functor
variable {W : Type} [Category.{0} W]

variable {A B : S × J ⥤ ChainAlgebra R}

/-- Weak equivalence of each singleton complex. -/
@[expose] def Good (f : A ⟶ B) : Prop :=
  ∀ z, QuasiIso ((ChainAlgebra.evaluation R).map (f.app z))

theorem Good.total {f : A ⟶ B} (h : Good f) (s : S) :
    QuasiIso (((collect R S J).map f).app s) :=
  pointwise (Functor.whiskerRight ((curry.map f).app s) (ChainAlgebra.evaluation R))
    (fun j => h (s, j))

variable (V : W ⥤ S × J ⥤ ChainAlgebra R)

/-- All vertical and horizontal arrows of the diagram with values in complexes. -/
theorem single_complex : totals (together V) = uncurry.obj (V ⋙ collect R S J) := by
  rw [← together_totals V, uncurry_obj_curry_obj]

theorem quasi_of_row {x y : W} (f : x ⟶ y) (h : Good (V.map f)) (s : S) :
    QuasiIso ((totals (together V)).map (Prod.mkHom f (𝟙 s))) := by
  rw [single_complex]
  simp only [uncurry_obj_map, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact h.total s

theorem quasi_of_parameter {s t : S} (g : s ⟶ t) (x : W)
    (h : QuasiIso ((totals (V.obj x)).map g)) :
    QuasiIso ((totals (together V)).map (Prod.mkHom (𝟙 x) g)) := by
  rw [single_complex]
  simp only [uncurry_obj_map, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]
  exact h

end Rows

end Masullo.Complete.EInfinity.CechLimit
