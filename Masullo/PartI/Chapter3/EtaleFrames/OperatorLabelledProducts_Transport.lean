module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Rows

/-!
# Transporting the test along a comparison of product diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. The only
boundedness hypothesis used here is on the two complexes which form the input to the
small-universe totalization test.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

open DerivedCategory CoherentChange Holim
variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Curry" => (Functor.curry : ((I × J) ⥤ N) ⥤ (I ⥤ J ⥤ N))
local notation "Rows" => (collectQ (J := J) (V := N) ⋙ DerivedCategory.Q)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ

theorem total_iff {X : I × J ⥤ CochainComplex M ℤ} {Y : I × J ⥤ CochainComplex N ℤ}
    (e : Q.obj (collectQ.obj (X ⋙ (U).mapHomologicalComplex Z)) ≅ Q.obj (collectQ.obj Y))
    {i j : I} (f : i ⟶ j) (h : ∀ t, (X.obj (i,t)).IsStrictlyGE 0)
    (k : ∀ t, (X.obj (j,t)).IsStrictlyGE 0) :
    QuasiIso (System.limMap (System.homOfNatTrans ((Functor.curry.obj X).map f))) ↔
      IsIso ((coverDerivedLimit J R).map (Q.map (collectQ.map ((Functor.curry.obj Y).map f)))) := by
  obtain ⟨a⟩ := rows_iso e
  exact (Detection.test_iff ((Functor.curry.obj X).map f) h k).trans
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight a (coverDerivedLimit J R)) f)

end Labelled

end Masullo.Complete.EInfinity.CechLimit
