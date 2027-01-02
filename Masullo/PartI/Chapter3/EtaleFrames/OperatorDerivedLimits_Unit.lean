module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Enlargement

/-!
# The comparison with unbounded derived limits

Paper: Complete I.3.5.3.1, pp. 102–103. For a map between bounded below
complexes of injective diagrams, the unbounded derived limit detects exactly the maps
inducing quasi-isomorphisms on ordinary limits.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))

theorem map_iff {C D : Type*} [Category* C] [Category* D] {G H : C ⥤ D}
    (η : G ⟶ H) {X Y : C} (f : X ⟶ Y) (hx : IsIso (η.app X)) (hy : IsIso (η.app Y)) :
    IsIso (G.map f) ↔ IsIso (H.map f) := by
  rw [← isIso_comp_right_iff _ (η.app Y), η.naturality, isIso_comp_left_iff]

theorem unit_iff {X Y : CochainComplex.Plus (J ⥤ N)} (f : X ⟶ Y)
    (hX : ∀ n, Injective (X.obj.X n)) (hY : ∀ n, Injective (Y.obj.X n)) :
    QuasiIso (((F).mapHomologicalComplex Z).map f.hom) ↔
      IsIso ((coverDerivedLimit J R).map (Q.map f.hom)) := by
  let e := Functor.whiskerRight (F).rightDerivedFunctorPlusUnit Plus.ι
  have hx : IsIso (e.app X) := by
      have := CoherentLimit.unit_isIso_of_injective (F) X hX
      exact inferInstanceAs (IsIso (Plus.ι.map ((F).rightDerivedFunctorPlusUnit.app X)))
  have hy : IsIso (e.app Y) := by
      have := CoherentLimit.unit_isIso_of_injective (F) Y hY
      exact inferInstanceAs (IsIso (Plus.ι.map ((F).rightDerivedFunctorPlusUnit.app Y)))
  exact (isIso_Q_map_iff_quasiIso _ _).symm.trans
    ((NatIso.isIso_map_iff (Plus.QCompιIso N) ((F).mapCochainComplexPlus.map f)).symm.trans
      ((map_iff e f hx hy).trans
        ((NatIso.isIso_map_iff (coverDerivedLimitPlusIso J R) (Plus.Q.map f)).symm.trans
          (NatIso.isIso_map_iff (Functor.isoWhiskerRight (Plus.QCompιIso _) (coverDerivedLimit J R)) f))))

end Detection

end Masullo.Complete.EInfinity.Holim
