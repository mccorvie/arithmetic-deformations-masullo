module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Resolution
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Acyclic
import StacksFrontier.CategoryTheory.Abelian.RightDerivedTransport
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive

/-!
# Underlying additive cohomology at a test object

The comparison is natural, in particular for the endomorphisms induced by the
fractional scalars. Flatness over the integers ensures that injective
module sheaves remain injective after forgetting the module structure.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite
open ModMuBypass.Coefficient

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {R : Type 1} [CommRing R]
  {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (Y : C)
local notation "M" => (ModuleCat R : Type 2)
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "U" => (sheafToPresheaf J M ⋙ Functor.obj (evaluation Cᵒᵖ M) (op Y))
local notation "V" => (forget₂ M Ab)
local notation "W" => (sheafCompose J V)
local notation "G" => (sheafToPresheaf J Ab ⋙ Functor.obj (evaluation Cᵒᵖ Ab) (op Y))

local instance groupGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J Ab) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J Ab

local instance forgetLex : PreservesFiniteLimits W :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{1} J R

local instance forgetRex : PreservesFiniteColimits W :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{1} J R

local instance forgetAdditive : (W).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance sectionsLinear : (U).Linear R := ⟨fun _ _ => rfl⟩

variable [Module.Flat ℤ R]

/-- Right derived evaluation commutes with forgetting scalars. -/
def evalUnderlying (n : ℕ) :
    (U).rightDerived n ⋙ V ≅ W ⋙ objectCohomology J Y n := by
  have : (W).PreservesInjectiveObjects := ConstantsAssembly.forget_preservesInjectiveObjects J R
  let e : U ⋙ V ≅ W ⋙ G := Iso.refl _
  exact (Functor.rightDerivedCompIso U V n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso e n ≪≫ Functor.compRightDerivedIso W G n

private theorem scalar_transfer
    {D E : Type 2} [Category.{1} D] [Category.{1} E] [Preadditive D] [Linear R D]
    (F : D ⥤ M) [F.Linear R] (L : D ⥤ E) (H : E ⥤ Ab)
    (e : F ⋙ V ≅ L ⋙ H) (X : D) (S : E) (b : S ⟶ S) (j : L.obj X ≅ S)
    (r : R) (hb : L.map (r • 𝟙 X) ≫ j.hom = j.hom ≫ b)
    (h : H.map b = 0) (x : F.obj X) : r • x = 0 := by
  let d : (V).obj (F.obj X) ≅ H.obj S := e.app X ≪≫ H.mapIso j
  have he : (V).map (F.map (r • 𝟙 X)) ≫ d.hom = d.hom ≫ H.map b := by
    have hn := e.hom.naturality (r • 𝟙 X)
    simp only [Functor.comp_map] at hn
    change (V).map _ ≫ e.hom.app X ≫ H.map j.hom =
      (e.hom.app X ≫ H.map j.hom) ≫ H.map _
    rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← H.map_comp, ← H.map_comp, hb]
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, h, comp_zero] at he
  apply (AddCommGrpCat.mono_iff_injective d.hom).mp inferInstance
  rw [map_zero]
  exact ConcreteCategory.congr_hom he x

/-- On a module sheaf, an additive annihilation statement in an identified
model gives linear annihilation on the right derived evaluation functor. -/
theorem eval_killed_of_additive
    (X : Sheaf J M) (S : Sheaf J Ab) (b : S ⟶ S) (j : (W).obj X ≅ S)
    (r : R) (hb : (W).map (r • 𝟙 X) ≫ j.hom = j.hom ≫ b)
    (i : ℕ) (h : (objectCohomology J Y i).map b = 0)
    (x : ((U).rightDerived i).obj X) : r • x = 0 :=
  scalar_transfer ((U).rightDerived i) W (objectCohomology J Y i)
    (evalUnderlying (R := R) J Y i) X S b j r hb h x
