module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Test

/-!
# From affine tests to restriction of derived limits

The augmentation on the product of the chart category with the cover
can be checked on the derived face diagram of each affine test. All
arrows are the ones induced by the specified family of restrictions.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory Limits DerivedCategory PerfectTower
open Masullo.PartII.Chapter2 (injectiveModel toInjectiveModel injectiveModel_injective
  isIso_Q_toInjectiveModel)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K] {J : Type u} [SmallCategory J]
  {X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
  {Y I : CochainComplex.Plus (K × J ⥤ ModuleCat.{u} R)}

local notation "pr" => CategoryTheory.Prod.fst K J
local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "slice(" x ")" => DiagramRoof.pre (CategoryTheory.Prod.sectR x J) R

section

private theorem quasi_of_Q {C : Type*} [Category* C] [Abelian C]
    {X Y : CochainComplex.Plus C} (i : X ⟶ Y) (h : IsIso (Plus.Q.map i)) : QuasiIso i.hom := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (ObjectProperty.isIso_hom_iff _).mpr h

private theorem slide {C : Type*} [Category* C] {A B D E F : C} (p : A ⟶ B)
    (l : B ⟶ D) (i : B ⟶ E) (m : E ⟶ F) (j : D ⟶ F) (q : A ⟶ E)
    (h : i ≫ m = l ≫ j) (e : q = p ≫ i) : q ≫ m = (p ≫ l) ≫ j := by
  rw [e, Category.assoc, h, Category.assoc]

end

/-- The local comparison is natural for the chosen map to a resolution. -/
theorem atChart_comp (a : cx(pre pr R).obj X ⟶ Y) (j : Y ⟶ I) (x : K) :
    atChart (a ≫ j) x = atChart a x ≫ induced (cx(slice(x)).map j) := by
  let V := cx((evaluation K (ModuleCat.{u} R)).obj x)
  let L := (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R)
  refine slide (Plus.Q.map (V.map (liftPlus a)))
    (L.rightDerivedFunctorPlusUnit.app (cx(slice(x)).obj Y))
    (Plus.Q.map (cx(L).map (cx(slice(x)).map j)))
    (L.rightDerivedFunctorPlusUnit.app (cx(slice(x)).obj I)) _ _
    (L.rightDerivedFunctorPlusUnit.naturality (cx(slice(x)).map j)) ?_
  exact (congrArg (V ⋙ Plus.Q).map (lift_comp a j)).trans ((V ⋙ Plus.Q).map_comp _ _)

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} (K × J)]

private theorem remove_iso {D : Type*} [Category* D] {A B C : D}
    (f : A ⟶ B) (i : B ⟶ C) (hi : IsIso i) (hf : IsIso (f ≫ i)) : IsIso f :=
  IsIso.of_isIso_comp_right f i

/-- For an injective model the chart comparison detects the quasi-isomorphism of
the factorization. -/
theorem lift_quasiIso (b : cx(pre pr R).obj X ⟶ I) (hI : ∀ n, Injective (I.obj.X n))
    (h : ∀ x, IsIso (atChart b x)) : QuasiIso (liftPlus b).hom := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun x ↦ ?_
  have hi : ∀ n, Injective ((cx(slice(x)).obj I).obj.X n) := fun n ↦
    haveI := hI n
    slice_injective x (I.obj.X n)
  let p := (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightDerivedFunctorPlusUnit.app
    (cx(slice(x)).obj I)
  have hp : IsIso p := unit_isIso_of_injective _ _ hi
  let z := cx((evaluation K (ModuleCat.{u} R)).obj x).map (liftPlus b)
  exact quasi_of_Q z (remove_iso (Plus.Q.map z) p hp (h x))

/-- A compatible family over the cover gives an isomorphism on derived limits
when it does so after taking the derived face limit at each test. -/
theorem pull_of_charts (a : cx(pre pr R).obj X ⟶ Y)
    (h : ∀ x, IsIso (atChart a x)) : IsIso (pull pr X ≫ induced a) := by
  let j := toInjectiveModel Y
  have hj : QuasiIso j.hom := quasi_of_Q j (isIso_Q_toInjectiveModel Y)
  refine pull_of_resolution a j hj (injectiveModel_injective Y)
    (lift_quasiIso _ (injectiveModel_injective Y) fun x ↦ ?_)
  have hjx : QuasiIso (cx(slice(x)).map j).hom :=
    inferInstanceAs (QuasiIso (((slice(x)).mapHomologicalComplex (.up ℤ)).map j.hom))
  have hQ : IsIso (Plus.Q.map (cx(slice(x)).map j)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hjx
  have h₁ := h x
  have h₂ : IsIso (induced (cx(slice(x)).map j)) := (derivedLimit R J).map_isIso _
  rw [atChart_comp]
  exact IsIso.comp_isIso

/-- Apply the test criterion to restriction along an index functor. -/
theorem descent {H : K × J ⥤ K} (a : pr ⟶ H) (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R))
    (h : ∀ x, IsIso (atChart (along a X) x)) : IsIso (pull H X) :=
  (pull_along a X) ▸ pull_of_charts (along a X) h

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
