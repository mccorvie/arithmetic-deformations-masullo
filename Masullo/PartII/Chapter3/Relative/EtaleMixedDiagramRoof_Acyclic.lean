module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Descent
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Checking the affine test in each form degree

A compatible family computes the derived limit if it computes the ordinary
limit in every degree and the terms are acyclic. For diagrams extended by
zero it suffices to check the two conditions in nonnegative degrees.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory Limits DerivedCategory VerticalTotal
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K] {J : Type u} [SmallCategory J]

local notation "pr" => CategoryTheory.Prod.fst K J
local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "ev(" x ")" => Functor.obj (evaluation K (ModuleCat R)) x
local notation "slice(" x ")" => DiagramRoof.pre (CategoryTheory.Prod.sectR x J) R
local notation "LL" => (lim : (J ⥤ ModuleCat R) ⥤ ModuleCat R)

/-- Acyclic terms and ordinary descent suffice for the actual derived map. -/
theorem atChart_of_acyclic [EssentiallySmall.{u} K] [EssentiallySmall.{u} (K × J)]
    {X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    {Y : CochainComplex.Plus (K × J ⥤ ModuleCat.{u} R)}
    (a : cx(pre pr R).obj X ⟶ Y) (x : K)
    (h : ∀ n, IsIso ((lift (a.hom.f n)).app x))
    (e : ∀ n, (LL).rightAcyclic ((slice(x)).obj (Y.obj.X n))) :
    IsIso (atChart a x) := by
  have hu := acyclicUnit LL (cx(slice(x)).obj Y) e
  let f := cx(ev(x)).map (liftPlus a)
  have : ∀ n, IsIso (f.hom.f n) := h
  have : IsIso f.hom := HomologicalComplex.Hom.isIso_of_components f.hom
  have : IsIso f := (ObjectProperty.isIso_hom_iff _).mp this
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Plus.Q.map_isIso f) hu

variable {H : K × J ⥤ K} (a : CategoryTheory.Prod.fst K J ⟶ H) (x : K)

/-- The ordinary augmentation at a test object, natural in the coefficient diagram. -/
@[expose] def augmentation :
    ev(x) ⟶ pre H R ⋙ slice(x) ⋙ LL where
  app E := (lift (((Functor.whiskeringLeft _ _ _).map a).app E)).app x
  naturality _ _ t := (NatTrans.congr_app (lift_square _ _ t ((pre H R).map t)
    (((Functor.whiskeringLeft _ _ _).map a).naturality t).symm) x).symm

/-- The augmentation computes ordinary sections and there are no higher limits. -/
@[expose] def Descent (E : K ⥤ ModuleCat.{u} R) : Prop :=
  IsIso ((augmentation a x).app E) ∧ (LL).rightAcyclic ((pre H R ⋙ slice(x)).obj E)

/-- Descent does not depend on the model of the diagram. -/
theorem descent_of_iso {E F : K ⥤ ModuleCat.{u} R} (i : E ≅ F) (h : Descent a x F) :
    Descent a x E :=
  ⟨((augmentation a x).isIso_app_iff_of_iso i).mpr h.1,
    (LL).rightAcyclic.prop_of_iso ((pre H R ⋙ slice(x)).mapIso i.symm) h.2⟩

/-- The zero diagram satisfies the test, including on the empty cover. -/
theorem descent_of_zero {E : K ⥤ ModuleCat.{u} R} (h : IsZero E) : Descent a x E := by
  have hz := (pre H R ⋙ slice(x)).map_isZero h
  have := hz.injective
  exact ⟨((ev(x)).map_isZero h).isIso ((LL).map_isZero hz) _, (LL).rightAcyclic_of_injective _⟩

/-- Descent in natural degrees gives descent for the extended complex. -/
theorem descent_extend (X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ n, Descent a x ((degreewise.obj X).X n)) (m : ℤ) :
    Descent a x ((plus X).obj.X m) := by
  by_cases hm : ∃ n, ComplexShape.embeddingUpNat.f n = m
  · obtain ⟨n, hn⟩ := hm
    exact descent_of_iso a x ((degreewise.obj X).extendXIso ComplexShape.embeddingUpNat hn) (h n)
  · exact descent_of_zero a x ((degreewise.obj X).isZero_extend_X ComplexShape.embeddingUpNat m
      fun n hn ↦ hm ⟨n, hn⟩)

/-- The affine test reduces to ordinary descent and acyclicity in natural degrees. -/
theorem atChart_of_degrees [EssentiallySmall.{u} K] [EssentiallySmall.{u} (K × J)]
    (X : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (h : ∀ n, Descent a x ((degreewise.obj X).X n)) :
    IsIso (atChart (along a (plus X)) x) :=
  atChart_of_acyclic _ _ (fun n ↦ (descent_extend a x X h n).1)
    (fun n ↦ (descent_extend a x X h n).2)

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
