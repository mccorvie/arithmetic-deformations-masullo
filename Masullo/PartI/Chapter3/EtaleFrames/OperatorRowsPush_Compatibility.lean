module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Family

/-!
# Comparison is natural for change of sites

Paper: Complete I.3.5.3.1, pp. 102–103. The two roofs agree for all labelled opens at once. The hypothesis on the representatives is a chain homotopy on the source site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck


open FormalLeg.PushComposition

variable {B : Type 1} [Category.{0} B]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology B}
  {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
  {L : DerivedCategory (Sheaf J' (ModuleCat.{1} A))}
  (u : C ⥤ B) [u.IsContinuous J J'] [RepresentablyFlat u]

local notation "ps" j:max => sheafToPresheaf j V
local notation "push" => Functor.sheafPushforwardContinuous u V J J'
local notation "res" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op t)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "fac" F:max => Functor.mapDerivedCategoryFactors F
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "RF" F:max => totalRightDerived F

variable (I : InjectiveModel K) (I' : InjectiveModel L)
    (a : K ⟶ (derivedPush J J' A u).obj L)
    (f : I.complex ⟶ ((u.sheafPushforwardContinuous (ModuleCat.{1} A) J J').mapHomologicalComplex (.up ℤ)).obj I'.complex)

    (b : Augments P T) (h : CechCovering J T P)
    (h' : CechCovering J' (T ⋙ u) (pushFamily u P))
    {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {N : Bᵒᵖ ⥤ ModuleCat.{1} A}
    (g : (sing _).obj M ⟶ I.presheaves) (g' : (sing _).obj N ⟶ I'.presheaves)
    (v : M ⟶ ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj u.op).obj N)

theorem site_descent :
    Q.map (cechTotal.map (nerveSectionsMap P ((H (ps J)).map f))) ≫
        (descent I' (pushAugment u b) h').inv =
      (descent I b h).inv ≫ Q.map (complexSectionsMap ((H (ps J)).map f) T) := by
  erw [← cancel_epi (descent I b h).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (descent I' (pushAugment u b) h').hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Q.map_comp _ _).symm.trans
    ((congrArg Q.map (nerveToTotal_naturality b.app b.naturality ((H (ps J)).map f))).trans
      (Q.map_comp _ _))

/-- The underlying morphism of Čech cochains induced by changing site and coefficient. -/
@[expose] def siteCochains (P : SimplicialObject (D ⥤ C)) :
    cochains M P ⟶ cochains N (pushFamily u P) :=
  HomologicalComplex.extendMap ((alternatingCofaceMapComplex _).map (nerveModulesMap v P)) emb


theorem site_input (P : SimplicialObject (D ⥤ C))
    {X : Ch (Cᵒᵖ ⥤ V)} {Y : Ch (Bᵒᵖ ⥤ V)} (χ : (sing _).obj M ⟶ X) (ψ : (sing _).obj N ⟶ Y)
    (k : X ⟶ (H (res u)).obj Y)
    (hg : Homotopy (χ ≫ k) ((sing _).map v ≫ restrictInput u ψ)) :
    Q.map (toNerve P χ) ≫ Q.map (cechTotal.map (nerveSectionsMap P k)) =
      Q.map (siteCochains u v P) ≫ Q.map (toNerve (pushFamily u P) ψ) := by
  have l := (congrArg Q.map (toNerve_post χ k P)).trans (Q.map_comp _ _)
  have r := (congrArg Q.map (toNerve_pre (restrictInput u ψ) v P)).trans (Q.map_comp _ _)
  refine l.symm.trans ((toNerve_homotopy hg P).trans (r.trans ?_))
  exact congrArg (_ ≫ ·) (congrArg Q.map (toNerve_push u ψ P))

private theorem site_paste {W : Type*} [Category* W] {x y z t x' y' z' t' : W}
    {b : x ⟶ y} {d : y ⟶ z} {s : z ⟶ t} {b' : x' ⟶ y'} {d' : y' ⟶ z'} {s' : z' ⟶ t'}
    {p : x ⟶ x'} {q : y ⟶ y'} {r : z ⟶ z'} {v : t ⟶ t'}
    (h₁ : b ≫ q = p ≫ b') (h₂ : q ≫ d' = d ≫ r) (h₃ : r ≫ s' = s ≫ v) :
    (b ≫ d ≫ s) ≫ v = p ≫ b' ≫ d' ≫ s' := by
  rw [Category.assoc, Category.assoc, ← h₃, ← Category.assoc d, ← h₂, Category.assoc,
    ← Category.assoc, h₁, Category.assoc]


theorem mapToSections_across
    (hf : Q.map f ≫ (values push I').hom = I.iso.hom ≫ a)
    (hg : Homotopy (g ≫ (H (ps J)).map f) ((sing _).map v ≫ restrictInput u g')) :
    mapToSections I b h g ≫ sectionsAcross u T a =
      Q.map (siteCochains u v P) ≫ mapToSections I' (pushAugment u b) h' g' := by
  exact site_paste (site_input u v P g g' ((H (ps J)).map f) hg)
    (site_descent u I I' f b h h') (sectionsAcross_values u I I' a f T hf)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
