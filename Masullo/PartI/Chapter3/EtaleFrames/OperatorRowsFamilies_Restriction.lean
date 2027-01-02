module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Nerve
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRefine_Sections

/-!
# Nested selections of Čech cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The change in the small rows and the change in the ambient family act on the actual cochains.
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

variable {D' : Type 1} [Category.{0} D'] (r : D' ⥤ D)
local notation "rr" => (Functor.obj (Functor.whiskeringLeft (Opposite D') (Opposite D) V) (Functor.op r))

variable {J : GrothendieckTopology C} {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (R : InjectiveModel K) (a : Augments P T) (h : CechCovering J T P)
    {M : Cᵒᵖ ⥤ ModuleCat.{1} A} (g : (sing _).obj M ⟶ R.presheaves)

local notation "res" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) (Functor.op t)
local notation "fac" F:max => Functor.mapDerivedCategoryFactors F
local notation "der" F:max => Functor.mapDerivedCategory F


open PointwiseEta
variable {I : Type} [SmallCategory I]
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ V) v


variable {I' : Type} [SmallCategory I']
    (v : I ⥤ Dᵒᵖ) (k : I' ⥤ I) (w : I' ⥤ D'ᵒᵖ) (z : k ⋙ v ⟶ w ⋙ r.op)


variable (A) in
theorem indexMap_isIso [IsIso z] :
    IsIso (indexMap A v k (w ⋙ r.op) z) := by
  apply forward_isIso

/-- Restrict the source cochains along changes of both indexing categories. -/
@[expose] def sourceRestriction (M : Cᵒᵖ ⥤ ModuleCat.{1} A)
    (P : SimplicialObject (D ⥤ C)) :
    (der (ρ k)).obj ((der (ρ v)).obj (Q.obj (cochains M P))) ⟶
      (der (ρ w)).obj (Q.obj (cochains M (restrictFamily r P))) :=
  (indexMap A v k (w ⋙ r.op) z).app (Q.obj (cochains M P)) ≫
    (Functor.mapDerivedCategoryCompIso rr (ρ w)).inv.app (Q.obj (cochains M P)) ≫
    (der (ρ w)).map (reindexSource r M P).inv

theorem sourceRestriction_isIso [IsIso z] (M : Cᵒᵖ ⥤ ModuleCat.{1} A)
    (P : SimplicialObject (D ⥤ C)) : IsIso (sourceRestriction r v k w z M P) := by
  have := indexMap_isIso A r v k w z
  unfold sourceRestriction
  infer_instance


private theorem cancelPair {𝒱 : Type*} [Category* 𝒱] {a b c d e : 𝒱}
    (f : a ⟶ b) (i : c ≅ b) (j : d ≅ c) (g : b ⟶ e) :
    f ≫ g = (f ≫ i.inv ≫ j.inv) ≫ j.hom ≫ i.hom ≫ g := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

theorem selected_restriction
    (x : I ⥤ Cᵒᵖ) (y : I' ⥤ Cᵒᵖ)
    (d : v ⋙ T.op ⟶ x) (e : w ⋙ (r ⋙ T).op ⟶ y) (s : k ⋙ x ⟶ y)
    (hs : ∀ i, d.app (k.obj i) ≫ s.app i = T.op.map (z.app i) ≫ e.app i) :
    (der (ρ k)).map (selected v T x d (mapToSections R a h g)) ≫ refineRows A J k x y s K =
      sourceRestriction r v k w z M P ≫ selected w (r ⋙ T) y e
        (mapToSections R (restrictAugment r a) (restrictCover r h) g) := by
  have h₁ := selected_refine v k (w ⋙ r.op) z T x y d e s hs (mapToSections R a h g)
  unfold sourceRestriction refineRows
  erw [h₁, selected_mapToSections r R a h g w y e]
  exact cancelPair _ ((Functor.mapDerivedCategoryCompIso rr (ρ w)).app _)
    ((der (ρ w)).mapIso (reindexSource r M P)) _

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
