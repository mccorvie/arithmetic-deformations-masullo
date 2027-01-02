module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSelection

/-!
# Selection of the actual maps of sites and nerves

Paper: Complete I.3.5.3.1, pp. 102–103. The composite of the
coefficient change and the restriction of nerves is represented on strict
complexes by a single cosimplicial transformation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows

open CategoryTheory Limits Opposite DerivedCategory
open FormalLeg.PushComposition PointwiseEta
attribute [local instance] HasDerivedCategory.standard
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "Ch" B:max => CochainComplex B ℤ

open DerivedCech AlgebraicTopology
variable {J C L C₁ : Type 1} [Category.{0} J] [Category.{0} C]
    [Category.{0} L] [Category.{0} C₁]
    {I I₁ : Type} [SmallCategory I] [SmallCategory I₁] {A : Type 1} [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "K" B:max =>
  (alternatingCofaceMapComplex B ⋙ ComplexShape.embeddingUpNat.extendFunctor B)
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ V) i

variable (r : L ⥤ J) (v : I ⥤ Jᵒᵖ) (k : I₁ ⥤ I) (w : I₁ ⥤ Lᵒᵖ)
    (z : k ⋙ v ⟶ w ⋙ r.op) (M : Cᵒᵖ ⥤ ModuleCat.{1} A) (N : C₁ᵒᵖ ⥤ ModuleCat.{1} A)
    (P : SimplicialObject (J ⥤ C)) (T : SimplicialObject (L ⥤ C₁))

local notation "Z" => nerveModules M P
local notation "U" => nerveModules N T
local notation "rr" => ρ (Functor.op r)

variable (F : C ⥤ C₁) (s : M ⟶ F.op ⋙ N) (u : T ⟶ pushFamily F (restrictFamily r P))

/-- Simultaneous change of the presheaf and the family of simplicial objects. -/
@[expose] def siteModulesChange : Z ⋙ rr ⟶ U :=
  nerveModulesMap s (restrictFamily r P) ≫ onModules N u

theorem selectedSite_change (b : k ⋙ v ⋙ (Z).flip ⟶ w ⋙ (U).flip)
    (e : ∀ i, b.app i = (Z).flip.map (z.app i) ≫
      Functor.whiskerRight (siteModulesChange r M N P T F s u) (ev (w.obj i))) :
    ((φ (ρ k)).hom.app (collectQ.obj (v ⋙ (Z).flip ⋙ K V)) ≫
      Q.map (collectQ.map (Functor.whiskerRight b (K V)))) ≫ (selectedRows w N T).hom =
    (D (ρ k)).map (selectedRows v M P).hom ≫ sourceRestriction r v k w z M P ≫
      (D (ρ w)).map (Q.map (siteCochains F s (restrictFamily r P)) ≫ Q.map (along N u)) := by
  have h := selectedRows_change r v k w z M N P T (siteModulesChange r M N P T F s u) b e
  unfold siteModulesChange at h
  erw [(K (Lᵒᵖ ⥤ V)).map_comp, Q.map_comp ((K (Lᵒᵖ ⥤ V)).map _)] at h
  exact h

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
