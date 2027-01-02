module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalStrict
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalLocalization

/-!
# Strict representatives of the selected Čech cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The representative on
the original small index category carries the actual change of families
on the site to the change of rows on the small diagram.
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

/-- A strict diagram of alternating complexes represents the selected family. -/
@[expose] def selectedRows :
    Q.obj (collectQ.obj (v ⋙ (Z).flip ⋙ K V)) ≅
      (D (ρ v)).obj (Q.obj (cochains M P)) :=
  Q.mapIso (selectedChains (Z) v) ≪≫ ((φ (ρ v)).app (cochains M P)).symm

/-- Compute the comparison in the derived category of the receiving diagram. -/
theorem selectedRows_change (a : Z ⋙ rr ⟶ U) (b : k ⋙ v ⋙ (Z).flip ⟶ w ⋙ (U).flip)
    (e : ∀ i, b.app i = (Z).flip.map (z.app i) ≫ Functor.whiskerRight a (ev (w.obj i))) :
    ((φ (ρ k)).hom.app (collectQ.obj (v ⋙ (Z).flip ⋙ K V)) ≫
      Q.map (collectQ.map (Functor.whiskerRight b (K V)))) ≫ (selectedRows w N T).hom =
    (D (ρ k)).map (selectedRows v M P).hom ≫ sourceRestriction r v k w z M P ≫
      (D (ρ w)).map (Q.map ((K (Lᵒᵖ ⥤ V)).map a)) := by
  have h := localized_selection (ρ v) (ρ k) rr (ρ w) ((Functor.whiskeringLeft _ _ V).map z)
    (selectedChains (Z) v) (selectedChains (U) w)
    (collectQ.map (Functor.whiskerRight b (K V))) ((mapChains rr (Z)).inv ≫
      (K (Lᵒᵖ ⥤ V)).map a)
    (selectedChains_change r.op v k w z (Z) (U) a b e)
  rw [Category.assoc, sourceRestriction, Category.assoc (NatTrans.app (indexMap _ _ _ _ _) _),
    Category.assoc (NatTrans.app (Functor.mapDerivedCategoryCompIso _ _).inv _),
    ← (D (ρ w)).map_comp]
  rw [Q.map_comp (mapChains rr (Z)).inv, ← Category.assoc ((φ rr).hom.app _)] at h
  exact h

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
