module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeExchange
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSelection

/-!
# Evaluation of the selected Čech cochains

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
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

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
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G

theorem selectedRows_eval (i : I) :
    (collectQEval (v ⋙ (Z).flip ⋙ K V) i).inv ≫
      (D (ev i)).map (selectedRows v M P).hom ≫
      (cmp (ρ v) (ev i)).hom.app (Q.obj (cochains M P)) =
    Q.map (mapChains (ev (v.obj i)) (Z)).hom ≫
      (φ (ev (v.obj i))).inv.app (cochains M P) := by
  change (φ (ev i)).inv.app _ ≫ (D (ev i)).map
    (Q.map (selectedChains (Z) v).hom ≫ (φ (ρ v)).inv.app (cochains M P)) ≫ _ = _
  erw [Functor.map_comp, Category.assoc, ← Category.assoc, factor_natural, Category.assoc,
    factor_comp (ρ v) (ev i) (cochains M P)]
  rfl

theorem select_at_id (t : J ⥤ C) :
    selectRows A v t (v ⋙ t.op) (𝟙 _) = (cmp (ρ t.op) (ρ v)).hom := by
  unfold selectRows
  have w : (Functor.whiskeringLeft I Cᵒᵖ V).map (𝟙 (v ⋙ t.op)) =
      𝟙 ((ρ t.op) ⋙ (ρ v)) := by
    apply NatTrans.ext
    funext G
    apply NatTrans.ext
    funext i
    exact G.map_id _
  rw [w]
  exact forwardIdentity _ _

theorem picked_eval (i : I) (t : J ⥤ C) {W : DerivedCategory (Cᵒᵖ ⥤ V)}
    (m : Q.obj (cochains M P) ⟶ (D (ρ t.op)).obj W) :
    (collectQEval (v ⋙ (Z).flip ⋙ K V) i).inv ≫
      (D (ev i)).map ((selectedRows v M P).hom ≫
        (D (ρ v)).map m ≫ (selectRows A v t (v ⋙ t.op) (𝟙 _)).app W) ≫
        (cmp (ρ (v ⋙ t.op)) (ev i)).hom.app W =
    Q.map (mapChains (ev (v.obj i)) (Z)).hom ≫
      (φ (ev (v.obj i))).inv.app (cochains M P) ≫
      (D (ev (v.obj i))).map m ≫ (cmp (ρ t.op) (ev (v.obj i))).hom.app W := by
  rw [select_at_id, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [compAssoc (ρ t.op) (ρ v) (ev i), ← Category.assoc _ _ ((cmp (ρ t.op) _).hom.app W),
    (cmp (ρ v) (ev i)).hom.naturality m, Category.assoc,
    reassoc_of% selectedRows_eval v M P i, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
