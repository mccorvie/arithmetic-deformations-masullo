module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalChains

/-!
# Simultaneous change of rows and coefficients

Paper: Complete I.3.5.3.1, pp. 102–103. The selection isomorphism
respects the actual reindexing maps before localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "emb" => ComplexShape.embeddingUpNat
local notation "alt" B:max => alternatingCofaceMapComplex B
local notation "K" B:max => (alt B ⋙ ComplexShape.embeddingUpNat.extendFunctor B)
local notation "ev" i:max => Functor.obj (CategoryTheory.evaluation _ _) i

section

variable {B X Y : Type*} [Category* B] [Category* X] [Category* Y]
  [Abelian B] [Abelian X] [Abelian Y] {F : X ⥤ B} {G : Y ⥤ B} {R : X ⥤ Y}
  [F.Additive] [G.Additive] [R.Additive]
  {T : CosimplicialObject X} {U : CosimplicialObject Y}

private theorem selectedAt (z : F ⟶ R ⋙ G) (a : T ⋙ R ⟶ U) (b : T ⋙ F ⟶ U ⋙ G)
    (e : b = Functor.whiskerLeft T z ≫ Functor.whiskerRight a G) :
    (K B).map b ≫ (mapChains G U).hom =
      (mapChains F T).hom ≫ (NatTrans.mapHomologicalComplex z (.up ℤ)).app ((K X).obj T) ≫
        (H G).map ((mapChains R T).inv ≫ (K Y).map a) := by
  subst b
  rw [CategoryTheory.Functor.map_comp, Category.assoc, mapChains_diagram,
    ← Category.assoc (mapChains F T).hom, ← mapChains_coeff F z T, mapChains_composite]
  rw [Category.assoc _ ((mapChains G (T ⋙ R)).hom ≫ _), Category.assoc (mapChains G (T ⋙ R)).hom,
    ← (H G).map_comp, Iso.hom_inv_id_assoc]

end

variable {B : Type*} [Category* B] [Abelian B] {J I L O : Type*}
    [Category* J] [Category* I] [Category* L] [Category* O]
    (r : L ⥤ J) (v : I ⥤ J) (k : O ⥤ I) (w : O ⥤ L)
    (z : k ⋙ v ⟶ w ⋙ r)
    (T : CosimplicialObject (J ⥤ B)) (U : CosimplicialObject (L ⥤ B))
local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ B) t

/-- The comparison on the selected rows intertwines the two changes of
indices and the map of cosimplicial diagrams. -/
theorem selectedChains_change (a : T ⋙ ρ r ⟶ U) (b : k ⋙ v ⋙ T.flip ⟶ w ⋙ U.flip)
    (e : ∀ i, b.app i =
      T.flip.map (z.app i) ≫ Functor.whiskerRight a (ev (w.obj i))) :
    collectQ.map (Functor.whiskerRight b (K B)) ≫ (selectedChains U w).hom =
      (H (ρ k)).map (selectedChains T v).hom ≫
        (NatTrans.mapHomologicalComplex ((Functor.whiskeringLeft _ _ B).map z) (.up ℤ)).app
          ((K (J ⥤ B)).obj T) ≫
        (H (ρ w)).map ((mapChains (ρ r) T).inv ≫ (K (L ⥤ B)).map a) := by
  refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun i => ?_)
  exact congrArg (fun u => HomologicalComplex.Hom.f u n)
    (selectedAt (F := ev (v.obj (k.obj i))) (G := ev (w.obj i)) (R := ρ r)
      ((CategoryTheory.evaluation J B).map (z.app i)) a (b.app i) (e i))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows
