module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Derived
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_EtaleFibre

/-!
# The affine complexes and the cochains on strings of étale rings

Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. The derived
limit over the presentations `(U, V)` of the affine complexes `C_{H_A}(Γ(U, O_U))` maps to the
cochains on strings with values in the étale rings (`affineStrings`), by the identification of the
affine complex with normalized cochains of the étale rings and the comparison with strings. The map
from `C_{H_A,V}(R)` to `C_{H_A}(R)` becomes the map `etaleModuleUnit` at the last vertex of every
string (`levels_affine`). No completion occurs here.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.PartII.Chapter2 StringCobar
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram Foundations.ChartSite.instLimAdditive

section Restrict
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {F : Masullo.PartII.Chapter2.Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
  (M : X.AffineEtaleᵒᵖ ⥤ CosimplicialObject (ModuleCat.{u} A))

local notation "π" => Chart.toAffineEtale f
local notation "Res" => restrictToPresentations f
local notation "Nm" => Masullo.PartII.Chapter2.normalizedCochains

/-- Normalized cochains commute with the restriction to the presentations. -/
@[expose] def restrictNormalized :
    ((Res).mapHomologicalComplex (.up ℕ)).obj (Nm M) ⟶ Nm (π ⋙ M) where
  f n := 𝟙 (π ⋙ (Nm M).X n)
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    exact (normalizedCochains_d (π ⋙ M) c n x).trans (normalizedCochains_d M (op c.U) n x).symm

variable {M} (t : F ⟶ Chart.toAffineEtale f ⋙ M)

private theorem unit_kan :
    (NatTrans.mapHomologicalComplex ((π).lanAdjunction (ModuleCat.{u} A)).unit (.up ℕ)).app (Nm F) ≫
      ((Res).mapHomologicalComplex (.up ℕ)).map (kanMap t) ≫ restrictNormalized M =
        normalizedMap t := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine Eq.trans ?_ (kanMap_unit t n)
  exact congrArg (((π).lanAdjunction (ModuleCat.{u} A)).unit.app ((Nm F).X n) ≫ ·)
    (Category.comp_id (Functor.whiskerLeft π ((kanMap t).f n)))

/-- The restriction to the presentations of the map from the affine complex to normalized
cochains. -/
@[expose] def restrictKan : (Res).mapCochainComplexPlus.obj (affineComplexOf f F) ⟶
    natPlus.obj (Nm (π ⋙ M)) :=
  (Res).mapCochainComplexPlus.map (natPlus.map (kanMap t)) ≫ (natPlusIso Res (Nm M)).hom ≫
    natPlus.map (restrictNormalized M)

private theorem paste_kan {D : Type*} [Category* D] {X₀ X₁ X₂ Y₁ Y₂ Z : D} {a : X₀ ⟶ X₁}
    (e : Y₁ ≅ X₁) (b : Y₁ ⟶ Y₂) (i : Y₂ ⟶ X₂) (b' : X₁ ⟶ X₂) (r : X₂ ⟶ Z) (c : X₀ ⟶ Z)
    (h : b ≫ i = e.hom ≫ b') (h' : a ≫ b' ≫ r = c) : (a ≫ e.inv) ≫ b ≫ i ≫ r = c := by
  rw [reassoc_of% h, Category.assoc, Iso.inv_hom_id_assoc, h']

/-- The map `C_{H_A,V}(R) → C_{H_A}(R)`, followed by the identification with normalized cochains, is
the normalized map of `t`. -/
theorem chartsToAffine_restrictKan :
    chartsToAffine f F ≫ restrictKan t = natPlus.map (normalizedMap t) := by
  refine paste_kan (natPlusIso Res _) _ _ _ _ _ (natPlusIso_natural Res (kanMap t)) ?_
  exact ((congrArg (_ ≫ ·) (natPlus.map_comp _ _).symm).trans (natPlus.map_comp _ _).symm).trans
    (congrArg natPlus.map (unit_kan t))

end Restrict

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "π" => Chart.toAffineEtale f
local notation "Fc" => completedLevels f N k
local notation "M" => etaleCosimplicial f N k
local notation "RL" => derivedLimit A (Masullo.PartII.Chapter2.Chart f)

/-- The factorial limits on `C × Δ`. -/
@[expose] def levelsFlat : flatten Fc ⟶ origDiagram f N k where
  app i := 𝟙 ((origDiagram f N k).obj i)
  naturality i j g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let D := Functor.curry.obj (levelModules f N k) ⋙ lim
    have h : D.map (show i ⟶ (j.1, i.2) from (g.1, 𝟙 _)) ≫
        D.map (show (j.1, i.2) ⟶ j from (𝟙 _, g.2)) = D.map g :=
      (D.map_comp _ _).symm.trans (congrArg D.map
        (Prod.ext (Category.comp_id _) (Category.id_comp _)))
    exact congrArg (projectionLift A).map h

/-- The modules underlying the étale rings on `C × Δ`. -/
@[expose] def etaleFlat : flatten (π ⋙ M) ⟶ etaleModules f N k where
  app i := 𝟙 ((etaleModules f N k).obj i)
  naturality i j g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl

theorem levelsFlat_etale : flattenMap (levelsUnit f N k) ≫ etaleFlat f N k =
    levelsFlat f N k ≫ etaleModuleUnit f N k := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (projectionLift A).map_comp _ _

/-- The comparison of the derived limit of the complexes `C_{H_A,V}(R)` with the cochains on strings
with values in the factorial limits. -/
@[expose] def levelsStrings :
    (raisePlus A).obj ((RL).obj (Q.obj (cechDiagram f N k))) ⟶
      Q.obj (stringPlus (origDiagram f N k)) :=
  stringComparison Fc ≫ Q.map (natPlus.map (stringComplexMap (levelsFlat f N k)))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. The
comparison of the derived limit of the affine complexes `C_{H_A}(R)` with the cochains on strings
with values in the étale rings. -/
@[expose] def affineStrings :
    (raisePlus A).obj ((RL).obj (Q.obj ((restrictToPresentations f).mapCochainComplexPlus.obj
      (affineComplex f N k)))) ⟶ Q.obj (stringPlus (etaleModules f N k)) :=
  (raisePlus A).map ((RL).map (Q.map (restrictKan (levelsUnit f N k)))) ≫
    stringComparison (π ⋙ M) ≫ Q.map (natPlus.map (stringComplexMap (etaleFlat f N k)))

private theorem stringComplexMap_comp {C : Type (u + 1)} [Category.{u} C]
    {D D' D'' : C × SimplexCategory ⥤ ModuleCat.{u + 1} A} (s : D ⟶ D') (t : D' ⟶ D'') :
    Q.map (natPlus.map (stringComplexMap s)) ≫ Q.map (natPlus.map (stringComplexMap t)) =
      Q.map (natPlus.map (stringComplexMap (s ≫ t))) := by
  refine (Q.map_comp _ _).symm.trans (congrArg Q.map ((natPlus.map_comp _ _).symm.trans ?_))
  exact congrArg natPlus.map ((alternatingCofaceMapComplex _).map_comp _ _).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Before completion, the maps
`C_{H_A,V}(R) → C_{H_A}(R)` on all the presentations correspond to the maps of rings `etaleUnit` at
the last vertex of every string. -/
theorem levels_affine :
    levelsStrings f N k ≫ Q.map (natPlus.map (stringComplexMap (etaleModuleUnit f N k))) =
      (raisePlus A).map ((RL).map (Q.map (chartsToAffine f Fc))) ≫ affineStrings f N k := by
  have h₁ := stringComparison_natural (levelsUnit f N k)
  have h₂ := stringComplexMap_comp (levelsFlat f N k) (etaleModuleUnit f N k)
  have h₃ := stringComplexMap_comp (flattenMap (levelsUnit f N k)) (etaleFlat f N k)
  have h₄ : (raisePlus A).map ((RL).map (Q.map (chartsToAffine f Fc))) ≫
      (raisePlus A).map ((RL).map (Q.map (restrictKan (levelsUnit f N k)))) =
        (raisePlus A).map ((RL).map (Q.map (natPlus.map (normalizedMap (levelsUnit f N k))))) := by
    refine ((raisePlus A).map_comp _ _).symm.trans (congrArg _ ?_)
    refine ((RL).map_comp _ _).symm.trans (congrArg _ ?_)
    exact (Q.map_comp _ _).symm.trans (congrArg _ (chartsToAffine_restrictKan _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  rw [← levelsFlat_etale, ← h₃]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) h₄).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
