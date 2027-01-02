module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCover_Nerve
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartOpenDescent_Derived
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Lift

/-!
# Global descent on the opens of all diagonal charts

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `f : X → Spec (A/I)` be smooth and let `finiteSite n` be the small crystalline site of its
special fibre at precision `n+1`. Every diagonal chart `C` of `f` gives the subobject `chartSheaf C`
of the final sheaf. For an abelian sheaf `I` on `finiteSite n` the sections on these subobjects form
a diagram `(chartSections n).obj I` over `DiagonalChart f`, with its augmentation `chartCone I` from
the global sections.

* For injective `I` the diagram is injective (`chartSections_injective`), its limit is the group of
  global sections (`chartCone_isLimit`), and its higher derived limits vanish
  (`chart_higherLimits_isZero`).
* For all bounded below complexes the derived global sections are the derived limit over the charts
  of the derived sections on `chartSheaf` (`chartOpenRestriction_isIso`).
* `simplexEvaluation` restricts sections on `chartSheaf C` to the simplices of `finiteThickenings`
  on `C`. Composed with the augmentation it is the value of a global section at the simplex.

The charts which contain the image of a point of the special fibre form a filtered diagram. The
scheme `X` need not be separated, and no chart is final.

Scope: the sheaves are abelian sheaves. An injective sheaf of modules over the structure sheaf is
not claimed to be injective as an abelian sheaf. The descent along the simplices on one chart is not
treated here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S)) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "site" n:arg => @finiteSite S _ p (crystallineBaseAlgebra p N) γ _ special n
local notation:max "Cr" n:arg => CrystallineThickening
  (@finiteSite S _ p (crystallineBaseAlgebra p N) γ _ special n)

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive
attribute [local instance high] instHasSheafifyAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Diagram

/-- The opens of the special fibre over the opens of all charts. -/
@[expose] def specialOpens (n : ℕ) : DiagonalChart f ⥤ ((site n).X.Opens)ᵒᵖ where
  obj C := op (chartOpen p C)
  map t := (homOfLE (chartOpen_mono p t)).op

/-- At every point of the special fibre the charts form a filtered diagram. No hypothesis of
separation is made on `X`. -/
theorem specialOpens_filtered (n : ℕ) (x : (site n).X) :
    IsFiltered {C : DiagonalChart f // x ∈ ((specialOpens p N f n).obj C).unop} :=
  chartOpens_filtered f N (pullback.fst f (Spec.map (CommRingCat.ofHom κ))) x

/-- The sections of an abelian sheaf on the subobjects `chartSheaf`, as a diagram over the
charts. -/
@[expose] def chartSections (n : ℕ) : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1} ⥤
    DiagonalChart f ⥤ AddCommGrpCat.{u+1} :=
  opensSections (specialOpens p N f n)

instance chartSections_additive (n : ℕ) : (chartSections p N f n).Additive :=
  opensSections_additive (specialOpens p N f n)

/-- The term at a chart `C` is the group of sections on `chartSheaf C`. -/
theorem chartSections_obj (n : ℕ) (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    ((chartSections p N f n).obj I).obj C =
      (sectionsOn.obj I.obj).obj (op (chartSheaf (p := p) N n C)) := rfl

/-- The transition maps are the restrictions along `chartSheafMap`. -/
theorem chartSections_map (n : ℕ) (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C C' : DiagonalChart f} (t : C ⟶ C') :
    ((chartSections p N f n).obj I).map t =
      (sectionsOn.obj I.obj).map (chartSheafMap (p := p) (N := N) (n := n) t).op := rfl

/-- The sections on `chartSheaf C` are the maps of presheaves of sets from `chartSheaf C`. -/
@[expose] def chartSectionsEquiv (n : ℕ) (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    ((chartSections p N f n).obj I).obj C ≃
      (chartSheaf (p := p) N n C ⟶ I.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u+1}) :=
  sectionsEquiv I.obj (chartSheaf (p := p) N n C)

end Diagram

section Descent

variable {p N f} {n : ℕ}

/-- The sections of an injective abelian sheaf on the opens of the charts form an injective diagram
of abelian groups. -/
theorem chartSections_injective
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) [Injective I] :
    Injective ((chartSections p N f n).obj I) :=
  opensSections_injective (specialOpens p N f n) I (specialOpens_filtered p N f n)

/-- The augmentation of the diagram of sections. A global section is restricted to the thickenings
over the open of each chart. -/
@[expose] def chartCone
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) :
    Cone ((chartSections p N f n).obj I) :=
  opensCone (specialOpens p N f n) I

/-- The value of the augmentation at a thickening over the open of a chart is the value of the
global section. -/
theorem chartCone_evalAt
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) (C : DiagonalChart f) (V : Cr n)
    (x : (chartSheaf (p := p) N n C).obj (op V)) :
    (chartCone I).π.app C ≫ evalAt I.obj (P := chartSheaf (p := p) N n C) (op V) x =
      (Sheaf.ΓNatIsoLim (smallTopology (site n)) AddCommGrpCat.{u+1}).hom.app I ≫
        limit.π I.obj (op V) := rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The global sections of an injective abelian sheaf
on the small crystalline site at precision `n+1` are the limit, over all diagonal charts, of its
sections on the opens of the charts. -/
theorem chartCone_isLimit
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) [Injective I] :
    Nonempty (IsLimit (chartCone I)) :=
  opensCone_isLimit (specialOpens p N f n) I (specialOpens_filtered p N f n)

variable (p N f n) in
/-- The augmentation as a natural map to the limit over all charts. -/
@[expose] def chartRestriction : globalSections (site n) ⟶ chartSections p N f n ⋙ lim :=
  opensRestriction (specialOpens p N f n)

theorem chartRestriction_π
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) (C : DiagonalChart f) :
    (chartRestriction p N f n).app I ≫ limit.π ((chartSections p N f n).obj I) C =
      (chartCone I).π.app C :=
  opensRestriction_π (specialOpens p N f n) I C

/-- For an injective abelian sheaf the augmentation is an isomorphism to the limit. -/
theorem chartRestriction_isIso
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) [Injective I] :
    IsIso ((chartRestriction p N f n).app I) :=
  opensRestriction_isIso (specialOpens p N f n) (specialOpens_filtered p N f n) I

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The higher derived limits, over all diagonal
charts, of the sections of an injective abelian sheaf on the opens of the charts vanish. -/
theorem chart_higherLimits_isZero
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) [Injective I] (q : ℕ) (hq : 0 < q) :
    IsZero (((lim : (DiagonalChart f ⥤ AddCommGrpCat.{u+1}) ⥤ _).rightDerived q).obj
      ((chartSections p N f n).obj I)) :=
  opens_higherLimits_isZero (specialOpens p N f n) (specialOpens_filtered p N f n)
    I q hq

end Descent

section Complexes

variable (n : ℕ)

/-- The strict augmentation on complexes of abelian sheaves, to the limit over all charts. -/
@[expose] def chartComplexRestriction :
    globalComplex (site n) ⟶ opensLimitComplex (specialOpens p N f n) :=
  opensComplexRestriction (specialOpens p N f n)

/-- On complexes of injective abelian sheaves the strict augmentation is an isomorphism. -/
theorem chartComplexRestriction_isIso
    (K : CochainComplex (Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) ℤ)
    (hK : ∀ q, Injective (K.X q)) : IsIso ((chartComplexRestriction p N f n).app K) :=
  opensComplexRestriction_isIso (specialOpens p N f n) (specialOpens_filtered p N f n) K hK

/-- The map from the derived global sections to the derived limit over all charts of the derived
sections on the opens of the charts. It is induced by the augmentation. -/
@[expose] def chartOpenRestriction :
    globalDerived (site n) ⟶ opensDerived (specialOpens p N f n) :=
  opensDerivedRestriction (specialOpens p N f n)

/-- On strict global sections this map is the strict augmentation followed by the two derived
units. -/
theorem chartOpenRestriction_unit :
    globalUnit (site n) ≫ chartOpenRestriction p N f n = opensUnit (specialOpens p N f n) :=
  opensDerivedRestriction_unit (specialOpens p N f n)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For bounded below complexes of abelian sheaves on
the small crystalline site at precision `n+1`, the derived global sections are the derived limit,
over all diagonal charts, of the derived sections on the opens of the charts. -/
theorem chartOpenRestriction_isIso : IsIso (chartOpenRestriction p N f n) :=
  opensDerivedRestriction_isIso (specialOpens p N f n) (specialOpens_filtered p N f n)

end Complexes

section Simplices

variable (n : ℕ)

/-- Restriction of the sections on the opens of the charts to the simplices of `finiteThickenings`,
naturally in the chart, the simplex and the sheaf. -/
@[expose] def simplexEvaluation :
    chartSections p N f n ⋙ (Functor.whiskeringLeft _ _ _).obj
        (CategoryTheory.Prod.fst (DiagonalChart f) SimplexCategory) ⟶
      sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (finiteThickenings p N f n) :=
  opensEvaluation (specialOpens p N f n) (finiteThickenings p N f n)
    (CategoryTheory.Prod.fst (DiagonalChart f) SimplexCategory) fun x => simplex_liesOver x

/-- The augmentation followed by the evaluation at a simplex is the value of the global section at
this simplex. -/
theorem chartCone_simplexEvaluation (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (x : DiagonalChart f × SimplexCategory) :
    (chartCone I).π.app x.1 ≫ ((simplexEvaluation p N f n).app I).app x =
      (Sheaf.ΓNatIsoLim (smallTopology (site n)) AddCommGrpCat.{u+1}).hom.app I ≫
        limit.π I.obj ((finiteThickenings p N f n).obj x) :=
  opensCone_evaluation (specialOpens p N f n) (finiteThickenings p N f n)
    (CategoryTheory.Prod.fst (DiagonalChart f) SimplexCategory) (fun x => simplex_liesOver x) I x

/-- The evaluation at a simplex is the restriction along `toChartSheaf`, read at the identity of
the simplex. -/
theorem simplexEvaluation_restrict (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (x : DiagonalChart f × SimplexCategory) :
    ((simplexEvaluation p N f n).app I).app x =
      (sectionsOn.obj I.obj).map (toChartSheaf (p := p) (N := N) (n := n) x).op ≫
        evalAt I.obj (P := uliftYoneda.{u+1}.obj (simplex p N f n x))
          (op (simplex p N f n x)) (ULift.up (𝟙 _)) := rfl

end Simplices

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
