module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechExact_Family
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCover
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomology

/-!
# The Čech resolution on a fixed chart

Complete, Theorem II.3.8.2.1, pp. 208–209.

Fix a precision `n+1` and a diagonal chart `C`. On the small crystalline site of the special fibre:

* the free abelian sheaves on the simplices of `finiteThickenings` on `C` resolve the free abelian
  sheaf on the open subobject `chartSheaf N n C` (`chartResolution`), naturally in `C`
  (`chartResolution_refine`);
* for an abelian sheaf `I` the complex `chartComplex I` has the terms `I (simplex (C, a))` and the
  alternating sums of the face restrictions. Its augmentation `chartAugmentation I` by the sections
  of `I` over the open of `C` is the value at the `0`-simplex (`chartAugmentation_zero`). Both are
  functors of `C`, for the refinement of charts;
* in degree zero the augmented complex is exact for every abelian sheaf
  (`chartSections_exact_zero`);
* the augmented complex is exact if `I` is injective (`chartAugmentation_quasiIso`), and also if `I`
  underlies an injective sheaf of modules (`chartAugmentation_quasiIso_module`). The second case
  does not follow from the first.

The chart is fixed here. No descent over the charts is used or proved.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech
open scoped Simplicial

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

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
section Resolution

variable {p} {n : ℕ}

variable (n) in
/-- The simplices on a chart, as a diagram of thickenings. -/
@[expose] def chartSimplices (C : DiagonalChart f) : SimplexCategory ⥤ (Cr n)ᵒᵖ :=
  Prod.sectR C SimplexCategory ⋙ finiteThickenings p N f n

/-- The refinement of charts on the simplices. -/
@[expose] def chartSimplicesMap {C C' : DiagonalChart f} (r : C ⟶ C') :
    chartSimplices (p := p) N n C ⟶ chartSimplices N n C' where
  app a := (finiteThickenings p N f n).map (X := (C, a)) (Y := (C', a)) (r, 𝟙 a)
  naturality a b θ := by
    refine ((finiteThickenings p N f n).map_comp (X := (C, a)) (Y := (C, b)) (Z := (C', b))
      (𝟙 C, θ) (r, 𝟙 b)).symm.trans (Eq.trans ?_ ((finiteThickenings p N f n).map_comp
        (X := (C, a)) (Y := (C', a)) (Z := (C', b)) (r, 𝟙 a) (𝟙 C', θ)))
    exact congrArg (finiteThickenings p N f n).map (Prod.ext (Subsingleton.elim _ _)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

theorem chartSimplicesMap_id (C : DiagonalChart f) :
    chartSimplicesMap (p := p) N (n := n) (𝟙 C) = 𝟙 _ :=
  NatTrans.ext (funext fun a => (finiteThickenings p N f n).map_id (C, a))

theorem chartSimplicesMap_comp {C C' C'' : DiagonalChart f} (r : C ⟶ C') (r' : C' ⟶ C'') :
    chartSimplicesMap (p := p) N (n := n) (r ≫ r') =
      chartSimplicesMap N r ≫ chartSimplicesMap N r' :=
  NatTrans.ext (funext fun a => (congrArg (finiteThickenings p N f n).map
    (Prod.ext rfl (Category.comp_id _).symm)).trans ((finiteThickenings p N f n).map_comp
      (X := (C, a)) (Y := (C', a)) (Z := (C'', a)) (r, 𝟙 a) (r', 𝟙 a)))

variable (n) in
/-- The simplices on the charts, as a functor of the chart. -/
@[expose] def chartSimplicesFunctor : DiagonalChart f ⥤ SimplexCategory ⥤ (Cr n)ᵒᵖ where
  obj C := chartSimplices N n C
  map r := chartSimplicesMap N r
  map_id C := chartSimplicesMap_id N C
  map_comp r r' := chartSimplicesMap_comp N r r'

variable (n) in
/-- The opens of the charts, as a functor of the chart. -/
@[expose] def chartSheafFunctor : (DiagonalChart f)ᵒᵖ ⥤ (Cr n)ᵒᵖ ⥤ Type (u+1) where
  obj C := chartSheaf (p := p) N n C.unop
  map r := chartSheafMap r.unop
  map_id C := chartSheaf_isSubterminal C.unop _ _
  map_comp {_ _ E} _ _ := chartSheaf_isSubterminal E.unop _ _

variable (n) in
/-- The simplicial presheaf of the simplices on a chart, with its map to the open of the chart. -/
@[expose] def augmentedSimplices (C : DiagonalChart f) :
    SimplicialObject.Augmented ((Cr n)ᵒᵖ ⥤ Type (u+1)) :=
  augmented (chartSimplices N n C) (chartSheaf N n C) (simplicesAugmentation N n C)

/-- It is the augmented Čech nerve of the covering of the open by the `0`-simplex. -/
@[expose] def augmentedCechIso (C : DiagonalChart f) :
    augmentedSimplices (p := p) N n C ≅ (zeroArrow N n C).augmentedCechNerve :=
  Comma.isoMk (cechNerveIso C) (Iso.refl _) (by
    refine (cechNerveIso_base (p := p) (N := N) (n := n) C).trans ?_
    exact NatTrans.ext (funext fun _ => chartSheaf_isSubterminal C _ _))

/-- The refinement of charts on the augmented simplicial presheaves. -/
@[expose] def augmentedSimplicesMap {C C' : DiagonalChart f} (r : C ⟶ C') :
    augmentedSimplices (p := p) N n C' ⟶ augmentedSimplices N n C where
  left := simplicesMap r
  right := chartSheafMap r
  w := NatTrans.ext (funext fun _ => chartSheaf_isSubterminal C _ _)

/-- The identification with the augmented Čech nerve is natural in refinements of charts. -/
theorem augmentedCechIso_refine {C C' : DiagonalChart f} (r : C ⟶ C') :
    augmentedSimplicesMap (p := p) N (n := n) r ≫ (augmentedCechIso N C).hom =
      (augmentedCechIso N C').hom ≫ Arrow.mapAugmentedCechNerve (zeroArrowMap r) :=
  Comma.hom_ext _ _ (cechNerveIso_refine r) (chartSheaf_isSubterminal C _ _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The free abelian sheaves on the simplices of a chart
resolve the free abelian sheaf on the open of the chart. -/
theorem chartResolution (C : DiagonalChart f) :
    QuasiIso (freeAbelianSheafAugmentation (smallTopology (site n))
      (augmentedSimplices (p := p) N n C)) :=
  quasiIso_augmentation_of_cechNerve _ (toChartSheaf (C, SimplexCategory.mk 0))
    (zeroSimplex_locallySurjective C) (augmentedCechIso N C)

/-- The resolution is natural in refinements of charts. -/
theorem chartResolution_refine {C C' : DiagonalChart f} (r : C ⟶ C') :
    (SimplicialObject.freeAbelianSheafComplexFunctor (smallTopology (site n))).map
        (simplicesMap (p := p) (N := N) r) ≫
          freeAbelianSheafAugmentation _ (augmentedSimplices N n C) =
      freeAbelianSheafAugmentation _ (augmentedSimplices N n C') ≫ (ChainComplex.single₀ _).map
        ((Presheaf.freeAbelianSheaf (smallTopology (site n))).map (chartSheafMap r)) :=
  freeAugmentation_natural (augmentedSimplicesMap N r)

end Resolution

section Sections

variable {p N} {n : ℕ}

/-- The sections of an abelian sheaf over the open of a chart, as a functor of the chart. -/
@[expose] def cechChartSections (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) :
    DiagonalChart f ⥤ AddCommGrpCat.{u+1} := familySections (chartSheafFunctor N n) I

/-- The point of the open of a chart given by a thickening which lies over it. -/
@[expose] def openPoint {C : DiagonalChart f} (V : Cr n) (h : LiesOver V C) :
    (chartSheaf (p := p) N n C).obj (op V) := ULift.up (homOfLE h)

variable (n) in
/-- The point of the open of a chart given by the `0`-simplex. -/
@[expose] def zeroPoint (C : DiagonalChart f) :
    (chartSheaf (p := p) N n C).obj (op (simplex p N f n (C, ⦋0⦌))) :=
  openPoint (simplex p N f n (C, ⦋0⦌)) (simplex_liesOver (C, ⦋0⦌))

/-- The value of a section over the open of a chart at a thickening which lies over this open. -/
@[expose] def chartValue (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C : DiagonalChart f} (V : Cr n) (h : LiesOver V C) :
    (cechChartSections I).obj C →+ I.obj.obj (op V) := valueAt I (openPoint V h)

/-- The values are compatible with maps of thickenings. -/
theorem chartValue_restrict (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C : DiagonalChart f} {V W : Cr n} (k : V ⟶ W) (h : LiesOver W C) (h' : LiesOver V C)
    (a : (cechChartSections I).obj C) :
    I.obj.map k.op (chartValue I W h a) = chartValue I V h' a :=
  valueAt_restrict_of_subsingleton (chartSheaf_subsingleton C) k.op _ (openPoint V h') a

/-- The values are compatible with refinements of charts. -/
theorem chartValue_refine (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C C' : DiagonalChart f} (r : C ⟶ C') (V : Cr n) (h : LiesOver V C) (h' : LiesOver V C')
    (a : (cechChartSections I).obj C) :
    chartValue I V h' ((cechChartSections I).map r a) = chartValue I V h a :=
  valueAt_map_of_subsingleton (chartSheaf_subsingleton C) (chartSheafMap r) (openPoint V h)
    (openPoint V h') a

/-- A section over the open of a chart is determined by its values. -/
theorem chartSections_ext (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C : DiagonalChart f} {a b : (cechChartSections I).obj C}
    (h : ∀ (V : Cr n) (hV : LiesOver V C), chartValue I V hV a = chartValue I V hV b) : a = b :=
  sections_ext_of_point (chartSheaf_subsingleton C) fun Y hY =>
    ⟨openPoint Y.unop ((chartSheaf_nonempty_iff C Y.unop).1 hY), h Y.unop _⟩

/-- Every compatible family of sections on the thickenings over the open of a chart comes from a
section over this open. In particular every global section gives one. -/
theorem chartSections_exists (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C : DiagonalChart f} (s : ∀ V : Cr n, LiesOver V C → I.obj.obj (op V))
    (hs : ∀ ⦃V W : Cr n⦄ (k : V ⟶ W) (h : LiesOver W C) (h' : LiesOver V C),
      I.obj.map k.op (s W h) = s V h') :
    ∃ a : (cechChartSections I).obj C, ∀ (V : Cr n) (h : LiesOver V C),
      chartValue I V h a = s V h := by
  obtain ⟨a, ha⟩ := free_hom_exists (P := chartSheaf (p := p) N n C) (I := I)
    (fun Y y => s Y.unop ((chartSheaf_nonempty_iff C Y.unop).1 ⟨y⟩)) (fun _ _ k _ => hs k.unop _ _)
  exact ⟨a, fun V h => ha (op V) (openPoint V h)⟩

/-- The alternating complex of the sections of an abelian sheaf on the simplices of a chart, as a
functor of the chart. -/
@[expose] def chartComplex (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) :
    DiagonalChart f ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  familyComplex (chartSimplicesFunctor N n) I

/-- The terms of the complex are the sections on the simplices. -/
theorem chartComplex_X (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) (a : ℕ) :
    ((chartComplex I).obj C).X a = I.obj.obj (op (simplex p N f n (C, ⦋a⦌))) := rfl

/-- The differential is the alternating sum of the restrictions along the faces. -/
theorem chartComplex_d (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) (a : ℕ) :
    ((chartComplex I).obj C).d a (a+1) = ∑ i : Fin (a+2), (-1 : ℤ) ^ (i : ℕ) •
      I.obj.map (simplexMap p N n (x := (C, ⦋a⦌)) (y := (C, ⦋a+1⦌))
        (𝟙 C, SimplexCategory.δ i)).op :=
  sectionsComplex_d (chartSimplices N n C) I a

/-- A refinement of charts acts by restriction on each simplex. -/
theorem chartComplex_map_f (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    {C C' : DiagonalChart f} (r : C ⟶ C') (a : ℕ) :
    ((chartComplex I).map r).f a =
      I.obj.map (simplexMap p N n (x := (C, ⦋a⦌)) (y := (C', ⦋a⦌)) (r, 𝟙 _)).op :=
  familyComplex_map_f (chartSimplicesFunctor N n) I r a

/-- The augmentation of the complex of sections on the simplices by the sections over the open of
the chart, natural in refinements of charts. -/
@[expose] def chartAugmentation (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) :
    cechChartSections (p := p) (N := N) (f := f) I ⋙ CochainComplex.single₀ AddCommGrpCat.{u+1} ⟶
      chartComplex I :=
  familyAugmentation (W := chartSimplicesFunctor N n) (Q := chartSheafFunctor N n)
    (fun C => simplicesAugmentation N n C) (fun C Y => chartSheaf_subsingleton C Y) I

/-- In degree zero the augmentation is the value at the `0`-simplex. -/
theorem chartAugmentation_zero (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    ((chartAugmentation (p := p) (N := N) I).app C).f 0 = AddCommGrpCat.ofHom (chartValue I
      (simplex p N f n (C, ⦋0⦌)) (simplex_liesOver (C, ⦋0⦌))) :=
  familyAugmentation_zero (W := chartSimplicesFunctor N n) (Q := chartSheafFunctor N n)
    (fun C => simplicesAugmentation N n C) (fun C Y => chartSheaf_subsingleton C Y) I C
    (zeroPoint n C)

/-- The sections over the open of a chart are natural in the coefficients. -/
@[expose] def chartSectionsMap {I I' : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}}
    (b : I ⟶ I') :
    cechChartSections (p := p) (N := N) (f := f) I ⟶ cechChartSections I' :=
  familySectionsMap (chartSheafFunctor N n) b

/-- The values are natural in the coefficients. -/
theorem chartValue_natural {I I' : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}} (b : I ⟶ I')
    {C : DiagonalChart f} (V : Cr n) (h : LiesOver V C) (a : (cechChartSections I).obj C) :
    chartValue I' V h ((chartSectionsMap b).app C a) = b.hom.app (op V) (chartValue I V h a) :=
  valueAt_sectionsOnMap (𝟙 (chartSheaf N n C)) b (openPoint V h) a

/-- The complex of sections on the simplices is natural in the coefficients. -/
@[expose] def chartComplexMap {I I' : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}}
    (b : I ⟶ I') :
    chartComplex (p := p) (N := N) (f := f) I ⟶ chartComplex I' :=
  familyComplexMap (chartSimplicesFunctor N n) b

/-- In each degree a map of coefficients is applied on the simplex. -/
theorem chartComplexMap_f {I I' : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}} (b : I ⟶ I')
    (C : DiagonalChart f) (a : ℕ) :
    ((chartComplexMap b).app C).f a = b.hom.app (op (simplex p N f n (C, ⦋a⦌))) :=
  familyComplexMap_f (chartSimplicesFunctor N n) b C a

/-- The augmentation is natural in the coefficients. -/
theorem chartAugmentation_natural {I I' : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}}
    (b : I ⟶ I') :
    Functor.whiskerRight (chartSectionsMap b) (CochainComplex.single₀ AddCommGrpCat.{u+1}) ≫
        chartAugmentation (p := p) (N := N) (f := f) I' =
      chartAugmentation I ≫ chartComplexMap b :=
  familyAugmentation_natural (W := chartSimplicesFunctor N n) (Q := chartSheafFunctor N n)
    (fun C => simplicesAugmentation N n C) (fun C Y => chartSheaf_subsingleton C Y) b

end Sections

section Exact

variable {p N} {n : ℕ}

/-- A section over the open of a chart is determined by its value at the `0`-simplex. This holds for
every abelian sheaf. -/
theorem chartValue_zero_injective (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    Function.Injective (chartValue I (simplex p N f n (C, ⦋0⦌)) (simplex_liesOver (C, ⦋0⦌))) :=
  point_injective (V := chartSimplices N n C) (P := chartSheaf N n C)
    (t := simplicesAugmentation N n C) (I := I) (chartSheaf_subsingleton C) (chartResolution N C)
    (zeroPoint n C)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A section on the `0`-simplex comes from the open of
the chart if and only if its restrictions to the `1`-simplex agree. This holds for every abelian
sheaf. -/
theorem chartSections_exact_zero (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    Function.Exact (chartValue I (simplex p N f n (C, ⦋0⦌)) (simplex_liesOver (C, ⦋0⦌)))
      (((chartComplex I).obj C).d 0 1).hom :=
  point_exact (V := chartSimplices N n C) (P := chartSheaf N n C)
    (t := simplicesAugmentation N n C) (I := I) (chartSheaf_subsingleton C) (chartResolution N C)
    (zeroPoint n C)

/-- In positive degrees the complex is exact if maps to `I` extend along monomorphisms with
torsion-free cokernel. -/
theorem chartComplex_exact_succ (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (hI : ExtendsTorsionFree (smallTopology (site n)) I) (C : DiagonalChart f) (i : ℕ) :
    Function.Exact (((chartComplex (p := p) (N := N) I).obj C).d i (i+1)).hom
      (((chartComplex I).obj C).d (i+1) (i+2)).hom :=
  sections_exact_succ (chartResolution (p := p) N (n := n) C) hI i

/-- The augmented complex is exact if maps to `I` extend along monomorphisms with torsion-free
cokernel. -/
theorem chartAugmentation_quasiIso_of_extends
    (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (hI : ExtendsTorsionFree (smallTopology (site n)) I) (C : DiagonalChart f) :
    QuasiIso ((chartAugmentation (p := p) (N := N) I).app C) :=
  sectionsAugmentation_quasiIso (chartResolution (p := p) N (n := n) C) hI

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For an injective abelian sheaf the augmented complex
of its sections on the simplices of a chart is exact. -/
theorem chartAugmentation_quasiIso (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    [Injective I] (C : DiagonalChart f) :
    QuasiIso ((chartAugmentation (p := p) (N := N) I).app C) :=
  chartAugmentation_quasiIso_of_extends I (extendsTorsionFree_of_injective I) C

/-- The abelian sheaf which underlies an injective sheaf of modules on the crystalline site has the
extension property. -/
theorem extendsTorsionFree_module (M : ModuleSheaf (site n)) [Injective M] :
    ExtendsTorsionFree (smallTopology (site n)) ((toAbelianSheaf (site n)).obj M) :=
  extendsTorsionFree_of_injective_module.{u+1, u, u+1, u} (smallTopology (site n))
    (SmallSite.structureSheaf (site n)) M

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For an injective sheaf of modules the augmented
complex of its sections on the simplices of a chart is exact. The underlying abelian sheaf is not
assumed to be injective. -/
theorem chartAugmentation_quasiIso_module (M : ModuleSheaf (site n)) [Injective M]
    (C : DiagonalChart f) :
    QuasiIso ((chartAugmentation (p := p) (N := N) ((toAbelianSheaf (site n)).obj M)).app C) :=
  chartAugmentation_quasiIso_of_extends _ (extendsTorsionFree_module M) C

end Exact

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
