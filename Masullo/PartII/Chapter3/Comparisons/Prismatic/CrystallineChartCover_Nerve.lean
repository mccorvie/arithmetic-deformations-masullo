module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCover_Lifts
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Subterminal
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.OpenSubobject

/-!
# The simplices on a chart as a Čech nerve

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `C` be a diagonal chart. The open of `C` defines a subobject of the final sheaf on the small
crystalline site of the special fibre at precision `n+1`. The `0`-simplex of `finiteThickenings` on
`C` maps to it. The simplicial presheaf of all simplices on `C` is the Čech nerve of this map. The
vertices give the identification, and it is compatible with the refinement of charts.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Crystalline.GlobalCrystallineSituation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "A₀" => A ⧸ G.I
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

section Vertices

variable {p N} {n : ℕ} {x y : DiagonalChart f × SimplexCategory}

/-- The vertex `i` of a map to a simplex. -/
@[expose] def vertices {V : Cr n} (t : V ⟶ simplex p N f n x) (i : Fin (x.2.len+1)) :
    V ⟶ simplex p N f n (x.1, SimplexCategory.mk 0) := t ≫ simplexMap p N n (vertex x i)

/-- Maps to the `a`-simplex as `(a+1)`-tuples of maps to the `0`-simplex. -/
@[expose] def verticesEquiv (V : Cr n) (x : DiagonalChart f × SimplexCategory) :
    (V ⟶ simplex p N f n x) ≃
      (Fin (x.2.len+1) → (V ⟶ simplex p N f n (x.1, SimplexCategory.mk 0))) :=
  Equiv.ofBijective vertices (vertices_bijective V x)

theorem verticesEquiv_apply (V : Cr n) (t : V ⟶ simplex p N f n x) (i : Fin (x.2.len+1)) :
    verticesEquiv V x t i = vertices t i := rfl

/-- The vertices are natural in the thickening. -/
theorem vertices_comp {V W : Cr n} (s : V ⟶ W) (t : W ⟶ simplex p N f n x) (i : Fin (x.2.len+1)) :
    vertices (s ≫ t) i = s ≫ vertices t i := Category.assoc _ _ _

/-- An arrow of charts and simplices relabels the vertices by the map of ordinals and refines the
chart of each vertex. -/
theorem vertices_map {V : Cr n} (a : x ⟶ y) (t : V ⟶ simplex p N f n y) (i : Fin (x.2.len+1)) :
    vertices (t ≫ simplexMap p N n a) i = vertices t (a.2.toOrderHom i) ≫
      simplexMap p N n (x := (x.1, SimplexCategory.mk 0)) (y := (y.1, SimplexCategory.mk 0))
        (a.1, 𝟙 _) := by
  have e : vertex x i ≫ a = ((a.1, 𝟙 _) : (x.1, SimplexCategory.mk 0) ⟶ (y.1, SimplexCategory.mk 0)) ≫
      vertex y (a.2.toOrderHom i) := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact (SimplexCategory.const_comp _ a.2 i).trans (Category.id_comp _).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (t ≫ ·) ?_
  exact (simplexMap_comp p N n _ _).symm.trans
    ((congrArg (simplexMap p N n) e).trans (simplexMap_comp p N n _ _))

/-- On a fixed chart a simplicial map relabels the vertices. -/
theorem vertices_simplicial {V : Cr n} {C : DiagonalChart f} {a b : SimplexCategory} (θ : a ⟶ b)
    (t : V ⟶ simplex p N f n (C, b)) (i : Fin (a.len+1)) :
    vertices (x := (C, a)) (t ≫ simplexMap p N n (x := (C, a)) (y := (C, b)) (𝟙 C, θ)) i =
      vertices (x := (C, b)) t (θ.toOrderHom i) := by
  refine (vertices_map (x := (C, a)) (y := (C, b)) (𝟙 C, θ) t i).trans ?_
  exact (congrArg (vertices (x := (C, b)) t (θ.toOrderHom i) ≫ ·)
    (simplexMap_id p N n (C, SimplexCategory.mk 0))).trans (Category.comp_id _)

/-- The face `j` omits the vertex `j`. -/
theorem vertices_face {V : Cr n} {C : DiagonalChart f} {a : ℕ} (j : Fin (a+2))
    (t : V ⟶ simplex p N f n (C, SimplexCategory.mk (a+1))) (i : Fin (a+1)) :
    vertices (x := (C, SimplexCategory.mk a)) (t ≫ simplexMap p N n
      (x := (C, SimplexCategory.mk a)) (y := (C, SimplexCategory.mk (a+1)))
        (𝟙 C, SimplexCategory.δ j)) i =
      vertices (x := (C, SimplexCategory.mk (a+1))) t (j.succAbove i) :=
  vertices_simplicial (SimplexCategory.δ j) t i

/-- The degeneracy `j` repeats the vertex `j`. -/
theorem vertices_degeneracy {V : Cr n} {C : DiagonalChart f} {a : ℕ} (j : Fin (a+1))
    (t : V ⟶ simplex p N f n (C, SimplexCategory.mk a)) (i : Fin (a+2)) :
    vertices (x := (C, SimplexCategory.mk (a+1))) (t ≫ simplexMap p N n
      (x := (C, SimplexCategory.mk (a+1))) (y := (C, SimplexCategory.mk a))
        (𝟙 C, SimplexCategory.σ j)) i =
      vertices (x := (C, SimplexCategory.mk a)) t (j.predAbove i) :=
  vertices_simplicial (SimplexCategory.σ j) t i

/-- A refinement of charts acts on each vertex separately. -/
theorem vertices_refine {V : Cr n} {C C' : DiagonalChart f} (r : C ⟶ C') {a : SimplexCategory}
    (t : V ⟶ simplex p N f n (C', a)) (i : Fin (a.len+1)) :
    vertices (x := (C, a)) (t ≫ simplexMap p N n (x := (C, a)) (y := (C', a)) (r, 𝟙 a)) i =
      vertices (x := (C', a)) t i ≫ simplexMap p N n (x := (C, SimplexCategory.mk 0))
        (y := (C', SimplexCategory.mk 0)) (r, 𝟙 _) :=
  vertices_map (x := (C, a)) (y := (C', a)) (r, 𝟙 a) t i

end Vertices

section Sheaf

variable {p N} {n : ℕ}

/-- Lying over the open of a chart, read in the site of opens of the special fibre. -/
theorem liesOver_iff (V : Cr n) (C : DiagonalChart f) :
    LiesOver V C ↔ (forgetToOpens (site n)).obj V ≤ chartOpen p C := Iff.rfl

variable (N n) in
/-- The subobject of the final sheaf cut out by the open of a chart. It has one section over the
thickenings which lie over this open and none over the others. -/
@[expose] def chartSheaf (C : DiagonalChart f) : (Cr n)ᵒᵖ ⥤ Type (u+1) :=
  (forgetToOpens (site n)).op ⋙ @opensRepr (site n) (chartOpen p C)

/-- It is a sheaf on the small crystalline site. -/
theorem chartSheaf_isSheaf (C : DiagonalChart f) :
    Presheaf.IsSheaf (smallTopology (site n)) (chartSheaf (p := p) N n C) :=
  @isSheaf_forgetToOpensOpCompOpensRepr (site n) (chartOpen p C)

theorem chartSheaf_subsingleton (C : DiagonalChart f) (V : (Cr n)ᵒᵖ) :
    Subsingleton ((chartSheaf (p := p) N n C).obj V) :=
  @subsingleton_opensRepr_obj (site n) (chartOpen p C) ((forgetToOpens (site n)).op.obj V)

/-- It is subterminal. -/
theorem chartSheaf_isSubterminal (C : DiagonalChart f) :
    IsSubterminal (chartSheaf (p := p) N n C) := fun _ _ _ =>
  NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun _ =>
    (chartSheaf_subsingleton C V).elim _ _)

/-- It has a section exactly over the thickenings which lie over the open of the chart. -/
theorem chartSheaf_nonempty_iff (C : DiagonalChart f) (V : Cr n) :
    Nonempty ((chartSheaf (p := p) N n C).obj (op V)) ↔ LiesOver V C :=
  @nonempty_opensRepr_obj_iff (site n) (chartOpen p C) ((forgetToOpens (site n)).obj V)

/-- The inclusion of these sheaves for a refinement of charts. -/
@[expose] def chartSheafMap {C C' : DiagonalChart f} (r : C ⟶ C') :
    chartSheaf (p := p) N n C' ⟶ chartSheaf N n C :=
  Functor.whiskerLeft (forgetToOpens (site n)).op
    (Functor.whiskerRight (yoneda.map (homOfLE (chartOpen_mono p r))) uliftFunctor.{u+1})

variable (N n) in
/-- The simplicial presheaf of the simplices on a chart. -/
@[expose] def simplices (C : DiagonalChart f) : SimplicialObject ((Cr n)ᵒᵖ ⥤ Type (u+1)) :=
  (Prod.sectR C SimplexCategory ⋙ finiteThickenings p N f n).leftOp ⋙ uliftYoneda.{u+1}

/-- The refinement of charts on the simplicial presheaves. -/
@[expose] def simplicesMap {C C' : DiagonalChart f} (r : C ⟶ C') :
    simplices (p := p) N n C' ⟶ simplices N n C where
  app a := uliftYoneda.{u+1}.map (simplexMap p N n (x := (C, a.unop)) (y := (C', a.unop)) (r, 𝟙 _))
  naturality a b θ := by
    refine (uliftYoneda.{u+1}.map_comp _ _).symm.trans (Eq.trans ?_ (uliftYoneda.{u+1}.map_comp _ _))
    refine congrArg uliftYoneda.{u+1}.map ?_
    refine (simplexMap_comp p N n _ _).symm.trans (Eq.trans ?_ (simplexMap_comp p N n _ _))
    exact congrArg (simplexMap p N n) (Prod.ext (Subsingleton.elim _ _)
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The map from a simplex to the open subobject of its chart. -/
@[expose] def toChartSheaf (x : DiagonalChart f × SimplexCategory) :
    uliftYoneda.{u+1}.obj (simplex p N f n x) ⟶ chartSheaf N n x.1 where
  app V := ↾fun t => ULift.up (homOfLE (liesOver_of_hom (V := V.unop) t.down))
  naturality _ W _ := ConcreteCategory.hom_ext _ _ fun _ => (chartSheaf_subsingleton x.1 W).elim _ _

end Sheaf

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
