module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCover_Nerve
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.RestrictionCalculus

/-!
# Local covering of a chart by its thickenings, and the Čech nerve

Complete, Theorem II.3.8.2.1, pp. 208–209.

Fix a precision `n+1` and a diagonal chart `C`. On the small crystalline site of the special fibre:

* the `0`-simplex of `finiteThickenings` on `C` covers locally the subobject `chartSheaf N n C` of
  the final sheaf, which is cut out by the open of `C` (`zeroSimplex_locallySurjective`);
* the simplicial presheaf of the simplices on `C` is the Čech nerve of this covering
  (`cechNerveIso`), naturally in `C` (`cechNerveIso_refine`).

One chart does not cover the final sheaf in general. No statement on the cohomology of sheaves on
affine thickenings is made here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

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

section Cover

variable {p N} {n : ℕ}

/-- Each thickening over the open of the chart has a Zariski covering by affine thickenings which
map to the simplex. -/
theorem simplex_covering (x : DiagonalChart f × SimplexCategory) (V : Cr n) (h : LiesOver V x.1) :
    ∃ R ∈ smallTopology (site n) V, ∀ ⦃W : Cr n⦄ (k : W ⟶ V), R k →
      Nonempty (W ⟶ simplex p N f n x) := by
  choose U hU hmem hle using fun t : ULift.{u+1} V.obj.thickening.target.scheme =>
    exists_isAffineOpen_mem_and_subset (X := V.obj.thickening.target.scheme)
      (x := t.down) (U := ⊤) trivial
  have hE := V.isZariskiCovering_restrictOpenCover U (fun x => ⟨⟨x⟩, hmem ⟨x⟩⟩)
  refine ⟨_, smallZariskiCovering_mem_smallTopology (site n) _ hE, ?_⟩
  rintro W k ⟨Z, a, b, ⟨i⟩, rfl⟩
  have := CrystallineThickening.isAffine_restrictOpen V (hU i)
  obtain ⟨t⟩ := simplex_hom_exists (V := V.restrictOpen (U i)) (x := x)
    (h.comp (V.restrictOpenHom (U i)))
  exact ⟨a ≫ t⟩

/-- Every simplex on a chart covers locally the open subobject of the chart. -/
theorem simplex_locallySurjective (x : DiagonalChart f × SimplexCategory) :
    Presheaf.IsLocallySurjective (smallTopology (site n)) (toChartSheaf (p := p) (N := N) x) where
  imageSieve_mem {V} s := by
    obtain ⟨R, hR, h⟩ := simplex_covering x V ((chartSheaf_nonempty_iff x.1 V).mp ⟨s⟩)
    refine (smallTopology (site n)).superset_covering (fun W k hk => ?_) hR
    obtain ⟨t⟩ := h k hk
    exact ⟨ULift.up t, (chartSheaf_subsingleton x.1 (op W)).elim _ _⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The `0`-simplex of `finiteThickenings` on the chart
`C` covers locally the subobject of the final sheaf cut out by the open of `C`. -/
theorem zeroSimplex_locallySurjective (C : DiagonalChart f) :
    Presheaf.IsLocallySurjective (smallTopology (site n))
      (toChartSheaf (p := p) (N := N) (C, SimplexCategory.mk 0)) :=
  simplex_locallySurjective _

/-- The covering as an epimorphism of sheaves of sets. -/
theorem zeroSimplex_epi (C : DiagonalChart f) :
    Epi ((presheafToSheaf (smallTopology (site n)) (Type (u+1))).map
      (toChartSheaf (p := p) (N := N) (C, SimplexCategory.mk 0))) := by
  have h := zeroSimplex_locallySurjective (p := p) (N := N) (n := n) C
  have h' := (Presheaf.isLocallySurjective_presheafToSheaf_map_iff (smallTopology (site n))
    (toChartSheaf (p := p) (N := N) (C, SimplexCategory.mk 0))).mpr h
  exact (Sheaf.isLocallySurjective_iff_epi _).mp h'

end Cover

section Abstract

variable {𝒞 : Type*} [Category* 𝒞]

/-- A family of maps which separates maps of objects separates maps of presheaves. -/
theorem uliftYoneda_hom_ext_of_injective {𝒟 : Type*} [Category.{u} 𝒟] {Y Z : 𝒟} {ι : Type*}
    (g : ι → (Y ⟶ Z))
    (hg : ∀ V : 𝒟, Function.Injective fun (t : V ⟶ Y) (i : ι) => t ≫ g i)
    {P : 𝒟ᵒᵖ ⥤ Type (max (u+1) u)} {s t : P ⟶ uliftYoneda.{u+1}.obj Y}
    (h : ∀ i, s ≫ uliftYoneda.{u+1}.map (g i) = t ≫ uliftYoneda.{u+1}.map (g i)) : s = t := by
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine ULift.down_injective (hg V.unop (funext fun i => ?_))
  exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (h i) V) z)

/-- A simplicial map relabels the projections of a Čech nerve. -/
theorem cechNerve_map_vertex (F : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} F.right (fun _ : Fin (n+1) => F.left) fun _ => F.hom]
    {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (i : Fin (b.unop.len+1)) :
    F.cechNerve.map θ ≫ WidePullback.π (fun _ : Fin (b.unop.len+1) => F.hom) i =
      WidePullback.π (fun _ : Fin (a.unop.len+1) => F.hom) (θ.unop.toOrderHom i) :=
  WidePullback.lift_π _ _ _ _ i

/-- A map of arrows acts on each projection of the Čech nerve. -/
theorem mapCechNerve_vertex {F F' : Arrow 𝒞}
    [∀ n : ℕ, HasWidePullback.{0} F.right (fun _ : Fin (n+1) => F.left) fun _ => F.hom]
    [∀ n : ℕ, HasWidePullback.{0} F'.right (fun _ : Fin (n+1) => F'.left) fun _ => F'.hom]
    (t : F ⟶ F') (a : SimplexCategoryᵒᵖ) (i : Fin (a.unop.len+1)) :
    (Arrow.mapCechNerve t).app a ≫ WidePullback.π (fun _ : Fin (a.unop.len+1) => F'.hom) i =
      WidePullback.π (fun _ : Fin (a.unop.len+1) => F.hom) i ≫ t.left :=
  WidePullback.lift_π _ _ _ _ i

end Abstract

section Nerve

variable {p N} {n : ℕ}

/-- The map from a simplex to its chart is compatible with arrows of charts and simplices. -/
theorem toChartSheaf_map {x y : DiagonalChart f × SimplexCategory} (a : x ⟶ y) :
    uliftYoneda.{u+1}.map (simplexMap p N n a) ≫ toChartSheaf x =
      toChartSheaf y ≫ chartSheafMap a.1 :=
  chartSheaf_isSubterminal x.1 _ _

/-- A simplex with its vertices, as a cone over the `0`-simplex and the open of the chart. -/
@[expose] def simplexCone (n : ℕ) (x : DiagonalChart f × SimplexCategory) :
    WidePullbackCone (fun _ : Fin (x.2.len+1) =>
      toChartSheaf (p := p) (N := N) (n := n) (x.1, SimplexCategory.mk 0)) :=
  WidePullbackCone.mk (toChartSheaf x)
    (fun i => uliftYoneda.{u+1}.map (simplexMap p N n (vertex x i)))
    fun _ => chartSheaf_isSubterminal x.1 _ _

/-- A family of maps of a presheaf to the `0`-simplex gives a map to the `a`-simplex. -/
@[expose] def simplexLift (x : DiagonalChart f × SimplexCategory) {P : (Cr n)ᵒᵖ ⥤ Type (u+1)}
    (s : Fin (x.2.len+1) →
      (P ⟶ uliftYoneda.{u+1}.obj (simplex p N f n (x.1, SimplexCategory.mk 0)))) :
    P ⟶ uliftYoneda.{u+1}.obj (simplex p N f n x) where
  app V := ↾fun z => ULift.up ((verticesEquiv V.unop x).symm fun i => ((s i).app V z).down)
  naturality V W k := by
    refine ConcreteCategory.hom_ext (C := Type (u+1)) _ _ (fun z => ?_)
    refine congrArg ULift.up ?_
    refine (verticesEquiv W.unop x).injective (funext fun i => ?_)
    refine (congrFun ((verticesEquiv W.unop x).apply_symm_apply _) i).trans ?_
    refine Eq.trans ?_ (vertices_comp k.unop _ i).symm
    refine Eq.trans ?_ (congrArg (k.unop ≫ ·)
      (congrFun ((verticesEquiv V.unop x).apply_symm_apply
        fun i => ((s i).app V z).down) i)).symm
    exact congrArg ULift.down (ConcreteCategory.congr_hom ((s i).naturality k) z)

theorem simplexLift_vertex (x : DiagonalChart f × SimplexCategory) {P : (Cr n)ᵒᵖ ⥤ Type (u+1)}
    (s : Fin (x.2.len+1) →
      (P ⟶ uliftYoneda.{u+1}.obj (simplex p N f n (x.1, SimplexCategory.mk 0))))
    (i : Fin (x.2.len+1)) :
    simplexLift x s ≫ uliftYoneda.{u+1}.map (simplexMap p N n (vertex x i)) = s i := by
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact congrArg ULift.up (congrFun ((verticesEquiv V.unop x).apply_symm_apply
    fun i => ((s i).app V z).down) i)

/-- Maps of a presheaf to a simplex are determined by the vertices. -/
theorem simplex_presheaf_hom_ext (x : DiagonalChart f × SimplexCategory)
    {P : (Cr n)ᵒᵖ ⥤ Type (u+1)} {s t : P ⟶ uliftYoneda.{u+1}.obj (simplex p N f n x)}
    (h : ∀ i : Fin (x.2.len+1), s ≫ uliftYoneda.{u+1}.map (simplexMap p N n (vertex x i)) =
      t ≫ uliftYoneda.{u+1}.map (simplexMap p N n (vertex x i))) : s = t :=
  uliftYoneda_hom_ext_of_injective (fun i => simplexMap p N n (vertex x i))
    (fun V => (vertices_bijective V x).injective) h

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The `a`-simplex is the fibre power with `a+1`
factors of the `0`-simplex over the open of the chart. -/
@[expose] def simplexCone_isLimit (x : DiagonalChart f × SimplexCategory) :
    IsLimit (simplexCone (p := p) (N := N) n x) :=
  WidePullbackCone.IsLimit.mk _ (fun s => simplexLift x s.π)
    (fun _ => chartSheaf_isSubterminal x.1 _ _) (fun s i => simplexLift_vertex x s.π i)
    (fun s _ _ hm => simplex_presheaf_hom_ext x fun i =>
      (hm i).trans (simplexLift_vertex x s.π i).symm)

variable (N n) in
/-- The covering of the open of a chart by its `0`-simplex, as an arrow. -/
@[expose] def zeroArrow (C : DiagonalChart f) : Arrow ((Cr n)ᵒᵖ ⥤ Type (u+1)) :=
  Arrow.mk (toChartSheaf (p := p) (N := N) (C, SimplexCategory.mk 0))

/-- The refinement of charts on the coverings. -/
@[expose] def zeroArrowMap {C C' : DiagonalChart f} (r : C ⟶ C') :
    zeroArrow (p := p) N n C' ⟶ zeroArrow N n C :=
  Arrow.homMk (uliftYoneda.{u+1}.map (simplexMap p N n (x := (C, SimplexCategory.mk 0))
    (y := (C', SimplexCategory.mk 0)) (r, 𝟙 _))) (chartSheafMap r)
    (chartSheaf_isSubterminal C _ _)

/-- The comparison of one simplex with the fibre power in the Čech nerve. -/
@[expose] def cechNerveComponent (C : DiagonalChart f) (a : SimplexCategoryᵒᵖ) :
    (simplices (p := p) N n C).obj a ≅ (zeroArrow N n C).cechNerve.obj a :=
  (simplexCone_isLimit (C, a.unop)).conePointUniqueUpToIso (limit.isLimit _)

theorem cechNerveComponent_vertex (C : DiagonalChart f) (a : SimplexCategoryᵒᵖ)
    (i : Fin (a.unop.len+1)) :
    (cechNerveComponent (p := p) (N := N) (n := n) C a).hom ≫
      WidePullback.π (fun _ : Fin (a.unop.len+1) => (zeroArrow (p := p) N n C).hom) i =
      uliftYoneda.{u+1}.map (simplexMap p N n (vertex (C, a.unop) i)) :=
  (simplexCone_isLimit (C, a.unop)).conePointUniqueUpToIso_hom_comp (limit.isLimit _) (some i)

/-- The vertices of a presheaf map, after an arrow of charts and simplices. -/
theorem uliftYoneda_vertex {x y : DiagonalChart f × SimplexCategory} (a : x ⟶ y)
    (i : Fin (x.2.len+1)) :
    uliftYoneda.{u+1}.map (simplexMap p N n a) ≫
        uliftYoneda.{u+1}.map (simplexMap p N n (vertex x i)) =
      uliftYoneda.{u+1}.map (simplexMap p N n (vertex y (a.2.toOrderHom i))) ≫
        uliftYoneda.{u+1}.map (simplexMap p N n (x := (x.1, SimplexCategory.mk 0))
          (y := (y.1, SimplexCategory.mk 0)) (a.1, 𝟙 _)) := by
  refine (uliftYoneda.{u+1}.map_comp _ _).symm.trans (Eq.trans ?_ (uliftYoneda.{u+1}.map_comp _ _))
  refine congrArg uliftYoneda.{u+1}.map ?_
  have h := vertices_map a (𝟙 (simplex p N f n y)) i
  exact ((congrArg (· ≫ simplexMap p N n (vertex x i)) (Category.id_comp _)).symm.trans h).trans
    (congrArg (· ≫ simplexMap p N n (x := (x.1, SimplexCategory.mk 0))
      (y := (y.1, SimplexCategory.mk 0)) (a.1, 𝟙 _)) (Category.id_comp _))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The simplicial presheaf of the simplices on a chart
is the Čech nerve of the covering of its open by the `0`-simplex. -/
@[expose] def cechNerveIso (C : DiagonalChart f) :
    simplices (p := p) N n C ≅ (zeroArrow N n C).cechNerve :=
  NatIso.ofComponents (cechNerveComponent C) fun {a b} θ => by
    refine WidePullback.hom_ext _ _ _ (fun i => ?_) (chartSheaf_isSubterminal C _ _)
    have h := uliftYoneda_vertex (p := p) (N := N) (n := n)
      (x := (C, b.unop)) (y := (C, a.unop)) (𝟙 C, θ.unop) i
    have h' : uliftYoneda.{u+1}.map (simplexMap p N n (x := (C, SimplexCategory.mk 0))
        (y := (C, SimplexCategory.mk 0)) (𝟙 C, 𝟙 _)) = 𝟙 _ :=
      (congrArg uliftYoneda.{u+1}.map (simplexMap_id p N n (C, SimplexCategory.mk 0))).trans
        (uliftYoneda.{u+1}.map_id _)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((simplices (p := p) N n C).map θ ≫ ·)
      (cechNerveComponent_vertex C b i)).trans ?_
    refine (h.trans ((congrArg (_ ≫ ·) h').trans (Category.comp_id _))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((cechNerveComponent (p := p) (N := N) (n := n) C a).hom ≫ ·)
      (cechNerve_map_vertex (zeroArrow (p := p) N n C) θ i)).symm
    exact (cechNerveComponent_vertex C a (θ.unop.toOrderHom i)).symm

/-- The projections of the Čech nerve are the vertices. -/
theorem cechNerveIso_vertex (C : DiagonalChart f) (a : SimplexCategoryᵒᵖ)
    (i : Fin (a.unop.len+1)) :
    (cechNerveIso (p := p) (N := N) (n := n) C).hom.app a ≫
      WidePullback.π (fun _ : Fin (a.unop.len+1) => (zeroArrow (p := p) N n C).hom) i =
      uliftYoneda.{u+1}.map (simplexMap p N n (vertex (C, a.unop) i)) :=
  cechNerveComponent_vertex C a i

variable (N n) in
/-- The augmentation of the simplices on a chart to the open subobject of the chart. -/
@[expose] def simplicesAugmentation (C : DiagonalChart f) :
    simplices (p := p) N n C ⟶ (SimplicialObject.const _).obj (chartSheaf N n C) where
  app a := toChartSheaf (C, a.unop)
  naturality _ _ _ := chartSheaf_isSubterminal C _ _

/-- The augmentation of the Čech nerve is the map to the open of the chart. -/
theorem cechNerveIso_base (C : DiagonalChart f) :
    (cechNerveIso (p := p) (N := N) (n := n) C).hom ≫ (zeroArrow N n C).augmentedCechNerve.hom =
      simplicesAugmentation N n C :=
  NatTrans.ext (funext fun _ => chartSheaf_isSubterminal C _ _)

/-- The identification with the Čech nerve is natural in refinements of charts. -/
theorem cechNerveIso_refine {C C' : DiagonalChart f} (r : C ⟶ C') :
    simplicesMap (p := p) (N := N) (n := n) r ≫ (cechNerveIso C).hom =
      (cechNerveIso C').hom ≫ Arrow.mapCechNerve (zeroArrowMap r) := by
  refine NatTrans.ext (funext fun a => ?_)
  refine WidePullback.hom_ext _ _ _ (fun i => ?_) (chartSheaf_isSubterminal C _ _)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((simplicesMap (p := p) (N := N) (n := n) r).app a ≫ ·)
    (cechNerveIso_vertex C a i)).trans ?_
  refine (uliftYoneda_vertex (p := p) (N := N) (n := n)
    (x := (C, a.unop)) (y := (C', a.unop)) (r, 𝟙 _) i).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg ((cechNerveIso (p := p) (N := N) (n := n) C').hom.app a ≫ ·)
    (mapCechNerve_vertex (zeroArrowMap (p := p) (N := N) (n := n) r) a i)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ uliftYoneda.{u+1}.map (simplexMap p N n (x := (C, SimplexCategory.mk 0))
    (y := (C', SimplexCategory.mk 0)) (r, 𝟙 _))) (cechNerveIso_vertex C' a i).symm

end Nerve

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
