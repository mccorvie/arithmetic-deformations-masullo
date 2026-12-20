module

public import Masullo.Foundations.ChartSite.Zariski
public import Masullo.PartII.Chapter2.UncompletedSite.Cohomology

/-! # The Zariski version of the site (Proposition II.2.1.2.2, p. 159).

Part of `Masullo.PartII.Chapter2.UncompletedSite`. The declarations instantiate
`Masullo.Foundations.ChartSite.Zariski` at the diagram of rings `levelFunctor f N k`. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-! ### The Zariski version -/

variable (f) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The objects `(i, W)` with `W → T_i` an open
immersion. -/
@[expose] def openCharts : ObjectProperty (EtaleChart f N k) :=
  Foundations.ChartSite.openCharts (levelFunctor f N k)

variable (f) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The site obtained by replacing the étale
topology on the `T_i` by their Zariski topology. All the indices `i = (U, V, a, r)`, with `U` étale
over `X`, and all maps between them are retained; only `W` is now restricted to the affine opens of
`T_i`. -/
@[expose] def ZariskiChart : Type (u + 1) := (openCharts f N k).FullSubcategory

/-- The category underlying the Zariski version of the site. -/
instance instCategoryZariskiChart : Category.{u} (ZariskiChart f N k) :=
  inferInstanceAs (Category (openCharts f N k).FullSubcategory)

namespace ZariskiChart

variable (f) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The inclusion of the Zariski version in
`𝒫_fac(X/A)`. -/
@[expose] def toEtale : ZariskiChart f N k ⥤ EtaleChart f N k :=
  Foundations.ChartSite.ZariskiChart.toEtale (levelFunctor f N k)

/-- The inclusion of the Zariski version is full. -/
instance instFullToEtale : (toEtale f N k).Full :=
  Foundations.ChartSite.ZariskiChart.instFullToEtale (levelFunctor f N k)

/-- The inclusion of the Zariski version is faithful. -/
instance instFaithfulToEtale : (toEtale f N k).Faithful :=
  Foundations.ChartSite.ZariskiChart.instFaithfulToEtale (levelFunctor f N k)

/-- The Zariski version of the site is essentially small. -/
instance instEssentiallySmallZariskiChart : EssentiallySmall.{u} (ZariskiChart f N k) :=
  Foundations.ChartSite.ZariskiChart.instEssentiallySmallZariskiChart (levelFunctor f N k)

variable {N k}

/-- The structure map of an object of the Zariski version is an open immersion. -/
theorem open_hom (Y : ZariskiChart f N k) : IsOpenImmersion Y.obj.W.hom :=
  Foundations.ChartSite.ZariskiChart.open_hom Y

/-- An inclusion of affine opens of `T_i` as a map with fixed index. -/
@[expose] def openSubchart (Y : ZariskiChart f N k) {W : (chartScheme N k Y.obj.index).AffineEtale}
    (hW : IsOpenImmersion W.hom) (v : W ⟶ Y.obj.W) :
    (⟨.mk Y.obj.index W, hW⟩ : ZariskiChart f N k) ⟶ Y :=
  Foundations.ChartSite.ZariskiChart.openSubchart Y hW v

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. A sieve on `(i, W)` is covering if its affine
opens with fixed index `i` cover `W`. -/
@[expose] def Covers (Y : ZariskiChart f N k) (S : Sieve Y) : Prop :=
  Foundations.ChartSite.ZariskiChart.Covers Y S

end ZariskiChart

namespace EtaleChart

variable {N k}

/-- Affine opens of the `T_i` are stable under base change. -/
theorem open_of_isPullback {Y' Y : EtaleChart f N k} {g : Y' ⟶ Y}
    {W : (chartScheme N k Y.index).AffineEtale} {v : W ⟶ Y.W}
    {W' : (chartScheme N k Y'.index).AffineEtale} {v' : W' ⟶ Y'.W}
    {g' : (.mk Y'.index W' : EtaleChart f N k) ⟶ .mk Y.index W}
    (h : IsPullback (points g') (Spec.map v'.left.unop) (Spec.map v.left.unop) (points g))
    (hW : IsOpenImmersion W.hom) (hY : IsOpenImmersion Y.W.hom) (hY' : IsOpenImmersion Y'.W.hom) :
    IsOpenImmersion W'.hom :=
  Foundations.ChartSite.EtaleChart.open_of_isPullback h hW hY hY'

/-- A map into an affine open of `T_i` is determined by its map of indices. -/
theorem hom_ext_of_open {Y' Y : EtaleChart f N k} (hY : IsOpenImmersion Y.W.hom) {g g' : Y' ⟶ Y}
    (h : g.indices = g'.indices) : g = g' :=
  Foundations.ChartSite.EtaleChart.hom_ext_of_open hY h

/-- The structure map `W → T_i` over `T_i`. -/
@[expose] def toWholeHom (Y : EtaleChart f N k) : Y.W ⟶ (whole N k Y.index).W :=
  Foundations.ChartSite.EtaleChart.toWholeHom Y

/-- The structure map `W → T_i` as a map of the site. -/
@[expose] def toWhole (Y : EtaleChart f N k) : Y ⟶ whole N k Y.index :=
  Foundations.ChartSite.EtaleChart.toWhole Y

variable (N k) in
/-- The map `T_{i'} → T_i` as a map of the site. -/
@[expose] def wholeMap {i j : Index f} (g : i ⟶ j) : whole N k j ⟶ whole N k i :=
  Foundations.ChartSite.EtaleChart.wholeMap (levelFunctor f N k) g

end EtaleChart

namespace ZariskiChart

variable {N k}

/-- Zariski coverings with fixed index pull back to coverings. -/
theorem Covers.pullback {Y' Y : ZariskiChart f N k} {S : Sieve Y} (hS : Covers Y S) (g : Y' ⟶ Y) :
    Covers Y' (S.pullback g) :=
  Foundations.ChartSite.ZariskiChart.Covers.pullback hS g

variable (f N k) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The Zariski topology on the
charts: coverings are the families of opens of `W` with fixed `i` which cover `W`. -/
@[expose] def topology : GrothendieckTopology (ZariskiChart f N k) :=
  Foundations.ChartSite.ZariskiChart.topology (levelFunctor f N k)

/-- Characterizing lemma for `ZariskiChart.topology`. -/
theorem mem_topology (Y : ZariskiChart f N k) (S : Sieve Y) :
    S ∈ topology f N k Y ↔ Covers Y S := Iff.rfl

variable (f N k) in
/-- Zariski coverings are étale coverings. -/
theorem toEtale_coverPreserving :
    CoverPreserving (topology f N k) (EtaleChart.topology f N k) (toEtale f N k) :=
  Foundations.ChartSite.ZariskiChart.toEtale_coverPreserving (levelFunctor f N k)

/-- Two maps from `Z` to objects of the Zariski version factor through a common one with the index
of `Z`, namely the intersection of the two inverse images in `T_i`. -/
theorem exists_factor {Y₁ Y₂ : ZariskiChart f N k} {Z : EtaleChart f N k}
    (a₁ : Z ⟶ Y₁.obj) (a₂ : Z ⟶ Y₂.obj) :
    ∃ (O : ZariskiChart f N k) (c : Z ⟶ O.obj) (b₁ : O ⟶ Y₁) (b₂ : O ⟶ Y₂),
      c ≫ b₁.hom = a₁ ∧ c ≫ b₂.hom = a₂ ∧ IsIso c.indices :=
  Foundations.ChartSite.ZariskiChart.exists_factor a₁ a₂

variable (f N k) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. An étale sheaf restricts to a Zariski sheaf on
the charts. -/
instance instIsContinuousToEtale :
    (toEtale f N k).IsContinuous (topology f N k) (EtaleChart.topology f N k) :=
  Foundations.ChartSite.ZariskiChart.instIsContinuousToEtale (levelFunctor f N k)

end ZariskiChart

end Masullo.PartII.Chapter2
