module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale

/-!
# Étale charts over a diagram of rings

Generic form of Complete, Part II, Definition II.2.1.1.1, p. 158.

The input is a diagram of `A`-algebras `D : I ⥤ CommAlgCat A` on an arbitrary index category. Arrows
of `I` point in the direction of the maps on rings. An object of the total site is a pair `(i, W)`
with `W` affine and étale over `T_i = Spec (D i)`, and a map `(i', W') → (i, W)` is an arrow
`i ⟶ i'` of `I` together with a map `W' → W` over `T_{i'} → T_i`.

Part II takes for `D` the rings `B^a_{U,V,r} = F^a_{U,V}/G_r`. Nothing in
`Masullo.Foundations.ChartSite` refers to a prism, a presentation or a filtration, and only Mathlib
is imported. The universes of `A` and of the objects of `I` are independent: `I : Type (u + 1)` for
presentations by étale schemes over a fixed `X`, and `I : Type 0` is allowed as well.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The scheme `T_i = Spec (D i)`.

Deviation (generality): the rings `B^a_{U,V,r}` are replaced by an arbitrary diagram `D` of
`A`-algebras. -/
@[expose] def chartScheme (i : I) : Scheme.{u} :=
  Spec (CommRingCat.of (D.obj i))

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The map `T_{i'} → T_i` over an arrow of indices
(generic diagram `D`). -/
@[expose] def chartSchemeMap {i j : I} (g : i ⟶ j) : chartScheme D j ⟶ chartScheme D i :=
  Spec.map (CommRingCat.ofHom (D.map g).hom.toRingHom)

/-- The maps `T_{i'} → T_i` preserve identities. -/
theorem chartSchemeMap_id (i : I) : chartSchemeMap D (𝟙 i) = 𝟙 _ := by
  exact (congrArg (fun t => Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom))
    (D.map_id i)).trans (Spec.map_id _)

/-- The maps `T_{i'} → T_i` compose. -/
theorem chartSchemeMap_comp {i j l : I} (g : i ⟶ j) (h : j ⟶ l) :
    chartSchemeMap D (g ≫ h) = chartSchemeMap D h ≫ chartSchemeMap D g := by
  exact (congrArg (fun t => Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom))
    (D.map_comp g h)).trans (Spec.map_comp
      (CommRingCat.ofHom (D.map g).hom.toRingHom)
      (CommRingCat.ofHom (D.map h).hom.toRingHom))

/-- Isomorphic indices give isomorphic schemes `T_i`. -/
instance instIsIsoChartSchemeMap {i j : I} (g : i ⟶ j) [IsIso g] :
    IsIso (chartSchemeMap D g) :=
  ⟨chartSchemeMap D (inv g), by rw [← chartSchemeMap_comp, IsIso.inv_hom_id, chartSchemeMap_id],
    by rw [← chartSchemeMap_comp, IsIso.hom_inv_id, chartSchemeMap_id]⟩

/-- An affine scheme as an object of its own small étale site. -/
@[expose] def AffineEtale.whole (R : CommRingCat.{u}) : (Spec R).AffineEtale :=
  .mk (𝟙 (Spec R))

/-- Paper: Complete Definition II.2.1.1.1, p. 158. An object of the site: an index `i` and an étale
map `W → T_i`.

Deviation: `W` is affine ("We may take `W` affine throughout", p. 158), presented as a spectrum in
Mathlib's small affine étale site. Deviation (generality): the indices `(U, V, a, r)` and the rings
`B^a_{U,V,r}` are replaced by an arbitrary diagram `D`. -/
structure EtaleChart where
  index : I
  W : (chartScheme D index).AffineEtale

namespace EtaleChart

variable {D}

/-- Paper: Complete Definition II.2.1.1.1, p. 158. A map of the site from `(i', W')` to `(i, W)`:
an arrow of indices together with a map `W' → W` over the resulting map `T_{i'} → T_i`. -/
@[ext] structure Hom (Y' Y : EtaleChart D) where
  indices : Y.index ⟶ Y'.index
  pullback : Y.W.left.unop ⟶ Y'.W.left.unop
  w : Spec.map pullback ≫ Y.W.hom = Y'.W.hom ≫ chartSchemeMap D indices

/-- The identity of `W` lies over the identity of `T_i`. -/
theorem id_w (Y : EtaleChart D) : Spec.map (𝟙 Y.W.left.unop) ≫ Y.W.hom =
    Y.W.hom ≫ chartSchemeMap D (𝟙 Y.index) := by
  have h1 : Spec.map (𝟙 Y.W.left.unop) ≫ Y.W.hom = Y.W.hom :=
    (congrArg (· ≫ Y.W.hom) (Spec.map_id _)).trans (Category.id_comp _)
  exact h1.trans ((congrArg (Y.W.hom ≫ ·) (chartSchemeMap_id D _)).trans
    (Category.comp_id _)).symm

/-- Composites of maps over the `T_i` lie over the composites. -/
theorem comp_w {Y₁ Y₂ Y₃ : EtaleChart D} (g : Hom Y₁ Y₂) (h : Hom Y₂ Y₃) :
    Spec.map (h.pullback ≫ g.pullback) ≫ Y₃.W.hom =
      Y₁.W.hom ≫ chartSchemeMap D (h.indices ≫ g.indices) := by
  have h1 : Spec.map (h.pullback ≫ g.pullback) ≫ Y₃.W.hom =
      Spec.map g.pullback ≫ Spec.map h.pullback ≫ Y₃.W.hom :=
    (congrArg (· ≫ Y₃.W.hom) (Spec.map_comp _ _)).trans (Category.assoc _ _ _)
  have h2 : Spec.map g.pullback ≫ Y₂.W.hom ≫ chartSchemeMap D h.indices =
      Y₁.W.hom ≫ chartSchemeMap D g.indices ≫ chartSchemeMap D h.indices :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartSchemeMap D h.indices) g.w).trans
      (Category.assoc _ _ _))
  exact h1.trans ((congrArg (Spec.map g.pullback ≫ ·) h.w).trans (h2.trans
    (congrArg (Y₁.W.hom ≫ ·) (chartSchemeMap_comp D _ _).symm)))

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The category of étale charts. -/
instance instCategoryEtaleChart : Category.{u} (EtaleChart D) where
  Hom := Hom
  id Y := ⟨𝟙 _, 𝟙 _, id_w Y⟩
  comp g h := ⟨h.indices ≫ g.indices, h.pullback ≫ g.pullback, comp_w g h⟩
  id_comp _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm

/-- A map over `T_i` is a map over the identity arrow of `i`. -/
theorem etale_w {i : I} {W W' : (chartScheme D i).AffineEtale} (g : W' ⟶ W) :
    Spec.map g.left.unop ≫ W.hom = W'.hom ≫ chartSchemeMap D (𝟙 i) := by
  have h : Spec.map g.left.unop ≫ W.hom = W'.hom := by simpa using g.w
  exact h.trans ((congrArg (W'.hom ≫ ·) (chartSchemeMap_id D _)).trans (Category.comp_id _)).symm

variable (D) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The inclusion of the small affine étale site of
`T_i`, with `i` fixed. -/
@[expose] def atIndex (i : I) : (chartScheme D i).AffineEtale ⥤ EtaleChart D where
  obj W := ⟨i, W⟩
  map g := ⟨𝟙 i, g.left.unop, etale_w g⟩
  map_id _ := Hom.ext rfl rfl
  map_comp _ _ := Hom.ext (Category.comp_id _).symm rfl

variable (D) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. (II.2.1.1.1) The presheaf of rings
`(i, W) ↦ Γ(W, O_W)`. -/
@[expose] def sections : (EtaleChart D)ᵒᵖ ⥤ CommRingCat.{u} where
  obj Y := Y.unop.W.left.unop
  map g := g.unop.pullback
  map_id _ := rfl
  map_comp _ _ := rfl

variable (D) in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The object `W = T_i` of the site. -/
@[expose] def whole (i : I) : EtaleChart D :=
  ⟨i, AffineEtale.whole _⟩

variable (D) in
/-- The map `T_{i'} → T_i` as a map of the site. -/
@[expose] def wholeMap {i j : I} (g : i ⟶ j) : whole D j ⟶ whole D i :=
  ⟨g, CommRingCat.ofHom (D.map g).hom.toRingHom,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

end EtaleChart

end Masullo.Foundations.ChartSite
