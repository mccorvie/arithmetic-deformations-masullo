module

public import Masullo.PartII.Chapter2.UncompletedSite.RingSheaf
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Fibre charts over a current étale base chart

Complete, Part II, Definition II.3.5.2.1, p. 187 (TeX 15536–15573).

Let `g : Y ⟶ Spec A₀` and `f : X ⟶ Y`. A base chart is an object `C = (U, V)` of the category
`Chart g` of Definition II.2.1.1.1, with `U` affine étale over `Y`. The fibre charts over it are the
objects `(W, Q)` of the same category for the scheme `X_U = X ×_Y U` over `Spec A₀`. So étale charts
are used on both levels.

* `fibreStructure f C`, `fibreSourceMap f t`: the structure map of `X_U` and the map
  `X_{U'} ⟶ X_U` given by an arrow `t : (U, V) ⟶ (U', V')` of base charts;
* `transport f t`: the functor which regards an étale chart of `X_{U'}` as an étale chart of `X_U`
  by composition, with the same generators;
* `MixedChart g f`: the category of pairs of a base chart and a fibre chart over it. An arrow
  changes both, and composition is strict;
* `fibreInclusion`, `transportLift`: the fibre charts over a fixed base, and the comparison of a
  fibre chart over `U'` with the same chart regarded over `U`. The arrow is cartesian
  (`transportLift_existsUnique`).

No smoothness or properness is used in this file.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The structure map of `X_U = X ×_Y U` over `A₀`,
for a base chart `(U, V)`. -/
@[expose] def fibreStructure (C : Chart g) :
    pullback f C.U.hom ⟶ Spec (CommRingCat.of (A ⧸ G.I)) :=
  pullback.fst f C.U.hom ≫ f ≫ g

/-- The structure map of `X_U` through the base chart `U`. -/
theorem fibreStructure_eq_snd (C : Chart g) :
    fibreStructure f C = pullback.snd f C.U.hom ≫ C.U.hom ≫ g := by
  rw [fibreStructure, pullback.condition_assoc]

/-- The projection `X_U ⟶ X` is étale. -/
theorem fst_etale (C : Chart g) : Etale (pullback.fst f C.U.hom) := by
  have : Etale C.U.hom := C.U.prop
  infer_instance

/-- For smooth `X ⟶ Y ⟶ Spec A₀` the scheme `X_U` is smooth over `A₀`. -/
theorem fibreStructure_smooth [Smooth g] [Smooth f] (C : Chart g) : Smooth (fibreStructure f C) := by
  have := fst_etale f C
  unfold fibreStructure
  infer_instance

variable {C D E : Chart g}

/-- The map of affine schemes `U' ⟶ U` of an arrow of base charts lies over `Y`. -/
theorem base_w (t : C ⟶ D) : Spec.map t.base.left.unop ≫ C.U.hom = D.U.hom :=
  Foundations.ChartSite.EtaleChart.affineEtale_w t.base

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map `X_{U'} ⟶ X_U` over `X` given by an
arrow `(U, V) ⟶ (U', V')` of base charts. -/
@[expose] def fibreSourceMap (t : C ⟶ D) : pullback f D.U.hom ⟶ pullback f C.U.hom :=
  pullback.lift (pullback.fst f D.U.hom) (pullback.snd f D.U.hom ≫ Spec.map t.base.left.unop)
    (by rw [Category.assoc, base_w, pullback.condition])

/-- The map `X_{U'} ⟶ X_U` is a map over `X`. -/
@[reassoc] theorem fibreSourceMap_fst (t : C ⟶ D) :
    fibreSourceMap f t ≫ pullback.fst f C.U.hom = pullback.fst f D.U.hom :=
  pullback.lift_fst _ _ _

/-- The map `X_{U'} ⟶ X_U` lies over `U' ⟶ U`. -/
@[reassoc] theorem fibreSourceMap_snd (t : C ⟶ D) :
    fibreSourceMap f t ≫ pullback.snd f C.U.hom =
      pullback.snd f D.U.hom ≫ Spec.map t.base.left.unop :=
  pullback.lift_snd _ _ _

/-- The map `X_{U'} ⟶ X_U` is a map over `A₀`. -/
theorem fibreSourceMap_structure (t : C ⟶ D) :
    fibreSourceMap f t ≫ fibreStructure f C = fibreStructure f D := by
  rw [fibreStructure, fibreSourceMap_fst_assoc, fibreStructure]

/-- The identity of a base chart gives the identity of `X_U`. -/
theorem fibreSourceMap_id (C : Chart g) : fibreSourceMap f (𝟙 C) = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [fibreSourceMap_fst, Category.id_comp]
  · rw [fibreSourceMap_snd, Category.id_comp]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)

/-- The maps `X_{U'} ⟶ X_U` compose strictly. -/
theorem fibreSourceMap_comp (s : C ⟶ D) (t : D ⟶ E) :
    fibreSourceMap f (s ≫ t) = fibreSourceMap f t ≫ fibreSourceMap f s := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, fibreSourceMap_fst, fibreSourceMap_fst, fibreSourceMap_fst]
  · rw [Category.assoc, fibreSourceMap_snd, fibreSourceMap_snd, fibreSourceMap_snd_assoc]
    exact congrArg (_ ≫ ·) (Spec.map_comp _ _)

/-- A scheme étale over `X_{U'}` is étale over `X_U`. -/
theorem comp_fibreSourceMap_etale (t : C ⟶ D) {Z : Scheme.{u}} (w : Z ⟶ pullback f D.U.hom)
    [Etale w] : Etale (w ≫ fibreSourceMap f t) := by
  have := fst_etale f C
  have := fst_etale f D
  have h : Etale ((w ≫ fibreSourceMap f t) ≫ pullback.fst f C.U.hom) := by
    rw [Category.assoc, fibreSourceMap_fst]
    infer_instance
  exact Etale.of_comp _ (pullback.fst f C.U.hom)

/-! ### Composition with a change of base chart -/

/-- Paper: Complete Definition II.3.5.2.1, p. 187. An affine étale `W' ⟶ X_{U'}` regarded as an
affine étale scheme over `X_U` by composition. -/
@[expose] def transportOpen (t : C ⟶ D) (W : (pullback f D.U.hom).AffineEtale) :
    (pullback f C.U.hom).AffineEtale :=
  haveI : Etale W.hom := W.prop
  haveI := comp_fibreSourceMap_etale f t W.hom
  Scheme.AffineEtale.mk (R := W.left.unop) (W.hom ≫ fibreSourceMap f t)

/-- The structure map of the composed chart. -/
theorem transportOpen_hom (t : C ⟶ D) (W : (pullback f D.U.hom).AffineEtale) :
    (transportOpen f t W).hom = W.hom ≫ fibreSourceMap f t := by rfl

/-- The scalars `A₀ → Γ(W)` do not change under composition. -/
theorem chartScalars_transportOpen (t : C ⟶ D) (W : (pullback f D.U.hom).AffineEtale) :
    chartScalars (fibreStructure f C) (transportOpen f t W) =
      chartScalars (fibreStructure f D) W := by
  have h : (W.hom ≫ fibreSourceMap f t) ≫ fibreStructure f C = W.hom ≫ fibreStructure f D :=
    (Category.assoc _ _ _).trans (congrArg (W.hom ≫ ·) (fibreSourceMap_structure f t))
  exact congrArg (fun w : Spec W.left.unop ⟶ _ => (Spec.preimage w).hom) h

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The fibre chart `(W', Q')` over `U'` regarded as a
fibre chart over `U`, "keeping the same list `Q'`". -/
@[expose] def transportChart (t : C ⟶ D) (W : Chart (fibreStructure f D)) :
    Chart (fibreStructure f C) where
  U := transportOpen f t W.U
  V := W.V
  generates := by
    rw [chartScalars_transportOpen]
    exact W.generates

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Composition with `X_{U'} ⟶ X_U` as a functor on
the étale charts with their lists of generators. -/
@[expose] def transport (t : C ⟶ D) :
    Chart (fibreStructure f D) ⥤ Chart (fibreStructure f C) where
  obj W := transportChart f t W
  map h :=
    { base := MorphismProperty.CostructuredArrow.homMk h.base.left trivial
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fibreSourceMap f t)
          (Foundations.ChartSite.EtaleChart.affineEtale_w h.base)))
      labels := h.labels }
  map_id _ := Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext rfl)
  map_comp _ _ := Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext rfl)

/-! ### Pairs of a base chart and a fibre chart -/

variable (g) in
/-- Paper: Complete Definition II.3.5.2.1, p. 187. The data `(U, V; W, Q)`: a base chart `(U, V)` and
an affine étale chart `W ⟶ X_U` with a finite set `Q` of generators of `Γ(W)` over `A₀`. -/
structure MixedChart where
  base : Chart g
  fibre : Chart (fibreStructure f base)

namespace MixedChart

variable {f}

/-- Paper: Complete Definition II.3.5.2.1, p. 187. An arrow `(U, V; W, Q) ⟶ (U', V'; W', Q')`, in the
direction of ring maps: an arrow of base charts and a map `W' ⟶ W` over `X_{U'} ⟶ X_U` whose
pullback carries `Q` into `Q'`. -/
@[ext] structure Hom (M M' : MixedChart g f) where
  base : M.base ⟶ M'.base
  pull : M.fibre.U.left.unop ⟶ M'.fibre.U.left.unop
  w : Spec.map pull ≫ M.fibre.U.hom = M'.fibre.U.hom ≫ fibreSourceMap f base
  labels : ∀ q ∈ M.fibre.V, pull q ∈ M'.fibre.V

/-- Pairs of charts form a category, and composition is strict. -/
instance instCategoryMixedChart : Category (MixedChart g f) where
  Hom := Hom
  id M :=
    { base := 𝟙 _
      pull := 𝟙 _
      w := by
        rw [fibreSourceMap_id]
        exact (congrArg (· ≫ _) (Spec.map_id _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      labels := fun _ h => h }
  comp s t :=
    { base := s.base ≫ t.base
      pull := s.pull ≫ t.pull
      w := by
        rw [Spec.map_comp, Category.assoc, s.w, ← Category.assoc, t.w, Category.assoc,
          fibreSourceMap_comp]
      labels := fun q hq => t.labels _ (s.labels q hq) }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable {M M' : MixedChart g f}

/-- Arrows of pairs agree if their base arrows and their maps of rings agree. -/
theorem hom_ext {s t : M ⟶ M'} (h₁ : s.base = t.base) (h₂ : s.pull = t.pull) : s = t :=
  Hom.ext h₁ h₂

/-- The base arrow of a composite. -/
theorem comp_base {M'' : MixedChart g f} (s : M ⟶ M') (t : M' ⟶ M'') :
    (s ≫ t).base = s.base ≫ t.base := by rfl

/-- The map of rings of a composite. -/
theorem comp_pull {M'' : MixedChart g f} (s : M ⟶ M') (t : M' ⟶ M'') :
    (s ≫ t).pull = s.pull ≫ t.pull := by rfl

variable (g f) in
/-- The base chart of a pair. -/
@[expose] def baseProjection : MixedChart g f ⥤ Chart g where
  obj M := M.base
  map s := s.base

end MixedChart

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The fibre charts over a fixed base chart, as pairs
with that base chart. -/
@[expose] def fibreInclusion (C : Chart g) : Chart (fibreStructure f C) ⥤ MixedChart g f where
  obj W := ⟨C, W⟩
  map h :=
    { base := 𝟙 C
      pull := h.base.left.unop
      w := by
        rw [fibreSourceMap_id]
        exact (Foundations.ChartSite.EtaleChart.affineEtale_w h.base).trans (Category.comp_id _).symm
      labels := h.labels }
  map_id _ := MixedChart.hom_ext rfl rfl
  map_comp _ _ := MixedChart.hom_ext (Category.comp_id _).symm rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187. For an arrow `t : (U, V) ⟶ (U', V')` the chart
`(W', Q')` regarded over `U` maps to the same chart over `U'`. On the rings of the fibre chart the
map is the identity; only the base variables change. The arrow is natural in `(W', Q')`. -/
@[expose] def transportLift (t : C ⟶ D) :
    transport f t ⋙ fibreInclusion f C ⟶ fibreInclusion f D where
  app W :=
    { base := t
      pull := 𝟙 W.U.left.unop
      w := (congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)
      labels := fun _ h => h }
  naturality _ _ h := MixedChart.hom_ext ((Category.id_comp t).trans (Category.comp_id t).symm)
    ((Category.comp_id h.base.left.unop).trans (Category.id_comp h.base.left.unop).symm)

/-- The arrow `transportLift t` lies over `t`. -/
theorem transportLift_base (t : C ⟶ D) (W : Chart (fibreStructure f D)) :
    ((transportLift f t).app W).base = t := by rfl

/-- The arrow `transportLift t` is the identity on `Γ(W')`. -/
theorem transportLift_pull (t : C ⟶ D) (W : Chart (fibreStructure f D)) :
    ((transportLift f t).app W).pull = 𝟙 W.U.left.unop := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Every arrow of pairs over `t` factors uniquely as a
restriction of fibre charts over `U` followed by the change of base variables `transportLift t`. So
an arrow is a fibre restriction together with a change of base chart. -/
theorem transportLift_existsUnique {M M' : MixedChart g f} (s : M ⟶ M') :
    ∃! h : M.fibre ⟶ (transport f s.base).obj M'.fibre,
      (fibreInclusion f M.base).map h ≫ (transportLift f s.base).app M'.fibre = s := by
  refine ⟨⟨MorphismProperty.CostructuredArrow.homMk s.pull.op trivial s.w, s.labels⟩,
    MixedChart.hom_ext (Category.id_comp _) (Category.comp_id _), fun h hh => ?_⟩
  have h₁ : h.base.left.unop ≫ 𝟙 _ = s.pull := congrArg MixedChart.Hom.pull hh
  rw [Category.comp_id] at h₁
  exact Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext (congrArg Quiver.Hom.op h₁))

end Masullo.PartII.Chapter3.EtaleMixed
