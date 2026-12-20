module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Transport
public import Masullo.PartIII.Chapter4.LubinTateCrystals_Divided

/-! Complete III.4.3.5.1, p. 334. Contract the diagram of lifts on an affine
thickening with a uniform order bound. Raise orders, prepend one fixed list of
lifts, and take the union of generators on the affine closed subscheme. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite AlgebraicGeometry NumberField IsDedekindDomain
open scoped Simplicial
open Lifts.Point

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}
    {T : RamifiedCrisObj M X.obj} {D : Lifts M X.obj (chartRings M X)}

local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "Poly[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- The generator at one vertex on the quotient of a presentation envelope. -/
@[expose] def variableAt (M : IntegralModel c) (i : Ch) (k : Fin (i.unop.a.len + 1))
    (b : i.unop.U) : (chartRings M X).obj i :=
  (pres i).toRing M i.unop.a.len i.unop.r (algebraMap Poly[Fin (i.unop.a.len + 1) × (pres i).U]
    (adamsEnvelope M (vertexIdeal (H := H) (pres i).coord i.unop.a.len)) (MvPolynomial.X (k, b)))

theorem variableAt_map {i j : Ch} (a : i ⟶ j) (k : Fin (i.unop.a.len + 1)) (b : i.unop.U) :
    ((chartRings M X).map a).hom (variableAt M i k b) =
      variableAt M j (a.unop.θ.toOrderHom k) ((subst a).onVariables b) := by
  unfold variableAt
  refine (Presentation.ringMap_toRing M (subst a) a.unop.levelLE a.unop.θ _).trans ?_
  rw [envelopeMap_algebraMap, MvPolynomial.rename_X]

@[expose] def atOrder (i : Ch) (r : ℕ+) : Ch :=
  op (((pres i).index r).chart i.unop.a)

@[expose] def orderArrow (i : Ch) {r : ℕ+} (h : i.unop.r ≤ r) : atOrder i r ⟶ i :=
  (ConnIndex.chartHom ((pres i).idHom.atLevel h) (𝟙 i.unop.a)).op

/-- The lifted coordinates of a point on a chart. -/
@[expose] def coords (x : D.Point T) (k : Fin (x.i.unop.a.len + 1)) (b : x.i.unop.U) :=
  x.p (variableAt M x.i k b)

theorem coords_natural {x y : D.Point T} (a : Lifts.Point.Arrow x y)
    (k : Fin (x.i.unop.a.len + 1)) (b : x.i.unop.U) :
    coords x k b = coords y (a.a.unop.θ.toOrderHom k) ((subst a.a).onVariables b) :=
  (a.comm _).trans (congrArg y.p (variableAt_map a.a k b))

/-- A fixed affine model Q for the closed subscheme of T. Above the bound r,
points are specified by arbitrary lists of lifted coordinates and chart changes
are detected on these coordinates. -/
structure Lists (D : Lifts M X.obj (chartRings M X)) (T : RamifiedCrisObj M X.obj) where
  Q : Presentation X
  r : ℕ+
  rho : Q.Y.left.unop → Γ(T.U.left, ⊤)
  sectionOf : Q.Y.left.unop → Γ(T.T.left, ⊤)
  section_eq (b) : T.i.appTop.hom (sectionOf b) = rho b
  base (x : D.Point T) : Q.Y ⟶ x.i.unop.Y
  base_comm {x y : D.Point T} (a : Lifts.Point.Arrow x y) : base y ≫ a.a.unop.y = base x
  reduces (x : D.Point T) (k b) :
    T.i.appTop.hom (coords x k b) = rho ((base x).left.unop.hom b.val)
  promote (x : D.Point T) (s : ℕ+) (h : x.i.unop.r ≤ s) :
    D.ok T (atOrder x.i s) (x.p.comp ((chartRings M X).map (orderArrow x.i h)).hom)
  exists_point (i : Ch) (_ : r ≤ i.unop.r) (f : Q.Y ⟶ i.unop.Y)
      (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤))
      (_ : ∀ k b, T.i.appTop.hom (v k b) = rho (f.left.unop.hom b.val)) :
    ∃ p, D.ok T i p ∧ ∀ k b, p (variableAt M i k b) = v k b
  detects (x y : D.Point T) (a : x.i ⟶ y.i) (_ : r ≤ y.i.unop.r)
      (_ : ∀ k b, coords x k b = coords y (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) :
    ∀ z, x.p z = y.p (((chartRings M X).map a).hom z)

namespace Lists

variable (L : Lists D T)

private def raise (x : D.Point T) : D.Point T :=
  ⟨_, _, L.promote x (max L.r x.i.unop.r) (le_max_right _ _)⟩

private def original (x : D.Point T) : Lifts.Point.Arrow (L.raise x) x :=
  ⟨orderArrow x.i (le_max_right _ _), fun _ ↦ rfl⟩

private theorem raise_eq (x : D.Point T) (k : Fin (x.i.unop.a.len + 1)) (b : x.i.unop.U) :
    coords (L.raise x) k b = coords x k b := coords_natural (L.original x) k b

private def raiseMap {x y : D.Point T} (a : Lifts.Point.Arrow x y) :
    Lifts.Point.Arrow (L.raise x) (L.raise y) := by
  let v := (ConnIndex.chartHom ((subst a.a).atLevel (max_le_max (le_refl L.r) a.a.unop.levelLE))
    a.a.unop.θ).op
  refine ⟨v, L.detects (L.raise x) (L.raise y) v (le_max_left _ _) ?_⟩
  intro k b
  exact (L.raise_eq x k b).trans ((coords_natural a _ _).trans (L.raise_eq y _ _).symm)

private def high : Diagram D T :=
  ⟨L.raise, fun a ↦ L.raiseMap a, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private def toOriginal : Transformation L.high (identity D T) where
  app := L.original
  square a := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

private def tailMap (a : SimplexCategory) : a ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h ↦ Nat.succ_le_succ h⟩

private def addFirst {a b : SimplexCategory} (θ : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (fun k ↦ (θ.toOrderHom k).succ), by
      intro i j h
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (Nat.not_succ_le_zero _ h)
        | succ j =>
          simp only [Fin.cases_succ]
          exact Nat.succ_le_succ (θ.toOrderHom.monotone (Nat.le_of_succ_le_succ h))⟩

private def choose (i : Ch) (h : L.r ≤ i.unop.r) (f : L.Q.Y ⟶ i.unop.Y)
    (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤))
    (hv : ∀ k b, T.i.appTop.hom (v k b) = L.rho (f.left.unop.hom b.val)) : D.Point T :=
  ⟨i, _, (L.exists_point i h f v hv).choose_spec.1⟩

private theorem choose_eq (i : Ch) (h : L.r ≤ i.unop.r) (f : L.Q.Y ⟶ i.unop.Y)
    (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤))
    (hv : ∀ k b, T.i.appTop.hom (v k b) = L.rho (f.left.unop.hom b.val)) (k b) :
    coords (L.choose i h f v hv) k b = v k b :=
  (L.exists_point i h f v hv).choose_spec.2 k b

private def enlarged (x : D.Point T) : D.Point T :=
  L.choose (op ((idx (L.raise x).i).chart ⦋x.i.unop.a.len + 1⦌))
    (le_max_left _ _) (L.base x)
    (Fin.cases (fun b ↦ L.sectionOf ((L.base x).left.unop.hom b.val)) (coords x))
    (fun k b ↦ by
      cases k using Fin.cases with
      | zero => exact L.section_eq _
      | succ k => exact L.reduces x k b)

private theorem first_eq (x : D.Point T) (b : x.i.unop.U) :
    coords (L.enlarged x) 0 b = L.sectionOf ((L.base x).left.unop.hom b.val) :=
  by unfold enlarged; erw [choose_eq]; rfl

private theorem rest_eq (x : D.Point T) (k : Fin (x.i.unop.a.len + 1)) (b : x.i.unop.U) :
    coords (L.enlarged x) k.succ b = coords x k b :=
  by unfold enlarged; erw [choose_eq]; rfl

private theorem base_natural {x y : D.Point T} (a : Lifts.Point.Arrow x y)
    (b : x.i.unop.U) :
    (L.base x).left.unop.hom b.val =
      (L.base y).left.unop.hom ((subst a.a).onVariables b).val :=
  congrArg (fun f : L.Q.Y ⟶ x.i.unop.Y ↦ f.left.unop.hom b.val) (L.base_comm a).symm

private def enlargedMap {x y : D.Point T} (a : Lifts.Point.Arrow x y) :
    Lifts.Point.Arrow (L.enlarged x) (L.enlarged y) := by
  let v := (ConnIndex.chartHom ((subst a.a).atLevel
    (max_le_max (le_refl L.r) a.a.unop.levelLE)) (addFirst a.a.unop.θ)).op
  refine ⟨v, L.detects (L.enlarged x) (L.enlarged y) v (le_max_left _ _) ?_⟩
  intro k b
  change Fin (x.i.unop.a.len + 1 + 1) at k
  cases k using Fin.cases with
  | zero =>
    exact (L.first_eq x b).trans ((congrArg L.sectionOf (L.base_natural a b)).trans
      (L.first_eq y _).symm)
  | succ k =>
    exact (L.rest_eq x k b).trans ((coords_natural a k b).trans (L.rest_eq y _ _).symm)

private def cylinder : Diagram D T := by
  refine ⟨L.enlarged, fun a ↦ L.enlargedMap a, ?_, ?_⟩
  · intro x
    apply Quiver.Hom.unop_inj
    refine DeformationChartHom.ext rfl (SimplexCategory.Hom.ext _ _ ?_)
    ext k
    cases k using Fin.cases <;> rfl
  · intro x y z a b
    apply Quiver.Hom.unop_inj
    refine DeformationChartHom.ext rfl (SimplexCategory.Hom.ext _ _ ?_)
    ext k
    cases k using Fin.cases <;> rfl

private def tail (x : D.Point T) : Lifts.Point.Arrow (L.raise x) (L.enlarged x) := by
  let v := (ConnIndex.chartHom (𝟙 (idx (L.raise x).i)) (tailMap x.i.unop.a)).op
  refine ⟨v, L.detects (L.raise x) (L.enlarged x) v (le_max_left _ _) ?_⟩
  exact fun k b ↦ (L.raise_eq x k b).trans (L.rest_eq x k b).symm

private def toCylinder : Transformation L.high L.cylinder where
  app := L.tail
  square a := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      (SimplexCategory.Hom.ext _ _ (by ext; rfl))

private def single (x : D.Point T) : D.Point T :=
  L.choose (op ((idx (L.raise x).i).chart ⦋0⦌)) (le_max_left _ _) (L.base x)
    (fun _ b ↦ L.sectionOf ((L.base x).left.unop.hom b.val)) (fun _ _ ↦ L.section_eq _)

private theorem single_eq (x : D.Point T) (k : Fin 1) (b : x.i.unop.U) :
    coords (L.single x) k b = L.sectionOf ((L.base x).left.unop.hom b.val) := by
  unfold single
  erw [choose_eq]

private def singleMap {x y : D.Point T} (a : Lifts.Point.Arrow x y) :
    Lifts.Point.Arrow (L.single x) (L.single y) := by
  let v := (ConnIndex.chartHom ((subst a.a).atLevel
    (max_le_max (le_refl L.r) a.a.unop.levelLE)) (𝟙 ⦋0⦌)).op
  refine ⟨v, L.detects (L.single x) (L.single y) v (le_max_left _ _) ?_⟩
  exact fun k b ↦ (L.single_eq x k b).trans ((congrArg L.sectionOf (L.base_natural a b)).trans
    (L.single_eq y k _).symm)

private def vertices : Diagram D T :=
  ⟨L.single, fun a ↦ L.singleMap a, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private def first (x : D.Point T) : Lifts.Point.Arrow (L.single x) (L.enlarged x) := by
  let v := vertex (L.enlarged x).i 0
  refine ⟨v, L.detects (L.single x) (L.enlarged x) v (le_max_left _ _) ?_⟩
  exact fun k b ↦ (L.single_eq x k b).trans (L.first_eq x b).symm

private def firstVertex : Transformation L.vertices L.cylinder where
  app := L.first
  square a := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      (SimplexCategory.Hom.ext _ _ (by ext; rfl))

open scoped Classical

private def union (w : Finset L.Q.Y.left.unop) : Presentation X where
  Y := L.Q.Y
  U := L.Q.U ∪ w
  gen := by
    let : Algebra (𝓞 H) L.Q.Y.left.unop :=
      (Scheme.Spec.preimage (L.Q.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    exact top_unique (L.Q.gen.ge.trans (Algebra.adjoin_mono fun _ h ↦
      Finset.mem_union_left _ h))

private def anchor (w : Finset L.Q.Y.left.unop) : D.Point T :=
  L.choose (op (((L.union w).index L.r).chart ⦋0⦌)) le_rfl (𝟙 L.Q.Y)
    (fun _ b ↦ L.sectionOf b.val) (fun _ b ↦ L.section_eq b.val)

private theorem anchor_eq (w : Finset L.Q.Y.left.unop) (k : Fin 1)
    (b : (L.union w).U) : coords (L.anchor w) k b = L.sectionOf b.val := by
  unfold anchor
  erw [choose_eq]

private def enlarge {w v : Finset L.Q.Y.left.unop} (h : w ⊆ v) :
    Lifts.Point.Arrow (L.anchor w) (L.anchor v) := by
  let b : Presentation.Hom (L.union v) (L.union w) :=
    ⟨𝟙 L.Q.Y, fun _ hu ↦ Finset.union_subset_union (Finset.Subset.refl L.Q.U) h hu⟩
  let a := (ConnIndex.chartHom (b.atLevel (le_refl L.r)) (𝟙 ⦋0⦌)).op
  refine ⟨a, L.detects (L.anchor w) (L.anchor v) a le_rfl ?_⟩
  exact fun k u ↦ (L.anchor_eq w k u).trans (L.anchor_eq v k (b.onVariables u)).symm

private def image (x : D.Point T) : Finset L.Q.Y.left.unop :=
  x.i.unop.U.image (L.base x).left.unop.hom

private theorem image_mono {x y : D.Point T} (a : Lifts.Point.Arrow x y) :
    L.image x ⊆ L.image y := by
  intro b hb
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨_, a.a.unop.genMap t ht, (L.base_natural a ⟨t, ht⟩).symm⟩

private def common : Diagram D T :=
  ⟨fun x ↦ L.anchor (L.image x), fun a ↦ L.enlarge (L.image_mono a),
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private def toCommon (x : D.Point T) :
    Lifts.Point.Arrow (L.single x) (L.anchor (L.image x)) := by
  let b : Presentation.Hom (L.union (L.image x)) (pres x.i) :=
    ⟨L.base x, fun t ht ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
  let a := (ConnIndex.chartHom (b.atLevel (le_max_left L.r x.i.unop.r)) (𝟙 ⦋0⦌)).op
  refine ⟨a, L.detects (L.single x) (L.anchor (L.image x)) a le_rfl ?_⟩
  exact fun k u ↦ (L.single_eq x k u).trans (L.anchor_eq _ k (b.onVariables u)).symm

private def changeBase : Transformation L.vertices L.common where
  app := L.toCommon
  square {x y} a := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext ((L.base_comm a).trans (Category.id_comp _).symm) rfl

private def compareAnchor : Transformation (constant (L.anchor ∅)) L.common where
  app x := L.enlarge (Finset.empty_subset (L.image x))
  square _ := rfl

/-- Paper: Complete III.4.3.5.1, p. 334. Compare every choice with the fixed
coordinates of the affine closed subscheme. The intermediate simplex with one
extra vertex implements the double and triple comparisons at once. -/
theorem contractible (L : Lists D T) : Contractible D T :=
  ⟨L.anchor ∅, .trans _ _ _ (.symm _ _ (.rel _ _ ⟨L.toOriginal⟩))
    (.trans _ _ _ (.rel _ _ ⟨L.toCylinder⟩)
      (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨L.firstVertex⟩))
        (.trans _ _ _ (.rel _ _ ⟨L.changeBase⟩) (.symm _ _ (.rel _ _ ⟨L.compareAnchor⟩)))))⟩

end Lists
end Masullo.ADIII.LTCrystals.Points
