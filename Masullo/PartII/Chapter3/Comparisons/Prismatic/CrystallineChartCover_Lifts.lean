module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCover_Maps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCover_Rings
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings

/-!
# Maps to the thickenings of a chart and lifts of the generators

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `V` be an object of the small crystalline site of the special fibre at precision `n+1`, and let
`C` be a diagonal chart. Maps from `V` to the `a`-simplex of `finiteThickenings` on `C` exist only
when the closed fibre of `V` lies over the open of `C`. In this case they correspond to the
families of functions `t (i, v)` on `V`, for `i ≤ a` and `v` in the generating set of `C`, which
restrict to the generators on the closed fibre of `V`.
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
local notation:max "Rk" C:arg => Finite.sections C ⧸ pI (Finite.sections C)
local notation:max "Cr" n:arg => CrystallineThickening
  (@finiteSite S _ p (crystallineBaseAlgebra p N) γ _ special n)

section Open

/-- The open of the special fibre over the open of a chart. -/
@[expose] def chartOpen (C : DiagonalChart f) :
    (pullback f (Spec.map (CommRingCat.ofHom κ))).Opens :=
  pullback.fst f (Spec.map (CommRingCat.ofHom κ)) ⁻¹ᵁ C.U

/-- A refinement of charts shrinks the open. -/
theorem chartOpen_mono {C C' : DiagonalChart f} (t : C ⟶ C') : chartOpen p C' ≤ chartOpen p C :=
  fun _ hx => DiagonalChart.Refines.subset (leOfHom t) hx

variable {p N} {n : ℕ}

/-- The closed fibre of the thickening `V` lies over the open of the chart `C`. -/
@[expose] def LiesOver (V : Cr n) (C : DiagonalChart f) : Prop :=
  Set.range V.obj.toX ⊆
    pullback.fst f (Spec.map (CommRingCat.ofHom κ)) ⁻¹' (C.U : Set X)

theorem LiesOver.comp {V W : Cr n} {C : DiagonalChart f} (h : LiesOver W C) (t : V ⟶ W) :
    LiesOver V C := by
  refine fun _ hx => h ?_
  obtain ⟨x, rfl⟩ := hx
  exact ⟨t.hom.sourceHom x, (Scheme.Hom.comp_apply _ _ x).symm.trans
    (congrArg (fun a : V.obj.thickening.source ⟶ _ => a x) t.hom.toX_naturality)⟩

theorem LiesOver.mono {V : Cr n} {C C' : DiagonalChart f} (h : LiesOver V C') (t : C ⟶ C') :
    LiesOver V C := fun _ hx => chartOpen_mono p t (h hx)

end Open

section Restrict

variable {p N} {n : ℕ} {C : DiagonalChart f}

/-- The map from the closed fibre of `V` to the spectrum of the functions on the chart modulo
`p`. -/
@[expose] def toChart {V : Cr n} (h : LiesOver V C) :
    V.obj.thickening.source ⟶ Spec (CommRingCat.of (Rk C)) :=
  haveI := chartPoint_isOpenImmersion p N C
  IsOpenImmersion.lift (chartPoint p N C) V.obj.toX (h.trans (chartPoint_range p N C).ge)

theorem toChart_point {V : Cr n} (h : LiesOver V C) : toChart h ≫ chartPoint p N C = V.obj.toX :=
  haveI := chartPoint_isOpenImmersion p N C
  IsOpenImmersion.lift_fac (chartPoint p N C) V.obj.toX (h.trans (chartPoint_range p N C).ge)

/-- It is the only map over the special fibre. -/
theorem toChart_unique {V : Cr n} (h : LiesOver V C) (s : V.obj.thickening.source ⟶ Spec (CommRingCat.of (Rk C)))
    (hs : s ≫ chartPoint p N C = V.obj.toX) : s = toChart h := by
  have := chartPoint_isOpenImmersion p N C
  exact (cancel_mono (chartPoint p N C)).mp (hs.trans (toChart_point h).symm)

/-- Restriction of functions from the chart modulo `p` to the closed fibre of `V`. -/
@[expose] def restrictChart {V : Cr n} (h : LiesOver V C) : Rk C →+* Γ(V.obj.thickening.source, ⊤) :=
  (toChart h).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (Rk C))).inv.hom

/-- Restriction is compatible with maps of thickenings. -/
theorem restrictChart_comp {V W : Cr n} (h : LiesOver W C) (t : V ⟶ W) (z : Rk C) :
    restrictChart (h.comp t) z = t.hom.sourceHom.appTop.hom (restrictChart h z) := by
  have e : t.hom.sourceHom ≫ toChart h = toChart (h.comp t) :=
    toChart_unique (h.comp t) _ ((Category.assoc _ _ _).trans
      ((congrArg (t.hom.sourceHom ≫ ·) (toChart_point h)).trans t.hom.toX_naturality))
  exact (ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop e) _).symm

/-- Restriction is compatible with the refinement of charts. -/
theorem restrictChart_refine {V : Cr n} {C' : DiagonalChart f} (h : LiesOver V C') (t : C ⟶ C') (z : Rk C) :
    restrictChart (h.mono t) z = restrictChart h (fibreRestriction p t z) := by
  have e : toChart h ≫ Spec.map (CommRingCat.ofHom (fibreRestriction p t)) = toChart (h.mono t) :=
    toChart_unique (h.mono t) _ ((Category.assoc _ _ _).trans
      ((congrArg (toChart h ≫ ·) (chartPoint_natural p N t)).trans (toChart_point h)))
  refine (ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop e) _).symm.trans ?_
  exact congrArg (toChart h).appTop.hom (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (fibreRestriction p t))) z).symm

/-- On the base it is the structure of the functions on `V`. -/
theorem restrictChart_base {V : Cr n} (h : LiesOver V C) (s : S) : letI := crystallineBaseAlgebra p N
    toFibreFunctions V ((functionStructure V).toRingHom s) =
      restrictChart h (fibreScalars p N C (Ideal.Quotient.mk (pI S) s)) := by
  let := crystallineBaseAlgebra p N
  have e : V.obj.toX ≫ special = toChart h ≫ Spec.map (CommRingCat.ofHom (fibreScalars p N C)) :=
    ((congrArg (· ≫ special) (toChart_point h).symm).trans (Category.assoc _ _ _)).trans
      (congrArg (toChart h ≫ ·) (chartPoint_snd p N C))
  refine (functionStructure_fibre V s).trans ?_
  refine (ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop e) _).trans ?_
  exact congrArg (toChart h).appTop.hom (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (fibreScalars p N C))) _).symm

end Restrict

section Simplex

variable (f) in
/-- The thickening `Spec (Dᵃ/pⁿ⁺¹)` of a chart and a simplex at precision `n+1`: the value of
`finiteThickenings`. -/
@[expose] def simplex (n : ℕ) (x : DiagonalChart f × SimplexCategory) : Cr n :=
  ((finiteThickenings p N f n).obj x).unop

/-- The map of thickenings defined by an arrow of charts and simplices. -/
@[expose] def simplexMap (n : ℕ) {x y : DiagonalChart f × SimplexCategory} (t : x ⟶ y) :
    simplex p N f n y ⟶ simplex p N f n x :=
  ((finiteThickenings p N f n).map t).unop

theorem simplexMap_id (n : ℕ) (x : DiagonalChart f × SimplexCategory) :
    simplexMap p N n (𝟙 x) = 𝟙 (simplex p N f n x) :=
  congrArg Quiver.Hom.unop ((finiteThickenings p N f n).map_id x)

theorem simplexMap_comp (n : ℕ) {x y z : DiagonalChart f × SimplexCategory} (t : x ⟶ y)
    (t' : y ⟶ z) : simplexMap p N n (t ≫ t') = simplexMap p N n t' ≫ simplexMap p N n t :=
  congrArg Quiver.Hom.unop ((finiteThickenings p N f n).map_comp t t')

variable {p N} {n : ℕ} {x y : DiagonalChart f × SimplexCategory}

/-- The thickening of a chart lies over its open. -/
theorem simplex_liesOver (x : DiagonalChart f × SimplexCategory) :
    LiesOver (simplex p N f n x) x.1 := (residuePoint_range p N x.1 x.2.len n).le

/-- A thickening with a map to a simplex on `C` lies over the open of `C`. -/
theorem liesOver_of_hom {V : Cr n} (t : V ⟶ simplex p N f n x) : LiesOver V x.1 :=
  (simplex_liesOver x).comp t

/-- The morphism of divided power rings of a map to a simplex. -/
@[expose] def simplexPull {V : Cr n} (t : V ⟶ simplex p N f n x) : letI := crystallineBaseAlgebra p N
    levelRing p N x.1 x.2.len n ⟶ functionRing V :=
  letI := crystallineBaseAlgebra p N
  (levelFamily p N f n).pull (fun i => level_prime_pow p N i.1 i.2.len n) (k := x) t

/-- The functions on `V` which are the coordinates of a map to a simplex: the pullbacks of the
generators at all vertices. -/
@[expose] def coordinate {V : Cr n} (t : V ⟶ simplex p N f n x) (i : Fin (x.2.len+1) × x.1.V) :
    Γ(V.obj.thickening.target.scheme, ⊤) :=
  (simplexPull t).toRingHom (levelVariable p N x.1 x.2.len n i)

/-- On the closed fibre the coordinates are the generators of the chart. -/
theorem coordinate_fibre {V : Cr n} (t : V ⟶ simplex p N f n x) (h : LiesOver V x.1)
    (i : Fin (x.2.len+1) × x.1.V) :
    V.obj.thickening.immersion.appTop.hom (coordinate t i) =
      restrictChart h (Ideal.Quotient.mk (pI (Finite.sections x.1)) i.2.val) := by
  let := crystallineBaseAlgebra p N
  have e : t.hom.sourceHom ≫ residueMap p N x.1 x.2.len n = toChart h :=
    toChart_unique h _ ((Category.assoc _ _ _).trans t.hom.toX_naturality)
  refine ((levelFamily p N f n).pull_fibre (fun i => level_prime_pow p N i.1 i.2.len n)
    (k := x) t (levelVariable p N x.1 x.2.len n i)).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop e) _)
  refine congrArg t.hom.sourceHom.appTop.hom ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (residueEquiv p N x.1 x.2.len n).symm.toRingHom)) _)
  refine congrArg (Scheme.ΓSpecIso (CommRingCat.of (levelRing p N x.1 x.2.len n ⧸
    (levelRing p N x.1 x.2.len n).ideal))).inv ?_
  exact ((residueEquiv p N x.1 x.2.len n).symm_apply_eq.mpr
    (levelAugmentation_variable p N x.1 x.2.len n i).symm).symm

/-- A map to a simplex is determined by its coordinates. -/
theorem coordinate_injective {V : Cr n} {t t' : V ⟶ simplex p N f n x} (h : coordinate t = coordinate t') :
    t = t' := by
  let := crystallineBaseAlgebra p N
  let F := levelFamily p N f n
  have hp := fun i : DiagonalChart f × SimplexCategory => level_prime_pow p N i.1 i.2.len n
  refine F.pull_injective hp (k := x) ?_
  exact level_hom_ext p N x.1 x.2.len n
    ((F.pull_structure hp (k := x) t).trans (F.pull_structure hp (k := x) t').symm) (congrFun h)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Every family of functions on `V` which lifts the
generators of the chart, at each vertex, is the family of coordinates of a map to the simplex. The
divided powers extend the lift, and the condition `pⁿ⁺¹ = 0` on `V` gives the factorization through
`Dᵃ/pⁿ⁺¹`. -/
theorem coordinate_exists {V : Cr n} (h : LiesOver V x.1)
    (c : Fin (x.2.len+1) × x.1.V → Γ(V.obj.thickening.target.scheme, ⊤))
    (hc : ∀ i, V.obj.thickening.immersion.appTop.hom (c i) =
      restrictChart h (Ideal.Quotient.mk (pI (Finite.sections x.1)) i.2.val)) :
    ∃ t : V ⟶ simplex p N f n x, coordinate t = c := by
  let := crystallineBaseAlgebra p N
  let F := levelFamily p N f n
  have hp := fun i : DiagonalChart f × SimplexCategory => level_prime_pow p N i.1 i.2.len n
  obtain ⟨φ, hφ, hφc⟩ := level_hom_exists p N x.1 x.2.len n (functionStructure V)
    (function_prime_pow V) (toFibreFunctions V) (ker_toFibreFunctions V).le (restrictChart h)
    (restrictChart_base h) c hc
  have hz (z : levelRing p N x.1 x.2.len n) : toFibreFunctions V (φ.toRingHom z) =
      restrictChart h (levelAugmentation p N x.1 x.2.len n z) :=
    level_hom_fibre p N x.1 x.2.len n φ (toFibreFunctions V) (ker_toFibreFunctions V).ge
      (restrictChart h)
      (fun s => (congrArg (fun a : DividedPowerRing.of S (pI S) γ ⟶ functionRing V =>
        toFibreFunctions V (a.toRingHom s)) hφ).trans (restrictChart_base h s))
      (fun i => (congrArg (toFibreFunctions V) (hφc i)).trans (hc i)) z
  let r := residueEquiv p N x.1 x.2.len n
  let s : V.obj.thickening.source ⟶ closedSpec (levelRing p N x.1 x.2.len n) :=
    toChart h ≫ Spec.map (CommRingCat.ofHom r.toRingHom)
  have hr : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ residueMap p N x.1 x.2.len n = 𝟙 _ := by
    refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_id _))
    exact CommRingCat.hom_ext (RingHom.ext r.apply_symm_apply)
  have hs : s ≫ residuePoint p N x.1 x.2.len n = V.obj.toX := by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (toChart h ≫ ·) ?_) (toChart_point h))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ chartPoint p N x.1) hr).trans (Category.id_comp _))
  obtain ⟨t, ht⟩ := F.pull_exists hp (k := x) φ hφ s hs fun z => (hz z).trans
    (congrArg (toChart h).appTop.hom (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom r.toRingHom))
        (Ideal.Quotient.mk (levelRing p N x.1 x.2.len n).ideal z)))
  refine ⟨t, funext fun i => ?_⟩
  exact (congrArg (fun a : levelRing p N x.1 x.2.len n ⟶ functionRing V =>
    a.toRingHom (levelVariable p N x.1 x.2.len n i)) ht).trans (hφc i)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Over the open of the chart, maps from `V` to the
`a`-simplex are the same as lifts to `V` of the generators at all vertices. -/
def coordinateEquiv {V : Cr n} (h : LiesOver V x.1) : (V ⟶ simplex p N f n x) ≃
    {c : Fin (x.2.len+1) × x.1.V → Γ(V.obj.thickening.target.scheme, ⊤) //
      ∀ i, V.obj.thickening.immersion.appTop.hom (c i) =
        restrictChart h (Ideal.Quotient.mk (pI (Finite.sections x.1)) i.2.val)} :=
  Equiv.ofBijective (fun t => ⟨coordinate t, coordinate_fibre t h⟩)
    ⟨fun _ _ e => coordinate_injective (congrArg Subtype.val e), fun c => by
      obtain ⟨t, ht⟩ := coordinate_exists h c.val c.property
      exact ⟨t, Subtype.ext ht⟩⟩

private theorem coordinateEquiv_aux {V : Cr n} (h : LiesOver V x.1) (t : V ⟶ simplex p N f n x) :
    (coordinateEquiv h t).val = coordinate t := rfl

theorem coordinateEquiv_apply {V : Cr n} (h : LiesOver V x.1) (t : V ⟶ simplex p N f n x) :
    (coordinateEquiv h t).val = coordinate t := coordinateEquiv_aux h t

/-- Coordinates are natural in the thickening. -/
theorem coordinate_comp {V W : Cr n} (s : V ⟶ W) (t : W ⟶ simplex p N f n x)
    (i : Fin (x.2.len+1) × x.1.V) :
    coordinate (s ≫ t) i = s.hom.targetHom.hom.appTop.hom (coordinate t i) := by
  let := crystallineBaseAlgebra p N
  exact congrArg (fun a : levelRing p N x.1 x.2.len n ⟶ functionRing V =>
      a.toRingHom (levelVariable p N x.1 x.2.len n i))
    ((levelFamily p N f n).pull_comp (fun i => level_prime_pow p N i.1 i.2.len n) (k := x) s t)

/-- The index of the coordinate at the vertex `θ k` of a refined chart, for the restriction of the
generator. -/
@[expose] def variableMap (a : x ⟶ y) (k : Fin (x.2.len+1) × x.1.V) : Fin (y.2.len+1) × y.1.V :=
  (a.2.toOrderHom k.1, ⟨X.presheaf.map
      (homOfLE (DiagonalChart.Refines.subset (leOfHom a.1))).op k.2.val,
    DiagonalChart.Refines.members (leOfHom a.1) _ k.2.property⟩)

/-- Coordinates are natural in the chart and the simplex: a simplicial map relabels the vertices
and a refinement of charts restricts the generators. -/
theorem coordinate_map {V : Cr n} (a : x ⟶ y) (t : V ⟶ simplex p N f n y)
    (k : Fin (x.2.len+1) × x.1.V) :
    coordinate (t ≫ simplexMap p N n a) k = coordinate t (variableMap a k) := by
  let := crystallineBaseAlgebra p N
  have h := (levelFamily p N f n).pull_map (fun i => level_prime_pow p N i.1 i.2.len n)
    (k := x) (l := y) a t
  refine (congrArg (fun a : levelRing p N x.1 x.2.len n ⟶ functionRing V =>
      a.toRingHom (levelVariable p N x.1 x.2.len n k)) h).trans ?_
  exact congrArg (simplexPull t).toRingHom (levelHom_variable p N (le_refl n) a k)

/-- The coordinates through the envelope of the special fibre: under `specialLevelIso` they are
the images of the classes of the polynomial variables. -/
theorem coordinate_special {V : Cr n} (t : V ⟶ simplex p N f n x) (i : Fin (x.2.len+1) × x.1.V) :
    letI := crystallineBaseAlgebra p N
    ((specialLevelIso p N x.1 x.2.len n).inv ≫ simplexPull t).toRingHom
      (Ideal.Quotient.mk _ ((fibreEnvelope p N x.1 x.2.len).algebraMap.toRingHom
        (MvPolynomial.X i))) = coordinate t i := by
  let := crystallineBaseAlgebra p N
  let e := specialLevelIso p N x.1 x.2.len n
  have h := congrArg (fun a : levelRing p N x.1 x.2.len n ⟶ levelRing p N x.1 x.2.len n =>
      a.toRingHom (levelVariable p N x.1 x.2.len n i))
    ((congrArg (· ≫ e.inv) (specialLevelIso_hom p N x.1 x.2.len n).symm).trans e.hom_inv_id)
  exact congrArg (simplexPull t).toRingHom ((congrArg e.inv.toRingHom
    (specialLevelHom_variable p N x.1 x.2.len n i).symm).trans h)

end Simplex

section Vertices

open scoped Simplicial

/-- The inclusion of the vertex `i` in a simplex, on a fixed chart. -/
@[expose] def vertex (x : DiagonalChart f × SimplexCategory) (i : Fin (x.2.len+1)) :
    (x.1, SimplexCategory.mk 0) ⟶ x :=
  (𝟙 x.1, SimplexCategory.const (SimplexCategory.mk 0) x.2 i)

theorem vertex_variable (x : DiagonalChart f × SimplexCategory) (i : Fin (x.2.len+1))
    (v : Fin 1 × x.1.V) : variableMap (vertex x i) v = (i, v.2) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op x.1.U)) v.2.val

variable {p N} {n : ℕ} {x : DiagonalChart f × SimplexCategory}

/-- The coordinates of a vertex of a map to a simplex. -/
theorem coordinate_vertex {V : Cr n} (t : V ⟶ simplex p N f n x) (i : Fin (x.2.len+1))
    (v : Fin 1 × x.1.V) :
    coordinate (x := (x.1, SimplexCategory.mk 0)) (t ≫ simplexMap p N n (vertex x i)) v =
      coordinate t (i, v.2) :=
  (coordinate_map (vertex x i) t v).trans (congrArg (coordinate t) (vertex_variable x i v))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A map from `V` to the `a`-simplex on a chart is the
same as an `(a+1)`-tuple of maps from `V` to the `0`-simplex. -/
theorem vertices_bijective (V : Cr n) (x : DiagonalChart f × SimplexCategory) :
    Function.Bijective (fun (t : V ⟶ simplex p N f n x) (i : Fin (x.2.len+1)) =>
      (t ≫ simplexMap p N n (vertex x i) : V ⟶ simplex p N f n (x.1, SimplexCategory.mk 0))) := by
  constructor
  · intro t t' h
    refine coordinate_injective (funext fun i => ?_)
    have e := congrArg (fun a : V ⟶ simplex p N f n (x.1, SimplexCategory.mk 0) =>
      coordinate a (0, i.2)) (congrFun h i.1)
    exact (coordinate_vertex t i.1 (0, i.2)).symm.trans (e.trans (coordinate_vertex t' i.1 (0, i.2)))
  · intro w
    let x₀ : DiagonalChart f × SimplexCategory := (x.1, SimplexCategory.mk 0)
    have h : LiesOver V x.1 := liesOver_of_hom (x := x₀) (w 0)
    let c (i : Fin (x.2.len+1) × x.1.V) : Γ(V.obj.thickening.target.scheme, ⊤) :=
      coordinate (x := x₀) (w i.1) ((0 : Fin 1), i.2)
    have hc (i : Fin (x.2.len+1) × x.1.V) : V.obj.thickening.immersion.appTop.hom (c i) =
        restrictChart h (Ideal.Quotient.mk (pI (Finite.sections x.1)) i.2.val) :=
      coordinate_fibre (x := x₀) (w i.1) h ((0 : Fin 1), i.2)
    obtain ⟨t, ht⟩ := coordinate_exists (x := x) h c hc
    refine ⟨t, funext fun i => coordinate_injective (funext fun v => ?_)⟩
    refine (coordinate_vertex t i v).trans ((congrFun ht (i, v.2)).trans ?_)
    exact congrArg (fun j : Fin 1 => coordinate (x := x₀) (w i) (j, v.2))
      (Subsingleton.elim (α := Fin 1) 0 v.1)

/-- Every affine thickening over the open of the chart has a map to each simplex: the generators
lift from the closed fibre. -/
theorem simplex_hom_exists {V : Cr n} [IsAffine V.obj.thickening.target.scheme]
    (h : LiesOver V x.1) : Nonempty (V ⟶ simplex p N f n x) := by
  let := crystallineBaseAlgebra p N
  choose c hc using fun i : Fin (x.2.len+1) × x.1.V => toFibreFunctions_surjective V
    (restrictChart h (Ideal.Quotient.mk (pI (Finite.sections x.1)) i.2.val))
  obtain ⟨t, -⟩ := coordinate_exists h c hc
  exact ⟨t⟩

end Vertices

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
