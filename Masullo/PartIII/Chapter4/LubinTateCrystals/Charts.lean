module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams
import Masullo.PartIII.Chapter4.LubinTateCrystals.Charts_Imports

/-! Complete, Part III, Chapter 4, §III.4.3.1 (PDF pp. 325–326; TeX lines 29227–29300).

* `IsCrystal`, `IsLocallyFreeCrystal`: Definition III.4.3.1.1.
* `ConnIndex`, `ringAt`, `vertexMap`, `edgeMap`: the rings `A_r^a` of (III.4.3.1.1) and the maps
  between them.
* `diagonalIdeal`, `vertexDifference`: the ideal `I_r` and `d b` of (III.4.3.1.3). -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory
open Masullo.ADIV (chartPullback FiniteCartesian)
open scoped TensorProduct Simplicial

section Crystals

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (X : (smoothBSchemes H).FullSubcategory)

local notation "S" => PowerSeries (𝓞 H)

/-! ### The rings on the site and on the presentation charts -/

/-- Paper: Complete Definition III.4.3.1.1, p. 325. The structure sheaf `𝒪` of `𝒮_G(X)` as a
presheaf of commutative rings `(T, W) ↦ Γ(W, 𝒪_W)`. -/
@[expose] def siteRings : (DeformationSiteObj M X)ᵒᵖ ⥤ CommRingCat.{0} where
  obj o := Γ(o.unop.etale.left, ⊤)
  map f := f.unop.schemeHom.appTop
  map_id _ := Scheme.Hom.id_appTop
  map_comp f f' := Scheme.Hom.comp_appTop f'.unop.schemeHom f.unop.schemeHom

/-- Paper: Complete Definition III.4.3.1.1, p. 325. A Lubin–Tate crystal: a sheaf of `𝒪`-modules
on `𝒮_G(X)` whose pullback map `Γ(W') ⊗_{Γ(W)} ℳ(W) → ℳ(W')` is an isomorphism for every arrow
between affine objects. On the affine objects étale over one fixed chart this is
quasi-coherence, and for the arrows which change the chart it is the crystal condition.

Deviation: the pullback maps are tested on affine objects, where the pullback of a
quasi-coherent module is the ordinary scalar extension of its sections. -/
@[expose] def IsCrystal : ObjectProperty (PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) :=
  fun ℳ ↦ Presheaf.IsSheaf (deformationSiteTopology M X) ℳ.presheaf ∧
    ∀ ⦃o o' : DeformationSiteObj M X⦄ (f : o' ⟶ o), IsAffine o.etale.left → IsAffine o'.etale.left →
      IsIso (chartPullback (siteRings M X) ℳ f.op)

/-- Paper: Complete Definition III.4.3.1.1, p. 325. The crystals `Crys^lf_G(X)` which are locally
free of finite rank on the charts: the sections on every affine object are finite projective. -/
@[expose] def IsLocallyFreeCrystal :
    ObjectProperty (PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) :=
  fun ℳ ↦ IsCrystal M X ℳ ∧ ∀ o : DeformationSiteObj M X, IsAffine o.etale.left →
    Module.Finite ((siteRings M X).obj (op o)) (ℳ.obj (op o)) ∧
      Module.Projective ((siteRings M X).obj (op o)) (ℳ.obj (op o))

variable {M X}

/-- Paper: Complete §III.4.2.4.1, p. 322. The whole chart `T_{Y,U,a,r}` as an object of the site. -/
@[expose] def wholeChart (ch : DeformationChart X) : DeformationSiteObj M X :=
  ⟨ch, MorphismProperty.Over.mk ⊤ (𝟙 (deformationChartScheme M ch)) inferInstance⟩

/-- Paper: Complete §III.4.2.4.1, p. 322. An arrow of charts as an arrow of the site. -/
@[expose] def wholeChartHom {ch' ch : DeformationChart X} (f : ch' ⟶ ch) :
    wholeChart (M := M) ch' ⟶ wholeChart (M := M) ch :=
  ⟨f, deformationChartSchemeMap M f, (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Identity arrows of charts act by the identity on the affine schemes. -/
theorem schemeMap_id (ch : DeformationChart X) :
    deformationChartSchemeMap M (𝟙 ch) = 𝟙 (deformationChartScheme M ch) := by
  have h := DeformationSiteHom.comm (𝟙 (wholeChart (M := M) ch))
  exact ((Category.id_comp _).symm.trans h.symm).trans (Category.id_comp _)

/-- Composition of chart maps on the affine schemes. -/
theorem schemeMap_comp {a b d : DeformationChart X} (f : a ⟶ b) (k : b ⟶ d) :
    deformationChartSchemeMap M (f ≫ k) =
      deformationChartSchemeMap M f ≫ deformationChartSchemeMap M k := by
  have h := DeformationSiteHom.comm (wholeChartHom (M := M) f ≫ wholeChartHom (M := M) k)
  exact ((Category.id_comp _).symm.trans h.symm).trans (Category.comp_id _)

/-- Identity arrows of charts act by the identity on `A_r^a`. -/
theorem chartRingHom_id (ch : DeformationChart X) :
    CommRingCat.ofHom (deformationChartRingHom M (𝟙 ch)).toRingHom = 𝟙 _ := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  exact (schemeMap_id ch).trans (CategoryTheory.Functor.map_id Scheme.Spec _).symm

/-- Composition of chart maps on the rings `A_r^a`. -/
theorem chartRingHom_comp {a b d : DeformationChart X} (f : a ⟶ b) (k : b ⟶ d) :
    CommRingCat.ofHom (deformationChartRingHom M (f ≫ k)).toRingHom =
      CommRingCat.ofHom (deformationChartRingHom M k).toRingHom ≫
        CommRingCat.ofHom (deformationChartRingHom M f).toRingHom := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  exact (schemeMap_comp f k).trans (CategoryTheory.Functor.map_comp Scheme.Spec _ _).symm

variable (M X)

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. The rings `A_r^a = E^a / G_r^a` on all
presentation charts, with the substitution maps. -/
@[expose] def chartRings : (DeformationChart X)ᵒᵖ ⥤ CommRingCat.{0} where
  obj ch := CommRingCat.of (deformationChartRing M ch.unop)
  map f := CommRingCat.ofHom (deformationChartRingHom M f.unop).toRingHom
  map_id ch := chartRingHom_id ch.unop
  map_comp f f' := chartRingHom_comp f'.unop f.unop

/-- Paper: Complete §III.4.2.4.1, p. 322. The whole charts as a functor to the site. -/
@[expose] def wholeChartFunctor : DeformationChart X ⥤ DeformationSiteObj M X where
  obj := wholeChart
  map := wholeChartHom
  map_id ch := DeformationSiteHom.ext rfl (schemeMap_id ch)
  map_comp f k := DeformationSiteHom.ext rfl (schemeMap_comp f k)

/-- Paper: Complete §III.4.3.1, p. 325. The ring `A_r^a` is the ring of functions on its chart. -/
@[expose] def chartRingsToSite : chartRings M X ⟶ (wholeChartFunctor M X).op ⋙ siteRings M X where
  app ch := (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M ch.unop))).inv
  naturality _ _ _ := (Scheme.ΓSpecIso_inv_naturality _)

/-- Paper: Complete §III.4.3.1, p. 325. The index `(Y, U, r)` of a module `N_r`: an affine étale
chart `Y` of `X`, a finite set `U` of generators of its algebra, and an order `r ≥ 1`. -/
structure ConnIndex (X : (smoothBSchemes H).FullSubcategory) where
  Y : X.obj.left.AffineEtale
  U : Finset Y.left.unop
  gen :
    letI : Algebra (𝓞 H) Y.left.unop :=
      (Scheme.Spec.preimage (Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (U : Set Y.left.unop) = ⊤
  r : ℕ+

variable {X}

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. The chart on `a + 1` vertices. -/
@[expose] def ConnIndex.chart (i : ConnIndex X) (a : SimplexCategory) : DeformationChart X :=
  ⟨i.Y, i.U, i.gen, a, i.r⟩

/-- Paper: Complete §III.4.3.1, (III.4.3.1.2), p. 325. A map of indices `(Y', U', r') → (Y, U, r)`:
a map `Y' → Y` over `X` for which the images of `U` belong to `U'`, and `r' ≤ r`. -/
@[ext] structure ConnIndexHom (i' i : ConnIndex X) where
  y : i'.Y ⟶ i.Y
  genMap : ∀ u ∈ i.U, y.left.unop.hom u ∈ i'.U
  levelLE : i'.r ≤ i.r

instance instCategoryConnIndex : Category.{0} (ConnIndex X) where
  Hom := ConnIndexHom
  id i := ⟨𝟙 i.Y, fun _ hu ↦ hu, le_rfl⟩
  comp f k := ⟨f.y ≫ k.y, fun u hu ↦ f.genMap _ (k.genMap u hu), f.levelLE.trans k.levelLE⟩
  id_comp _ := ConnIndexHom.ext (Category.id_comp _)
  comp_id _ := ConnIndexHom.ext (Category.comp_id _)
  assoc _ _ _ := ConnIndexHom.ext (Category.assoc _ _ _)

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. A map of indices together with a simplicial
operator gives an arrow of charts. -/
@[expose] def ConnIndex.chartHom {i' i : ConnIndex X} (f : i' ⟶ i) {a b : SimplexCategory}
    (θ : a ⟶ b) : i'.chart b ⟶ i.chart a :=
  ⟨f.y, f.genMap, θ, f.levelLE⟩

/-- The charts in one simplicial degree. -/
@[expose] def degreeCharts (a : SimplexCategory) : ConnIndex X ⥤ DeformationChart X where
  obj i := i.chart a
  map f := ConnIndex.chartHom f (𝟙 a)
  map_id _ := rfl
  map_comp _ _ := DeformationChartHom.ext rfl (Category.id_comp _).symm

/-- Paper: Complete §III.4.3.1, (III.4.3.1.1), p. 325. The ring `A_r^a` at an index. -/
@[expose] def ringAt (i : ConnIndex X) (a : ℕ) : Type :=
  deformationChartRing M (i.chart ⦋a⦌)

instance instCommRingRingAt (i : ConnIndex X) (a : ℕ) : CommRing (ringAt M i a) :=
  inferInstanceAs (CommRing (deformationChartRing M (i.chart ⦋a⦌)))

instance instAlgebraRingAt (i : ConnIndex X) (a : ℕ) : Algebra S (ringAt M i a) :=
  inferInstanceAs (Algebra S (deformationChartRing M (i.chart ⦋a⦌)))

/-- Paper: Complete §III.4.3.1, p. 325. The map `A_r^a → A_{r'}'^b` induced by a map of indices
and a simplicial operator `[a] → [b]`. -/
@[expose] def ringMap {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    ringAt M i a →ₐ[S] ringAt M i' b :=
  deformationChartRingHom M (ConnIndex.chartHom f θ)

/-- Paper: Complete §III.4.3.1, p. 325. The ring map `p_i : A_r^0 → A_r^a` from the `i`th vertex. -/
@[expose] def vertexMap (i : ConnIndex X) (a : ℕ) (k : Fin (a + 1)) :
    ringAt M i 0 →ₐ[S] ringAt M i a :=
  ringMap M (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)

/-- Paper: Complete §III.4.3.1, p. 325. The ring map `p_{jk} : A_r^1 → A_r^a` from the edge
`(j, k)` with `j ≤ k`. -/
@[expose] def edgeMap (i : ConnIndex X) (a : ℕ) (j k : Fin (a + 1)) (h : j ≤ k) :
    ringAt M i 1 →ₐ[S] ringAt M i a :=
  ringMap M (𝟙 i) (SimplexCategory.mkOfLe j k h)

/-- Paper: Complete §III.4.3.1, p. 325. Repetition of the vertex, `s : A_r^1 → A_r^0`. -/
@[expose] def repeatVertex (i : ConnIndex X) : ringAt M i 1 →ₐ[S] ringAt M i 0 :=
  ringMap M (𝟙 i) (SimplexCategory.σ (n := 0) 0)

theorem ringMap_id (i : ConnIndex X) (a : ℕ) (x : ringAt M i a) :
    ringMap M (𝟙 i) (𝟙 ⦋a⦌) x = x :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (chartRingHom_id (M := M) (i.chart ⦋a⦌))) x

theorem ringMap_comp {i'' i' i : ConnIndex X} (f : i'' ⟶ i') (k : i' ⟶ i) {a b d : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (η : ⦋b⦌ ⟶ ⦋d⦌) (x : ringAt M i a) :
    ringMap M f η (ringMap M k θ x) = ringMap M (f ≫ k) (θ ≫ η) x :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (chartRingHom_comp (M := M) (ConnIndex.chartHom f η) (ConnIndex.chartHom k θ))) x).symm

/-- Both vertices of the edge are retracted by `s`. -/
theorem repeatVertex_vertexMap (i : ConnIndex X) (k : Fin 2) (b : ringAt M i 0) :
    repeatVertex M i (vertexMap M i 1 k b) = b := by
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.σ (n := 0) 0 = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  refine (ringMap_comp M (𝟙 i) (𝟙 i) _ _ b).trans ?_
  rw [h]
  exact ringMap_id M i 0 b

/-- The vertices of an edge are its end points. -/
theorem edgeMap_vertexMap (i : ConnIndex X) (a : ℕ) (j k : Fin (a + 1)) (h : j ≤ k)
    (b : ringAt M i 0) :
    edgeMap M i a j k h (vertexMap M i 1 0 b) = vertexMap M i a j b ∧
      edgeMap M i a j k h (vertexMap M i 1 1 b) = vertexMap M i a k b := by
  constructor
  · refine (ringMap_comp M (𝟙 i) (𝟙 i) _ _ b).trans ?_
    exact congrArg (fun θ ↦ ringMap M (𝟙 i) θ b) (SimplexCategory.Hom.ext _ _ (by ext x; rfl))
  · refine (ringMap_comp M (𝟙 i) (𝟙 i) _ _ b).trans ?_
    exact congrArg (fun θ ↦ ringMap M (𝟙 i) θ b) (SimplexCategory.Hom.ext _ _ (by ext x; rfl))

/-- Paper: Complete §III.4.3.1, (III.4.3.1.3), p. 325. The ideal `I_r = ker(s : A_r^1 → A_r^0)`. -/
@[expose] def diagonalIdeal (i : ConnIndex X) : Ideal (ringAt M i 1) :=
  RingHom.ker (repeatVertex M i)

/-- Paper: Complete §III.4.3.1, (III.4.3.1.3), p. 325. The difference `d b = p_1(b) - p_0(b)`. -/
@[expose] def vertexDifference (i : ConnIndex X) (b : ringAt M i 0) : diagonalIdeal M i :=
  ⟨vertexMap M i 1 1 b - vertexMap M i 1 0 b, by
    rw [diagonalIdeal, RingHom.mem_ker, map_sub, repeatVertex_vertexMap, repeatVertex_vertexMap,
      sub_self]⟩

/-- Paper: Complete §III.4.3.1, p. 325. The product rule `d(bb') = p_1(b) d b' + p_0(b') d b`. -/
theorem vertexDifference_mul (i : ConnIndex X) (b b' : ringAt M i 0) :
    vertexDifference M i (b * b') =
      vertexMap M i 1 1 b • vertexDifference M i b' +
        vertexMap M i 1 0 b' • vertexDifference M i b := by
  apply Subtype.ext
  change vertexMap M i 1 1 (b * b') - vertexMap M i 1 0 (b * b') =
    vertexMap M i 1 1 b * (vertexMap M i 1 1 b' - vertexMap M i 1 0 b') +
      vertexMap M i 1 0 b' * (vertexMap M i 1 1 b - vertexMap M i 1 0 b)
  rw [map_mul, map_mul]
  ring
end Crystals

end Masullo.ADIII.LTCrystals
