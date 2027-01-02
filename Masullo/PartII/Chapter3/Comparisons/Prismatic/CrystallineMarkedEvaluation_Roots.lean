module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Opens
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Strings

/-!
# Strings of selected simplices

Paper: Complete Theorem II.3.8.2.1, p. 208. A rooted string on an affine
chart selects an arrow from a simplex of its nerve to the unrooted endpoint.
Keep all commuting squares over changes of chart and simplex. Restriction
to the endpoint is homotopic to restriction to the simplex followed by this
arrow. The vertex strings give a simultaneous retraction on pairs.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic NerveRoos ChaoticNerve SiteSquare
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u

section
variable {C : Type (u+1)} [SmallCategory C] (F : SimplexCategory ⥤ C)

/-- The constant string at the simplex with successive vertices as roots. -/
@[expose] def vertexString (m : SimplexCategory) :
    Fin (m.len + 1) ⥤ Rooted (F.obj ⦋0⦌) where
  obj i := ⟨F.obj m, F.map (vertex m i)⟩
  map _ := 𝟙 (F.obj m)
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm

/-- These roots select the identity arrow. -/
theorem glue_vertexString (h : IsNerve F) (m : SimplexCategory) :
    glue h m (vertexString F m) = 𝟙 (F.obj m) :=
  h.hom_ext fun i => vertex_glue h m (vertexString F m) i

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "B" => CompletedBase G p
local notation "L" => DiagonalChart f × SimplexCategory
local notation "idx" C:arg => op (op (AsSmall.up.obj C))
local notation "post" C:arg => Functor.op (siteMap
  (adamsMap (IsAffineOpen.fromSpec (DiagonalChart.affine C)) p N f))
local notation "K" C:arg => tests p N (idx C)
local notation "T" => (Site 𝐏 Y₀)ᵒᵖ
local notation "O" => openTests f p N

/-- A chart-simplex pair together with a rooted string of that shape. -/
structure ChartString where
  pair : L
  chain : Fin (pair.2.len + 1) ⥤ Rooted ((K pair.1).obj ⦋0⦌)

/-- The arrow used by the comparison with rooted cochains, pushed to the
ambient site. The induced category retains every commuting square. -/
@[expose] def selectedArrow (s : ChartString f p N) : Comma (O) (𝟭 (T)) where
  left := s.pair
  right := (post s.pair.1).obj ((s.chain.obj (Fin.last s.pair.2.len)).obj)
  hom := (post s.pair.1).map (glue (tests_nerve p N (idx s.pair.1)) s.pair.2 s.chain)

local notation "S" => InducedCategory _ (selectedArrow f p N)

/-- Projection to the chart and the shape of the string. -/
@[expose] def stringPairs : S ⥤ L :=
  inducedFunctor (selectedArrow f p N) ⋙ Comma.fst (O) (𝟭 (T))

/-- Forget the roots and use the last test of the string. -/
@[expose] def stringEnds : S ⥤ T :=
  inducedFunctor (selectedArrow f p N) ⋙ Comma.snd (O) (𝟭 (T))

/-- The maps prescribed by the roots are natural over the entire diagram. -/
@[expose] def stringSelection : stringPairs f p N ⋙ O ⟶ stringEnds f p N :=
  Functor.whiskerLeft (inducedFunctor (selectedArrow f p N)) (Comma.natTrans (O) (𝟭 (T)))

/-- Use all the vertices in their given order. -/
@[expose] def vertexChartString (i : L) : ChartString f p N :=
  ⟨i, vertexString (K i.1) i.2⟩

theorem selectedArrow_vertex (i : L) :
    (selectedArrow f p N (vertexChartString f p N i)).hom = 𝟙 ((O).obj i) :=
  (congrArg (post i.1).map (glue_vertexString _ (tests_nerve p N (idx i.1)) i.2)).trans
    ((post i.1).map_id _)

/-- The commuting square induced by a substitution on the vertex strings. -/
@[expose] def vertexSquare {i j : L} (g : i ⟶ j) :
    selectedArrow f p N (vertexChartString f p N i) ⟶
      selectedArrow f p N (vertexChartString f p N j) where
  left := g
  right := (O).map g
  w := (congrArg ((O).map g ≫ ·) (selectedArrow_vertex f p N j)).trans
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ (O).map g) (selectedArrow_vertex f p N i).symm)))

theorem vertexSquare_id (i : L) :
    vertexSquare f p N (𝟙 i) = 𝟙 _ :=
  Comma.hom_ext _ _ rfl ((O).map_id i)

theorem vertexSquare_comp {i j k : L} (g : i ⟶ j) (h : j ⟶ k) :
    vertexSquare f p N (g ≫ h) = vertexSquare f p N g ≫ vertexSquare f p N h :=
  Comma.hom_ext _ _ rfl ((O).map_comp g h)

/-- The vertex strings form a section on all pairs, including simultaneous
changes of chart and simplex. -/
@[expose] def vertexSection : L ⥤ S where
  obj i := vertexChartString f p N i
  map g := InducedCategory.homMk (vertexSquare f p N g)
  map_id i := InducedCategory.hom_ext (vertexSquare_id f p N i)
  map_comp g h := InducedCategory.hom_ext (vertexSquare_comp f p N g h)

local notation "D₀" => Functor.uncurry.obj (resolution (sourceReference p N f)) ⋙ forgetMod B
local notation "coeff" => deltaRings 𝐏 Y₀ ⋙ forgetMod B
local notation "b₀" => Functor.isoWhiskerRight (openTestsIso f p N) (forgetMod B)
local notation "E" => stringEnds f p N
local notation "π" => stringPairs f p N
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

/-- Evaluate a coefficient at the selected arrow, after undoing the chart
coefficient identification. -/
@[expose] def selectedCoefficient : π ⋙ D₀ ⟶ E ⋙ coeff :=
  Functor.whiskerLeft (π) (b₀).inv ≫ Functor.whiskerRight (stringSelection f p N) (coeff)

/-- The map from strings of pairs to strings of rooted simplices. -/
@[expose] def selectedCochains :=
  expandComplex (π) (E ⋙ coeff) (selectedCoefficient f p N)

/-- The other map reads just the unrooted endpoints. -/
@[expose] def endpointCochains :=
  (mc (low B)).map (FibreEval.pullComplex (G := deltaPre 𝐏 Y₀) (E) (𝟙 _))

/-- Postcomposing restriction with the selected arrows gives the unrooted
map in the derived category. -/
theorem selectedCochains_fac :
    Q.map (extendMap (restrictStrings (coeff) (O) (b₀).hom) emb) ≫
      Q.map (extendMap (selectedCochains f p N) emb) =
    Q.map (extendMap (endpointCochains f p N) emb) := by
  obtain ⟨h⟩ := restrictStrings_expand (coeff) (O) (π) (b₀) (E) (stringSelection f p N)
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (extendMap_comp _ _ emb).symm).trans
    (Q_map_eq_of_homotopy _ (h.extend emb)))

/-- Restriction to the vertex strings gives back every cochain on pairs. -/
@[expose] def vertexRetraction :=
  restrictStrings (E ⋙ coeff) (vertexSection f p N) (V := D₀) (b₀).hom

private theorem selectedCoefficient_vertex (i : L) :
    (selectedCoefficient f p N).app ((vertexSection f p N).obj i) ≫ (b₀).hom.app i =
      𝟙 ((D₀).obj i) := by
  have h := congrArg (coeff).map (selectedArrow_vertex f p N i)
  have k := h.trans ((coeff).map_id _)
  exact (congrArg (fun t => ((b₀).inv.app i ≫ t) ≫ (b₀).hom.app i) k).trans
    ((congrArg (· ≫ (b₀).hom.app i) (Category.comp_id _)).trans (Iso.inv_hom_id_app _ _))

/-- The section is strict, before extending complexes or localizing. -/
theorem selectedCochains_retraction :
    selectedCochains f p N ≫ vertexRetraction f p N = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up (funext fun s => ?_))
  exact ConcreteCategory.congr_hom (selectedCoefficient_vertex f p N (s.obj (Fin.last n)))
    (x.down s)

section
private theorem map_mono_of_section {C D : Type*} [Category* C] [Category* D]
    (H : C ⥤ D) {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 _) :
    Mono (H.map i) :=
  mono_of_mono_fac (show H.map i ≫ H.map r = 𝟙 _ by rw [← H.map_comp, h, H.map_id])
end

/-- Postcomposition with evaluation at the selected arrows detects equality of derived maps. -/
theorem selectedCochains_mono : Mono (Q.map (extendMap (selectedCochains f p N) emb)) :=
  map_mono_of_section ((emb).extendFunctor (ModuleCat.{u+1} B) ⋙ Q) _ _
    (selectedCochains_retraction f p N)

end Masullo.ADIV.PrimeComparison.MarkedDescent
