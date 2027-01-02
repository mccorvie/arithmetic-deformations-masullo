module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots_Tests
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Opens

/-!
# Substitution in the posted chart nerves

Paper: Complete Theorem II.3.8.2.1, p. 208. The transported diagram on pairs
uses the actual changes of chart and simplex, including endpoint transport.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos
open Masullo.Foundations.PrismaticSite Masullo.Roos SiteSquare AlgebraicTopology
open TauCeti

universe u

open AlgebraicGeometry Masullo.ADIV.PrimewiseComparisonUncompleted
open Prismatic HodgeTateChart CrystallineTower CrystallineTower.Marked
open scoped CategoryTheory.Prod

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G}

local notation "C" i:arg => CategoryTheory.Functor.obj (charts f) i
local notation "α" a:arg => CategoryTheory.Functor.map (charts f) a
local notation "m₀" a:arg => move p N (α a)
local notation "Y₀" i:arg => adamsOver p N (IsAffineOpen.fromSpec (DiagonalChart.affine (C i)) ≫ f)
local notation "𝐏" => completedBP p N
local notation "X₀" => adamsOver p N f
local notation "p₀" i:arg => Functor.op (siteMap
  (adamsMap (IsAffineOpen.fromSpec (DiagonalChart.affine (C i))) p N f))
local notation "M₀" => sourceReference p N f
local notation "b₀" => openTests f p N

section
variable (M : MarkedFamily p N f)

/-- The data of the chart presentations with their explicit restrictions and
cochain identifications. These fields are used in the substitution calculation. -/
@[expose] def presentations : FrameFamily (P := 𝐏) (targets p f N) (charts f ⋙ resolution M) where
  Y i := Y₀ i
  u a := m₀ a
  cmp i := asSpectrum p N i
  natural a := asSpectrum_natural p N a
  K i := tests p N i
  nerve i := tests_nerve p N i
  change a := pullTests M a
  coeff i := coefficients p N i
  square a t := pullTests_square M a t
  cochains i :=
    @chartCochains A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    ((C i).affine.fromSpec ≫ f)
    (base_map (C i)) (cover p N (C i))
  equivariant {i j} a :=
    @chartCochains_square A _ G N p _
    (CrystallineTower.Finite.sections (C i)) _ _ (CrystallineTower.Finite.chart N (C i))
    (CrystallineTower.Finite.sections (C j)) _ _ (CrystallineTower.Finite.chart N (C j))
    ((C i).affine.fromSpec ≫ f) ((C j).affine.fromSpec ≫ f) (m₀ a)
    (base_map (C i)) (base_map (C j)) (CrystallineTower.Finite.restriction (α a))
    (specMap_over (α a)) (move_covers p N (α a))
    (cover p N (C i)) (cover p N (C j)) ((resolution M).map (α a)) (changeCover_restricts M (α a))

end

variable (f p N) in
/-- On the fixed cover use the map from the spectrum of the affine open. -/
@[expose] def reference :
    Placement (presentations (sourceReference p N f)) (augmentation p f N) where
  incl i := adamsMap (C i).affine.fromSpec p N f
  fac := spectrum_inclusion p N

local notation "T₀" => reference f p N

variable {i j : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ} {t v : SimplexCategory}

variable (p N) in
/-- The chart square is an equality of functors to the ambient site. -/
theorem post_inclusion
    (a : i ⟶ j) : (siteMap (m₀ a)).op ⋙ (p₀ i) = p₀ j :=
  congrArg Functor.op ((siteMap_comp _ _).symm.trans
    (congrArg siteMap (move_inclusion p N (α a))))

section
variable (p N)

private theorem pair_map (a : i ⟶ j) (θ : t ⟶ v) :
    (b₀).map ((α a) ×ₘ θ) =
      ((T₀).substitute a).app t ≫ (p₀ j).map ((tests p N j).map θ) := by
  apply test_ext
  apply (cancel_mono (((coefficients p N j).app v).hom)).mp
  refine (openTests_map f p N ((α a) ×ₘ θ)).trans ?_
  exact Placement.comp_square (deltaRings 𝐏 X₀) (((T₀).substitute a).app t)
    ((p₀ j).map ((tests p N j).map θ)) (j := (coefficients p N j).hom.app t)
    ((T₀).substitute_square a t) ((coefficients p N j).hom.naturality θ)

end

variable (p N)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. General substitution on
the open tests, including the transport of the point after changing charts. -/
theorem openTests_substitution (a : i ⟶ j) (θ : t ⟶ v) :
    (b₀).map ((α a) ×ₘ θ) =
      (p₀ i).map ((pullTests M₀ a).app t) ≫ (T₀).transport a ((tests p N j).obj t) ≫
        (p₀ j).map ((tests p N j).map θ) := by
  refine (pair_map p N a θ).trans ?_
  exact (congrArg (· ≫ (p₀ j).map ((tests p N j).map θ))
    ((T₀).substitute_app a t)).trans (Category.assoc _ _ _)

/-- A substitution within a chart is the posted simplex map. -/
theorem openTests_simplex (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) (θ : t ⟶ v) :
    (b₀).map (𝟙 (C i) ×ₘ θ) = (p₀ i).map ((tests p N i).map θ) := by
  have h := pair_map p N (𝟙 i) θ
  rw [(charts f).map_id] at h
  refine h.trans ?_
  exact (congrArg (· ≫ (p₀ i).map ((tests p N i).map θ))
    (NatTrans.congr_app ((T₀).posted.map_id i) t)).trans (Category.id_comp _)

/-- The chart component of the curried diagram of open tests. -/
theorem openTests_chart (a : i ⟶ j) (t : SimplexCategory) :
    (b₀).map ((α a) ×ₘ 𝟙 t) = ((T₀).substitute a).app t := by
  refine (pair_map p N a (𝟙 t)).trans ?_
  exact (congrArg (((T₀).substitute a).app t ≫ ·)
    (((T₀).posted.obj j).map_id t)).trans (Category.comp_id _)

/-- Currying the actual diagram of pairs gives the posted nerve on each chart. -/
theorem openTests_at (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    (Functor.curry.obj (b₀)).obj (C i) = (T₀).posted.obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun t v θ => ?_
  exact (openTests_simplex p N i θ).trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- The entire chart diagram agrees, including changes of chart. -/
theorem openTests_posted (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    charts f ⋙ Functor.curry.obj (openTests f p N) = (reference f p N).posted := by
  refine CategoryTheory.Functor.ext (openTests_at p N) fun i j a =>
    NatTrans.ext (funext fun t => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact (openTests_chart p N a t).trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
