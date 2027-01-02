module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Forms
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Pairing

/-!
# The cup product on the Hodge–Tate cohomology sheaves

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). On the full formal étale site of the
Adams pullback, the cohomology sheaves of the Hodge–Tate complex carry a unique bilinear product
which on every induced chart `U_p^(1)` is the product `chartCup` of classes of derived sections.
That product is defined by cochains of Adams diagonals. Differential forms are used only to prove that on
induced charts every section of a cohomology sheaf is the image of a unique class.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite Simplicial
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup HodgeTateForms HomologicalComplex
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open SiteSquare CechCochains Masullo.Foundations.PrismaticSite.SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "HH" j:arg U:arg =>
  ModuleCat.carrier (Functor.obj (chartCohomology p N f j) (op (Functor.obj (Z) U)))

variable [Smooth f]

local notation "SH" j:arg V:arg =>
  ModuleCat.carrier (Functor.obj (ObjectProperty.FullSubcategory.obj (adamsCohomologySheaf p N f j))
    (op V))

attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

section Induced

variable (U : X.AffineEtale)

/-- On an induced chart the canonical map from the cohomology of derived sections to the sections of
the cohomology sheaf is an isomorphism. -/
theorem adamsToCohomologySheaf_isIso (j : ℕ) :
    IsIso ((adamsToCohomologySheaf p N f j).app (op ((Z).obj U))) := by
  have h : (adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U)) =
      (chartHodgeTate p N f j).hom.app (op U) ≫
        (adamsToCohomologySheaf p N f j).app (op ((Z).obj U)) :=
    (NatTrans.congr_app (adamsHodgeTateIso_restrict p N f j) (op U)).trans
      (formsToCohomologySheaf_app p N f j (op U))
  have h₁ : IsIso ((adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U))) :=
    (((sheafToPresheaf _ _).mapIso (adamsHodgeTateIso p N f j)).app (op ((Z).obj U))).isIso_hom
  have h₂ : IsIso ((chartHodgeTate p N f j).hom.app (op U) ≫
      (adamsToCohomologySheaf p N f j).app (op ((Z).obj U))) := h ▸ h₁
  exact IsIso.of_isIso_comp_left ((chartHodgeTate p N f j).hom.app (op U)) _

/-- The sections of the cohomology sheaf on an induced chart are the classes of derived sections. -/
@[expose] def sectionClassEquiv (j : ℕ) : HH j U ≃ₗ[C] SH j ((Z).obj U) :=
  (@asIso _ _ _ _ ((adamsToCohomologySheaf p N f j).app (op ((Z).obj U)))
    (adamsToCohomologySheaf_isIso p N f U j)).toLinearEquiv

theorem sectionClassEquiv_apply (j : ℕ) (x : HH j U) : sectionClassEquiv p N f U j x =
    (adamsToCohomologySheaf p N f j).app (op ((Z).obj U)) x := by rfl

/-- The product `chartCup`, read on sections of the cohomology sheaves. -/
@[expose] def inducedCup {i j n : ℕ} (h : i + j = n) :
    SH i ((Z).obj U) →ₗ[C] SH j ((Z).obj U) →ₗ[C] SH n ((Z).obj U) :=
  ((chartCup p N f U h).compl₁₂ (sectionClassEquiv p N f U i).symm.toLinearMap
    (sectionClassEquiv p N f U j).symm.toLinearMap).compr₂ (sectionClassEquiv p N f U n).toLinearMap

theorem inducedCup_apply {i j n : ℕ} (h : i + j = n) (x : HH i U) (y : HH j U) :
    inducedCup p N f U h (sectionClassEquiv p N f U i x) (sectionClassEquiv p N f U j y) =
      sectionClassEquiv p N f U n (chartCup p N f U h x y) :=
  congrArg₂ (fun a b => sectionClassEquiv p N f U n (chartCup p N f U h a b))
    ((sectionClassEquiv p N f U i).symm_apply_apply x)
    ((sectionClassEquiv p N f U j).symm_apply_apply y)

variable {U} in
theorem sectionClassEquiv_restrict {V : X.AffineEtale} (s : U ⟶ V) (j : ℕ) (x : HH j V) :
    (adamsCohomologySheaf p N f j).obj.map ((Z).map s).op (sectionClassEquiv p N f V j x) =
      sectionClassEquiv p N f U j ((chartCohomology p N f j).map ((Z).map s).op x) :=
  (ConcreteCategory.congr_hom ((adamsToCohomologySheaf p N f j).naturality ((Z).map s).op) x).symm

variable {U} in
theorem inducedCup_restrict {V : X.AffineEtale} (s : U ⟶ V) {i j n : ℕ} (h : i + j = n)
    (x : SH i ((Z).obj V)) (y : SH j ((Z).obj V)) :
    (adamsCohomologySheaf p N f n).obj.map ((Z).map s).op (inducedCup p N f V h x y) =
      inducedCup p N f U h ((adamsCohomologySheaf p N f i).obj.map ((Z).map s).op x)
        ((adamsCohomologySheaf p N f j).obj.map ((Z).map s).op y) := by
  obtain ⟨x, rfl⟩ := (sectionClassEquiv p N f V i).surjective x
  obtain ⟨y, rfl⟩ := (sectionClassEquiv p N f V j).surjective y
  refine (congrArg ((adamsCohomologySheaf p N f n).obj.map ((Z).map s).op)
    (inducedCup_apply p N f V h x y)).trans ?_
  refine (sectionClassEquiv_restrict p N f s n _).trans ?_
  refine (congrArg (sectionClassEquiv p N f U n) (chartCup_restrict p N f s h x y)).trans ?_
  refine (inducedCup_apply p N f U h _ _).symm.trans ?_
  exact congrArg₂ (fun a b => inducedCup p N f U h a b)
    (sectionClassEquiv_restrict p N f s i x).symm
    (sectionClassEquiv_restrict p N f s j y).symm

end Induced

section Sheaf

variable {i j n : ℕ}

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. There is exactly one bilinear product
`Hⁱ × Hʲ → Hⁱ⁺ʲ` of the cohomology sheaves of the Hodge–Tate complex which on classes of derived
sections over every induced chart is the cup product `chartCup`. -/
theorem adamsCup_existsUnique (h : i + j = n) :
    ∃! β : pairs (adamsCohomologySheaf p N f i).obj (adamsCohomologySheaf p N f j).obj ⟶
        (adamsCohomologySheaf p N f n).obj,
      ∀ (U : X.AffineEtale) (x : HH i U) (y : HH j U),
        pairing β ((Z).obj U) ((adamsToCohomologySheaf p N f i).app (op ((Z).obj U)) x)
            ((adamsToCohomologySheaf p N f j).app (op ((Z).obj U)) y) =
          (adamsToCohomologySheaf p N f n).app (op ((Z).obj U)) (chartCup p N f U h x y) := by
  obtain ⟨β, hβ, hu⟩ := dense_pairing (Z) (adamsCohomologySheaf p N f n)
    (fun U => inducedCup p N f U h) (fun U V s x y => inducedCup_restrict p N f s h x y)
  refine ⟨β, fun U x y => (hβ U _ _).trans (inducedCup_apply p N f U h x y), fun γ hγ => ?_⟩
  refine hu γ fun U x y => ?_
  obtain ⟨x, rfl⟩ := (sectionClassEquiv p N f U i).surjective x
  obtain ⟨y, rfl⟩ := (sectionClassEquiv p N f U j).surjective y
  exact (hγ U x y).trans (inducedCup_apply p N f U h x y).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The cup product of the cohomology sheaves of
the Hodge–Tate complex, on the full formal étale site of the Adams pullback. -/
def adamsCup (h : i + j = n) :
    pairs (adamsCohomologySheaf p N f i).obj (adamsCohomologySheaf p N f j).obj ⟶
      (adamsCohomologySheaf p N f n).obj :=
  (adamsCup_existsUnique p N f h).choose

/-- On an induced chart the product of sheaves is the cup product of classes. -/
theorem adamsCup_classes (h : i + j = n) (U : X.AffineEtale) (x : HH i U) (y : HH j U) :
    pairing (adamsCup p N f h) ((Z).obj U)
        ((adamsToCohomologySheaf p N f i).app (op ((Z).obj U)) x)
        ((adamsToCohomologySheaf p N f j).app (op ((Z).obj U)) y) =
      (adamsToCohomologySheaf p N f n).app (op ((Z).obj U)) (chartCup p N f U h x y) :=
  (adamsCup_existsUnique p N f h).choose_spec.1 U x y

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The cup product on induced charts respects
restriction along every map of formal étale charts, also if the map is not induced from `X`. -/
theorem chartCup_restrict_formal (h : i + j = n) {U V : X.AffineEtale}
    (s : (Z).obj U ⟶ (Z).obj V) (x : HH i V) (y : HH j V) :
    (chartCohomology p N f n).map s.op (chartCup p N f V h x y) =
      chartCup p N f U h ((chartCohomology p N f i).map s.op x)
        ((chartCohomology p N f j).map s.op y) := by
  have e (k : ℕ) (z : HH k V) : (adamsCohomologySheaf p N f k).obj.map s.op
      (sectionClassEquiv p N f V k z) =
        sectionClassEquiv p N f U k ((chartCohomology p N f k).map s.op z) :=
    (ConcreteCategory.congr_hom ((adamsToCohomologySheaf p N f k).naturality s.op) z).symm
  refine (sectionClassEquiv p N f U n).injective ?_
  refine (e n _).symm.trans ?_
  refine (congrArg ((adamsCohomologySheaf p N f n).obj.map s.op)
    (adamsCup_classes p N f h V x y)).symm.trans ?_
  refine (pairing_restrict (adamsCup p N f h) s _ _).trans ?_
  refine Eq.trans ?_ (adamsCup_classes p N f h U _ _)
  exact congrArg₂ (fun a b => pairing (adamsCup p N f h) ((Z).obj U) a b) (e i x) (e j y)

end Sheaf

end Masullo.ADIV.PrimeComparison.HodgeTateChart
