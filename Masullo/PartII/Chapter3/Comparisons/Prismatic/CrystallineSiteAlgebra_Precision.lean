module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Derived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Rows

/-!
# Finite precision and the canonical crystalline comparison

Paper: Complete II.3.8.2.1, pp. 208–209. The underlying tower of the
commutative algebras has the actual transition and projection maps of
the small crystalline sites. These maps realize the specified reductions
of the marked family at every positive precision.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.ChartThickening CrystallineTower.Marked
open CrystallineTower.Coherent CrystallineTower.Finite
attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
open Masullo.ADIV.CompletedSupplements
open CrystallineTower.SiteTower CrystallineTower.CechClosureAbelian
open CrystallineTower.Marked.MarkedFamily
open Masullo.ADIV.SmallModel CrystallineCoefficientAlgebras
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] uliftCategory
open DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

section

private theorem paste_legs {C : Type*} [Category* C] {X Y Y₀ Z Z₀ P : C}
    {g : X ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z₀} {c : Z ⟶ Z₀} {d : Z₀ ⟶ P}
    {e : Y₀ ≅ Y} {w : Y₀ ⟶ P} (h : g ≫ b = a ≫ c) (k : e.hom ≫ b ≫ d = w) :
    a ≫ c ≫ d = (g ≫ e.inv) ≫ w := by
  rw [← k, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← h, Category.assoc]

end

section

private theorem paste_precision {C : Type*} [Category* C] {A B V D E G : C}
    {a : A ⟶ B} {b : B ⟶ V} {c : V ⟶ D} {d : A ⟶ E} {e : E ⟶ D}
    (h : a ≫ b ≫ c = d ≫ e) (f : D ⟶ G) :
    a ≫ b ≫ c ≫ f = d ≫ e ≫ f := by
  rw [← Category.assoc d, ← h, Category.assoc, Category.assoc]

end

variable {A : Type} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "PD" => completedPDAlgebras p N f
local notation "T" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "V" => values p N f

local notation "Sc" => CommRingCat.of S
local notation "U" => algebraToDerived Sc
local notation "rep" => smallReplacement Index S
local notation "W" => moduleDiagram Index S
local notation "L" => sections p N f
local notation "F" => largeLimit Index S
local notation "J" => standardChartResolution p N f
local notation "R" => standardFibreResolution p N f
local notation "O" => crystallineSections p γ special (Ideal.mem_span_singleton_self _)

open CrystallineTower.Evaluation
local notation "A₁" => underlying ℕᵒᵖ (ModuleCat S : Type 2)

/-- Realization on the coherent tower of affine sections. -/
@[expose] def finiteRow (n : ℕ) :
    (raise S).obj ((U).obj (.mk (finiteAlgebra p N f n))) ≅
      ((A₁).obj (coherentSections (J))).obj (op n) :=
  row (J) (D := (V).obj (op n)) ((valueModules p N f).symm.app (op n))
    (InjectiveResolution.of _) (InjectiveResolution.of _)

theorem finiteRow_transition (n : ℕ) :
    (raise S).map ((U).map (homMk (restrict p N f n))) ≫ (finiteRow p N f n).hom =
      (finiteRow p N f (n+1)).hom ≫ ((A₁).obj (coherentSections (J))).map (stepDown n) :=
  row_transition (J) (stepDown n) ((V).map (stepDown n))
    ((valueModules p N f).symm.app (op (n+1))) ((valueModules p N f).symm.app (op n))
    ((valueModules p N f).inv.naturality (stepDown n))
    (InjectiveResolution.of _) (InjectiveResolution.of _)
    (InjectiveResolution.of _) (InjectiveResolution.of _)

theorem finiteRow_project (n : ℕ) (K : InjectiveResolution ((W).obj (L))) :
    (raise S).map ((U).map (homMk (project p N f n))) ≫ (finiteRow p N f n).hom =
      (realization (L) K).hom ≫ (derivedLimitComparison (F) (moduleCone p N f)
        (moduleCone_exact p N f) K (J)).hom ≫ towerLimitLeg (op n) (coherentPlus (J)) :=
  row_leg (J) n (projection p N f n) ((valueModules p N f).symm.app (op n))
    (moduleCone p N f) (moduleCone_exact p N f) rfl K
    (InjectiveResolution.of _) (InjectiveResolution.of _)

/-- The evaluation comparison of towers, viewed on the individual terms. -/
@[expose] def finiteTower :
    letI := crystallineBaseAlgebra p N
    (A₁).obj (coherentSections (J)) ≅ tower p γ special :=
  letI := crystallineBaseAlgebra p N
  (A₁).mapIso (Plus.ι.mapIso (crystallineTowerIso (J) (R))) ≪≫ siteSystemIso (R)

/-- The finite algebra computes the derived sections of the structure
sheaf on the site at precision n+1. -/
@[expose] def finiteUnderlying (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (raise S).obj ((U).obj (.mk (finiteAlgebra p N f n))) ≅ level p γ special n :=
  finiteRow p N f n ≪≫ (finiteTower p N f).app (op n)

/-- Restriction of algebras induces the actual transition map. -/
theorem restrict_underlying (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (restrict p N f n))) ≫ (finiteUnderlying p N f n).hom =
      (finiteUnderlying p N f (n+1)).hom ≫ transition p γ special n := by
  let := crystallineBaseAlgebra p N
  exact ((CommSq.mk (finiteRow_transition p N f n)).vert_comp
    (CommSq.mk (((finiteTower p N f).hom.naturality (stepDown n)).trans
      (congrArg ((finiteTower p N f).hom.app (op (n+1)) ≫ ·) (tower_step p γ special n))))).w

/-- The legs of the derived limit are the restriction maps to the finite sites. -/
theorem finiteTower_projection (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    towerLimitLeg (op n) (coherentPlus (J)) ≫ (finiteTower p N f).hom.app (op n) =
      (pdCrystallineIso (J) (R)).hom ≫ leg p γ special n := by
  let := crystallineBaseAlgebra p N
  have h := towerLimitLeg_naturality (op n) (crystallineTowerIso (J) (R)).hom
  have k := siteLimitIso_leg (R) n
  rw [← siteSystemIso_app (R) n] at k
  exact paste_legs h k

/-- The comparison of the limit with the site identifies every projection,
for an arbitrary resolution of the completed diagram of sheaf values. -/
theorem project_realization (n : ℕ) (K : InjectiveResolution ((W).obj (L))) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (project p N f n))) ≫ (finiteUnderlying p N f n).hom =
      (siteRealization p N f K).hom ≫ leg p γ special n := by
  let := crystallineBaseAlgebra p N
  let e := derivedLimitComparison (F) (moduleCone p N f) (moduleCone_exact p N f) K (J)
  have h := (finiteRow_project p N f n K).trans
    (Category.assoc (realization (L) K).hom e.hom _).symm
  have t := ((CommSq.mk h).vert_comp (CommSq.mk (finiteTower_projection p N f n))).w
  exact t.trans (congrArg (· ≫ leg p γ special n) (Category.assoc _ _ _))

/-- The algebra projection realizes the named crystalline restriction. -/
theorem project_underlying (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (project p N f n))) ≫ (finiteUnderlying p N f n).hom =
      (siteUnderlying p N f).hom ≫ leg p γ special n :=
  project_realization p N f n (InjectiveResolution.of _)

section Marked

variable {p N f} (M : MarkedFamily p N f) (K : InjectiveResolution M.fibreModules)
  (H : InjectiveResolution (completedModules p N f))

/-- The projection of the comparison to any precision agrees with the
projection of the named underlying isomorphism. -/
theorem siteEdge_precision (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (siteEdge p N f))) ≫
        (raise S).map ((U).map (homMk (project p N f n))) ≫ (finiteUnderlying p N f n).hom =
      (crystallineUnderlying M K H).hom ≫ leg p γ special n := by
  let := crystallineBaseAlgebra p N
  exact (congrArg ((raise S).map ((U).map (homMk (siteEdge p N f))) ≫ ·)
    (project_underlying p N f n)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ leg p γ special n) (siteEdge_underlying M K H)))

local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation "Charts" => chartEvaluation p N f

/-- Paper: Complete II.3.8.2.1, pp. 208–209. At every finite precision,
the algebraic comparison followed by evaluation gives the specified PD
reduction, independently of the extension of the evaluation map. -/
theorem marked_site_precision (n : ℕ)
    (Z : InjectiveResolution (M.quotientModules (n+1)))
    (P : InjectiveResolution (finitePDQuotientDiagram p N f (n+1)))
    {T₀ : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n T₀) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (markedEdge M))) ≫
      (raise S).map ((U).map (homMk (siteEdge p N f))) ≫
        (raise S).map ((U).map (homMk (project p N f n))) ≫ (finiteUnderlying p N f n).hom ≫
          (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
            (restrictedLevelIso (red (n+1)) T₀ P).hom =
      (markedUnderlying M K).hom ≫ M.sectionLeg n K Z ≫
        (ModuleCat.restrictScalars.{1} (red (n+1))).mapDerivedCategory.map
          (M.levelSectionIso n Z P).hom := by
  let := crystallineBaseAlgebra p N
  let H : InjectiveResolution (completedModules p N f) := InjectiveResolution.of _
  refine Eq.trans ?_ (markedEdge_precision M K H n Z P y)
  refine congrArg ((raise S).map ((U).map (homMk (markedEdge M))) ≫ ·) ?_
  exact paste_precision (siteEdge_precision M K H n) _

end Marked

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
