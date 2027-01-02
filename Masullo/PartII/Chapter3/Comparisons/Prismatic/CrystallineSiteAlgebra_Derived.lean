module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Limit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Realization

/-!
# Derived sections of the crystalline structure sheaf

Paper: Complete II.3.8.2.1, pp. 208–209. Use all affine Čech–Alexander
thickenings of the finite sites and take the coherent inverse limit.
The comparison with the PD algebra is induced by evaluation of functions.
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
open DerivedCategory Masullo.Complete.EInfinity.DiscreteResolution
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

section

variable {I D : Type} [SmallCategory I] [CommRing D]
  {X Y Z : I ⥤ CommAlgCat.{0} D}

/-- The functorial edge on string totalizations of algebra diagrams. -/
@[expose] def onStrings (a : X ⟶ Y) :
    Edge (derivedAlgebra (strings X)) (derivedAlgebra (strings Y)) :=
  derivedMap ((smallReplacement I D).map a)

theorem onStrings_comp {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (w : a ≫ b = c) :
    Nonempty ((onStrings a).CompStruct (onStrings b) (onStrings c)) :=
  derivedMap_comp (((smallReplacement I D).map_comp a b).symm.trans
    (congrArg (smallReplacement I D).map w))

theorem onStrings_equiv (e : X ≅ Y) : (onStrings e.hom).IsEquivalence :=
  (derivedMap_isEquivalence_iff ((smallReplacement I D).map e.hom)).mpr
    ((smallTotal D).map_isIso ((smallReplacement I D).map e.hom))

end

section

private theorem compare_triangle {𝒞 : Type*} [Category* 𝒞] {A B C D E G X Y Z : 𝒞}
    {a : A ⟶ B} {b : B ⟶ C} (f : A ⟶ G) (t : G ⟶ D) (g : D ⟶ E) {w : E ⟶ C}
    {k : C ⟶ Y} {l : E ⟶ Y} (d : Y ⟶ Z) (m : X ≅ D) {u : X ⟶ Z}
    (h : a ≫ b = (f ≫ t ≫ g) ≫ w) (e : w ≫ k = l) (hc : u = m.hom ≫ (g ≫ l) ≫ d) :
    a ≫ b ≫ k ≫ d = (f ≫ t) ≫ m.inv ≫ u := by
  rw [← Category.assoc, h, hc, Iso.inv_hom_id_assoc, Category.assoc, ← Category.assoc w,
    e]
  simp only [Category.assoc]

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

/-- Paper: Complete II.3.8.2.1, p. 208. The derived commutative algebra of
the structure sheaf on the finite crystalline site at precision n+1,
computed on its affine Čech–Alexander diagram. -/
@[expose] def finiteAlgebra (n : ℕ) : (TotalLoc.derivedAlgebras Sc).obj _⦋0⦌ :=
  derivedAlgebra (strings ((V).obj (op n)))

/-- Restriction of crystalline functions to the next lower precision. -/
@[expose] def restrict (n : ℕ) :
    Edge (finiteAlgebra p N f (n+1)) (finiteAlgebra p N f n) :=
  onStrings ((V).map (stepDown n))

/-- Paper: Complete II.3.8.2.1, p. 208. Derived crystalline sections over S.
Their algebra structure is computed entirely from the structure sheaf. -/
@[expose] def siteAlgebra : (TotalLoc.derivedAlgebras Sc).obj _⦋0⦌ :=
  derivedAlgebra (strings (L))

/-- The projection of the diagram of sheaf values to one precision. -/
@[expose] def projection (n : ℕ) : L ⟶ (V).obj (op n) :=
  limit.π (V) (op n)

/-- The projection of crystalline functions to the finite site. -/
@[expose] def project (n : ℕ) : Edge (siteAlgebra p N f) (finiteAlgebra p N f n) :=
  onStrings (projection p N f n)

/-- The tower of actual restrictions has a limit in derived commutative
S-algebras. Its base is given by `towerCone_base` and its legs by
`towerCone_leg`, applied to `values p N f`. -/
theorem siteAlgebra_isLimit :
    IsLimitCone (towerCone (V)) ∧ Reindex.tip (towerCone (V)) = siteAlgebra p N f :=
  ⟨towerCone_limit (V) (fun n i => restriction_surjective p N f (stepDown n) i),
    towerCone_tip (V)⟩

/-- The finite algebra is itself the limit of the discrete string levels. -/
theorem finiteAlgebra_isLimit (n : ℕ) :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Sc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Sc (strings ((V).obj (op n))) ∧
        IsLimitCone c ∧ apex c = finiteAlgebra p N f n :=
  derivedAlgebra_isLimit (strings ((V).obj (op n)))

/-- The comparison of derived algebras from the chart model to site sections. -/
@[expose] def siteEdge : Edge (crystallineAlgebra p N f) (siteAlgebra p N f) :=
  onStrings (comparison p N f).hom

theorem siteEdge_isEquivalence : (siteEdge p N f).IsEquivalence :=
  onStrings_equiv (comparison p N f)

/-- The chart and site presentations are both limits of discrete
algebras. The map between their diagrams is the isomorphism induced
by evaluation on the finite thickenings. -/
theorem comparison_limits :
    (∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Sc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Sc (pdCochains p N f) ∧ IsLimitCone c ∧
        apex c = crystallineAlgebra p N f) ∧
    (∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Sc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Sc (strings (L)) ∧ IsLimitCone c ∧
        apex c = siteAlgebra p N f) ∧
    (siteEdge p N f).IsEquivalence :=
  ⟨crystallineAlgebra_isLimit p N f, derivedAlgebra_isLimit (strings (L)),
    siteEdge_isEquivalence p N f⟩

/-- The projected comparison is the totalization of the actual finite
evaluation, as a triangle of commutative derived algebras. -/
theorem siteEdge_project (n : ℕ) :
    Nonempty ((siteEdge p N f).CompStruct (project p N f n)
      (onStrings (evaluateRow p N f (op n)))) :=
  onStrings_comp (a := (comparison p N f).hom) (b := projection p N f n) (comparison_π p N f (op n))

/-- The finite projection factors through the next precision by restriction. -/
theorem project_restrict (n : ℕ) :
    Nonempty ((project p N f (n+1)).CompStruct (restrict p N f n) (project p N f n)) :=
  onStrings_comp (a := projection p N f (n+1)) (b := (V).map (stepDown n))
    (c := projection p N f n) (limit.w (V) (stepDown n))

/-- Underlying sections via the resolution of the sheaf values, the
coherent cone of their projections and inverse crystalline evaluation. -/
@[expose] def siteRealization (K : InjectiveResolution ((W).obj (L))) :
    letI := crystallineBaseAlgebra p N
    (raise S).obj ((U).obj (.mk (siteAlgebra p N f))) ≅ O :=
  realization (L) K ≪≫
    derivedLimitComparison (F) (moduleCone p N f) (moduleCone_exact p N f) K (J) ≪≫
      pdCrystallineIso (J) (R)

/-- Canonical realization using the standard resolution of the site diagram. -/
@[expose] def siteUnderlying :
    letI := crystallineBaseAlgebra p N
    (raise S).obj ((U).obj (.mk (siteAlgebra p N f))) ≅ O :=
  siteRealization p N f (InjectiveResolution.of _)

section Comparison

variable {p N f} (M : MarkedFamily p N f) (K : InjectiveResolution M.fibreModules)
  (H : InjectiveResolution (completedModules p N f))

/-- The comparison with the named map holds on the derived limit of the
whole tower, for every resolution and every marking. -/
theorem siteEdge_realization (Z : InjectiveResolution ((W).obj (L))) :
    (raise S).map ((U).map (homMk (siteEdge p N f))) ≫ (siteRealization p N f Z).hom =
      (crystallineUnderlying M K H).hom := by
  have h := realization_map (comparison p N f).hom H Z
  have e := limit_change (pdCone p N f) (moduleCone p N f)
    (pdCone_exact p N f) (moduleCone_exact p N f) ((W).map (comparison p N f).hom)
    (comparison_modules p N f) H Z (J)
  exact compare_triangle ((raise S).map (derivedUnderlying (pdCochains p N f)).hom)
    (pdSections H).hom (largeLimitIso H).inv (pdCrystallineIso (J) (R)).hom
    (M.sectionsCompletedIso K H) h e (canonicalCrystallineIso_completed M K H)

theorem siteEdge_underlying :
    (raise S).map ((U).map (homMk (siteEdge p N f))) ≫ (siteUnderlying p N f).hom =
      (crystallineUnderlying M K H).hom :=
  siteEdge_realization M K H _

end Comparison

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
