module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Tower
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Comparison
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Reaches

/-!
# The canonical map from the crystalline tower to the ordinary PD quotients

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `f : X → Spec (A/I)` and let `special` be its fibre modulo `p` over `S`. Let `E` be a diagram of
affine thickenings in the small crystalline site of `special`, indexed by the precisions, the
diagonal charts and the simplices, together with an identification of its tower of functions with
the tower of ordinary PD quotients (`ChartEvaluation`). For all resolutions `R` of the structure
sheaf and `J'` of the tower of PD quotients we construct the canonical map `siteMap J' R E` from
`fibreTower R` to `coherentPlus J'` in the derived category of towers.

* It is given by evaluation of sections at the thickenings. It does not depend on choices and it is
  compatible with changes of `R` and `J'`.
* Its level `siteMapLevel` is computed by an explicit strict map of complexes (`siteMapLevel_eq`).
* The map is an isomorphism if these strict maps are quasi-isomorphisms (`comparison`).

Scope: the diagram `E` is an argument. The statement that the strict maps are quasi-isomorphisms is
the comparison of crystalline cohomology with the Čech–Alexander complex at the precision `n+1`. It
is an explicit hypothesis of `comparison` and it is not proved here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Affine thickenings of the special fibre at all
precisions, on all diagonal charts and simplices, whose functions are the ordinary PD quotients. -/
structure ChartEvaluation where
  /-- The thickenings, functorial in the precision, the chart and the simplex. -/
  thickenings : letI := crystallineBaseAlgebra p N
    ℕᵒᵖ × Index ⥤ (GlobalCrystallineSituation.CrystallineThickening (site p γ special))ᵒᵖ
  /-- The thickenings are affine. -/
  affine : ∀ x, IsAffine (thickenings.obj x).unop.obj.thickening.target.scheme
  /-- The functions on the thickenings are the ordinary PD quotients. -/
  functionsIso : letI := crystallineBaseAlgebra p N
    (pdPrecision p N f).positiveTower ≅ functionTower thickenings

namespace ChartEvaluation

variable (E : ChartEvaluation p N f)

private theorem quotient_torsion (n : ℕ) (c : Index)
    (x : ((pdPrecision p N f).positiveTower.obj (op n)).obj c) :
    (p.val : S) ^ (n+1) • x = 0 := by
  have h : red (n+1) ((p.val : S) ^ (n+1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  let y : (PD (n+1)).obj c := x
  have e : red (n+1) ((p.val : S) ^ (n+1)) • y = 0 := by rw [h, zero_smul]
  exact e

/-- The thickenings at the precision `n+1` have arrows to objects of the finite site. -/
theorem reaches : letI := crystallineBaseAlgebra p N
    Reaches E.thickenings :=
  letI := crystallineBaseAlgebra p N
  reaches_of_iso E.functionsIso.symm quotient_torsion

end ChartEvaluation

variable (J' K' : InjectiveResolution (pdPrecision p N f).positiveTower)
  (R R' : FibreResolution p N f) (E : ChartEvaluation p N f)

section Map

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map in the derived category of towers
from the tower of the small crystalline site of the special fibre to the coherent derived sections
of the ordinary PD quotients. It evaluates sections at the affine thickenings of the charts. -/
@[expose] def siteMap : fibreTower R ⟶ coherentPlus J' :=
  letI := crystallineBaseAlgebra p N
  towerMap R E.functionsIso.inv J' E.affine E.reaches

/-- The isomorphism between the towers of two resolutions of the structure sheaf. -/
@[expose] def fibreChange : fibreTower R ≅ fibreTower R' :=
  letI := crystallineBaseAlgebra p N
  siteChange R R'

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map is compatible with a change of the
resolution of the structure sheaf. -/
theorem siteMap_change : (fibreChange R R').hom ≫ siteMap J' R' E = siteMap J' R E :=
  letI := crystallineBaseAlgebra p N
  towerMap_siteChange R R' E.functionsIso.inv J' E.affine E.reaches

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map is compatible with a change of the
resolution of the tower of PD quotients. -/
theorem siteMap_resolution :
    siteMap J' R E ≫ (towerValuePlusIso (largeLimit Index S) (Iso.refl _) J' K').hom =
      siteMap K' R E :=
  letI := crystallineBaseAlgebra p N
  towerMap_resolution R E.functionsIso.inv J' E.affine E.reaches K'

end Map

section Level

/-- The extensions, at the precision `n+1`, of the identification of the functions on the
thickenings with the PD quotients to the evaluated resolution of the structure sheaf and to the
resolution `L`. They are unique up to homotopy. -/
@[expose] def FibreExtension (n : ℕ)
    (L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))) : Type (u+1) :=
  letI := crystallineBaseAlgebra p N
  LevelExtension (P := pdPrecision p N f) E.functionsIso.inv n L

/-- Extensions exist. -/
theorem fibreExtension_nonempty (n : ℕ)
    (L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))) : Nonempty (FibreExtension E n L) :=
  letI := crystallineBaseAlgebra p N
  levelExtension_nonempty (P := pdPrecision p N f) E.functionsIso.inv n L E.affine

variable {E} in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Čech–Alexander map at the precision `n+1`, a
strict map of complexes of `S`-modules. A section over the finite crystalline site is restricted to
the thickenings of all charts and simplices. Then the extension `y` is applied, and the limit over
all charts and simplices is taken. -/
@[expose] def cechAlexander {n : ℕ}
    {L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension E n L) :
    letI := crystallineBaseAlgebra p N
    finiteComplex p γ special n ⟶
      ((largeLimit Index S).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.cochainComplex :=
  letI := crystallineBaseAlgebra p N
  precisionStrict (P := pdPrecision p N f) E.reaches y

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The level `n` of the canonical map is given by the
Čech–Alexander map at the precision `n+1`. All resolutions and the extension `y` are arbitrary. -/
theorem siteMapLevel_eq (n : ℕ) (H : InjectiveResolution (PD (n+1)))
    (L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))) (y : FibreExtension E n L) :
    letI := crystallineBaseAlgebra p N
    siteMapLevel J' R (siteMap J' R E) n H = (finiteComplexIso p γ special n).hom ≫
      Q.map (cechAlexander y) ≫ (restrictedLevelIso (red (n+1)) L H).hom :=
  letI := crystallineBaseAlgebra p N
  towerMap_precision (P := pdPrecision p N f) R E.functionsIso.inv J' n H L E.affine E.reaches y

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The level `n` of the canonical map is an isomorphism
if and only if the Čech–Alexander map at the precision `n+1` is a quasi-isomorphism. -/
theorem siteMapLevel_isIso_iff (n : ℕ) (H : InjectiveResolution (PD (n+1)))
    (L : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))) (y : FibreExtension E n L) :
    IsIso (siteMapLevel J' R (siteMap J' R E) n H) ↔ QuasiIso (cechAlexander y) :=
  letI := crystallineBaseAlgebra p N
  towerMap_precision_isIso_iff (P := pdPrecision p N f) R E.functionsIso.inv J' n H L
    E.affine E.reaches y

end Level

section Comparison

/-- If the Čech–Alexander maps are quasi-isomorphisms, then all levels of the canonical map are
isomorphisms. -/
theorem siteMapLevel_isIso
    (L : ∀ n : ℕ, InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1))))
    (y : ∀ n, FibreExtension E n (L n)) (H : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (h : ∀ n, QuasiIso (cechAlexander (y n))) (n : ℕ) :
    IsIso (siteMapLevel J' R (siteMap J' R E) n (H n)) :=
  (siteMapLevel_isIso_iff J' R E n (H n) (L n) (y n)).mpr (h n)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. If the Čech–Alexander maps at all precisions are
quasi-isomorphisms, for one choice of resolutions and extensions, then the canonical map of towers
is an isomorphism. -/
@[expose] def comparison
    (L : ∀ n : ℕ, InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1))))
    (y : ∀ n, FibreExtension E n (L n)) (H : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (h : ∀ n, QuasiIso (cechAlexander (y n))) : coherentPlus J' ≅ fibreTower R :=
  comparisonOfSiteMap J' R (siteMap J' R E) H (siteMapLevel_isIso J' R E L y H h)

/-- The inverse of this isomorphism is the canonical map. -/
theorem comparison_inv
    (L : ∀ n : ℕ, InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1))))
    (y : ∀ n, FibreExtension E n (L n)) (H : ∀ n : ℕ, InjectiveResolution (PD (n+1)))
    (h : ∀ n, QuasiIso (cechAlexander (y n))) :
    (comparison J' R E L y H h).inv = siteMap J' R E := rfl

end Comparison

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
