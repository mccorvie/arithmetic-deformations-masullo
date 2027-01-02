module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Model
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Sections

/-!
# The tower of the small crystalline site in the derived category of towers

Complete, §II.3.8.2 and Theorem II.3.8.2.1, pp. 207–209.

Let `R` be an injective resolution of the structure sheaf on the small crystalline site `B` of `g`
over `D`. We restrict `R` to the subsites `Tₙ` on which `pⁿ⁺¹` vanishes and take sections. This is a
strict complex of towers of `D`-modules. It defines the object `siteTower R` of the bounded below
derived category of `ℕᵒᵖ`-diagrams of `D`-modules.

* The level `n` of `siteTower R` is the finite crystalline term `level p γ g n`, and the transitions
  are the maps `transition p γ g n` (`siteSystemIso`). They are restrictions.
* The derived limit of `siteTower R` is `crystallineSections` (`siteLimitIso`). The projections are
  the maps `leg p γ g n`, hence restrictions from `B` to `Tₙ`.
* Two resolutions give canonically isomorphic towers (`siteChange`). The identifications of the
  levels and of the derived limit respect this isomorphism.

The construction does not use Milnor triangles. Smoothness of `g` is not needed.

Scope: the comparison of `siteTower R` with the coherent sections of the PD quotients is not made
here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Stacks.SheafOfModules (uliftUnit)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance siteDerivedFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n
local notation "O" => crystallineSections p γ g (Ideal.mem_span_singleton_self _)
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "red" n:arg => Ideal.Quotient.mk (Ideal.span {(p.val : D)} ^ (n+1))
local notation:max "res" q:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars q)

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

/-- Injective resolutions of the structure sheaf on the small crystalline site, in the module
universe of the site. -/
@[expose] def SiteResolution : Type (u+2) :=
  CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (ModuleSheaf B) 0).obj
    (uliftUnit.{u+1} (structureSheaf B)))

variable {p γ g}

section Construction

/-- Paper: Complete §II.3.8.2, p. 207. The tower of derived sections over the finite crystalline
sites, as an object of the derived category of `ℕᵒᵖ`-diagrams of `D`-modules. In degree `q` and at
the level `n` the underlying complex consists of the sections of `R^q` over the thickenings on
which `pⁿ⁺¹` vanishes. -/
@[expose] def siteTower (R : SiteResolution p γ g) :
    DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} D) :=
  modelTower (X := levelSections p γ g) (restrictStep p γ g) R

/-- The tower is represented by the strict complex of sections over the finite sites of one
resolution. -/
theorem siteTower_strict (R : SiteResolution p γ g) :
    Plus.ι.obj (siteTower R) = Q.obj (strictTower p γ g R.cocomplex) := rfl

/-- The isomorphism between the towers of two resolutions. -/
@[expose] def siteChange (R R' : SiteResolution p γ g) : siteTower R ≅ siteTower R' :=
  modelChange (X := levelSections p γ g) (restrictStep p γ g) R R'

/-- Any map of resolutions over the identity, up to homotopy, induces this isomorphism. -/
theorem siteChange_eq (R R' : SiteResolution p γ g) (x : R.cocomplex ⟶ R'.cocomplex)
    (h : Nonempty (Homotopy (R.ι ≫ x) R'.ι)) :
    Plus.ι.map (siteChange R R').hom =
      Q.map ((mc (familyTower (X := levelSections p γ g) (restrictStep p γ g))).map x) :=
  modelChange_eq (X := levelSections p γ g) (restrictStep p γ g) R R' x h

/-- The change from a resolution to itself is the identity. -/
theorem siteChange_refl (R : SiteResolution p γ g) : siteChange R R = Iso.refl _ :=
  modelChange_refl (X := levelSections p γ g) (restrictStep p γ g) R

/-- Changes of resolutions compose. -/
theorem siteChange_trans (R R' R'' : SiteResolution p γ g) :
    siteChange R R' ≪≫ siteChange R' R'' = siteChange R R'' :=
  modelChange_trans (X := levelSections p γ g) (restrictStep p γ g) R R' R''

end Construction

section Levels

/-- Paper: Complete §II.3.8.2, p. 207. The level `n` of the tower is the finite crystalline term at
precision `n+1`. -/
@[expose] def siteLevelIso (R : SiteResolution p γ g) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).obj (Plus.ι.obj (siteTower R))).obj (op n) ≅
      level p γ g n :=
  modelLevelIso (X := levelSections p γ g) (restrictStep p γ g) (resolution p γ g)
    (finiteIso p γ g) R n

private theorem transition_eq (n : ℕ) : transition p γ g n = (finiteIso p γ g (n+1)).hom ≫
    Q.map (complexStep p γ g (resolution p γ g).cocomplex n) ≫ (finiteIso p γ g n).inv := by
  rw [complexStep_eq p γ g (resolution p γ g).cocomplex (resolution p γ g).injective n]
  rfl

/-- Paper: Complete §II.3.8.2, p. 207. The transitions of the tower are the restrictions
`transition`. -/
theorem siteLevelIso_transition (R : SiteResolution p γ g) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).obj (Plus.ι.obj (siteTower R))).map (stepDown n) ≫
        (siteLevelIso R n).hom = (siteLevelIso R (n+1)).hom ≫ transition p γ g n :=
  modelLevelIso_transition (X := levelSections p γ g) (restrictStep p γ g) (resolution p γ g)
    (finiteIso p γ g) (transition p γ g) transition_eq R n

/-- The identification of the levels does not depend on the resolution. -/
theorem siteLevelIso_change (R R' : SiteResolution p γ g) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).map (Plus.ι.map (siteChange R R').hom)).app (op n) ≫
        (siteLevelIso R' n).hom = (siteLevelIso R n).hom :=
  modelLevelIso_change (X := levelSections p γ g) (restrictStep p γ g) (resolution p γ g)
    (finiteIso p γ g) R R' n

/-- Paper: Complete §II.3.8.2, p. 207. The inverse system in the derived category of `D`-modules
which underlies the tower is the finite crystalline tower. -/
@[expose] def siteSystemIso (R : SiteResolution p γ g) :
    (underlying ℕᵒᵖ (ModuleCat.{u+1} D)).obj (Plus.ι.obj (siteTower R)) ≅ tower p γ g :=
  sequenceIso (U := level p γ g) (t := transition p γ g) (siteLevelIso R)
    (siteLevelIso_transition R)

/-- The components of this isomorphism. -/
theorem siteSystemIso_app (R : SiteResolution p γ g) (n : ℕ) :
    (siteSystemIso R).hom.app (op n) = (siteLevelIso R n).hom :=
  sequenceIso_app (U := level p γ g) (t := transition p γ g) (siteLevelIso R)
    (siteLevelIso_transition R) n

end Levels

section Limit

/-- Paper: Complete Equation (II.3.8.2.2), p. 207. The derived sections of the structure sheaf over
the small crystalline site are the derived limit of the tower of the finite sites. -/
def siteLimitIso (R : SiteResolution p γ g) :
    O ≅ Plus.ι.obj ((towerLimit (ModuleCat.{u+1} D)).obj (siteTower R)) :=
  modelLimitIso (restrictStep p γ g) (project p γ g) (resolution p γ g) (baseIso p γ g)
    (project_restrictStep p γ g) R (strictTower_surjective p γ g R.cocomplex R.injective)
    (strictLimitMap_isIso p γ g R.cocomplex R.injective)

/-- Paper: Complete §II.3.8.2, p. 207. The projection of the derived limit to the level `n` is the
restriction `leg` from the small crystalline site to the finite site. -/
theorem siteLimitIso_leg (R : SiteResolution p γ g) (n : ℕ) :
    (siteLimitIso R).hom ≫ towerLimitLeg (op n) (siteTower R) ≫ (siteLevelIso R n).hom =
      leg p γ g n :=
  modelLimitIso_leg (restrictStep p γ g) (project p γ g) (resolution p γ g) (baseIso p γ g)
    (finiteIso p γ g) (project_restrictStep p γ g) R
    (strictTower_surjective p γ g R.cocomplex R.injective)
    (strictLimitMap_isIso p γ g R.cocomplex R.injective) n

/-- The identification of the derived limit does not depend on the resolution. -/
theorem siteLimitIso_change (R R' : SiteResolution p γ g) :
    (siteLimitIso R).hom ≫ Plus.ι.map ((towerLimit (ModuleCat.{u+1} D)).map (siteChange R R').hom) =
      (siteLimitIso R').hom :=
  modelLimitIso_change (restrictStep p γ g) (project p γ g) (resolution p γ g) (baseIso p γ g)
    (project_restrictStep p γ g) R R'
    (strictTower_surjective p γ g R.cocomplex R.injective)
    (strictLimitMap_isIso p γ g R.cocomplex R.injective)
    (strictTower_surjective p γ g R'.cocomplex R'.injective)
    (strictLimitMap_isIso p γ g R'.cocomplex R'.injective)

/-- The finite-site limit comparison on a chosen resolution uses the base
identification and change of resolution before taking the strict limit. -/
theorem siteLimitIso_def (R : SiteResolution p γ g) : siteLimitIso R =
    modelLimitIso (restrictStep p γ g) (project p γ g) (resolution p γ g) (baseIso p γ g)
      (project_restrictStep p γ g) R (strictTower_surjective p γ g R.cocomplex R.injective)
      (strictLimitMap_isIso p γ g R.cocomplex R.injective) := by rfl

end Limit

section Quotients

/-- The level `n` of the tower as a complex over `D/pⁿ⁺¹`, with scalars restricted to `D`. -/
def siteQuotientIso (R : SiteResolution p γ g) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).obj (Plus.ι.obj (siteTower R))).obj (op n) ≅
      (res (red n)).obj (quotientLevel p γ g n) :=
  siteLevelIso R n ≪≫ levelIso p γ g n

/-- The transitions of the tower are the restrictions between the complexes over the quotients. -/
theorem siteQuotientIso_transition (R : SiteResolution p γ g) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).obj (Plus.ι.obj (siteTower R))).map (stepDown n) ≫
        (siteQuotientIso R n).hom = (siteQuotientIso R (n+1)).hom ≫ quotientTransition p γ g n := by
  have h := siteLevelIso_transition R n
  simp only [siteQuotientIso, quotientTransition, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

/-- Paper: Complete §II.3.8.2, p. 207. The reduction of the crystalline sections to precision `n+1`
is the projection of the derived limit of the tower. -/
theorem siteLimitIso_quotientLeg (R : SiteResolution p γ g) (n : ℕ) :
    (siteLimitIso R).hom ≫ towerLimitLeg (op n) (siteTower R) ≫ (siteQuotientIso R n).hom =
      quotientLeg p γ g n := by
  have h := congrArg (· ≫ (levelIso p γ g n).hom) (siteLimitIso_leg R n)
  refine Eq.trans ?_ h
  simp only [siteQuotientIso, Iso.trans_hom, Category.assoc]

/-- The reductions do not depend on the resolution. -/
theorem siteQuotientIso_change (R R' : SiteResolution p γ g) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).map (Plus.ι.map (siteChange R R').hom)).app (op n) ≫
        (siteQuotientIso R' n).hom = (siteQuotientIso R n).hom :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (levelIso p γ g n).hom) (siteLevelIso_change R R' n))

end Quotients

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
