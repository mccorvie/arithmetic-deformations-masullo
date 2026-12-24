module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Etale
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Localization
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Model

/-!
# Pasting at cohomology of the generic period sheaf

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The two maps into the
same cohomology group have opposite orientations in β. Their construction
and naturality are separate from their invertibility. The data below do
not establish that the two input maps are the canonical comparison maps.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega AOmega.InvertMu
open ProperBeta IntegralEtale
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Base(N))

local notation "T" => Localization.Away (PeriodData.μ d)
local notation "W" => PeriodData.W d
local notation "U" => Functor.mapDerivedCategory
  (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "H(" n ")" => DerivedCategory.homologyFunctor (ModuleCat T : Type 2) (n : ℤ)

local instance pasteLaurent : Algebra L(N) T := d.toTp.toAlgebra
local instance pastePadic : Algebra ℤ_[p.val] T := (padicScalars d).toAlgebra

/-- A fixed presentation of the analytic fibre and the finite comparison at each level. -/
structure AnalyticData (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime] where
  cover : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)), IsProper g →
    SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))
  finite : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (h : IsProper g) (n : ℕ),
    FiniteComparison p g (cover g h) n

variable (a : AnalyticData N p)

/-- The exact sources of the two arrows still needed on the given integral model.
The second arrow lands in completed constants, before the fixed Witt sheaf map. -/
structure Maps (s : Smooth g) (h : IsProper g) where
  q : (U).obj (completedDW d (siteD g s)) ⟶ formalSections (cyclo d) (model d g h)
  scalar : ∀ n : ℕ, (T ⊗[ℤ_[p.val]] analyticModule p g (a.cover g h) n (a.finite g h n)) →ₗ[T]
    (localized d n).obj (constantSections d (model d g h))

/-- The common target on the generic fibre. -/
@[expose] def periodH (h : IsProper g) (n : ℕ) : ModuleCat.{1} T :=
  (localized d n).obj (genericSections d (model d g h))

namespace Maps

variable {d g a}

/-- The map induced by q-to-AΩ followed by the formal décalage comparison. -/
def qMap {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (n : ℕ) : (localized d n).obj ((U).obj (completedDW d (siteD g s))) →ₗ[T]
    periodH d g h n :=
  ((H(n)).map ((invertMuLarge d).map m.q ≫ (formalIso d (model d g h)).hom)).hom

/-- The map of BMS 5.7 on cohomology, given the map into completed constants. -/
def bmsMap {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (n : ℕ) :
    (T ⊗[ℤ_[p.val]] analyticModule p g (a.cover g h) n (a.finite g h n)) →ₗ[T] periodH d g h n :=
  ((H(n)).map (constantsMap d (model d g h))).hom ∘ₗ m.scalar n

/-- Dependence on the two inputs, before either map is inverted. -/
theorem qMap_apply {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (n : ℕ) (x : _) :
    m.qMap n x =
      (H(n)).map ((invertMuLarge d).map m.q ≫ (formalIso d (model d g h)).hom) x := by rfl

/-- Evaluation first passes to the completed constant Witt module. -/
theorem bmsMap_apply {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (n : ℕ) (x : _) :
    m.bmsMap n x = (H(n)).map (constantsMap d (model d g h)) (m.scalar n x) := by rfl

/-- Invertibility of the integral q map suffices on the left. -/
theorem qMap_bijective {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (hq : IsIso m.q) (n : ℕ) : Function.Bijective (m.qMap n) :=
  ((H(n)).mapIso ((invertMuLarge d).mapIso (@asIso _ _ _ _ m.q hq) ≪≫
    formalIso d (model d g h))).toLinearEquiv.bijective

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The composite in the direction
from the q site to the actual integral étale module. -/
def comparison {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (hq : IsIso m.q) (n : ℕ) (hb : Function.Bijective (m.bmsMap n)) :
    (T ⊗[L(N)] QY g s n) ≃ₗ[T] (T ⊗[ℤ_[p.val]] etaleCohomology p g n) :=
  coefficientLeg d g s h n ≪≫ₗ LinearEquiv.ofBijective _ (m.qMap_bijective hq n) ≪≫ₗ
    (LinearEquiv.ofBijective _ hb).symm ≪≫ₗ
    ((analyticEquiv p g (a.cover g h) n (a.finite g h n)).baseChange ℤ_[p.val] T _ _).symm

/-- Characterize the composite before cancelling the maps out of constants. -/
theorem comparison_spec {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (hq : IsIso m.q) (n : ℕ) (hb : Function.Bijective (m.bmsMap n))
    (x : T ⊗[L(N)] QY g s n) :
    m.bmsMap n ((analyticEquiv p g (a.cover g h) n (a.finite g h n)).baseChange ℤ_[p.val] T _ _
      (m.comparison hq n hb x)) = m.qMap n (coefficientLeg d g s h n x) := by
  let e := LinearEquiv.ofBijective _ hb
  let b := (analyticEquiv p g (a.cover g h) n (a.finite g h n)).baseChange ℤ_[p.val] T _ _
  let z := m.qMap n (coefficientLeg d g s h n x)
  exact (congrArg e (b.apply_symm_apply (e.symm z))).trans (e.apply_symm_apply z)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Evaluate the inverse
comparison on a class of the derived étale limit. The same finite Artin
comparison supplies finiteness for the Milnor edge isomorphism. -/
theorem comparison_derived {s : Smooth g} {h : IsProper g} (m : Maps d g a s h)
    (hq : IsIso m.q) (n : ℕ) (hb : Function.Bijective (m.bmsMap n))
    (A : EtaleComparison.ArtinFiniteComparison p) (t : T)
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p g).obj) :
    m.qMap n (coefficientLeg d g s h n ((m.comparison hq n hb).symm
      (t ⊗ₜ[ℤ_[p.val]] derivedLimitEquiv p g n A s h x))) =
    m.bmsMap n (t ⊗ₜ[ℤ_[p.val]] fromDerived p g (a.cover g h) n (a.finite g h n) A s h x) := by
  rw [← m.comparison_spec hq n hb, LinearEquiv.apply_symm_apply,
    LinearEquiv.baseChange_tmul, fromDerived_apply]

end Maps

/-- The two natural arrows with values in the generic period cohomology.
Each square concerns forward maps, before any invertibility assumption. -/
structure NaturalMaps where
  app : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g), Maps d g a s h
  pull : ∀ {X Y : Over Base(N)} (_s : Smooth X.hom) (_t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (n : ℕ) (_ : X ⟶ Y),
      periodH d Y.hom hY n →ₗ[T] periodH d X.hom hX n
  q_natural : ∀ {X Y : Over Base(N)} (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (n : ℕ) (f : X ⟶ Y) (x : _),
    (app X.hom s hX).qMap n
      ((localized d n).map ((U).map (completedDWPullback d s t f)) x) =
      pull s t hX hY n f ((app Y.hom t hY).qMap n x)
  bms_natural : ∀ {X Y : Over Base(N)} (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (n : ℕ) (f : X ⟶ Y) (x : _),
    (app X.hom s hX).bmsMap n ((analyticMap p (a.cover X.hom hX) (a.cover Y.hom hY)
      n (a.finite X.hom hX n) (a.finite Y.hom hY n) f).baseChange T x) =
      pull s t hX hY n f ((app Y.hom t hY).bmsMap n x)

namespace NaturalMaps

variable {d a} (m : NaturalMaps d a)

/-- Invertibility of the completed q-to-formal-sections map. -/
@[expose] def QIso : Prop :=
  ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g), IsIso (m.app g s h).q

/-- Invertibility of the full constants-to-period map after inverting μ. -/
@[expose] def BMSIso : Prop :=
  ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) (n : ℕ),
    Function.Bijective ((m.app g s h).bmsMap n)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Paste both natural
squares and cancel the two invertible comparisons on the étale side. -/
def assemble (hq : m.QIso) (hb : m.BMSIso) : Comparison d where
  beta g s h n := (m.app g s h).comparison (hq g s h) n (hb g s h n)
  natural {X Y} s t hX hY n f := by
    let u := analyticEquiv p X.hom (a.cover X.hom hX) n (a.finite X.hom hX n)
    let v := analyticEquiv p Y.hom (a.cover Y.hom hY) n (a.finite Y.hom hY n)
    let w := analyticMap p (a.cover X.hom hX) (a.cover Y.hom hY)
      n (a.finite X.hom hX n) (a.finite Y.hom hY n) f
    have hw : u.toLinearMap ∘ₗ etalePullback p n f = w ∘ₗ v.toLinearMap :=
      LinearMap.ext fun x => (analyticEquiv_natural p _ _ _ _ _ f x).symm
    have hw' := congrArg (LinearMap.baseChange T) hw
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hw'
    apply LinearMap.ext
    intro x
    apply (u.baseChange ℤ_[p.val] T _ _).injective
    apply (hb X.hom s hX n).1
    let y := (m.app Y.hom t hY).comparison (hq Y.hom t hY) n (hb Y.hom t hY n) x
    have hx := (m.app X.hom s hX).comparison_spec (hq X.hom s hX) n (hb X.hom s hX n)
      ((fQStar s t n f).baseChange T x)
    have hy := (m.app Y.hom t hY).comparison_spec (hq Y.hom t hY) n (hb Y.hom t hY n) x
    have k := coefficientLeg_natural d s t hX hY n f x
    have l := m.q_natural s t hX hY n f (coefficientLeg d Y.hom t hY n x)
    have r := m.bms_natural s t hX hY n f (v.baseChange ℤ_[p.val] T _ _ y)
    exact hx.trans ((congrArg ((m.app X.hom s hX).qMap n) k).trans (l.trans
      ((congrArg (m.pull s t hX hY n f) hy.symm).trans (r.symm.trans
        (congrArg ((m.app X.hom s hX).bmsMap n) (LinearMap.congr_fun hw' y).symm)))))

/-- Component formula for the assembled natural family. -/
theorem assemble_beta (hq : m.QIso) (hb : m.BMSIso) (s : Smooth g) (h : IsProper g) (n : ℕ) :
    (m.assemble hq hb).beta g s h n =
      (m.app g s h).comparison (hq g s h) n (hb g s h n) := by rfl

end NaturalMaps

end Masullo.Complete.BettiLattices.ProperBetaMaster
