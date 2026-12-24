module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge

/-!
# The analytic inverse limit and the actual integral étale module

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Take the inverse limit of the
analytification maps. Keep the finite projections to characterize scalar
multiplication, the map from the derived limit and geometric pullback.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open ProperBeta IntegralEtale

attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
local notation "π(" p "," g ")" => pullback.snd g (EtaleComparison.padicSpec p _)
local notation "An(" D "," n ")" => siteH (AnalyticEtale.topology (SchemeCover.space D)) n

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+}

section

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (D : SchemeCover π(p,g)) (n : ℕ)

/-- The compatible families on the actual analytic étale site. -/
@[expose] def families : AddSubgroup (∀ k, (An(D,n)).obj (coefficients p k)) where
  carrier := {y | ∀ k, (An(D,n)).map (reduce p k) (y (k + 1)) = y k}
  zero_mem' k := map_zero ((An(D,n)).map (reduce p k)).hom
  add_mem' {x y} hx hy k := by simp only [Pi.add_apply, map_add, hx k, hy k]
  neg_mem' {x} hx k := by simp only [Pi.neg_apply, map_neg, hx k]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Analytification at every precision. -/
def toAnalytic : etaleCohomology p g n →+ families p g D n where
  toFun x := ⟨fun k => algToAnEtale D k n (actualPi p g n k x), fun k => by
    exact (ConcreteCategory.congr_hom (algToAnEtale_reduce D k n)
      (actualPi p g n (k + 1) x)).symm.trans
        (congrArg (algToAnEtale D k n) (actualPi_reduce p g n k x))⟩
  map_zero' := Subtype.ext (funext fun k => (congrArg (algToAnEtale D k n)
    (map_zero (actualPi p g n k))).trans (map_zero (algToAnEtale D k n).hom))
  map_add' x y := Subtype.ext (funext fun k => (congrArg (algToAnEtale D k n)
    (map_add (actualPi p g n k) x y)).trans (map_add (algToAnEtale D k n).hom _ _))

/-- The precise finite-coefficient hypothesis used for analytification. -/
@[expose] def FiniteComparison : Prop := ∀ k, IsIso (algToAnEtale D k n)

theorem toAnalytic_bijective (h : FiniteComparison p g D n) :
    Function.Bijective (toAnalytic p g D n) := by
  let : ∀ k, IsIso (algToAnEtale D k n) := h
  have inj (k : ℕ) := (ConcreteCategory.bijective_of_isIso (algToAnEtale D k n)).1
  constructor
  · intro x y hxy
    exact actualPi_ext p g n fun k => inj k (congrArg (fun u : families p g D n => u.val k) hxy)
  · intro y
    choose x hx using fun k =>
      (ConcreteCategory.bijective_of_isIso (algToAnEtale D k n)).2 (y.val k)
    have hc (k : ℕ) : (etaleFunctor (padicFiber p g) n).map (reduce p k) (x (k + 1)) = x k := by
      apply inj k
      exact (ConcreteCategory.congr_hom (algToAnEtale_reduce D k n) (x (k+1))).trans
        ((congrArg ((An(D,n)).map (reduce p k)) (hx (k+1))).trans ((y.property k).trans (hx k).symm))
    exact ⟨ofCompatible p g n x hc, Subtype.ext (funext fun k => (congrArg (algToAnEtale D k n)
      (actualPi_ofCompatible p g n x hc k)).trans (hx k))⟩

private def addIso (h : FiniteComparison p g D n) :=
  AddEquiv.ofBijective (toAnalytic p g D n) (toAnalytic_bijective p g D n h)

/-- The analytic limit with the scalar action transported by analytification. -/
def analyticModule (h : FiniteComparison p g D n) : ModuleCat.{2} ℤ_[p.val] :=
  letI := (addIso p g D n h).symm.module ℤ_[p.val]
  ModuleCat.of ℤ_[p.val] (families p g D n)

/-- The integral étale comparison with the inverse limit of analytic cohomology. -/
def analyticEquiv (h : FiniteComparison p g D n) :
    etaleCohomology p g n ≃ₗ[ℤ_[p.val]] analyticModule p g D n h :=
  ((addIso p g D n h).symm.linearEquiv ℤ_[p.val]).symm

/-- Evaluation in the original finite analytic groups. -/
def analyticPi (h : FiniteComparison p g D n) (k : ℕ) :
    analyticModule p g D n h →+ (An(D,n)).obj (coefficients p k) where
  toFun y := (show families p g D n from y).val k
  map_zero' := rfl
  map_add' _ _ := rfl

theorem analyticPi_equiv (h : FiniteComparison p g D n) (k : ℕ) (x : etaleCohomology p g n) :
    analyticPi p g D n h k (analyticEquiv p g D n h x) = algToAnEtale D k n (actualPi p g n k x) :=
  by rfl

/-- The transported action is multiplication by the corresponding residue at every level. -/
theorem analyticPi_smul (h : FiniteComparison p g D n) (k : ℕ) (a : ℤ_[p.val]) (y : analyticModule p g D n h) :
    analyticPi p g D n h k (a • y) =
      (PadicInt.toZModPow k a).val • analyticPi p g D n h k y := by
  obtain ⟨x, rfl⟩ := (analyticEquiv p g D n h).surjective y
  let m := (PadicInt.toZModPow k a).val
  have he : scale p k a = scale p k (m : ℤ_[p.val]) := by
    unfold scale m
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [← map_smul, analyticPi_equiv, analyticPi_equiv, actualPi_smul, he, ← actualPi_smul,
    Nat.cast_smul_eq_nsmul, map_nsmul]
  exact map_nsmul (algToAnEtale D k n).hom _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. From cohomology of the
derived limit to the analytic compatible families by the Milnor edge map. -/
def fromDerived (h : FiniteComparison p g D n) (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (hp : IsProper g) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p g).obj ≃+
      analyticModule p g D n h :=
  (derivedLimitEquiv p g n A s hp).trans (analyticEquiv p g D n h).toAddEquiv

/-- The image of a derived class in analytic coordinates. -/
theorem fromDerived_apply (h : FiniteComparison p g D n) (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth g) (hp : IsProper g)
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p g).obj) :
    fromDerived p g D n h A s hp x =
      analyticEquiv p g D n h (derivedLimitEquiv p g n A s hp x) := by rfl

end

section

variable {X Y : Over Base(N)}
  (D : SchemeCover π(p,X.hom)) (E : SchemeCover π(p,Y.hom))
  (n : ℕ)

/-- Pullback in the analytic coordinates. -/
def analyticMap (hD : FiniteComparison p X.hom D n)
    (hE : FiniteComparison p Y.hom E n) (f : X ⟶ Y) :
    analyticModule p Y.hom E n hE →ₗ[ℤ_[p.val]] analyticModule p X.hom D n hD :=
  (analyticEquiv p X.hom D n hD).toLinearMap ∘ₗ etalePullback p n f ∘ₗ
    (analyticEquiv p Y.hom E n hE).symm.toLinearMap

theorem analyticEquiv_natural (hD : FiniteComparison p X.hom D n)
    (hE : FiniteComparison p Y.hom E n) (f : X ⟶ Y) (x : etaleCohomology p Y.hom n) :
    analyticMap p D E n hD hE f (analyticEquiv p Y.hom E n hE x) =
      analyticEquiv p X.hom D n hD (etalePullback p n f x) := by
  simp only [analyticMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- This is the geometric pullback along the analytification, on every finite quotient. -/
theorem analyticPi_map (hD : FiniteComparison p X.hom D n)
    (hE : FiniteComparison p Y.hom E n) (f : X ⟶ Y) (k : ℕ) (y : analyticModule p Y.hom E n hE) :
    analyticPi p X.hom D n hD k (analyticMap p D E n hD hE f y) =
      (analyticPullback D E (padicFiberMap p f)
        (Over.w ((Over.pullback (EtaleComparison.padicSpec p N)).map f)) n).app (coefficients p k)
        (analyticPi p Y.hom E n hE k y) := by
  obtain ⟨x, rfl⟩ := (analyticEquiv p Y.hom E n hE).surjective y
  rw [analyticEquiv_natural, analyticPi_equiv, analyticPi_equiv, actualPi_etalePullback]
  exact ConcreteCategory.congr_hom (algToAnEtale_natural D E (padicFiberMap p f)
    (Over.w ((Over.pullback (EtaleComparison.padicSpec p N)).map f)) k n) _

/-- Natural comparison of the derived limit and the actual finite analytic coordinates. -/
theorem fromDerived_natural (hD : FiniteComparison p X.hom D n)
    (hE : FiniteComparison p Y.hom E n) (f : X ⟶ Y) (A : EtaleComparison.ArtinFiniteComparison p)
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj (etaleMilnor p Y.hom).obj) :
    fromDerived p X.hom D n hD A s hX (derivedLimitPullback p n A s hX f x) =
      analyticMap p D E n hD hE f (fromDerived p Y.hom E n hE A t hY x) :=
  (congrArg (analyticEquiv p X.hom D n hD) (derivedLimitEquiv_natural p n A s t hX hY f x)).trans
    (analyticEquiv_natural p D E n hD hE f _).symm

end

end Masullo.Complete.BettiLattices.ProperBetaMaster
