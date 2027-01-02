module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Model
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquareCommShift

/-!
# The completion unit modulo `p` on the sections of injective models

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(vi), p. 46. Let `M` be a sheaf of
modules on a site. We show that the map `completionUnit` from `M` to its derived `p`-completion becomes
invertible modulo `p` after every additive functor to modules is derived. If injective models of both sides
are chosen, then the same holds for the map of complexes which represents it.

* `completionUnit_derived`: the statement for derived functors.
* `model_modP`: the statement for a map of injective models.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Opposite ComplexShape
open Stacks.DerivedFunctor ModMuBypass FixedCech ProperPullback ConstantsArrow FormalLeg
open Masullo.ADIV.PrimeComparison.FiniteFixed
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (R : Type 1) [CommRing R]

/-- Paper: BMS Definition 5.4(vi), p. 46. The completion unit is invertible modulo `p` after applying the
right derived functor of an additive functor to modules. -/
theorem completionUnit_derived (G : Sheaf J (ModuleCat.{1} R) ⥤ ModuleCat.{1} R) [G.Additive] (p : ℕ)
    (M : Sheaf J (ModuleCat.{1} R)) :
    IsIso ((derivedReduction p).map ((totalRightDerived G).map (completionUnit J R p M))) := by
  have := completeTowerInjectives J R
  have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
  let V := totalRightDerived G ⋙ derivedReduction p
  change IsIso (V.map _)
  rw [← isIso_comp_right_iff _ (V.map (eqToHom (completeDerived_eq J R p M))),
    ← V.map_comp, completionUnit_factor]
  exact reduce_unit _ p M (toKoszul p M) (toKoszul_hom p M)

variable {J R}

/-- The values of an additive functor on a map of K-injective complexes are the values of its derived
functor. -/
private theorem value_square {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
    [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B] (G : A ⥤ B) [G.Additive]
    {I K : CochainComplex A ℤ} [I.IsKInjective] [K.IsKInjective] (w : I ⟶ K) :
    Q.map ((G.mapHomologicalComplex (up ℤ)).map w) ≫ (injectiveComputation G K).hom =
      (injectiveComputation G I).hom ≫ (totalRightDerived G).map (Q.map w) := by
  let β := (Functor.isoWhiskerLeft (G.mapHomologicalComplex (up ℤ))
    (DerivedCategory.quotientCompQhIso B)).symm
  let γ := Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (up ℤ)).symm
    (DerivedCategory.Qh (C := B))
  let δ := (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (up ℤ))
  have h₁ := β.hom.naturality w
  have h₂ := γ.hom.naturality w
  have h₃ := δ.naturality ((HomotopyCategory.quotient A (up ℤ)).map w)
  have h₄ := congrArg (totalRightDerived G).map ((DerivedCategory.quotientCompQhIso A).hom.naturality w)
  have h₄' := ((totalRightDerived G).map_comp _ _).symm.trans
    (h₄.trans ((totalRightDerived G).map_comp _ _))
  change _ ≫ β.hom.app K ≫ γ.hom.app K ≫ δ.app _ ≫ _ = (β.hom.app I ≫ γ.hom.app I ≫ δ.app _ ≫ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (β.hom.app I ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (γ.hom.app I ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (δ.app _ ≫ ·) h₄'

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(vi), p. 46. Let `u` be an injective
resolution of a sheaf `M`, and let `w` be a map from it to an injective model of an object `K`. Suppose that
`w` represents the completion unit, where `K` is identified with the derived `p`-completion of `M`. Then
every additive functor to modules takes `w` to a map which is invertible modulo `p`. -/
theorem model_modP (G : Sheaf J (ModuleCat.{1} R) ⥤ ModuleCat.{1} R) [G.Additive] (p : ℕ)
    (M : Sheaf J (ModuleCat.{1} R)) (N : InjectiveModel (completeDerived J R p M))
    {I : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ} (hI : I.IsKInjective)
    (u : (HomologicalComplex.single _ (up ℤ) 0).obj M ⟶ I) (hu : QuasiIso u) (w : I ⟶ N.complex)
    (h : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ Q.map u ≫ Q.map w ≫ N.iso.hom =
      completionUnit J R p M) :
    IsIso ((derivedReduction p).map (Q.map ((G.mapHomologicalComplex (up ℤ)).map w))) := by
  have := N.isKInjective
  let V := totalRightDerived G ⋙ derivedReduction p
  have hw : IsIso (V.map (Q.map w)) := by
    have hc : IsIso (V.map (completionUnit J R p M)) := completionUnit_derived J R G p M
    have hq : IsIso (Q.map u) := inferInstance
    rw [← h, V.map_comp, V.map_comp, V.map_comp] at hc
    have h₁ := (isIso_comp_left_iff (V.map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M)) _).mp hc
    have h₂ := (isIso_comp_left_iff (V.map (Q.map u)) _).mp h₁
    exact (isIso_comp_right_iff _ (V.map N.iso.hom)).mp h₂
  have e := congrArg (derivedReduction p).map (value_square G w)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [← isIso_comp_right_iff _ ((derivedReduction p).map (injectiveComputation G N.complex).hom), e]
  exact IsIso.comp_isIso' inferInstance hw

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
