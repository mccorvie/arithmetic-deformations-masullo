module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Compatibility

/-!
# Reduction of the coefficients for the value of the fixed points

Complete, Theorem II.3.8.4.1, p. 211. The comparison `chartComparison` commutes with the reduction
from `pʳ⁺¹` to `pʳ` on both sides.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex
open ComplexShape (embeddingUpNat)

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal NearbyCech
open TauCeti

section Abstract

/-- A map of finite fibres commutes with reduction of the coefficients. -/
theorem fibreSquare_fibreStep {C : Type*} [Category* C] [Abelian C] {K L K' L' : CochainComplex C ℤ}
    {f : K ⟶ L} {g : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) (q M m : ℕ)
    (hm : M = m * q) :
    fibreSquare M a b h ≫ fibreStep q M m hm g = fibreStep q M m hm f ≫ fibreSquare m a b h := by
  subst hm
  exact fibreSquare_step q m a b h

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasCoproducts.{0} B] {P : A ⥤ C} [P.Additive] {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] {M : A} (E : C ⥤ B) [E.Additive] (u : T ⋙ P ⟶ P) (φ : M ⟶ T.obj M)
  (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
  {F : A ⥤ CochainComplex B ℤ} [F.Additive] (ε : (P ⋙ E) ⋙ single B (.up ℤ) 0 ⟶ F) (w : T ⋙ F ⟶ F)

/-- Evaluation followed by the left leg of the roof commutes with reduction of the coefficients. -/
theorem evaluated_step (h : ∀ X, ε.app (T.obj X) ≫ w.app X =
      (single B (.up ℤ) 0).map ((evalUntwist E u).app X) ≫ ε.app X) (q n m : ℕ) (hm : n = m * q) :
    (E.mapHomologicalComplex (.up ℤ)).map (fibreStep q n m hm _) ≫ fixedValue E u φ I J m ≫
        roofLeft ε (evalUntwist E u) w φ I J h m =
      (fixedValue E u φ I J n ≫ roofLeft ε (evalUntwist E u) w φ I J h n) ≫ fibreStep q n m hm _ := by
  subst hm
  have e₁ := fixedValue_step E u φ I J q m
  have e₂ := roofLeft_step ε (evalUntwist E u) w φ I J h q m
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) e₂.symm

end Abstract

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)
variable (V : AsSmall.{u+1} (Over X)) (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ)

/-- Reduction of the coefficients on the value of the presheaf of fixed points. -/
@[expose] def presheafStep (r : ℕ+) : presheafValue P X V (r + 1) ⟶ presheafValue P X V r :=
  ((evalAt P X V).mapHomologicalComplex (.up ℤ)).map (fixedPresheafStep P X r)

/-- Reduction of the coefficients on the fibre of `1 - ψ`. -/
@[expose] def cechFibreStep (r : ℕ+) : cechFibre P X V N (r + 1) ⟶ cechFibre P X V N r :=
  fibreStep p _ _ (pow_succ p r.val) _

/-- Reduction of the coefficients on the middle term of the roof. -/
@[expose] def middleStep (r : ℕ+) : chartMiddle P X V N (r + 1) ⟶ chartMiddle P X V N r :=
  fibreStep p _ _ (pow_succ p r.val) _

theorem chartLeft_step (r : ℕ+) : presheafStep P X V r ≫ chartLeft P X V N r =
    chartLeft P X V N (r + 1) ≫ middleStep P X V N r :=
  evaluated_step (evalAt P X V) (untwistFamilies X _ (denominators P) (liftedFrobenius P)
      (frob_denominators P)) (deltaOFrob P X) (InjectiveResolution.of (deltaO P X))
    (InjectiveResolution.of ((frobTwist P X).obj (deltaO P X))) (chartUnit P X V N)
    (chartAction P X V N) (chartUnit_action P X V N) p _ _ (pow_succ p r.val)

theorem chartRight_step (r : ℕ+) : cechFibreStep P X V N r ≫ chartRight P X V N r =
    chartRight P X V N (r + 1) ≫ middleStep P X V N r :=
  (fibreSquare_fibreStep _ _ (columnPair_square (chartAction P X V N) (deltaOFrob P X)
    (InjectiveResolution.of (deltaO P X)) (InjectiveResolution.of ((frobTwist P X).obj (deltaO P X))))
    p _ _ (pow_succ p r.val)).symm

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The comparison on charts commutes with reduction of
the coefficients from `pʳ⁺¹` to `pʳ`. -/
theorem chartComparison_step (hp : DeltaRing.IsPerfect p P.obj.carrier) (hN : IsNerve N) (r : ℕ+) :
    DerivedCategory.Q.map (presheafStep P X V r) ≫ (chartComparison P X hp V hN r).hom =
      (chartComparison P X hp V hN (r + 1)).hom ≫ DerivedCategory.Q.map (cechFibreStep P X V N r) :=
  roof_square DerivedCategory.Q (chartComparison_roof P X hp V hN (r + 1))
    (chartComparison_roof P X hp V hN r) (chartLeft_step P X V N r) (chartRight_step P X V N r)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_chartRight P X V (N := N) hp r))

/-- Restriction between charts commutes with reduction of the coefficients on the fibres. -/
theorem cechFibreRestriction_step {V V' : AsSmall.{u+1} (Over X)} (f : V' ⟶ V)
    {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
    {N' : SimplexCategory ⥤ (Site P (ULift.down V').left)ᵒᵖ} (α : N ⟶ N' ⋙ (siteMap f.down.left).op)
    (r : ℕ+) : cechFibreRestriction P X f α (r + 1) ≫ cechFibreStep P X V' N' r =
      cechFibreStep P X V N r ≫ cechFibreRestriction P X f α r :=
  fibreSquare_fibreStep _ _ (cechRestriction_square P X f α) p _ _ (pow_succ p r.val)

end Masullo.Foundations.PrismaticSite.NearbyRoof
