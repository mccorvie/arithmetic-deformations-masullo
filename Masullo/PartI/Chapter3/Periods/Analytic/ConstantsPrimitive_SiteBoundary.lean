module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RestrictedArrow
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralTest

/-!
# The boundary test from exactness on the pro-étale site

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pull étale constants to the pro-étale site once. The compatible short
exact sequences there give the boundary test before and after scalar
extension.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


attribute [local instance] restrict_additive restrict_lex restrict_rex

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

local notation "G" => global S R
local notation "P" => directImage S R
local notation "U" => (directImage S R ⋙ global S R)
local notation "H" => (directImage S A ⋙ global S A)
local notation "X" => Sheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "Y" => Sheaf (ProEtaleSite S) (ModuleCat A : Type 2)
local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "B" => sheafCompose (ProEtaleSite S) W


local notation "Z" => Sheaf (ProEtaleSite S) (ModuleCat R : Type 2)
local notation "β(" N "," r ")" => CategoryTheory.Functor.map B ((r : A) • 𝟙 (N : Y))
local notation "π" => acyclic_projection (R := R) S


theorem site_boundary (hf : f.Flat) (p : ℕ) {M : X} {L : Z} {N : Y}
    (j : M ⟶ (P).obj L) (hj : ∀ i, IsIso (ordinarySite P G π j i))
    (v : L ⟶ (B).obj N) (a : M ⟶ (push S f).obj N) (ha : a = j ≫ (P).map v)
    (u : (B).obj N ⟶ (B).obj N) (r : ℕ → A)
    (hz : ∀ n, (v ≫ β(N,r n)) ≫ (u - β(N,r (n * (p-1)))) = 0)
    (he : ∀ n, (ShortComplex.mk _ _ (hz n)).ShortExact)
    (ha' : ∀ n m, (v ≫ β(N,r n)) ≫ β(N,r m) = v ≫ β(N,r (n+m)))
    (hb' : ∀ n m, (u - β(N,r (n * (p-1)))) ≫ β(N,r (m*p)) =
      β(N,r m) ≫ (u - β(N,r ((n+m) * (p-1))))) :
    integralTest p f (fun i => ordinarySections S f hf a i) (siteAction S f hf N u) r := by
  refine integralBoundary.of_equiv (constantsEquiv S j hj) (restrictedEquiv S f hf N)
    ?_ ?_ ?_ (ordinary_boundary U (fun n => v ≫ β(N,r n))
      (fun n => u - β(N,r (n * (p-1)))) (fun m => β(N,r (m*p))) (fun m => β(N,r m))
      hz he ha' hb')
  · intro i n x
    have := hj i
    obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso (ordinarySite P G π j i)).2 x
    dsimp only
    erw [constantsEquiv_apply S j hj i y]
    exact restrictedEquiv_arrow S f hf j v a ha i (r n) y
  · exact fun i n => restrictedEquiv_sub S f hf N i _ u
  · exact fun i m => restrictedEquiv_smul S f hf N i _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
