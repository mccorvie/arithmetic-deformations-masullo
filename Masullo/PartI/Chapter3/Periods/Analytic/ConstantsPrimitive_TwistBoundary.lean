module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistComplex
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_SiteBoundary

/-!
# The boundary test from the integral twists

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two compatibility identities follow from the power law and
semilinearity. Only levelwise short exactness remains.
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


theorem restricted_smul_add (N : Y) (r : ℕ → A)
    (hr : ∀ a b, r (a + b) = r a * r b) (n m : ℕ) :
    β(N,r n) ≫ β(N,r m) = β(N,r (n + m)) := by
  rw [← Functor.map_comp, hr, Linear.smul_comp, Category.id_comp, mul_smul]

theorem twist_boundary (hf : f.Flat) (p : ℕ) [Fact p.Prime]
    {M : X} {L : Z} {N : Y}
    (j : M ⟶ (P).obj L) (hj : ∀ i, IsIso (ordinarySite P G π j i))
    (v : L ⟶ (B).obj N) (a : M ⟶ (push S f).obj N) (ha : a = j ≫ (P).map v)
    (u : (B).obj N ⟶ (B).obj N) (r : ℕ → A)
    (hr : ∀ a b, r (a + b) = r a * r b)
    (hv : v ≫ u = v) (hu : ∀ n, β(N,r n) ≫ u = u ≫ β(N,r (n * p)))
    (he : ∀ n (h : (v ≫ β(N,r n)) ≫ (u - β(N,r (n * (p-1)))) = 0),
      (ShortComplex.mk _ _ h).ShortExact) :
    integralTest p f (fun i => ordinarySections S f hf a i) (siteAction S f hf N u) r := by
  have h := restricted_smul_add S f N r hr
  let k (m : ℕ) := β(N,r m)
  have hz := twist_zero v u k p h hv hu
  have hb := twist_change u k p h hu
  have h₁ := twist_add v k h
  exact site_boundary S f hf p j hj v a ha u r
    hz (fun n => he n (hz n)) h₁ hb

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
