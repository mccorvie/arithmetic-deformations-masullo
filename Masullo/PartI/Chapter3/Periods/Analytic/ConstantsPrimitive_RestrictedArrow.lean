module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RestrictedEquiv

/-!
# The restricted comparison is the specified map

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Pull the constants to the pro-étale site before applying the
coefficient map. Apply the scalar twist after this identification.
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


theorem restrictedEquiv_arrow (hf : f.Flat) {M : X} {L : Z} {N : Y}
    (j : M ⟶ (P).obj L) (v : L ⟶ (B).obj N) (a : M ⟶ (push S f).obj N)
    (ha : a = j ≫ (P).map v) (i : ℤ) (r : A)
    (x : (ordinaryGroups G i).obj M) :
    restrictedEquiv S f hf N i ((ordinaryGroups U i).map (v ≫ β(N,r))
      (ordinarySite P G π j i x)) =
      r • onConstants f (ordinarySections S f hf a i) x := by
  rw [Functor.map_comp, ModuleCat.comp_apply, restrictedEquiv_smul,
    onConstants_ordinary, underlyingArrow_eq, ha, ordinarySite_post]
  rfl

/-- Conversion from pro-étale classes of the constant sheaf to étale
classes when the given map induces an isomorphism. -/
@[expose] def constantsEquiv {M : X} {L : Z} (j : M ⟶ (P).obj L)
    (hj : ∀ i, IsIso (ordinarySite P G π j i)) (i : ℤ) :
    (ordinaryGroups U i).obj L ≃+ (ordinaryGroups G i).obj M :=
  (asIso (ordinarySite P G π j i)).symm.toLinearEquiv.toAddEquiv

theorem constantsEquiv_apply {M : X} {L : Z} (j : M ⟶ (P).obj L)
    (hj : ∀ i, IsIso (ordinarySite P G π j i)) (i : ℤ)
    (x : (ordinaryGroups G i).obj M) :
    constantsEquiv S j hj i (ordinarySite P G π j i x) = x :=
  ConcreteCategory.congr_hom (IsIso.hom_inv_id (ordinarySite P G π j i)) x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
