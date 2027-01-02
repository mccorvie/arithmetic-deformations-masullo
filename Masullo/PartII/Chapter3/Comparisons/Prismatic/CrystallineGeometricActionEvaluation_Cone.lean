module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Augmentation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose_Model

/-!
# Localizing the big section cone

Complete II.3.8.2.1, pp. 208–209. Evaluate the restricted big resolution on
all charts and precisions together. The inverse of the identification of
functions with PD quotients fixes the direction of the augmentation.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Evaluation

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

section Family

variable {S : Type u} [CommRing S] {p : Nat.Primes}
attribute [local instance] actionEvalPrime
variable
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  {γ : DividedPowers (Ideal.span {(p.val : S)})}
  {Y : Scheme.{u}} {special : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
  {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ special))ᵒᵖ} {σ : S →+* S}
  {D : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (e : D ≅ functionTower T)

local notation "Index" => C
local notation "F" => towerLift C S
local notation "V" => twist C σ
local notation "Z" => site p γ special
local notation "Res" => moduleRestrictι (Z)
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))
local notation "E" => Evaluation.evaluate T
local notation "aug" I:arg => familyAugmentation e I

section TwistExact

variable {C₁ : Type u} [SmallCategory C₁] {R : Type u} [CommRing R] (q : R →+* R)

private theorem whiskerLimits {B₁ : Type*} [Category* B₁] (H : B₁ ⥤ B₁)
    [HasFiniteLimits B₁] [PreservesFiniteLimits H] :
    PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      ((Functor.whiskeringRight C₁ _ _).obj H)) where
  preservesFiniteLimits _ _ _ := by infer_instance

private theorem whiskerColimits {B₁ : Type*} [Category* B₁] (H : B₁ ⥤ B₁)
    [HasFiniteColimits B₁] [PreservesFiniteColimits H] :
    PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      ((Functor.whiskeringRight C₁ _ _).obj H)) where
  preservesFiniteColimits _ _ _ := by infer_instance

private theorem actionLimits : PreservesFiniteLimits (twist.{u,u+1} C₁ q) := by
  have hx := ((Functor.exact_tfae (ModuleCat.restrictScalars.{u+1} q)).out 2 4).mp
    (ModuleCat.restrictScalars_map_exact q)
  have := hx.1
  exact whiskerLimits (C₁ := C₁) (ModuleCat.restrictScalars.{u+1} q)

private theorem actionColimits : PreservesFiniteColimits (twist.{u,u+1} C₁ q) := by
  have hx := ((Functor.exact_tfae (ModuleCat.restrictScalars.{u+1} q)).out 2 4).mp
    (ModuleCat.restrictScalars_map_exact q)
  have := hx.2
  exact whiskerColimits (C₁ := C₁) (ModuleCat.restrictScalars.{u+1} q)

end TwistExact

/-- Pointwise restriction of scalars preserves the evaluated quasi-isomorphism. -/
theorem familyAugmentation_twisted_quasiIso (q : S →+* S)
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M)) :
    QuasiIso ((mc (twist C q)).map (aug I₀)) := by
  have := actionLimits (C₁ := C) q
  have := actionColimits (C₁ := C) q
  have := familyAugmentation_quasiIso e hT I₀
  infer_instance

local notation "Δ" => doubleConstant (Index) S
local notation "sc" => scalars p γ special
local notation "Γ" => bigBaseModuleGlobalSections (Z) ⋙ ModuleCat.restrictScalars (sc)
local notation:max "bc" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (bigCone (T)) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)

/-- Localization of the evaluated augmentation. -/
@[expose] def familyAugmentationIso
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M)) :
    Q.obj ((mc (F)).obj ((single).obj (D))) ≅ Q.obj ((mc (Res ⋙ E)).obj I₀.cochainComplex) :=
  have := familyAugmentation_quasiIso e hT I₀
  asIso (Q.map (aug I₀))

/-- The big section cone with target the lifted positive PD diagram in degree zero. -/
@[expose] def familyBigCone
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M)) :
    Q.obj ((mc (Δ)).obj ((mc (Γ)).obj I₀.cochainComplex)) ⟶
      Q.obj ((mc (F)).obj ((single).obj (D))) :=
  Q.map (bc I₀) ≫ (familyAugmentationIso e hT I₀).inv

/-- The same augmentation after pointwise restriction of scalars. -/
@[expose] def familyTwistedAugmentationIso
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M)) :
    Q.obj ((mc (V)).obj ((mc (F)).obj ((single).obj (D)))) ≅
      Q.obj ((mc (V)).obj ((mc (Res ⋙ E)).obj I₀.cochainComplex)) :=
  have := familyAugmentation_twisted_quasiIso e σ hT I₀
  asIso (Q.map ((mc (V)).map (aug I₀)))

end Family

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
