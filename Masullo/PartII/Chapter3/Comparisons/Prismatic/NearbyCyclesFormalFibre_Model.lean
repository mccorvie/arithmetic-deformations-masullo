module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Marked

/-!
# Restricting the completed Frobenius fibre along a formal arrow

Complete, Theorem II.3.8.4.1, p. 211. We compare both legs of the integral
recovery diagram before reducing. Only the markings of the tests change.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FixedNatural FixedRecovery FiniteFixed Generic HomologicalComplex CochainComplex
attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns

universe u

local notation "N" => ComplexShape.up ℕ

section
variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    (F : C ⥤ B) [F.Additive] [F.PreservesHomology]
    {X : C} {Y : B} (c : Y ≅ F.obj X) (I : InjectiveResolution X)

/-- Transport a resolution through an exact functor preserving injectives,
using the given identification of the object being resolved. -/
@[expose] def transportResolution (inj : ∀ X, Injective X → Injective (F.obj X)) : InjectiveResolution Y where
  cocomplex := (F.mapHomologicalComplex N).obj I.cocomplex
  injective n := inj _ (I.injective n)
  ι := (single₀ _).map c.hom ≫ (singleMapHomologicalComplex F N 0).inv.app X ≫
    (F.mapHomologicalComplex N).map I.ι
  quasiIso := by
    have : IsIso ((single₀ B).map c.hom) := inferInstance
    infer_instance

theorem transportResolution_zero (inj : ∀ X, Injective X → Injective (F.obj X)) :
    (transportResolution F c I inj).ι.f 0 = c.hom ≫ F.map (I.ι.f 0) := by
  unfold transportResolution
  erw [comp_f, comp_f, single₀_map_f_zero]
  exact congrArg (c.hom ≫ ·) (id_comp _)

/-- Transport the lift with its strict augmentation equation. -/
@[expose] def transportLift (inj : ∀ X, Injective X → Injective (F.obj X))
    {v : X ⟶ X} {w : Y ⟶ Y}
    (l : InjectiveResolution.Hom I I v) (h : w ≫ c.hom = c.hom ≫ F.map v) :
    InjectiveResolution.Hom (transportResolution F c I inj) (transportResolution F c I inj) w where
  hom := (F.mapHomologicalComplex N).map l.hom
  ι_f_zero_comp_hom_f_zero := by
    have a := l.ι_f_zero_comp_hom_f_zero
    erw [single₀_map_f_zero] at a
    erw [transportResolution_zero, single₀_map_f_zero, assoc, ← F.map_comp, a, F.map_comp,
      ← assoc, ← h, assoc]
    rfl

end

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R) {e : P.obj.carrier}

local notation "U" => Functor.op (pullPerfect g)
local notation "J₁" => LiftConstants.testTopology p R
local notation "J₂" => LiftConstants.testTopology p S
local notation "M₁" => FixedRecovery.coefficients p R e
local notation "M₂" => FixedRecovery.coefficients p S e
local notation "a₁" => presheafToSheaf J₁
local notation "a₂" => presheafToSheaf J₂
local notation "η₁" => NatTrans.app (Adjunction.unit (sheafificationAdjunction J₁ _)) M₁
local notation "η₂" => NatTrans.app (Adjunction.unit (sheafificationAdjunction J₂ _)) M₂

/-- Completed Laurent coefficients ignore the change of marking. -/
theorem pullPerfect_coefficients : (U).op ⋙ M₁ = M₂ := rfl

/-- Frobenius is the same endomorphism after strict restriction. -/
theorem pullPerfect_operator :
    Functor.whiskerLeft (U).op (operator p R e) = operator p S e := rfl

variable [hcU : Functor.IsContinuous (pullPerfect g).op
    (LiftConstants.testTopology p S) (LiftConstants.testTopology p R)]

/-- Precompose sheaves of abelian groups on the perfect tests. -/
@[expose] def formalSheafRestriction : Sheaf J₁ AddCommGrpCat.{u+1} ⥤
    Sheaf J₂ AddCommGrpCat.{u+1} :=
  (pullPerfect g).op.sheafPushforwardContinuous AddCommGrpCat.{u+1} J₂ J₁

local notation "F" => formalSheafRestriction g

variable (c :
    (presheafToSheaf (LiftConstants.testTopology p S) AddCommGrpCat.{u+1}).obj
      (FixedRecovery.coefficients p S e) ≅
    (formalSheafRestriction g).obj
      ((presheafToSheaf (LiftConstants.testTopology p R) AddCommGrpCat.{u+1}).obj
        (FixedRecovery.coefficients p R e)))

/-- The unit equation alone forces equivariance of the sheafification comparison. -/
theorem pullPerfect_sheafOperator (hc : η₂ ≫ c.hom.hom = Functor.whiskerLeft (U).op η₁) :
    (a₂ AddCommGrpCat.{u+1}).map (operator p S e) ≫ c.hom =
      c.hom ≫ (F).map ((a₁ AddCommGrpCat.{u+1}).map (operator p R e)) := by
  let adj := sheafificationAdjunction J₂ AddCommGrpCat.{u+1}
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    ← assoc]
  erw [← adj.unit.naturality (operator p S e), assoc]
  change operator p S e ≫ η₂ ≫ c.hom.hom =
    η₂ ≫ c.hom.hom ≫ Functor.whiskerLeft (U).op ((a₁ AddCommGrpCat.{u+1}).map (operator p R e)).hom
  erw [← assoc η₂, hc]
  exact congrArg (Functor.whiskerLeft (U).op)
    ((sheafificationAdjunction J₁ AddCommGrpCat.{u+1}).unit.naturality (operator p R e))


section
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (u₀ : D ⥤ C)

private theorem family_naturality {X Y : Cᵒᵖ ⥤ AddCommGrpCat.{u+1}} (f : X ⟶ Y) :
    limMap f ≫ limit.pre Y u₀.op =
      limit.pre X u₀.op ≫ limMap (Functor.whiskerLeft u₀.op f) := by
  apply limit.hom_ext
  intro i
  erw [assoc, limit.pre_π, limMap_π, assoc, limMap_π, ← assoc, limit.pre_π]
  rfl

end

local notation "G₁" => ResidueFibre.sections p R
local notation "G₂" => ResidueFibre.sections p S

/-- The restriction of compatible families, before deriving. -/
@[expose] def formalFamilyMap : G₁ ⟶ (F) ⋙ G₂ where
  app X := limit.pre X.obj (U).op
  naturality X Y f := by
    exact family_naturality U f.hom

/-- Site inputs for transport. The comparison points from the associated
sheaf of the restricted presheaf to the restriction of the associated sheaf. -/
structure FormalFibreData where
  injective : ∀ X, Injective X → Injective ((F).obj X)
  comparison : (a₂ AddCommGrpCat.{u+1}).obj M₂ ≅
    (F).obj ((a₁ AddCommGrpCat.{u+1}).obj M₁)
  unit : η₂ ≫ comparison.hom.hom = Functor.whiskerLeft (U).op η₁

variable [(formalSheafRestriction g).Additive]
    [(formalSheafRestriction g).PreservesHomology]
    (H : FormalFibreData g (e := e)) (W : Model p R e)

/-- Restrict both columns of the model using exactly the same resolution. -/
@[expose] def formalFibreModel : Model p S e where
  I := transportResolution F H.comparison W.I H.injective
  v := transportLift F H.comparison W.I H.injective W.v
    (pullPerfect_sheafOperator g H.comparison H.unit)

local notation "Z" => formalFibreModel g H W

/-- The augmented degree zero term restricts strictly, including the unit
from the presheaf of completed coefficients. -/
theorem formalFibre_unit :
    (FixedRecovery.unit J₂ M₂ (Z).I).f 0 =
      Functor.whiskerLeft (U).op ((FixedRecovery.unit J₁ M₁ W.I).f 0) := by
  rw [unit_zero, unit_zero]
  erw [transportResolution_zero F H.comparison W.I H.injective]
  change η₂ ≫ H.comparison.hom.hom ≫ Functor.whiskerLeft (U).op (W.I.ι.f 0).hom = _
  exact (assoc η₂ H.comparison.hom.hom (Functor.whiskerLeft (U).op (W.I.ι.f 0).hom)).symm.trans
    (congrArg (· ≫ Functor.whiskerLeft (U).op (W.I.ι.f 0).hom) H.unit)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
