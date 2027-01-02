module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Semilinear
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_LimitComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Quotients
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Coherent derived sections of a tower of precisions

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `Fₘ` be diagrams on `C` of modules over `V/Iᵐ`, with semilinear changes of precision. They form
the tower `precisionTower I F` of diagrams of `V`-modules. We restrict it to the precisions
`m = n+1` and apply `largeLimit C V` to one resolution of the whole tower. The result
`coherentSections` is an object of the derived category of `ℕᵒᵖ`-diagrams of `V`-modules.

Its level `n` is the restriction to `V` of the derived sections of `Fₙ₊₁`, computed by any injective
resolution over `V/Iⁿ⁺¹`. The transitions are the semilinear maps `largeTransition`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory Marked Opposite
attribute [local instance] HasDerivedCategory.standard

universe u w

section Instances

variable (C : Type u) [SmallCategory C] (V : Type u) [CommRing V]

/-- Diagrams of modules on a small category have enough injectives. -/
instance diagram_enough : EnoughInjectives (C ⥤ ModuleCat.{u} V) :=
  CoefficientReduction.diagram_injectives C V

/-- Towers of diagrams of modules have enough injectives. -/
instance diagramTower_enough : EnoughInjectives (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V) :=
  letI : HasProductsOfShape ℕᵒᵖ (C ⥤ ModuleCat.{u} V) :=
    hasLimitsOfShape_of_equivalence (Discrete.equivalence equivToOpposite)
  diagram_enoughInjectives ℕᵒᵖ (C ⥤ ModuleCat.{u} V)

/-- Towers of modules in the next universe have enough injectives. -/
instance moduleTower_enough : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) :=
  letI : HasProductsOfShape ℕᵒᵖ (ModuleCat.{u+1} V) := ModuleCat.hasLimitsOfShape
  diagram_enoughInjectives ℕᵒᵖ (ModuleCat.{u+1} V)

/-- Towers of modules in the next universe have limits. -/
instance largeModule_towerLimits : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{u+1} V) :=
  ModuleCat.hasLimitsOfShape

/-- Countable products of modules in the next universe exist. -/
instance largeModule_products : HasProductsOfShape ℕ (ModuleCat.{u+1} V) :=
  ModuleCat.hasLimitsOfShape

end Instances

/-- The shift `n ↦ n+1` of precisions. A tower indexed by all `m ≥ 0` becomes the tower of its
positive precisions. -/
@[expose] def positive : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (Monotone.functor (f := fun n : ℕ => n+1) fun _ _ h => Nat.succ_le_succ h).op

variable {V : Type u} [CommRing V] (I : Ideal V) {C : Type u} [SmallCategory C]

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "red" m:arg => Ideal.Quotient.mk (I ^ m)
local notation:max "step" h:arg => Ideal.Quotient.factorPow I h

section Sections

variable {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}

/-- The derived sections over `C` of a tower of diagrams of `V`-modules, as an object of the derived
category of `ℕᵒᵖ`-diagrams of `V`-modules. One resolution of the whole tower is used. -/
@[expose] def coherentSections (J : InjectiveResolution T) :
    DerivedCategory (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) :=
  towerValue (largeLimit C V) J

end Sections

section Data

variable (C) in
/-- Diagrams on `C` of modules over the quotients `V/Iᵐ` with compatible semilinear changes of
precision. -/
structure PrecisionData where
  /-- The diagram at precision `m`. -/
  diagram (m : ℕ) : C ⥤ ModuleCat.{u} (V ⧸ I ^ m)
  /-- The change of precision. -/
  reduction {m n : ℕ} (h : n ≤ m) :
    diagram m ⟶ diagram n ⋙ ModuleCat.restrictScalars (Ideal.Quotient.factorPow I h)
  /-- The change of precision from `m` to `m` is the identity. -/
  reduction_refl (m : ℕ) (i : C) (z : (diagram m).obj i) : (reduction (le_refl m)).app i z = z
  /-- The changes of precision compose. -/
  reduction_trans {m n k : ℕ} (h : n ≤ m) (l : k ≤ n) (i : C) (z : (diagram m).obj i) :
    (reduction (l.trans h)).app i z = (reduction l).app i ((reduction h).app i z)

variable {I}

/-- The tower of diagrams of `V`-modules over all precisions. -/
@[expose] def PrecisionData.tower (F : PrecisionData I C) : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V :=
  precisionTower I F.diagram F.reduction F.reduction_refl F.reduction_trans

/-- The tower over the positive precisions. The level `n` has precision `n+1`. -/
@[expose] def PrecisionData.positiveTower (F : PrecisionData I C) : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V :=
  positive ⋙ F.tower

/-- The level `n` of the tower over the positive precisions. -/
theorem PrecisionData.positiveTower_obj (F : PrecisionData I C) (n : ℕ) :
    F.positiveTower.obj (op n) =
      F.diagram (n+1) ⋙ ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ (n+1))) := rfl

end Data

section Levels

variable {I} (F : PrecisionData I C) (J : InjectiveResolution F.positiveTower)

private def levelBase (n : ℕ) : InjectiveResolution (F.diagram (n+1) ⋙ U (red (n+1))) :=
  levelResolution (op n) J

/-- The level `n` of the coherent sections, for any resolution over `V/Iⁿ⁺¹`. It is the
composite of the evaluation of the strict tower and the comparison of `V` with `V/Iⁿ⁺¹`. -/
def coherentLevelIso (n : ℕ) (K : InjectiveResolution (F.diagram (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (coherentSections J)).obj (op n) ≅
      (res (red (n+1))).obj (largeSections K) :=
  towerValueLevelIso (largeLimit C V) (op n) J (levelBase F J n) ≪≫
    restrictedLevelIso (red (n+1)) (levelBase F J n) K

private theorem paste {B : Type*} [Category* B] {x x' y y' z z' : B} {a : x ⟶ x'} {e : x ⟶ y}
    {e' : x' ⟶ y'} {m : y ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z'} {n : z ⟶ z'} (h : a ≫ e' = e ≫ m)
    (l : m ≫ k' = k ≫ n) : a ≫ e' ≫ k' = (e ≫ k) ≫ n := by
  rw [← Category.assoc, h, Category.assoc, l, Category.assoc]

/-- The level can be computed through any resolution of the restricted diagram. -/
theorem coherentLevelIso_eq (n : ℕ) (K : InjectiveResolution (F.diagram (n+1)))
    (L : InjectiveResolution (F.diagram (n+1) ⋙ U (red (n+1)))) :
    (coherentLevelIso F J n K).hom =
      (towerValueLevelIso (largeLimit C V) (op n) J L).hom ≫
        (restrictedLevelIso (red (n+1)) L K).hom := by
  have h₁ := towerValueLevelIso_change (largeLimit C V) (op n) J (levelBase F J n) L
  have h₂ := restrictedLevelIso_change (red (n+1)) (levelBase F J n) L K
  exact (congrArg (_ ≫ ·) h₂).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (restrictedLevelIso (red (n+1)) L K).hom) h₁))

/-- The change of precision from `n+2` to `n+1` on derived sections, over `V`. -/
@[expose] def precisionTransition (n : ℕ) (K : InjectiveResolution (F.diagram (n+1+1)))
    (H : InjectiveResolution (F.diagram (n+1))) :
    (res (red (n+1+1))).obj (largeSections K) ⟶ (res (red (n+1))).obj (largeSections H) :=
  largeTransition (red (n+1+1)) (step (Nat.le_succ (n+1))) (F.reduction (Nat.le_succ (n+1))) K H

/-- The transition of the coherent sections is `largeTransition`. The resolutions at the two
precisions are arbitrary. -/
theorem coherentLevelIso_transition (n : ℕ) (K : InjectiveResolution (F.diagram (n+1+1)))
    (H : InjectiveResolution (F.diagram (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (coherentSections J)).map (stepDown n) ≫
        (coherentLevelIso F J n H).hom =
      (coherentLevelIso F J (n+1) K).hom ≫ precisionTransition F n K H :=
  paste (towerValueLevelIso_transition (largeLimit C V) (stepDown n) J
      (levelBase F J (n+1)) (levelBase F J n))
    (restrictedLevelIso_transition (red (n+1+1)) (step (Nat.le_succ (n+1)))
      (F.reduction (Nat.le_succ (n+1))) (levelBase F J (n+1)) (levelBase F J n) K H)

/-- The inverse system in the derived category of `V`-modules formed by the derived sections at all
precisions, each computed by its own resolution. -/
@[expose] def precisionSystem (K : ∀ n : ℕ, InjectiveResolution (F.diagram (n+1))) :
    ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} V) :=
  Functor.ofOpSequence (X := fun n => (res (red (n+1))).obj (largeSections (K n)))
    (fun n => precisionTransition F n (K (n+1)) (K n))

/-- The transitions of the inverse system. -/
theorem precisionSystem_map (K : ∀ n : ℕ, InjectiveResolution (F.diagram (n+1))) (n : ℕ) :
    (precisionSystem F K).map (stepDown n) = precisionTransition F n (K (n+1)) (K n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

private def coherentSystemMap (K : ∀ n : ℕ, InjectiveResolution (F.diagram (n+1))) :
    (underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (coherentSections J) ⟶ precisionSystem F K :=
  NatTrans.ofOpSequence (fun n => (coherentLevelIso F J n (K n)).hom) (fun n => by
    exact (coherentLevelIso_transition F J n (K (n+1)) (K n)).trans
      (congrArg ((coherentLevelIso F J (n+1) (K (n+1))).hom ≫ ·)
        (precisionSystem_map F K n).symm))

/-- The coherent sections have the inverse system of derived sections as their underlying diagram
in the derived category. -/
@[expose] def coherentSystemIso (K : ∀ n : ℕ, InjectiveResolution (F.diagram (n+1))) :
    (underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (coherentSections J) ≅ precisionSystem F K :=
  NatIso.ofComponents (fun n => coherentLevelIso F J n.unop (K n.unop))
    (fun g => by exact (coherentSystemMap F J K).naturality g)

/-- The components of the isomorphism are the identifications of the levels. -/
theorem coherentSystemIso_app (K : ∀ n : ℕ, InjectiveResolution (F.diagram (n+1))) (n : ℕ) :
    (coherentSystemIso F J K).hom.app (op n) = (coherentLevelIso F J n (K n)).hom := rfl

variable (F' : PrecisionData I C) (J' : InjectiveResolution F'.positiveTower)

/-- A map of towers which at the level `n` is the restriction of a map `g` over `V/Iⁿ⁺¹` induces
at this level the restriction of `largeMap`, for any extension of `g` to the resolutions. -/
theorem coherentLevelIso_natural (a : F.positiveTower ⟶ F'.positiveTower)
    (n : ℕ) (g : F.diagram (n+1) ⟶ F'.diagram (n+1))
    (h : a.app (op n) = Functor.whiskerRight g (ModuleCat.restrictScalars (red (n+1))))
    {K : InjectiveResolution (F.diagram (n+1))} {K' : InjectiveResolution (F'.diagram (n+1))}
    (y : InjectiveResolution.Hom K K' g) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).map (towerValueMap (largeLimit C V) a J J')).app (op n) ≫
        (coherentLevelIso F' J' n K').hom =
      (coherentLevelIso F J n K).hom ≫ (res (red (n+1))).map (largeMap y) := by
  refine paste (towerValueLevelIso_natural (largeLimit C V) (op n) a J J'
    (levelBase F J n) (levelBase F' J' n)) ?_
  rw [h]
  exact restrictedLevelIso_natural (red (n+1)) (levelBase F J n) (levelBase F' J' n) y

end Levels

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
