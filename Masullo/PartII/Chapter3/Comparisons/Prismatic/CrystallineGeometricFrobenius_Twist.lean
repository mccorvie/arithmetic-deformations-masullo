module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTransposeScalar_Maps

/-!
# Restricting the big crystalline cone along Frobenius

Complete II.3.8.2.1, p. 208. Restrict the roof given by evaluation and
the augmentation in the derived category of the full tower of diagrams.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits DerivedCategory Evaluation

universe u

attribute [local instance] HasDerivedCategory.standard

local notation:max "mc" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

section Localization

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (V : A ⥤ A) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

private theorem inverse_naturality {X Y : CochainComplex A ℤ}
    (a : X ⟶ Y) (i : Q.obj X ≅ Q.obj Y)
    (j : Q.obj ((mc V).obj X) ≅ Q.obj ((mc V).obj Y))
    (hi : i.hom = Q.map a) (hj : j.hom = Q.map ((mc V).map a)) :
    V.mapDerivedCategory.map i.inv ≫ V.mapDerivedCategoryFactors.hom.app X =
      V.mapDerivedCategoryFactors.hom.app Y ≫ j.inv := by
  rw [← cancel_mono j.hom, Category.assoc, Category.assoc, j.inv_hom_id]
  erw [Category.comp_id]
  rw [hj, ← Functor.mapDerivedCategoryFactors_hom_naturality,
    ← hi, ← Functor.map_comp_assoc, i.inv_hom_id, V.mapDerivedCategory.map_id]
  erw [Category.id_comp]

end Localization

section Twist

variable {C : Type u} [SmallCategory C] {S : Type u} [CommRing S] (q : S →+* S)
  {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S}
  {X : CochainComplex (ModuleCat.{u+1} S) ℤ}
  {Y : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} S) ℤ}

local notation "D" => doubleConstant C S
local notation "F" => towerLift C S
local notation "target" => Functor.obj (mc (F)) (Functor.obj (single) T)

private theorem scalarRoof (b : (mc (D)).obj X ⟶ Y) (a : target ⟶ Y)
    (i : Q.obj target ≅ Q.obj Y)
    (j : Q.obj ((mc (twist.{u,u+1} C q)).obj target) ≅ Q.obj ((mc (twist.{u,u+1} C q)).obj Y))
    (hi : i.hom = Q.map a) (hj : j.hom = Q.map ((mc (twist.{u,u+1} C q)).map a)) :
    scalarMap q (Z := Q.obj X) (T := T)
        ((D).mapDerivedCategoryFactors.hom.app X ≫ Q.map b ≫ i.inv) =
      (D).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.hom.app X) ≫
        (D).mapDerivedCategoryFactors.hom.app ((mc (ModuleCat.restrictScalars.{u+1} q)).obj X) ≫
          Q.map ((mc (twist.{u,u+1} C q)).map b) ≫ j.inv ≫ Q.map (singleTwistIso q T).hom := by
  unfold scalarMap
  rw [← Category.assoc _ (Q.map b), Functor.map_comp, scalarTarget_hom,
    Category.assoc, ← Category.assoc _ _ (Q.map (scalarSingle q T).hom),
    inverse_naturality (twist.{u,u+1} C q) a i j hi hj, Category.assoc,
    ← Category.assoc _ _ (j.inv ≫ _), ← Category.assoc _ _ (j.inv ≫ _),
    scalarSource_strict q b, Category.assoc, Category.assoc]
  -- Both single comparisons lift the same single-complex map.
  rfl

private theorem roof_square (b : (mc (D)).obj X ⟶ Y) (a : target ⟶ Y)
    (i : Q.obj target ≅ Q.obj Y)
    (j : Q.obj ((mc (twist.{u,u+1} C q)).obj target) ≅ Q.obj ((mc (twist.{u,u+1} C q)).obj Y))
    (hi : i.hom = Q.map a) (hj : j.hom = Q.map ((mc (twist.{u,u+1} C q)).map a))
    (k : X ⟶ (mc (ModuleCat.restrictScalars.{u+1} q)).obj X)
    (v : Q.obj target ⟶ Q.obj ((mc (F)).obj ((single).obj ((twist.{u,u} C q).obj T))))
    (h : (Q.map b ≫ i.inv) ≫ v =
      Q.map ((mc (D)).map k) ≫ Q.map ((mc (twist.{u,u+1} C q)).map b) ≫
        j.inv ≫ Q.map (singleTwistIso q T).hom) :
    ((D).mapDerivedCategoryFactors.hom.app X ≫ Q.map b ≫ i.inv) ≫ v =
      (D).mapDerivedCategory.map (Q.map k ≫
        (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategoryFactors.inv.app X) ≫
        scalarMap q (Z := Q.obj X) (T := T)
          ((D).mapDerivedCategoryFactors.hom.app X ≫ Q.map b ≫ i.inv) := by
  rw [Category.assoc, h, scalarRoof q b a i j hi hj, ← (D).mapDerivedCategory.map_comp_assoc,
    Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id (Q.map k), Functor.mapDerivedCategoryFactors_hom_naturality_assoc]

end Twist

open AlgebraicGeometry Crystalline Opposite
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Marked
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

attribute [local instance] crystallineBaseFactPrime
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

section Family

variable {S : Type u} [CommRing S] {p : Nat.Primes}
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  {γ : DividedPowers (Ideal.span {(p.val : S)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
  {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ} {σ : S →+* S}
  {D : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (e : D ≅ functionTower T)

local notation "Δ" => doubleConstant C S
local notation "F" => towerLift C S
local notation "Z" => site p γ g
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))
local notation "sc" => scalars p γ g
local notation "Γ" => bigBaseModuleGlobalSections (Z) ⋙ ModuleCat.restrictScalars (sc)
local notation:max "sec" I:arg => Functor.obj (mc (Γ)) (InjectiveResolution.cochainComplex I)
local notation:max "bc" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (bigCone T) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)

private theorem family_scalar
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme)
    (I₀ : InjectiveResolution (M)) (φ : D ⟶ (twist C σ).obj D)
    (k : sec I₀ ⟶ (mc (ModuleCat.restrictScalars σ)).obj (sec I₀))
    (h : familyBigCone e hT I₀ ≫ Q.map ((mc (F)).map ((single).map φ)) =
      Q.map ((mc (Δ)).map k) ≫ Q.map ((mc (twist C σ)).map (bc I₀)) ≫
        (familyTwistedAugmentationIso (σ := σ) e hT I₀).inv ≫ Q.map (singleTwistIso σ D).hom) :
    ((Δ).mapDerivedCategoryFactors.hom.app (sec I₀) ≫ familyBigCone e hT I₀) ≫
        Q.map ((mc (F)).map ((single).map φ)) =
      (Δ).mapDerivedCategory.map (Q.map k ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategoryFactors.inv.app (sec I₀)) ≫
      scalarMap σ (T := D) («Z» := Q.obj (sec I₀))
        ((Δ).mapDerivedCategoryFactors.hom.app (sec I₀) ≫ familyBigCone e hT I₀) :=
  roof_square (T := D) (X := sec I₀) σ (bc I₀) (familyAugmentation e I₀)
    (familyAugmentationIso e hT I₀) (familyTwistedAugmentationIso (σ := σ) e hT I₀)
    rfl rfl k (Q.map ((mc (F)).map ((single).map φ))) h

end Family

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "P" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "σ" => basePhi p N
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "D" => Coherent.PrecisionData.positiveTower (pdPrecision p N f)
local notation "F" => towerLift (Index) S
local notation "Z" => @site S _ p (crystallineBaseAlgebra p N) γ _ special
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))

local notation "L" => chartLiftFamily p N f
local notation "e" => ChartEvaluation.functionsIso (chartEvaluation p N f)
local notation "aff" => ChartEvaluation.affine (chartEvaluation p N f)
local notation "Δ" => doubleConstant (Index) S
local notation "sc" => scalars p γ special
local notation "Γ" => bigBaseModuleGlobalSections (Z) ⋙ ModuleCat.restrictScalars (sc)
local notation:max "sec" I:arg => Functor.obj (mc (Γ)) (InjectiveResolution.cochainComplex I)
local notation:max "cone" I:arg =>
  (NatTrans.app (Iso.hom (Functor.mapDerivedCategoryFactors (Δ))) (sec I) ≫
    familyBigCone (e) (aff) I)
local notation "Pb" => LiftFamily.pullback (L)

/-- Paper: Complete II.3.8.2.1, p. 208. For every comparison over the pullback
augmentation, the cone of big crystalline sections intertwines its action
with the PD Frobenius in the derived category of the entire tower. -/
theorem chartBigCone_scalar (I₀ : InjectiveResolution (M)) :
    letI := crystallineBaseAlgebra p N
    ∀ (τ : (mc (Pb)).obj I₀.cochainComplex ⟶ I₀.cochainComplex),
    (Pb).map I₀.inclusionZero ≫ τ.f 0 = I₀.inclusionZero →
    cone I₀ ≫ Q.map ((mc (F)).map ((single).map (pdPositivePhi p N f))) =
      (Δ).mapDerivedCategory.map (Q.map (sectionAction (L) I₀ I₀ τ) ≫
        (ModuleCat.restrictScalars.{u+1} (σ)).mapDerivedCategoryFactors.inv.app (sec I₀)) ≫
      scalarMap (σ) («T» := D) («Z» := Q.obj (sec I₀)) (cone I₀) := by
  let := crystallineBaseAlgebra p N
  intro τ hτ
  exact family_scalar (e) (aff) I₀ (pdPositivePhi p N f) (sectionAction (L) I₀ I₀ τ)
    (chartBigCone_square p N f I₀ τ hτ)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
