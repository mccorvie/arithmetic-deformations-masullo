module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Cone

/-!
# Frobenius and restriction on the localized cone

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
local notation:max "sg" F:arg =>
  HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

section Extension

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Abelian C₁] [Category* C₂] [Abelian C₂]
  [Category* C₃] [Abelian C₃] [HasDerivedCategory C₂]

private theorem restriction_commutes (R : C₁ ⥤ C₂) [R.Additive] {X : C₁}
    (I : InjectiveResolution X) (K : InjectiveResolution (R.obj X))
    (t : (mc R).obj I.cochainComplex ⟶ K.cochainComplex)
    (ht : R.map I.inclusionZero ≫ t.f 0 = K.inclusionZero) :
    ((sg R).inv.app X ≫ (mc R).map I.ι') ≫ t = K.ι' := by
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (R.obj X)).inv).mp
  rw [HomologicalComplex.comp_f, ← Category.assoc, mappedInclusionZero, ht]
  rfl

private theorem extends_square (U : C₁ ⥤ C₂) [U.Additive] (H : C₃ ⥤ C₂) [H.Additive]
    {X : C₁} {Y : C₃} (b : H.obj Y ≅ U.obj X)
    {Z : CochainComplex C₃ ℤ} (i : (single).obj Y ⟶ Z)
    (K : InjectiveResolution Y) (J : InjectiveResolution X)
    (t : Z ⟶ K.cochainComplex) (ht : i ≫ t = K.ι')
    (y : (mc H).obj K.cochainComplex ⟶ (mc U).obj J.cochainComplex)
    (hy : Extends (U := U) (E := H) K.toCochainComplexResolution b.hom J y) :
    Q.map ((sg U).hom.app X ≫ (single).map b.inv ≫ (sg H).inv.app Y ≫ (mc H).map i) ≫
      Q.map ((mc H).map t) ≫ Q.map y = Q.map ((mc U).map J.ι') := by
  obtain ⟨h⟩ := hy
  have eq : Q.map ((mc H).map K.ι' ≫ y) = Q.map (evaluatedUnit H U b.hom J) :=
    Q_map_eq_of_homotopy _ h
  rw [← Q.map_comp, ← Q.map_comp, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, ht, Q.map_comp, Q.map_comp ((single).map b.inv),
    Q.map_comp ((sg H).inv.app Y), eq, ← Q.map_comp, ← Q.map_comp, ← Q.map_comp]
  unfold evaluatedUnit
  simp only [CochainComplex.singleFunctor, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_map_assoc]

end Extension

section Paste

variable {C : Type*} [Category* C] {x y z w r s t : C}

private theorem localize_square {B₁ : Type*} [Category* B₁] (Q₁ : C ⥤ B₁)
    {b : x ⟶ y} {m : y ⟶ z} {u : x ⟶ w} {d : w ⟶ z} (h : b ≫ m = u ≫ d) :
    Q₁.map b ≫ Q₁.map m = Q₁.map u ≫ Q₁.map d := by
  rw [← Q₁.map_comp, h, Q₁.map_comp]

private theorem localize_action {B₁ : Type*} [Category* B₁] (Q₁ : C ⥤ B₁)
    {b : x ⟶ y} {m : y ⟶ z} {v : x ⟶ r} {k : r ⟶ w} {j : w ⟶ z}
    (h : b ≫ m = (v ≫ k) ≫ j) :
    Q₁.map b ≫ Q₁.map m = (Q₁.map v ≫ Q₁.map k) ≫ Q₁.map j := by
  rw [← Q₁.map_comp, h, Q₁.map_comp, Q₁.map_comp]

private theorem paste_action (b : x ⟶ y) (i : z ≅ y) (u : x ⟶ w) (d : w ⟶ r)
    (m : y ⟶ r) (j : s ≅ r) (v : z ⟶ t) (k : s ≅ t)
    (hb : b ≫ m = u ≫ d) (hi : i.hom ≫ m = (v ≫ k.inv) ≫ j.hom) :
    (b ≫ i.inv) ≫ v = u ≫ d ≫ j.inv ≫ k.hom := by
  have h : i.inv ≫ v = m ≫ j.inv ≫ k.hom := by
    rw [← cancel_epi i.hom, i.hom_inv_id_assoc, ← Category.assoc, hi,
      Category.assoc, j.hom_inv_id_assoc, Category.assoc, k.inv_hom_id, Category.comp_id]
  rw [Category.assoc, h, ← Category.assoc b, hb, Category.assoc]

private theorem paste_restriction (b : x ⟶ y) (i : z ≅ y) (u : x ⟶ w) (d : w ⟶ r)
    (m : y ⟶ r) (j : z ≅ s) (v : r ⟶ s)
    (hb : b ≫ m = u ≫ d) (hi : i.hom ≫ m ≫ v = j.hom) :
    b ≫ i.inv = u ≫ d ≫ v ≫ j.inv := by
  have h : i.inv = m ≫ v ≫ j.inv := by
    rw [← cancel_epi i.hom, i.hom_inv_id, ← Category.assoc m, ← Category.assoc,
      hi, j.hom_inv_id]
  rw [h, ← Category.assoc b, hb, Category.assoc]

end Paste

section Family

variable {S : Type u} [CommRing S] {p : Nat.Primes}
attribute [local instance] actionEvalPrime
variable
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  {γ : DividedPowers (Ideal.span {(p.val : S)})}
  {Y : Scheme.{u}} {special : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
  {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ special))ᵒᵖ} {σ : S →+* S}
  (L : LiftFamily T σ) {D : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (e : D ≅ functionTower T)
  (φ : D ⟶ (twist C σ).obj D)

local notation "Index" => C
local notation "F" => towerLift C S
local notation "V" => twist C σ
local notation "Sit" => geometricSituation p γ special σ L.dp L.modPrime
local notation "Z" => site p γ special
local notation "Res" => moduleRestrictι (Z)
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))
local notation "E" => Evaluation.evaluate T
local notation "a" => unitMap (T := T) e.inv
local notation "R₀" I:arg => InjectiveResolution.toCochainComplexResolution I

local notation "iU" => familyUnitIso e
local notation "Pb" => LiftFamily.pullback L

local notation "Δ" => doubleConstant (Index) S
local notation "sc" => scalars p γ special
local notation:max "bc" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (bigCone (T)) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)
local notation:max "sm" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (smallCone (T)) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)

/-- Paper: Complete II.3.8.2.1, p. 208. The geometric action on big sections
and the lifted single of the positive PD action agree under the big cone.
The right hand side uses the restricted cone and the single comparison. -/
theorem familyBigCone_square
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M))
    (hsq : (a) ≫ (F).map φ = (F).map (functionMap L) ≫ (V).map (a))
    (τ : (mc (Pb)).obj I₀.cochainComplex ⟶ I₀.cochainComplex)
    (hτ : (Pb).map I₀.inclusionZero ≫ τ.f 0 = I₀.inclusionZero) :
    familyBigCone e hT I₀ ≫ Q.map ((mc (F)).map ((single).map (φ))) =
      Q.map ((mc (Δ)).map (sectionAction (L) I₀ I₀ τ)) ≫
        Q.map ((mc (V)).map (bc I₀)) ≫ (familyTwistedAugmentationIso (σ := σ) e hT I₀).inv ≫
          Q.map (singleTwistIso σ D).hom := by
  exact paste_action (Q.map (bc I₀)) (familyAugmentationIso e hT I₀)
    (Q.map ((mc (Δ)).map (sectionAction (L) I₀ I₀ τ))) (Q.map ((mc (V)).map (bc I₀)))
    (Q.map (Geometric.towerMap (L) I₀.cochainComplex I₀.cochainComplex τ))
    (familyTwistedAugmentationIso (σ := σ) e hT I₀) (Q.map ((mc (F)).map ((single).map (φ))))
    (Q.mapIso (singleTwistIso σ D))
    (localize_square Q (towerMap_square (L) I₀ I₀ τ))
    (localize_action Q (familyAugmentation_square L e φ I₀ hsq τ hτ))

/-- Paper: Complete II.3.8.2.1, p. 208. Restriction to the small site, the
small cone and any extension of the family unit give the same derived map. -/
theorem familyBigCone_restriction
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M))
    (R : InjectiveResolution ((Res).obj (M)))
    (t : (mc (Res)).obj I₀.cochainComplex ⟶ R.cochainComplex)
    (ht : (Res).map I₀.inclusionZero ≫ t.f 0 = R.inclusionZero)
    (I : InjectiveResolution (D)) :
    ∀ (y : (mc (E)).obj R.cochainComplex ⟶ liftedComplex I),
    Extends (U := F) («E» := E) (R₀ R) (a) I y →
    familyBigCone e hT I₀ =
      Q.map ((mc (Δ)).map ((mc (ModuleCat.restrictScalars (sc))).map
        (restrictionMap (Sit) I₀ R t))) ≫
        Q.map (sm R) ≫ Q.map y ≫ (liftedUnit I).inv := by
  intro y hy
  exact paste_restriction (Q.map (bc I₀)) (familyAugmentationIso e hT I₀)
    (Q.map ((mc (Δ)).map ((mc (ModuleCat.restrictScalars (sc))).map
      (restrictionMap (Sit) I₀ R t)))) (Q.map (sm R))
    (Q.map ((mc (E)).map t)) (liftedUnit I) (Q.map y)
    (localize_square Q (restrictionMap_square (L) I₀ R t))
    (extends_square (F) (E) (iU) (restrictedAugmentation (R₀ I₀)) R I t
      (restriction_commutes (Res) I₀ R t ht) y hy)

end Family

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
