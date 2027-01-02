module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionResolution
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTransposeSite

/-!
# The cone of crystalline evaluation on a big resolution

Complete II.3.8.2.1, p. 208. Compare small resolutions before transposing
the inverse of crystalline evaluation. The same comparison from the big
site then works for both the evaluation and the geometric action.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Coherent Evaluation SiteTower Marked CechClosureAbelian
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Resolutions

variable {S : Type u} [CommRing S] {p : Nat.Primes}
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  {γ : DividedPowers (Ideal.span {(p.val : S)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}

private theorem removeLimit {C : Type*} [Category* C] {w x y z : C}
    (a : w ≅ x) (b : x ≅ y) (c : y ≅ z) :
    (c ≪≫ (a ≪≫ b ≪≫ c).symm).hom = b.inv ≫ a.inv := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

private theorem smallModelIso_eq (R : SiteResolution p γ g) :
    (smallModelIso R).hom =
      (compareIso (sections p γ g) R (resolution p γ g)).hom ≫
        (resolutionBaseIso p γ g).inv := by
  have h : baseIso p γ g = resolutionBaseIso p γ g := baseIso_def p γ g
  unfold smallModelIso
  rw [siteLimitIso_def, h]
  exact removeLimit (resolutionBaseIso p γ g)
    (compareIso (sections p γ g) (resolution p γ g) R) (siteDerivedIso R)

end Resolutions

section Naturality

private theorem changeLimit {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ B) (G : B ⥤ C) {x y z : A} {w : C}
    (a : w ⟶ G.obj (F.obj x)) (b : w ⟶ G.obj (F.obj y)) (c : x ⟶ y)
    (m : x ⟶ z) (n : y ⟶ z) (h : a ≫ G.map (F.map c) = b) (k : c ≫ n = m) :
    a ≫ G.map (F.map m) = b ≫ G.map (F.map n) := by
  rw [← h, ← k, F.map_comp, G.map_comp, Category.assoc]

private theorem precomposeCone {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    (D : A ⥤ B) [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D]
    {X Y : CochainComplex A ℤ} {Z : DerivedCategory A} {W : DerivedCategory B}
    (x : X ⟶ Y) (c c₁ : Q.obj Y ⟶ Z) (hc : c = c₁)
    (t : D.mapDerivedCategory.obj Z ⟶ W)
    (d : Q.obj ((mc D).obj X) ⟶ W) (a : Q.obj ((mc D).obj Y) ⟶ W)
    (ht : D.mapDerivedCategory.map c ≫ t = D.mapDerivedCategoryFactors.hom.app Y ≫ a)
    (hd : d = Q.map ((mc D).map x) ≫ a) :
    D.mapDerivedCategory.map (Q.map x ≫ c₁) ≫ t = D.mapDerivedCategoryFactors.hom.app X ≫ d := by
  rw [← hc, Functor.map_comp, Category.assoc, ht, hd,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc]

private theorem restriction_of_zero {A B : Type*} [Category* A] [Abelian A] [Category* B]
    [Abelian B] (P : A ⥤ B) [P.Additive] {X : A}
    (I : InjectiveResolution X) (R : InjectiveResolution (P.obj X))
    (t : (mc P).obj I.cochainComplex ⟶ R.cochainComplex)
    (ht : P.map I.inclusionZero ≫ t.f 0 = R.inclusionZero) :
    Nonempty (Homotopy (((P.mapCochainComplexSingleFunctor 0).inv.app X ≫
      (mc P).map I.ι') ≫ t) R.ι') := by
  refine ⟨Homotopy.ofEq ?_⟩
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (P.obj X)).inv).mp
  rw [HomologicalComplex.comp_f, ← Category.assoc]
  exact (congrArg (· ≫ t.f 0) (mappedInclusionZero P I)).trans ht

end Naturality

section Family

variable {S : Type u} [CommRing S] {p : Nat.Primes}
  [Algebra (DividedPowers.IntegersAtPrime p.val) S]
  {γ : DividedPowers (Ideal.span {(p.val : S)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
  {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ} {σ : S →+* S}
  (L : LiftFamily T σ) {D : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (e : D ≅ functionTower T)

local notation "Δ" => doubleConstant C S
local notation "F" => towerLift C S
local notation "Z" => site p γ g
local notation "Res" => moduleRestrictι (Z)
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))
local notation "sc" => scalars p γ g
local notation "Γ" => bigBaseModuleGlobalSections (Z) ⋙ ModuleCat.restrictScalars (sc)
local notation:max "sec" I:arg => Functor.obj (mc (Γ)) (InjectiveResolution.cochainComplex I)
local notation "Sit" => geometricSituation p γ g σ L.dp L.modPrime
local notation:max "sm" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (smallCone T) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)
local notation "O" => crystallineSections p γ g (Ideal.mem_span_singleton_self _)

-- This specializes the restriction calculation of `chartBigCone_restriction`
-- before inserting the chart data, keeping the naturality proof small.
private theorem family_transpose
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme)
    (I₀ : InjectiveResolution (M)) (R : InjectiveResolution ((Res).obj (M)))
    (t : (mc (Res)).obj I₀.cochainComplex ⟶ R.cochainComplex)
    (ht : (Res).map I₀.inclusionZero ≫ t.f 0 = R.inclusionZero)
    (I : InjectiveResolution D) (m : O ⟶ coherentLimit I)
    (hm : ∀ (y : (mc (evaluate T)).obj R.cochainComplex ⟶ liftedComplex I),
      Extends (U := F) (E := evaluate T) R.toCochainComplexResolution
        (unitMap (T := T) e.inv) I y →
      (Δ).mapDerivedCategory.map
          (smallModelIso (p := p) (γ := γ) (g := g) R.toCochainComplexResolution).hom ≫
          transpose I m =
        (Δ).mapDerivedCategoryFactors.hom.app ((mc (sections p γ g)).obj R.cochainComplex) ≫
          Q.map (sm R) ≫ Q.map y ≫ (liftedUnit I).inv) :
    (Δ).mapDerivedCategory.map (sectionComparison L I₀ R t) ≫ transpose I m =
      (Δ).mapDerivedCategoryFactors.hom.app (sec I₀) ≫ familyBigCone e hT I₀ := by
  let R₁ := R.toCochainComplexResolution
  obtain ⟨y, hy⟩ := extends_exists (E := evaluate T) (U := F) R₁
    (unitMap (T := T) e.inv) I (evaluate_quasiIso T hT R₁)
  have hc := smallModelIso_eq (p := p) (γ := γ) (g := g) R₁
  exact precomposeCone (Δ) (X := sec I₀) (Y := (mc (sections p γ g)).obj R.cochainComplex)
    ((mc (ModuleCat.restrictScalars (sc))).map (restrictionMap (Sit) I₀ R t))
    _ _ hc _ _ _ (hm y hy) (familyBigCone_restriction L e hT I₀ R t ht I y hy)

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
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "D" => Coherent.PrecisionData.positiveTower (pdPrecision p N f)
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
local notation "Res" => moduleRestrictι (Z)
local notation "R₀" => standardFibreResolution p N f

section Charts

private theorem inverse_change (I : InjectiveResolution (D)) (R : FibreResolution p N f) :
    (pdCrystallineIso I (R₀)).inv = (pdCrystallineIso I R).inv := by
  let := crystallineBaseAlgebra p N
  -- Both inverse tower maps are the chart maps by `crystallineTowerIso_inv`.
  exact changeLimit (towerLimit (ModuleCat.{u+1} S)) Plus.ι
    (siteLimitIso (p := p) («γ» := γ) (g := special) (R₀)).hom
    (siteLimitIso (p := p) («γ» := γ) (g := special) R).hom (fibreChange (R₀) R).hom
    (chartMap I (R₀)) (chartMap I R) (siteLimitIso_change (R₀) R)
    (siteMap_change I (R₀) R (chartEvaluation p N f))

/-- Choose one restriction comparison with the degree-zero identity for
evaluation and the homotopy for the geometric section comparison. -/
theorem exists_chartRestriction
    (I₀ : InjectiveResolution (M)) (R : InjectiveResolution ((Res).obj (M))) :
    letI := crystallineBaseAlgebra p N
    ∃ t : (mc (Res)).obj I₀.cochainComplex ⟶ R.cochainComplex,
      CompatibleRestriction (p := p) («γ» := γ) (g := special) I₀ R t ∧
        (Res).map I₀.inclusionZero ≫ t.f 0 = R.inclusionZero := by
  let := crystallineBaseAlgebra p N
  obtain ⟨t, _, ht⟩ := exists_restrictionComparison (chartSituation p N f) I₀ R
  exact ⟨t, restriction_of_zero (Res) I₀ R t ht, ht⟩

/-- Paper: Complete II.3.8.2.1, p. 208. The cone obtained by transposing
inverse crystalline evaluation and precomposing with the comparison on
sections is the cone evaluated on the big resolution. -/
theorem sectionComparison_transpose
    (I₀ : InjectiveResolution (M)) (R : InjectiveResolution ((Res).obj (M)))
    (t : (mc (Res)).obj I₀.cochainComplex ⟶ R.cochainComplex)
    (ht : (Res).map I₀.inclusionZero ≫ t.f 0 = R.inclusionZero)
    (I : InjectiveResolution (D)) :
    letI := crystallineBaseAlgebra p N
    (Δ).mapDerivedCategory.map (sectionComparison (L) I₀ R t) ≫
      transpose I (pdCrystallineIso I (R₀)).inv = cone I₀ := by
  let := crystallineBaseAlgebra p N
  let R₁ : FibreResolution p N f := R.toCochainComplexResolution
  rw [inverse_change p N f I R₁]
  exact family_transpose (L) (e) (aff) I₀ R t ht I (pdCrystallineIso I R₁).inv
    (transpose_pdCrystallineIso_inv I R₁)

end Charts

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
