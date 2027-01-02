module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Tower
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCochains
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricAcyclic
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge

/-!
# Evaluating the geometric action on the positive PD tower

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

section Single

open HomologicalComplex

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Abelian C₁] [Category* C₂] [Abelian C₂]
  [Category* C₃] [Abelian C₃]

local notation:max "x0" X:arg => singleObjXSelf (ComplexShape.up ℤ) 0 X
private theorem augmentation_quasi (U : C₁ ⥤ C₂) [U.Additive]
    (H : C₃ ⥤ C₂) [H.Additive] {X : C₁} {Y : C₃} (b : H.obj Y ≅ U.obj X)
    {Z : CochainComplex C₃ ℤ} (i : (single).obj Y ⟶ Z) (h : QuasiIso ((mc H).map i)) :
    QuasiIso ((sg U).hom.app X ≫ (single).map b.inv ≫ (sg H).inv.app Y ≫ (mc H).map i) := by
  have : QuasiIso ((sg H).inv.app Y ≫ (mc H).map i) := quasiIso_comp _ _
  have : QuasiIso ((single).map b.inv ≫ (sg H).inv.app Y ≫ (mc H).map i) := quasiIso_comp _ _
  exact quasiIso_comp _ _

private theorem lifted_ext (U : C₁ ⥤ C₂) [U.Additive] {X : C₁}
    {Y : CochainComplex C₂ ℤ} {b c : (mc U).obj ((single).obj X) ⟶ Y}
    (h : U.map (x0 X).inv ≫ b.f 0 = U.map (x0 X).inv ≫ c.f 0) :
    b = c := by
  apply (cancel_epi ((sg U).inv.app X)).mp
  apply from_single_hom_ext
  rw [comp_f, comp_f, singleMapHomologicalComplex_inv_app_self,
    Category.assoc, Category.assoc, h]

/-- The degree-zero inclusion after applying the single comparison of an additive functor. -/
theorem mappedInclusionZero (R : C₁ ⥤ C₂) [R.Additive] {X : C₁}
    (I : InjectiveResolution X) :
    (x0 (R.obj X)).inv ≫ ((sg R).inv.app X ≫ (mc R).map I.ι').f 0 =
      R.map I.inclusionZero := by
  rw [comp_f, singleMapHomologicalComplex_inv_app_self, Category.assoc,
    Iso.inv_hom_id_assoc, Functor.mapHomologicalComplex_map_f, ← R.map_comp]
  rfl

private theorem augmentation_zero (U : C₁ ⥤ C₂) [U.Additive]
    (H : C₃ ⥤ C₂) [H.Additive] {X : C₁} {Y : C₃} (b : U.obj X ⟶ H.obj Y)
    {Z : CochainComplex C₃ ℤ} (i : (single).obj Y ⟶ Z) :
    U.map (x0 X).inv ≫
        ((sg U).hom.app X ≫ (single).map b ≫ (sg H).inv.app Y ≫ (mc H).map i).f 0 =
      b ≫ H.map ((x0 Y).inv ≫ i.f 0) := by
  simp only [CochainComplex.singleFunctor, comp_f, singleMapHomologicalComplex_hom_app_self,
    single_map_f_self, singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_map_assoc]

private theorem single_action_zero (U : C₁ ⥤ C₂) [U.Additive] (W₁ : C₁ ⥤ C₁)
    [W₁.Additive] {X : C₁} (b : X ⟶ W₁.obj X) :
    U.map (x0 X).inv ≫ ((mc U).map ((single).map b ≫ (sg W₁).inv.app X)).f 0 =
      U.map b ≫ U.map (W₁.map (x0 X).inv) := by
  rw [Functor.mapHomologicalComplex_map_f, ← U.map_comp, ← U.map_comp]
  simp only [CochainComplex.singleFunctor, comp_f, single_map_f_self,
    singleMapHomologicalComplex_inv_app_self, Category.assoc, Iso.inv_hom_id_assoc]

end Single

section Squares

variable {C : Type*} [Category* C] {X Y Z₁ Z₂ X₀ : C}

private theorem transport_zero (V₁ : C ⥤ C) (u : X ⟶ X₀) (b : Y ≅ X)
    (v : Y ⟶ V₁.obj Y) (w : X ⟶ V₁.obj X) (i : Y ⟶ Z₁) (j : Y ⟶ Z₂)
    (m : Z₁ ⟶ V₁.obj Z₂) (l : X₀ ⟶ Z₁) (r : X₀ ⟶ Z₂) (d : X₀ ⟶ V₁.obj X₀)
    (h : b.hom ≫ w = v ≫ V₁.map b.hom) (hm : i ≫ m = v ≫ V₁.map j)
    (hl : u ≫ l = b.inv ≫ i) (hr : u ≫ r = b.inv ≫ j)
    (hd : u ≫ d = w ≫ V₁.map u) :
    u ≫ l ≫ m = u ≫ d ≫ V₁.map r := by
  rw [← Category.assoc, hl, Category.assoc, hm, ← Category.assoc u, hd,
    Category.assoc, ← V₁.map_comp, hr, V₁.map_comp, ← cancel_epi b.hom,
    b.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id_map_assoc]

end Squares
section Family

variable {S : Type u} [CommRing S] {p : Nat.Primes}
local instance actionEvalPrime : Fact p.val.Prime := ⟨p.property⟩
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
local notation "W" => twist C σ
local notation "Sit" => geometricSituation p γ special σ L.dp L.modPrime
local notation "Z" => site p γ special
local notation "Res" => moduleRestrictι (Z)
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))
local notation "E" => Evaluation.evaluate T
local notation "a" => unitMap (T := T) e.inv
local notation "R₀" I:arg => InjectiveResolution.toCochainComplexResolution I
/-- The isomorphism whose forward map is the family unit map. -/
@[expose] def familyUnitIso :
    (E).obj ((Res).obj (M)) ≅ (F).obj (D) :=
  evaluateUnit (T) ≪≫ (F).mapIso (e).symm

local notation "iU" => familyUnitIso e

/-- Paper: Complete II.3.8.2.1, p. 208. Change from the lifted single of PD
quotients to evaluated functions, then evaluate the restricted augmentation. -/
@[expose] def familyAugmentation (I₀ : InjectiveResolution (M)) :
    (mc (F)).obj ((single).obj (D)) ⟶ (mc (Res ⋙ E)).obj I₀.cochainComplex :=
  (sg (F)).hom.app (D) ≫ (single).map (iU).inv ≫ (sg (E)).inv.app ((Res).obj (M)) ≫
    (mc (E)).map (restrictedAugmentation (R₀ I₀))

/-- The whole evaluated tower resolves the lifted single. -/
theorem familyAugmentation_quasiIso
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (I₀ : InjectiveResolution (M)) :
    QuasiIso (familyAugmentation e I₀) := by
  exact augmentation_quasi (F) (E) (iU) (restrictedAugmentation (R₀ I₀))
    (evaluate_restrictedAugmentation_quasiIso (T) hT (R₀ I₀))

local notation "s0" => HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (D)
local notation "aug" I:arg => familyAugmentation e I
local notation "Pb" => LiftFamily.pullback L
private theorem lift_map_twist {D₁ D₂ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (q : S →+* S)
    (k : D₁ ⟶ D₂) :
    (F).map ((twist C q).map k) = (twist C q).map ((F).map k) := by
  exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- Identify restriction of the lifted single with the lifted single of
the restricted diagram. The comparison is made before localization. -/
@[expose] def singleTwistIso (q : S →+* S) (D₁ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S) :
    (mc (twist C q)).obj ((mc (F)).obj ((single).obj D₁)) ≅
      (mc (F)).obj ((single).obj ((twist C q).obj D₁)) :=
  (mc (F)).mapIso ((sg (twist C q)).app D₁)


private theorem family_action_zero :
    (F).map (s0).inv ≫ ((mc (F)).map ((single).map φ) ≫ (singleTwistIso σ D).inv).f 0 = (F).map φ ≫ (V).map ((F).map (s0).inv) := by
  have h := single_action_zero (F) (W) φ
  rw [Functor.map_comp] at h
  exact h.trans (congrArg ((F).map φ ≫ ·) (lift_map_twist σ (s0).inv))

private theorem strict_action {X₁ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} S}
    {Y₁ : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} S) ℤ}
    (b : X₁ ≅ (F).obj D) (v : X₁ ⟶ (V).obj X₁) (i : X₁ ⟶ Y₁.X 0)
    (m : Y₁ ⟶ (mc (V)).obj Y₁) (l : (mc (F)).obj ((single).obj D) ⟶ Y₁)
    (h : b.hom ≫ (F).map φ = v ≫ (V).map b.hom)
    (hm : i ≫ m.f 0 = v ≫ (V).map i)
    (hl : (F).map (s0).inv ≫ l.f 0 = b.inv ≫ i) :
    l ≫ m = ((mc (F)).map ((single).map φ) ≫ (singleTwistIso σ D).inv) ≫ (mc (V)).map l := by
  apply lifted_ext (F)
  exact transport_zero (V) ((F).map (s0).inv) b v ((F).map φ) i i (m.f 0)
    (l.f 0) (l.f 0) (((mc (F)).map ((single).map φ) ≫ (singleTwistIso σ D).inv).f 0)
    h hm hl hl (family_action_zero (σ := σ) (D := D) φ)

private theorem familyAugmentation_zero (I₀ : InjectiveResolution (M)) :
    (F).map (s0).inv ≫ (aug I₀).f 0 =
      (iU).inv ≫ (Res ⋙ E).map I₀.inclusionZero := by
  exact (augmentation_zero (F) (E) (iU).inv (restrictedAugmentation (R₀ I₀))).trans
    (congrArg (fun k => (iU).inv ≫ (E).map k) (mappedInclusionZero (Res) I₀))

/-- Paper: Complete II.3.8.2.1, p. 208. Frobenius commutes strictly with
the augmentation. The single on the twisted tower is identified with the
twist of the single before applying the twisted augmentation. -/
theorem familyAugmentation_square (I₀ : InjectiveResolution (M))
    (hsq : (a) ≫ (F).map φ = (F).map (functionMap L) ≫ (V).map (a))
    (τ : (mc (Pb)).obj I₀.cochainComplex ⟶ I₀.cochainComplex)
    (hτ : (Pb).map I₀.inclusionZero ≫ τ.f 0 = I₀.inclusionZero) :
    aug I₀ ≫ Geometric.towerMap (L) I₀.cochainComplex I₀.cochainComplex τ =
      ((mc (F)).map ((single).map φ) ≫ (singleTwistIso σ D).inv) ≫ (mc (V)).map (aug I₀) := by
  exact strict_action (Y₁ := (mc (Res ⋙ E)).obj I₀.cochainComplex) φ (iU)
    ((F).map (functionMap L)) ((Res ⋙ E).map I₀.inclusionZero)
    (Geometric.towerMap L I₀.cochainComplex I₀.cochainComplex τ) (aug I₀) hsq
    (towerMap_inclusionZero L I₀ I₀ τ hτ) (familyAugmentation_zero e I₀)

end Family

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
