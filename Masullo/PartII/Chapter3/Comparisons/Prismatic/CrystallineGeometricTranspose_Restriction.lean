module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose_Completion
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# A strict representative of restriction on completed sections

Complete II.3.8.2.1, p. 208. Only the fresh resolution over the source
ring is required to be K-injective.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits DerivedCategory Coherent Marked Evaluation
attribute [local instance] HasDerivedCategory.standard

universe u
variable {C : Type u} [SmallCategory C] {V : Type u} [CommRing V] (q : V →+* V)
  {P : C ⥤ ModuleCat.{u} V} (K : InjectiveResolution P)
  (J : InjectiveResolution (P ⋙ ModuleCat.restrictScalars q))

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "L" => largeLimit C V
local notation "U" => ModuleCat.restrictScalars q
local notation "W" => Functor.obj (Functor.whiskeringRight C (ModuleCat V) (ModuleCat V)) (U)
local notation "lc" => lim.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "s" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "sc" => HomologicalComplex.singleMapHomologicalComplex (W) (ComplexShape.up ℤ) 0
local notation "ex" => NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) (U)) (ComplexShape.up ℤ)

/-- A comparison into a fresh resolution computing the inverse restriction
isomorphism and agreeing on the augmentation up to homotopy. -/
theorem restrictionWitness :
    ∃ b : (mc (W)).obj K.cochainComplex ⟶ J.cochainComplex,
      Nonempty (Homotopy ((sc).inv.app P ≫ (mc (W)).map K.ι' ≫ b) J.ι') ∧
      (sectionBaseIso q J K).inv =
        (U).mapDerivedCategoryFactors.hom.app ((lc).obj K.cochainComplex) ≫
        Q.map ((ex).hom.app K.cochainComplex) ≫ Q.map ((lc).map b) := by
  have := CochainComplex.isKInjective_of_injective J.cochainComplex 0
  obtain ⟨b, ⟨hb⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    ((sc).inv.app P ≫ (mc (W)).map K.ι') J.ι').1
  have h := (Homotopy.ofEq (Category.assoc _ _ _).symm).trans hb
  refine ⟨b, ⟨h⟩, ?_⟩
  have r := sectionMap_fac q (𝟙 _) J K (𝟙 _) b (by
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact h.symm)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at r
  apply (cancel_epi (sectionBaseIso q J K).hom).mp
  exact (sectionBaseIso q J K).hom_inv_id.trans r.symm

local notation "D" => doubleConstant C V
local notation "T" => towerLift C V
local notation "c" => Functor.const ℕᵒᵖ

section Replacement

variable {M : C ⥤ ModuleCat.{u} V} {X : CochainComplex (C ⥤ ModuleCat.{u} V) ℤ}
  (i : (s).obj M ⟶ X) [QuasiIso i]

/-- The diagonal evaluated on any complex with a specified quasi-isomorphism
from the completed diagram. -/
@[expose] def coneValue :
    (D).mapDerivedCategory.obj (Q.obj ((mc (L)).obj X)) ⟶
      Q.obj ((mc (T)).obj ((s).obj ((c).obj M))) :=
  let a := asIso (Q.map ((mc (T)).map ((mc (c)).map i)))
  (D).mapDerivedCategoryFactors.hom.app ((mc (L)).obj X) ≫
    Q.map ((NatTrans.mapHomologicalComplex (repeatedCone C V) (.up ℤ)).app X) ≫
      a.inv ≫ Q.map ((mc (T)).map
        ((HomologicalComplex.singleMapHomologicalComplex (c) (.up ℤ) 0).hom.app M))

private theorem replaceUnit (Y : InjectiveResolution M) (b : X ⟶ Y.cochainComplex)
    (h : Homotopy (i ≫ b) Y.ι') :
    Q.map ((mc (T)).map ((mc (c)).map b)) ≫ (repeatedUnit Y).inv =
      inv (Q.map ((mc (T)).map ((mc (c)).map i))) := by
  have e := Q_map_eq_of_homotopy _ ((T).mapHomotopy ((c).mapHomotopy h))
  rw [(mc (c)).map_comp, (mc (T)).map_comp, Q.map_comp] at e
  apply (cancel_epi (Q.map ((mc (T)).map ((mc (c)).map i)))).mp
  erw [IsIso.hom_inv_id, ← Category.assoc, e]
  exact (repeatedUnit Y).hom_inv_id

private theorem replaceCone (Y : InjectiveResolution M) (b : X ⟶ Y.cochainComplex)
    (h : Homotopy (i ≫ b) Y.ι') :
    (D).mapDerivedCategory.map (Q.map ((mc (L)).map b)) ≫ completedTranspose Y = coneValue i := by
  let t := NatTrans.mapHomologicalComplex (repeatedCone C V) (.up ℤ)
  have e : (D).mapDerivedCategory.map (Q.map ((mc (L)).map b)) ≫
      (D).mapDerivedCategoryFactors.hom.app ((mc (L)).obj Y.cochainComplex) =
      (D).mapDerivedCategoryFactors.hom.app ((mc (L)).obj X) ≫
        Q.map ((mc (D)).map ((mc (L)).map b)) :=
    (D).mapDerivedCategoryFactors.hom.naturality _
  have r : Q.map ((mc (D)).map ((mc (L)).map b)) ≫ Q.map (t.app Y.cochainComplex) =
      Q.map (t.app X) ≫ Q.map ((mc (T)).map ((mc (c)).map b)) :=
    (Q.map_comp _ _).symm.trans ((congrArg (fun z => Q.map z) (t.naturality b)).trans
      (Q.map_comp _ _))
  unfold completedTranspose
  erw [reassoc_of% e, reassoc_of% r, reassoc_of% replaceUnit i Y b h]
  rfl

end Replacement

/-- Pass from the restricted large sections to the ordinary large limit
of the restricted complex. This step uses only the change of universe
and preservation of limits by restriction. -/
@[expose] def restrictionSource :
    (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.obj (largeSections K) ⟶
      Q.obj ((mc (L)).obj ((mc (W)).obj K.cochainComplex)) :=
  (liftRestrictIso q).inv.app _ ≫
    (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.map
      ((U).mapDerivedCategoryFactors.hom.app ((lc).obj K.cochainComplex) ≫
       Q.map ((ex).hom.app K.cochainComplex)) ≫
    (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategoryFactors.hom.app _

private theorem restrictionPaste {B : Type*} [Category* B] {x y z t u v : B}
    (a : x ⟶ y) (b : y ⟶ z) (k : z ⟶ t) (d : t ⟶ v) (e : z ⟶ u) (f : u ⟶ v)
    (h : k ≫ d = e ≫ f) :
    (a ≫ b ≫ k) ≫ d = (a ≫ b ≫ e) ≫ f := by
  simp only [Category.assoc, h]

private theorem restrictionSource_eq (b : (mc (W)).obj K.cochainComplex ⟶ J.cochainComplex)
    (hb : (sectionBaseIso q J K).inv =
        (U).mapDerivedCategoryFactors.hom.app ((lc).obj K.cochainComplex) ≫
        Q.map ((ex).hom.app K.cochainComplex) ≫ Q.map ((lc).map b)) :
    (restrictedLevelIso q J K).inv =
      restrictionSource q K ≫ Q.map ((mc (L)).map b) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} V
  have e : F.mapDerivedCategory.map (Q.map ((lc).map b)) ≫
      F.mapDerivedCategoryFactors.hom.app ((lc).obj J.cochainComplex) =
      F.mapDerivedCategoryFactors.hom.app ((lc).obj ((mc (W)).obj K.cochainComplex)) ≫
        Q.map ((mc (L)).map b) := F.mapDerivedCategoryFactors.hom.naturality _
  unfold restrictedLevelIso restrictionSource largeLimitIso
  erw [Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, hb, ← Category.assoc
    ((U).mapDerivedCategoryFactors.hom.app _), Functor.map_comp]
  exact restrictionPaste _ _ _ _ _ _ e

/-- Restriction of the completed transpose. The right hand side is computed
entirely on the restricted complex, even when its terms are not injective. -/
theorem completedTranspose_restrict :
    (D).mapDerivedCategory.map (restrictedLevelIso q J K).inv ≫ completedTranspose J =
      (D).mapDerivedCategory.map (restrictionSource q K) ≫
        coneValue ((sc).inv.app P ≫ (mc (W)).map K.ι') := by
  obtain ⟨b, ⟨h⟩, hb⟩ := restrictionWitness q K J
  erw [restrictionSource_eq q K J b hb, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (replaceCone _ J b
    ((Homotopy.ofEq (Category.assoc _ _ _)).trans h))


/-- The repeated evaluation on a restricted complex, precomposed with
preservation of limits, is the restriction of the original repeated evaluation.
This equality is in complexes of double diagrams. -/
theorem repeatedCone_restrict (X : CochainComplex (C ⥤ ModuleCat.{u} V) ℤ) :
    (mc (D)).map ((mc (ModuleCat.uliftFunctor.{u+1,u} V)).map ((ex).hom.app X)) ≫
      (NatTrans.mapHomologicalComplex (repeatedCone C V) (.up ℤ)).app ((mc (W)).obj X) =
    (mc ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      ((Functor.whiskeringRight C _ _).obj (ModuleCat.restrictScalars.{u+1} q)))).map
        ((NatTrans.mapHomologicalComplex (repeatedCone C V) (.up ℤ)).app X) := by
  ext1 m
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
  let F := ModuleCat.uliftFunctor.{u+1,u} V
  exact (F.map_comp _ _).symm.trans
    (congrArg F.map (preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} q) (X.X m) j))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
