module

public import Masullo.PartII.Chapter2.Globalisation.Classical
public import StacksFrontier.Homology.Perfect.Defs
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Localization.Predicate
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction
import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Precision

/-!
# Projection formula for a perfect quotient

The argument of CoefficientReduction.DerivedLimits.Projection needs only a
perfect quotient of a commutative ring. Here we work without completeness
of the base ring and track naturality in the two diagrams.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Projection
open CategoryTheory CategoryTheory.Limits DerivedCategory Masullo.PartII.Chapter2
open CoefficientReduction
attribute [local instance] HasDerivedCategory.standard openLimits_additive
universe u

section
variable {A : Type u} [CommRing A] {J₀ : Ideal A}

/-- Derive a map from ordinary extension of scalars to a module in degree zero. -/
@[expose] public def liftReduction {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ J₀)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk J₀)).obj M ⟶ T) :
    (derivedBaseChange (Ideal.Quotient.mk J₀)).obj ((DerivedCategory.singleFunctor _ 0).obj M) ⟶
      (DerivedCategory.singleFunctor _ 0).obj T :=
  let q := Ideal.Quotient.mk J₀
  let F := ModuleCat.extendScalars.{u,u,u} q
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let τ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} q).comparison
  τ.app ((CochainComplex.singleFunctor _ 0).obj M) ≫
    DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app M) ≫
    (DerivedCategory.singleFunctor _ 0).map k

end

section
open CochainComplex.DerivedExtensionScalars
variable {A : Type u} [CommRing A] (J₀ : Ideal A)
local notation "q" => Ideal.Quotient.mk (J₀)
local notation "U" => ModuleCat.restrictScalars q
local notation "Uc" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj q) (ComplexShape.up ℤ)
/-- Additivity of ordinary extension of scalars along the residue map. -/
private theorem reduction_additive : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u} q).left_adjoint_additive

attribute [local instance] reduction_additive

/-- The derived adjunction used in the reduction of ADIV §3. -/
private def reductionAdjunction : derivedBaseChange (Ideal.Quotient.mk J₀) ⊣ (ModuleCat.restrictScalars.{u} q).mapDerivedCategory :=
  let D := totalDerivedExtensionScalars.{u,u,0} q
  @derivedExtensionScalarsAdjunction.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived

/-- Move the coefficient comparison to a map over the original ring. -/
private def transpose (X : CochainComplex (ModuleCat.{u} A) ℤ) (Y : CochainComplex (ModuleCat.{u} (A ⧸ J₀)) ℤ) :
    ((derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj X) ⟶ Q.obj Y) ≃ (Q.obj X ⟶ Q.obj ((Uc).obj Y)) :=
  ((reductionAdjunction J₀).homEquiv _ _).trans
    ((U).mapDerivedCategoryFactors.app Y).homToEquiv

variable {X X' P : CochainComplex (ModuleCat.{u} A) ℤ} {Y Y' : CochainComplex (ModuleCat.{u} (A ⧸ J₀)) ℤ}

/-- Naturality in the source of the transpose. -/
private theorem transpose_left (g : X ⟶ X') (a : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj X') ⟶ Q.obj Y) :
    transpose J₀ X Y ((derivedBaseChange (Ideal.Quotient.mk J₀)).map (Q.map g) ≫ a) =
      Q.map g ≫ transpose J₀ X' Y a := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]

/-- Naturality in the target of the transpose. -/
private theorem transpose_right (h : Y ⟶ Y') (a : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj X) ⟶ Q.obj Y) :
    transpose J₀ X Y' (a ≫ Q.map h) = transpose J₀ X Y a ≫ Q.map ((Uc).map h) := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_right, Category.assoc]
  rw [Category.assoc]
  exact congrArg ((reductionAdjunction J₀).homEquiv _ _ a ≫ ·)
    ((U).mapDerivedCategoryFactors.hom.naturality h)

/-- A chain map out of ordinary scalar extension gives the expected
adjoint when precomposed with the derived comparison. -/
private theorem transpose_comparison (m : (Ec).obj P ⟶ Y) :
    let δ : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj P) ⟶ Q.obj ((Ec).obj P) :=
      (totalDerivedExtensionScalars.{u,u,0} q).comparison.app P
    transpose J₀ P Y (δ ≫ Q.map m) = Q.map ((adjC).homEquiv _ _ m) := by
  intro δ
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have hu : (reductionAdjunction J₀).unit.app (Q.obj P) ≫ (U).mapDerivedCategory.map δ =
      Q.map ((adjC).unit.app P) ≫ (U).mapDerivedCategoryFactors.inv.app ((Ec).obj P) :=
    @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived P
  change (reductionAdjunction J₀).homEquiv _ _ (δ ≫ Q.map m) ≫
    (U).mapDerivedCategoryFactors.hom.app Y = _
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, hu, Category.assoc,
    Category.assoc, Adjunction.homEquiv_unit, Q.map_comp]
  erw [(U).mapDerivedCategoryFactors.hom.naturality m, Iso.inv_hom_id_app_assoc]
  rfl

/-- A K-flat roof detects invertibility after derived reduction by an
ordinary quasi-isomorphism test on the adjoint chain map. -/
private theorem iso_iff_quasiIso (a : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj X) ⟶ Q.obj Y)
    (p : P ⟶ X) (m : P ⟶ (Uc).obj Y) (hP : CochainComplex.KFlat.{u,u} P)
    [QuasiIso p] (ha : Q.map p ≫ transpose J₀ X Y a = Q.map m) :
    IsIso a ↔ QuasiIso (((adjC).homEquiv P Y).symm m) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let δ : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj P) ⟶ Q.obj ((Ec).obj P) := D.comparison.app P
  have : IsIso δ := D.comparison_isIso_of_kFlat P hP
  have eq : (derivedBaseChange (Ideal.Quotient.mk J₀)).map (Q.map p) ≫ a =
      δ ≫ Q.map (((adjC).homEquiv P Y).symm m) := by
    apply (transpose J₀ P Y).injective
    rw [transpose_left, ha, transpose_comparison, Equiv.apply_symm_apply]
  rw [← isIso_comp_left_iff ((derivedBaseChange (Ideal.Quotient.mk J₀)).map (Q.map p)) a, eq,
    isIso_comp_left_iff, isIso_Q_map_iff_quasiIso]

/-- Every arrow after derived reduction admits an adjoint roof on the
original base with K-flat source. -/
private theorem flatRoof (a : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj X) ⟶ Q.obj Y) :
    ∃ (Z : CochainComplex (ModuleCat.{u} A) ℤ) (p : Z ⟶ X) (m : Z ⟶ (Uc).obj Y),
      CochainComplex.KFlat.{u,u} Z ∧ QuasiIso p ∧ Q.map p ≫ transpose J₀ X Y a = Q.map m := by
  obtain ⟨V, s, hs, b, h⟩ := right_fac (transpose J₀ X Y a)
  obtain ⟨Z, t, hZ, _, ht, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} V
  have := (isIso_Q_map_iff_quasiIso _ _).mp hs
  refine ⟨Z, t ≫ s, t ≫ b, hZ, inferInstance, ?_⟩
  rw [Q.map_comp, Q.map_comp, h, Category.assoc, IsIso.hom_inv_id_assoc]


end
attribute [local instance] reduction_additive
section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {E : CochainComplex C ℤ ⥤ CochainComplex D ℤ} {U : CochainComplex D ℤ ⥤ CochainComplex C ℤ}
    (d : E ⊣ U) {F : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (θ : F ⟶ E ⋙ U)

private def scalarAction : U ⋙ F ⟶ U where
  app Y := θ.app (U.obj Y) ≫ U.map (d.counit.app Y)
  naturality {X Y} g := by
    dsimp only [Functor.comp_map]
    rw [θ.naturality_assoc]
    change _ ≫ U.map (E.map (U.map g)) ≫ _ = _
    rw [Category.assoc, ← U.map_comp, ← U.map_comp]
    exact congrArg (fun l => θ.app _ ≫ U.map l) (d.counit.naturality g)

private theorem scalarAction_mate {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (m : E.obj X ⟶ Y) :
    F.map (d.homEquiv _ _ m) ≫ (scalarAction d θ).app Y = θ.app X ≫ U.map m := by
  change _ ≫ θ.app _ ≫ _ = _
  rw [θ.naturality_assoc]
  change _ ≫ U.map (E.map _) ≫ _ = _
  rw [← U.map_comp, ← d.homEquiv_counit]
  exact congrArg (fun g => θ.app X ≫ U.map g) ((d.homEquiv _ _).symm_apply_apply m)

/-- Transport a commutative square in the derived category through a
functor on complexes that preserves quasi-isomorphisms. -/
private theorem map_square (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (ht : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (T.map g))
    {Z X Y I : CochainComplex C ℤ} (p : Z ⟶ X) (a : X ⟶ I) (m : Z ⟶ Y) (b : Y ⟶ I)
    (h : Q.map p ≫ Q.map a = Q.map m ≫ Q.map b) :
    Q.map (T.map p) ≫ Q.map (T.map a) = Q.map (T.map m) ≫ Q.map (T.map b) := by
  have ht' : (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy (T ⋙ Q) :=
    fun _ _ g hg => (isIso_Q_map_iff_quasiIso _ _).mpr (ht g hg)
  rw [← Q.map_comp, ← Q.map_comp] at h
  rw [← Q.map_comp, ← Q.map_comp, ← T.map_comp, ← T.map_comp]
  exact ((areEqualizedByLocalization_iff Q _ _ _).mpr h).map_eq_of_isInvertedBy _ ht'

end

variable {A : Type u} [CommRing A] {J₀ : Ideal A}
local notation "q" => Ideal.Quotient.mk (J₀)
local notation "res" => ModuleCat.restrictScalars q
local notation "Uc" => Functor.mapHomologicalComplex res (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj q) (ComplexShape.up ℤ)

section
open CochainComplex.DerivedExtensionScalars

/-- On modules the adjoint of the derived lift is the ordinary adjoint
placed in degree zero. -/
private theorem transpose_single {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ J₀)}
    (k : (ModuleCat.extendScalars q).obj M ⟶ T) :
    let j := (ModuleCat.extendRestrictScalarsAdj q).homEquiv M T k
    transpose J₀ ((CochainComplex.singleFunctor _ 0).obj M)
        ((CochainComplex.singleFunctor _ 0).obj T) (liftReduction k) =
      Q.map ((CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app T) := by
  intro j
  let U := ModuleCat.restrictScalars.{u} q
  let E := ModuleCat.extendScalars.{u,u,u} q
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} q
  let : E.Additive := adj.left_adjoint_additive
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let X := (CochainComplex.singleFunctor _ 0).obj M
  let h := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor _ 0).map k
  have he : (adj.mapHomologicalComplex (.up ℤ)).unit.app X ≫ (U.mapHomologicalComplex _).map h =
      (CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app T := by
    apply HomologicalComplex.from_single_hom_ext
    change adj.unit.app (X.X 0) ≫ U.map (h.f 0) = _
    simp only [h, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.single_map_f_self,
      Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    dsimp only [j, U, X, E, adj]
    simp only [Adjunction.homEquiv_unit, Iso.inv_hom_id_assoc]
    erw [← Category.assoc, ← (ModuleCat.extendRestrictScalarsAdj q).unit.naturality]
  have hl : liftReduction k = D.comparison.app X ≫ DerivedCategory.Q.map h := by
    rw [show h = _ from rfl, DerivedCategory.Q.map_comp]
    rfl
  rw [hl]
  exact (transpose_comparison J₀ (P := X) h).trans (congrArg Q.map he)

/-- A K-flat roof computes the adjoint after extension of scalars.
Compare it with the roof obtained using the perfect tensor model. -/
private theorem reduction_test
    {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X I : CochainComplex (ModuleCat.{u} A) ℤ} {Y : CochainComplex (ModuleCat.{u} (A ⧸ J₀)) ℤ}
    (a : X ⟶ I) (b : (Uc).obj Y ⟶ I) [QuasiIso b] [QuasiIso (F.map b)]
    (g : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj X) ⟶ Q.obj Y)
    (hg : transpose J₀ X Y g ≫ Q.map b = Q.map a) :
    IsIso g ↔ IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((scalarAction (adjC) θ).app Y)) := by
  obtain ⟨Z, p, m, hZ, hp, he⟩ := flatRoof J₀ g
  have hs := map_square F hf p a m b (by rw [← hg, ← Category.assoc, he])
  have := hf p hp
  have := hθ Z hZ
  let k := ((adjC).homEquiv Z Y).symm m
  have hk : F.map m ≫ (scalarAction (adjC) θ).app Y = θ.app Z ≫ (Uc).map k := by
    have h : (adjC).homEquiv Z Y k = m := ((adjC).homEquiv Z Y).apply_symm_apply m
    exact (congrArg (fun f => F.map f ≫ (scalarAction (adjC) θ).app Y) h.symm).trans
      (scalarAction_mate (adjC) θ k)
  rw [iso_iff_quasiIso J₀ g p m hZ he,
    ← isIso_comp_left_iff (Q.map (F.map p)), ← Category.assoc, hs, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Q.map_comp, hk, Q.map_comp, isIso_comp_left_iff,
    isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

private theorem single_action {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ J₀)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk J₀)).obj M ⟶ T)
    (hi : IsIso (liftReduction k)) :
    let j := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J₀)).homEquiv M T k
    let m := (CochainComplex.singleFunctor _ 0).map j ≫
      (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app T
    QuasiIso (F.map m ≫ (scalarAction (adjC) θ).app ((CochainComplex.singleFunctor _ 0).obj T)) := by
  intro j m
  let Y := (CochainComplex.singleFunctor _ 0).obj T
  let b := 𝟙 ((Uc).obj Y)
  have hb := hf b inferInstance
  have h := (reduction_test θ hf hθ m b (liftReduction k) (by
    erw [transpose_single]
    unfold b
    erw [Q.map_id, Category.comp_id])).mp hi
  rw [← isIso_Q_map_iff_quasiIso, Q.map_comp]
  have he : inv (Q.map (F.map b)) = 𝟙 _ := by
    apply IsIso.inv_eq_of_hom_inv_id
    unfold b
    erw [F.map_id, Q.map_id, Category.comp_id]
  erw [he, Category.id_comp] at h
  exact h

end

section
variable {R S : Type u} [CommRing R] [CommRing S]
variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
  (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)

private theorem pointwise_action (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X₀ X I : CochainComplex (ModuleCat.{u} R) ℤ} {Y₀ Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : X₀ ⟶ X) (v : Y₀ ⟶ Y) (m : X₀ ⟶ (Bc).obj Y₀) (a : X ⟶ I) (b : (Bc).obj Y ⟶ I)
    [QuasiIso u] [QuasiIso ((Bc).map v)] (hb : QuasiIso b)
    (ha : u ≫ a = m ≫ (Bc).map v ≫ b) (hm : QuasiIso (F.map m ≫ t.app Y₀))
    (φ : F.obj I ⟶ I) (hφ : Homotopy (F.map b ≫ φ) (t.app Y ≫ b)) :
    QuasiIso (F.map a ≫ φ) := by
  have := hf u inferInstance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff (Q.map (F.map u))]
  have ht : F.map ((Bc).map v) ≫ t.app Y = t.app Y₀ ≫ (Bc).map v := t.naturality v
  rw [← Q.map_comp, ← Category.assoc, ← F.map_comp, ha, F.map_comp, F.map_comp,
    Category.assoc, Category.assoc, Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ hφ,
    ← Q.map_comp, ← Q.map_comp, ← Category.assoc _ (t.app Y), ht, Category.assoc,
    ← Category.assoc]
  infer_instance

end

section

/-- A lift to a bounded below injective complex can be made strict on the
augmentation of an injective resolution. -/
private theorem extendResolution {C : Type*} [Category* C] [Abelian C]
    {P : C} (J : InjectiveResolution P) {I : CochainComplex C ℤ}
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (w : (CochainComplex.singleFunctor _ 0).obj P ⟶ I) :
    ∃ a : J.cochainComplex ⟶ I, J.ι' ≫ a = w := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  have hmono (n : ℤ) : Mono (J.ι'.f n) := by
    by_cases hn : n = 0
    · subst n
      rw [J.ι'_f_zero]
      infer_instance
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P n hn).mono _
  exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso J.ι' w).2

private def evalResolution {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    (CochainComplex.singleFunctor _ 0).obj (D.obj i) ⟶ J.cochainComplex.asFunctor.obj i :=
  let H := (evaluation _ (ModuleCat.{u} R)).obj i
  (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app D ≫
    (H.mapHomologicalComplex _).map J.ι'

private theorem evalResolution_quasi {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    QuasiIso (evalResolution J i) := by
  let H := (evaluation _ (ModuleCat.{u} R)).obj i
  exact quasiIso_comp
    ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app D)
    ((H.mapHomologicalComplex _).map J.ι')

end

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {P : C ⥤ ModuleCat.{u} A} {B : C ⥤ ModuleCat.{u} (A ⧸ J₀)}
local notation "resD" => Functor.obj (Functor.whiskeringRight C _ _) res
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

section

private def transposedMap (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk J₀) ⟶ B) :
    P ⟶ B ⋙ res where
  app i := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J₀)).homEquiv (P.obj i) (B.obj i) (k.app i)
  naturality {i j} g := by
    dsimp only [Functor.comp_map]
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    exact congrArg ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk J₀)).homEquiv
      (P.obj i) (B.obj j)) (k.naturality g)

/-- Resolve the restricted diagram and lift the transposed comparison
strictly at the two augmentations. -/
private theorem chartResolution (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk J₀) ⟶ B)
    (J : InjectiveResolution P) (K : InjectiveResolution B) :
    ∃ (I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ) (_ : I.IsStrictlyGE 0)
      (_ : ∀ n, Injective (I.X n)) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
      (_ : QuasiIso b) (a : J.cochainComplex ⟶ I),
      J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap k) ≫
        (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
        ((resD).mapHomologicalComplex _).map K.ι' ≫ b := by
  let L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ := ((resD).mapHomologicalComplex _).obj K.cochainComplex
  have : EnoughInjectives (C ⥤ ModuleCat.{u} A) := diagram_injectives _ _
  have : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (resD).map_isZero (K.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨I, b, hb, hi, hge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective L 0
  exact ⟨I, hge, hi, b, hb, extendResolution J _⟩

/-- The strict equality at the augmentations remains the equality of
adjoints after evaluation at any object of the diagram. -/
private theorem evalResolution_lift (J : InjectiveResolution P) (K : InjectiveResolution B)
    (v : P ⟶ B ⋙ res)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b) (i : C) :
    evalResolution J i ≫ ((asD).map a).app i =
      ((CochainComplex.singleFunctor _ 0).map (v.app i) ≫
        (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app (B.obj i)) ≫
        (Uc).map (evalResolution K i) ≫ ((asD).map b).app i := by
  let H := (evaluation _ (ModuleCat.{u} A)).obj i
  let H' := (evaluation _ (ModuleCat.{u} (A ⧸ J₀))).obj i
  let e := (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app P
  let e' := (HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) 0).inv.app B
  let m := (CochainComplex.singleFunctor _ 0).map (v.app i) ≫
    (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app (B.obj i)
  let t := (CochainComplex.singleFunctor _ 0).map v ≫
    (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B
  have ht : e ≫ (H.mapHomologicalComplex _).map t = m ≫ (Uc).map e' := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [e, e', m, t, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.single_map_f_self,
      Functor.mapHomologicalComplex_map_f, Category.assoc, Functor.map_comp]
    rfl
  change (e ≫ (H.mapHomologicalComplex _).map J.ι') ≫ (H.mapHomologicalComplex _).map a =
    m ≫ (Uc).map (e' ≫ (H'.mapHomologicalComplex _).map K.ι') ≫ _
  rw [Category.assoc, ← Functor.map_comp, ha, ← Category.assoc _ _ (_ ≫ b),
    Functor.map_comp, ← Category.assoc, ht, Category.assoc, Functor.map_comp, Category.assoc]
  rfl

end

section
variable (π : C ⥤ D)

private def sections {R : Type u} [CommRing R] :
    CochainComplex (C ⥤ ModuleCat.{u} R) ℤ ⥤ D ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  π.ran.mapHomologicalComplex (.up ℤ) ⋙ asD

private def restrictSections (L : CochainComplex (C ⥤ ModuleCat.{u} (A ⧸ J₀)) ℤ) :
    (sections π).obj L ⋙ Uc ≅ (sections π).obj (((resD).mapHomologicalComplex _).obj L) :=
  (asD).mapIso ((NatIso.mapHomologicalComplex
    (Functor.ranCompIsoOfPreserves (res) π) (.up ℤ)).app L)

private theorem restriction_quasiIso (K : InjectiveResolution B)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I) [QuasiIso b] (W : D) :
    QuasiIso (((restrictSections π K.cochainComplex).hom ≫ (sections π).map b).app W) := by
  let := (ModuleCat.extendRestrictScalarsAdj.{u} q).isRightAdjoint
  have : QuasiIso (((sections π).map b).app W) :=
    restriction_sections_quasiIso π W (res) K.cochainComplex b
  exact quasiIso_comp ((restrictSections π K.cochainComplex).hom.app W) (((sections π).map b).app W)

/-- The projection formula at W, tested on the transposed map. -/
private theorem projection_at (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk J₀) ⟶ B)
    (hi : ∀ i, IsIso (liftReduction (k.app i)))
    (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ J₀))
    (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    [QuasiIso b]
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap k) ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b)
    (W : D) (g : (derivedBaseChange (Ideal.Quotient.mk J₀)).obj (Q.obj (((sections π).obj J.cochainComplex).obj W)) ⟶
      Q.obj (((sections π).obj K.cochainComplex).obj W))
    (hg : transpose J₀ _ _ g ≫
      Q.map (((restrictSections π K.cochainComplex).hom ≫ (sections π).map b).app W) =
      Q.map (((sections π).map a).app W)) : IsIso g := by
  obtain ⟨F, θ, hf, hθ, hl, hj⟩ := perfect_tensor_model q hp
  let := (ModuleCat.extendRestrictScalarsAdj.{u} q).isRightAdjoint
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
  let b' := (sectionRestriction π W (res) K.cochainComplex).hom ≫ (T.mapHomologicalComplex _).map b
  let Y := ((π.ran ⋙ (evaluation _ (ModuleCat.{u} (A ⧸ J₀))).obj W).mapHomologicalComplex
    (.up ℤ)).obj K.cochainComplex
  have hb' : QuasiIso b' := restriction_quasiIso π K b W
  have := hf b' hb'
  apply (reduction_test θ hf hθ (Y := Y) ((T.mapHomologicalComplex _).map a) b' g hg).mpr
  have := CochainComplex.isKInjective_of_injective I 0
  have := hj J.cochainComplex
  have := hl (StructuredArrow W π)
  refine section_action_iso F (res) π W (scalarAction (adjC) θ) hf K.cochainComplex a b ?_
  intro i φ hφ
  have hu := evalResolution_quasi J i
  have hv := evalResolution_quasi K i
  have hb : QuasiIso (((asD).map b).app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation b).mp inferInstance i
  refine pointwise_action (Y := K.cochainComplex.asFunctor.obj i) _ (res) (scalarAction (adjC) θ) hf
    (evalResolution J i) (evalResolution K i)
    _ (((asD).map a).app i) (((asD).map b).app i) hb ?_
    (single_action θ hf hθ (k.app i) (hi i)) φ hφ
  exact evalResolution_lift J K (transposedMap k) a b ha i


end

section
local notation "V" => Functor.mapHomologicalComplex (resD) (ComplexShape.up ℤ)
local notation "S" => CochainComplex.singleFunctor (C ⥤ ModuleCat A) 0
local notation "S'" => CochainComplex.singleFunctor (C ⥤ ModuleCat (A ⧸ J₀)) 0
local notation "swap" => HomologicalComplex.singleMapHomologicalComplex resD (ComplexShape.up ℤ) 0

variable {P' : C ⥤ ModuleCat.{u} A} {B' : C ⥤ ModuleCat.{u} (A ⧸ J₀)}
  {I H : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [H.IsKInjective]
  {J : InjectiveResolution P} {K : InjectiveResolution B}
  {J' : InjectiveResolution P'} {K' : InjectiveResolution B'}

private theorem respect
    {k : P ⋙ ModuleCat.extendScalars q ⟶ B} {k' : P' ⋙ ModuleCat.extendScalars q ⟶ B'}
    {x : P ⟶ P'} {y : B ⟶ B'}
    (h : Functor.whiskerRight x (ModuleCat.extendScalars q) ≫ k' = k ≫ y) :
    x ≫ transposedMap k' = transposedMap k ≫ (resD).map y := by
  apply NatTrans.ext
  funext i
  exact ((ModuleCat.extendRestrictScalarsAdj q).homEquiv_naturality_left (x.app i)
    (k'.app i)).symm.trans ((congrArg ((ModuleCat.extendRestrictScalarsAdj q).homEquiv _ _)
      (NatTrans.congr_app h i)).trans
        ((ModuleCat.extendRestrictScalarsAdj q).homEquiv_naturality_right (k.app i) (y.app i)))

private theorem squares (u : P ⟶ (resD).obj B) (u' : P' ⟶ (resD).obj B')
    (x : P ⟶ P') (y : B ⟶ B') (h : x ≫ u' = u ≫ (resD).map y)
    (s : J.cochainComplex ⟶ J'.cochainComplex) (t : K.cochainComplex ⟶ K'.cochainComplex)
    (hs : J.ι' ≫ s = (S).map x ≫ J'.ι') (ht : K.ι' ≫ t = (S').map y ≫ K'.ι')
    (a : J.cochainComplex ⟶ I) (b : (V).obj K.cochainComplex ⟶ I) [QuasiIso b]
    (a' : J'.cochainComplex ⟶ H) (b' : (V).obj K'.cochainComplex ⟶ H)
    (ha : J.ι' ≫ a = (S).map u ≫ (swap).inv.app B ≫ (V).map K.ι' ≫ b)
    (ha' : J'.ι' ≫ a' = (S).map u' ≫ (swap).inv.app B' ≫ (V).map K'.ι' ≫ b') :
    ∃ z : I ⟶ H, Nonempty (Homotopy (a ≫ z) (s ≫ a')) ∧
      Nonempty (Homotopy (b ≫ z) ((V).map t ≫ b')) := by
  obtain ⟨z,⟨hz⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso b
    ((V).map t ≫ b')).1
  refine ⟨z, CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso J.ι' ?_, ⟨hz⟩⟩
  rw [← Category.assoc, ha, ← Category.assoc J.ι', hs, Category.assoc _ J'.ι', ha',
    Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, h,
    Functor.map_comp, Category.assoc]
  refine ((hz.compLeft ((V).map K.ι')).compLeft ((swap).inv.app B) |>.compLeft ((S).map u)).trans
    (Homotopy.ofEq ?_)
  rw [← Functor.map_comp_assoc, ht, Functor.map_comp, Category.assoc]
  exact congrArg ((S).map u ≫ ·) ((swap).inv.naturality_assoc y _).symm

private theorem mapSquare {E L : Type*} [Category* E] [Abelian E] [Category* L] [Abelian L]
    (T : E ⥤ L) [T.Additive] {X Y Z W : CochainComplex E ℤ}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W} {d : W ⟶ Z} (h : Homotopy (a ≫ b) (c ≫ d)) :
    let F := T.mapHomologicalComplex (.up ℤ)
    Q.map (F.map a) ≫ Q.map (F.map b) = Q.map (F.map c) ≫ Q.map (F.map d) := by
  intro F
  rw [← Q.map_comp, ← Q.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact Q_map_eq_of_homotopy _ (T.mapHomotopy h)

variable (π : C ⥤ D) (W : D)
local notation "Γ(" R ")" => Functor.ran π ⋙ Functor.obj (evaluation _ (ModuleCat R)) W
local notation "Γc(" R ")" => Functor.mapHomologicalComplex (Γ(R)) (ComplexShape.up ℤ)

private theorem restrict_naturality (t : K.cochainComplex ⟶ K'.cochainComplex) :
    (Uc).map ((Γc(A ⧸ J₀)).map t) ≫ (restrictSections π K'.cochainComplex).hom.app W =
      (restrictSections π K.cochainComplex).hom.app W ≫ (Γc(A)).map ((V).map t) := by
  exact NatTrans.congr_app (NatTrans.naturality
    (Functor.whiskerRight (NatIso.mapHomologicalComplex
      (Functor.ranCompIsoOfPreserves (res) π) (.up ℤ)).hom (asD)) t) W


local notation "red" => derivedBaseChange (Ideal.Quotient.mk J₀)
local notation "ρ(" K ")" => NatTrans.app (Iso.hom (restrictSections π
  (InjectiveResolution.cochainComplex K))) W

private theorem roof_square {L : Type*} [Category* L] {X X' Y Y' Z Z' U U' : L}
    {s : X ⟶ X'} {t : Y ⟶ Y'} {z : Z ⟶ Z'} {l : U ⟶ U'}
    {r : Y ⟶ U} {r' : Y' ⟶ U'} {a : X ⟶ Z} {a' : X' ⟶ Z'} {b : U ⟶ Z} {b' : U' ⟶ Z'}
    {g : X ⟶ Y} {g' : X' ⟶ Y'} (hi : IsIso (r' ≫ b'))
    (h : g ≫ r ≫ b = a) (h' : g' ≫ r' ≫ b' = a')
    (ha : a ≫ z = s ≫ a') (hb : b ≫ z = l ≫ b') (hr : t ≫ r' = r ≫ l) :
    s ≫ g' = g ≫ t := by
  apply (cancel_mono (r' ≫ b')).mp
  rw [Category.assoc, h', ← ha, ← h, Category.assoc, Category.assoc, hb,
    Category.assoc, ← Category.assoc t, hr, Category.assoc]

private theorem natural
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    [H.IsStrictlyGE 0] [∀ n, Injective (H.X n)]
    {k : P ⋙ ModuleCat.extendScalars q ⟶ B} {k' : P' ⋙ ModuleCat.extendScalars q ⟶ B'}
    {x : P ⟶ P'} {y : B ⟶ B'}
    (h : Functor.whiskerRight x (ModuleCat.extendScalars q) ≫ k' = k ≫ y)
    {s : J.cochainComplex ⟶ J'.cochainComplex} {t : K.cochainComplex ⟶ K'.cochainComplex}
    (hs : J.ι' ≫ s = (S).map x ≫ J'.ι') (ht : K.ι' ≫ t = (S').map y ≫ K'.ι')
    {a : J.cochainComplex ⟶ I} {b : (V).obj K.cochainComplex ⟶ I} [QuasiIso b]
    {a' : J'.cochainComplex ⟶ H} {b' : (V).obj K'.cochainComplex ⟶ H} [QuasiIso b']
    (ha : J.ι' ≫ a = (S).map (transposedMap k) ≫ (swap).inv.app B ≫ (V).map K.ι' ≫ b)
    (ha' : J'.ι' ≫ a' = (S).map (transposedMap k') ≫ (swap).inv.app B' ≫ (V).map K'.ι' ≫ b')
    {g : (red).obj (Q.obj ((Γc(A)).obj J.cochainComplex)) ⟶
      Q.obj ((Γc(A ⧸ J₀)).obj K.cochainComplex)}
    {g' : (red).obj (Q.obj ((Γc(A)).obj J'.cochainComplex)) ⟶
      Q.obj ((Γc(A ⧸ J₀)).obj K'.cochainComplex)}
    (hg : transpose J₀ _ _ g ≫ Q.map (ρ(K) ≫ (Γc(A)).map b) = Q.map ((Γc(A)).map a))
    (hg' : transpose J₀ _ _ g' ≫ Q.map (ρ(K') ≫ (Γc(A)).map b') = Q.map ((Γc(A)).map a')) :
    (red).map (Q.map ((Γc(A)).map s)) ≫ g' = g ≫ Q.map ((Γc(A ⧸ J₀)).map t) := by
  have := CochainComplex.isKInjective_of_injective H 0
  obtain ⟨z,⟨hz⟩,⟨hw⟩⟩ := squares _ _ _ _ (respect h) s t hs ht a b a' b' ha ha'
  let T := Γ(A)
  let := T.additive_of_preserves_binary_products
  have hi : IsIso (Q.map (ρ(K') ≫ (Γc(A)).map b')) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (restriction_quasiIso π K' b' W)
  apply (transpose J₀ _ _).injective
  rw [transpose_left, transpose_right]
  erw [Q.map_comp (ρ(K))] at hg
  erw [Q.map_comp (ρ(K'))] at hg' hi
  refine roof_square hi hg hg' (mapSquare T hz) (mapSquare T hw) ?_
  erw [← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (restrict_naturality π W t)

end

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
variable {L M : Type*} [Category* L] [Abelian L] [Category* M] [Abelian M]
  [EnoughInjectives L] (T : L ⥤ M) [T.Additive]
  {X Y : L}

private def resolution (J : InjectiveResolution X) :
    CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor L 0).obj X) :=
  { cocomplex := J.cochainComplex
    boundedBelow := ⟨0, inferInstance⟩
    ι := J.ι' }

private theorem transport {E : Type*} [Category* E] {X Y Z U V W B C : E}
    (i : X ⟶ Y) (j : Z ⟶ U) (s : X ⟶ Z) (t : Y ⟶ U)
    (a : Y ⟶ V) (b : U ⟶ W) (c : V ⟶ W)
    (d : V ⟶ B) (e : W ⟶ C) (f : B ⟶ C)
    (h₁ : s ≫ j = i ≫ t) (h₂ : t ≫ b = a ≫ c) (h₃ : c ≫ e = d ≫ f) :
    (i ≫ a ≫ d) ≫ f = s ≫ j ≫ b ≫ e := by
  rw [Category.assoc, Category.assoc, ← Category.assoc s, h₁, Category.assoc,
    ← Category.assoc t, h₂, Category.assoc, h₃]

private theorem calculation {R : L ⥤ M} [R.Additive] (e : T ≅ R)
    (J : InjectiveResolution X) (K : InjectiveResolution Y)
    (f : X ⟶ Y) (s : J.cochainComplex ⟶ K.cochainComplex)
    (hs : J.ι' ≫ s = (CochainComplex.singleFunctor _ 0).map f ≫ K.ι') :
    let a Z (I : InjectiveResolution Z) := T.rightDerivedFunctorPlusInjectiveResolutionIso Z (resolution I) ≪≫
      Q.mapIso ((NatIso.mapHomologicalComplex e (.up ℤ)).app I.cochainComplex)
    (DerivedCategory.Plus.singleFunctor L 0 ⋙ T.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map f ≫
      (a Y K).hom = (a X J).hom ≫ Q.map ((R.mapHomologicalComplex _).map s) := by
  intro a
  let u := (resolution J).boundedBelow
  let v := (resolution K).boundedBelow
  let j := CochainComplex.InjectiveResolution.qhIso X (resolution J)
  let k := CochainComplex.InjectiveResolution.qhIso Y (resolution K)
  let m := DerivedCategory.Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk u v s)
  have h : j.hom ≫ m = (DerivedCategory.Plus.singleFunctor L 0).map f ≫ k.hom :=
    (DerivedCategory.Plus.qhHomMk_comp X u v J.ι' s).trans
      ((congrArg (DerivedCategory.Plus.qhHomMk X v) hs).trans
        (DerivedCategory.Plus.singleFunctor_map_comp_qhHomMk f v K.ι').symm)
  have h' : m ≫ k.inv = j.inv ≫ (DerivedCategory.Plus.singleFunctor L 0).map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  erw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  let τ := (NatIso.mapHomologicalComplex e (.up ℤ)).inv
  let γ := T.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let F := R.mapHomologicalComplex (.up ℤ)
  let E := T.mapHomologicalComplex (.up ℤ)
  have eq : Q.map (F.map s) ≫ Q.map (τ.app K.cochainComplex) =
      Q.map (τ.app J.cochainComplex) ≫ Q.map (E.map s) := by
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map (τ.naturality s)
  change (Q.map (τ.app J.cochainComplex) ≫ T.mapHomologicalComplexDerivedUnit u ≫ γ.map j.inv) ≫
    γ.map ((DerivedCategory.Plus.singleFunctor L 0).map f) =
    Q.map (F.map s) ≫ Q.map (τ.app K.cochainComplex) ≫ T.mapHomologicalComplexDerivedUnit v ≫ γ.map k.inv
  have hv : Q.map (E.map s) ≫ T.mapHomologicalComplexDerivedUnit v =
      T.mapHomologicalComplexDerivedUnit u ≫ γ.map m :=
    T.mapHomologicalComplexDerivedUnit_naturality u v s
  exact transport _ _ _ _ _ _ _ _ _ _ eq hv
    ((γ.map_comp m k.inv).symm.trans ((congrArg γ.map h').trans (γ.map_comp _ _)))

end

section
private def constAdj (L : Type*) [Category* L] :
    (Functor.const (Discrete PUnit.{u+1}) : L ⥤ _) ⊣
      (evaluation _ _).obj (Discrete.mk PUnit.unit) := by
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun X F => {
        toFun := fun t => t.app _
        invFun := fun f => { app := fun _ => f
                             naturality := by
                               intro i j a
                               obtain ⟨⟨⟩⟩ := i
                               obtain ⟨⟨⟩⟩ := j
                               have h : a = 𝟙 (Discrete.mk PUnit.unit) := Subsingleton.elim _ _
                               exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
                                 (congrArg (f ≫ ·) ((congrArg F.map h).trans (F.map_id _)).symm)) }
        left_inv := fun t => NatTrans.ext (funext fun _ => rfl)
        right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

private def terminal (Y : Type u) [SmallCategory Y] : Y ⥤ Discrete PUnit.{u+1} :=
  (Functor.const _).obj (Discrete.mk PUnit.unit)

private def limIso (Y : Type u) [SmallCategory Y] (L : Type u) [CommRing L] :
    (lim : (Y ⥤ ModuleCat.{u} L) ⥤ _) ≅
      (terminal Y).ran ⋙ (evaluation _ (ModuleCat.{u} L)).obj (Discrete.mk PUnit.unit) :=
  Adjunction.rightAdjointUniq constLimAdj ((constAdj _).comp ((terminal Y).ranAdjunction _))

end

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] diagram_injectives
local notation "w" => Discrete.mk (PUnit.unit)
local notation "Γ(" R ")" => Functor.ran (terminal C) ⋙ Functor.obj (evaluation _ (ModuleCat R)) w
local notation "Γc(" R ")" => Functor.mapHomologicalComplex (Γ(R)) (ComplexShape.up ℤ)
local notation "red" => derivedBaseChange (Ideal.Quotient.mk J₀)
local notation "V" => Functor.mapHomologicalComplex (resD) (ComplexShape.up ℤ)
local notation "ρ(" K ")" => NatTrans.app (Iso.hom (restrictSections (terminal C)
  (InjectiveResolution.cochainComplex K))) w

private theorem pointwise (k : P ⋙ ModuleCat.extendScalars q ⟶ B)
    (hi : ∀ i, IsIso (liftReduction (k.app i)))
    (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ J₀))
    (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (a : J.cochainComplex ⟶ I) (b : (V).obj K.cochainComplex ⟶ I) [QuasiIso b]
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap k) ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      (V).map K.ι' ≫ b) :
    ∃ g : (red).obj (Q.obj ((Γc(A)).obj J.cochainComplex)) ≅
        Q.obj ((Γc(A ⧸ J₀)).obj K.cochainComplex),
      transpose J₀ _ _ g.hom ≫ Q.map (ρ(K) ≫ (Γc(A)).map b) = Q.map ((Γc(A)).map a) := by
  let β := Q.map (ρ(K) ≫ (Γc(A)).map b)
  have : IsIso β := (isIso_Q_map_iff_quasiIso _ _).mpr (restriction_quasiIso (terminal C) K b w)
  let g := (transpose J₀ _ _).symm (Q.map ((Γc(A)).map a) ≫ inv β)
  have hg : transpose J₀ _ _ g ≫ β = Q.map ((Γc(A)).map a) := by
    rw [show g = _ from rfl, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hiso : IsIso g := projection_at (terminal C) k hi hp J K a b ha w g hg
  exact ⟨@asIso _ _ _ _ g hiso,hg⟩

private def smallLim (R : Type u) [CommRing R] (Z : Type u) [SmallCategory Z] :
    DerivedCategory.Plus (Z ⥤ ModuleCat.{u} R) ⥤ DerivedCategory.Plus (ModuleCat.{u} R) :=
  (lim : (Z ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightDerivedFunctorPlus

private def calcIso {R : Type u} [CommRing R] {X : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution X) :
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim R C ⋙ DerivedCategory.Plus.ι).obj X ≅
      Q.obj ((Γc(R)).obj J.cochainComplex) :=
  (lim : (C ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusInjectiveResolutionIso X (resolution J) ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex (limIso C R) (.up ℤ)).app J.cochainComplex)

private theorem calcNat {R : Type u} [CommRing R] {X Y : C ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution X) (K : InjectiveResolution Y) (f : X ⟶ Y)
    (s : J.cochainComplex ⟶ K.cochainComplex)
    (h : J.ι' ≫ s = (CochainComplex.singleFunctor _ 0).map f ≫ K.ι') :
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim R C ⋙ DerivedCategory.Plus.ι).map f ≫
      (calcIso K).hom = (calcIso J).hom ≫ Q.map ((Γc(R)).map s) := by
  let := (Γ(R)).additive_of_preserves_binary_products
  exact calculation lim (limIso C R) J K f s h

private theorem compare {L : Type*} [Category* L] (X : L ⥤ C ⥤ ModuleCat.{u} A)
    (Y : L ⥤ C ⥤ ModuleCat.{u} (A ⧸ J₀))
    (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ J₀))
    (k : X ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars q) ⟶ Y)
    (hi : ∀ l i, IsIso (liftReduction ((k.app l).app i))) :
    Nonempty (X ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim A C ⋙ reduceToBase J₀ ≅
      Y ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim (A ⧸ J₀) C ⋙ DerivedCategory.Plus.ι) := by
  let J l := injectiveResolution (X.obj l)
  let K l := injectiveResolution (Y.obj l)
  choose I hge hinj b hb a ha using fun l => chartResolution (k.app l) (J l) (K l)
  choose g hg using fun l => pointwise (k.app l) (hi l) hp (J l) (K l) (a l) (b l) (ha l)
  refine ⟨NatIso.ofComponents (fun l => (red).mapIso (calcIso (J l)) ≪≫ g l ≪≫ (calcIso (K l)).symm) ?_⟩
  intro l l' m
  obtain ⟨s,hs⟩ := extendResolution (J l)
    ((CochainComplex.singleFunctor _ 0).map (X.map m) ≫ (J l').ι')
  obtain ⟨t,ht⟩ := extendResolution (K l)
    ((CochainComplex.singleFunctor _ 0).map (Y.map m) ≫ (K l').ι')
  have : (I l').IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  have hn := natural (terminal C) w (x := X.map m) (y := Y.map m)
    (k := k.app l) (k' := k.app l') (k.naturality m) hs ht (ha l) (ha l') (hg l) (hg l')
  let R (T : Type u) [CommRing T] := DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim T C ⋙
    DerivedCategory.Plus.ι
  change (red).map ((R A).map (X.map m)) ≫
    (red).map (calcIso (J l')).hom ≫ (g l').hom ≫ (calcIso (K l')).inv =
      ((red).map (calcIso (J l)).hom ≫ (g l).hom ≫ (calcIso (K l)).inv) ≫ (R (A ⧸ J₀)).map (Y.map m)
  have h := calcNat (K l) (K l') _ t ht
  have h' : (calcIso (K l)).inv ≫ (R (A ⧸ J₀)).map (Y.map m) =
      Q.map ((Γc(A ⧸ J₀)).map t) ≫ (calcIso (K l')).inv := by
    apply (Iso.inv_comp_eq _).mpr
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  erw [← Category.assoc, ← Functor.map_comp, calcNat _ _ _ s hs, Functor.map_comp,
    Category.assoc, ← Category.assoc _ (g l').hom, hn, Category.assoc,
    Category.assoc, Category.assoc, h']

end


section
attribute [local instance] diagram_injectives
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  CategoryTheory.IsGrothendieckAbelian.hasExt
variable {L : Type*} [Category* L] {Z : Type (u+1)} [Category.{u} Z] [EssentiallySmall.{u} Z]
section
variable {I : Type (u+1)} [Category.{u} I] [EssentiallySmall.{u} I]
  {J : Type u} [SmallCategory J] {B : Type*} [Category* B]
private def push (T : B ⥤ I ⥤ ModuleCat.{u} A)
    (U : (I ⥤ ModuleCat.{u} A) ⥤ J ⥤ ModuleCat.{u} A)
    [U.Additive] [U.PreservesInjectiveObjects]
    (e : lim ≅ U ⋙ (lim : (J ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A))
    (h : ∀ b, U.rightAcyclic (T.obj b)) :
    T ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A I ≅
      T ⋙ U ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim A J :=
  let i : derivedLimit A I ≅ U.rightDerivedFunctorPlus ⋙ smallLim A J :=
    Functor.rightDerivedFunctorPlusNatIso e ≪≫
      Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic U
        (lim : (J ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)
        (fun E hE => by
          have : Injective (U.obj E) := U.injective_obj_of_injective hE
          exact Functor.rightAcyclic_of_injective _ _)
  Functor.isoWhiskerLeft (T ⋙ DerivedCategory.Plus.singleFunctor _ 0) i ≪≫
    Functor.isoWhiskerRight (Precision.single T U h) (smallLim A J)

private def reindex (T : B ⥤ I ⥤ ModuleCat.{u} A)
    (e : J ≌ I) :
    T ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A I ≅
      T ⋙ (Functor.whiskeringLeft _ _ _).obj e.functor ⋙
        DerivedCategory.Plus.singleFunctor _ 0 ⋙ smallLim A J := by
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj e.functor
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (e.toAdjunction.whiskerLeft (ModuleCat.{u} A))
  exact push T W (Functor.Initial.limIso e.functor).symm (fun _ => W.rightAcyclic_of_exact _)

end

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For a perfect quotient,
pointwise derived base change on a diagram passes to derived limits,
naturally in an arbitrary parameter category. -/
public theorem comparison (X : L ⥤ Z ⥤ ModuleCat.{u} A) (Y : L ⥤ Z ⥤ ModuleCat.{u} (A ⧸ J₀))
    (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ J₀))
    (k : X ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars q) ⟶ Y)
    (hi : ∀ l i, IsIso (liftReduction ((k.app l).app i))) :
    Nonempty (X ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A Z ⋙ reduceToBase J₀ ≅
      Y ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit (A ⧸ J₀) Z ⋙ DerivedCategory.Plus.ι) := by
  let e := (equivSmallModel.{u} Z).symm
  let U (R : Type u) [CommRing R] := (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj e.functor
  obtain ⟨d⟩ := compare (X ⋙ U A) (Y ⋙ U (A ⧸ J₀)) hp (Functor.whiskerRight k (U (A ⧸ J₀)))
    (fun l i => hi l (e.functor.obj i))
  exact ⟨Functor.isoWhiskerRight (reindex X e) (reduceToBase J₀) ≪≫ d ≪≫
    Functor.isoWhiskerRight (reindex Y e).symm DerivedCategory.Plus.ι⟩

end
end Masullo.ADIV.UncompletedCoefficientComparison.Projection
