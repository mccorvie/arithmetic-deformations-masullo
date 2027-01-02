module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization_Resolution
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Boundary
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Cycle normalization for the finite comparison

Paper: Complete I.3.5.3.2–3, pp. 103–104. Compute the given comparison on sections
of the big cycles, first as a class on the chosen shifted injective resolution,
then by transport of the spliced extension.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open CategoryTheory Limits Abelian HomologicalComplex Support Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard sheaf_enoughInjectives

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))
local notation "BigAb" => Sheaf (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) Ab₁

section
universe v u w a b r
variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {D : Type b} [Category.{a} D] [Abelian D] [HasExt.{r} D]
  {T : CochainComplex A ℕ} {Q P : D} (J : InjectiveResolution Q)
  (F : A ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (φ : (F.mapHomologicalComplex _).obj T ⟶ shifted J.cocomplex)

/-- The map on the extension given by any normalized cochain arrow. -/
theorem carry_spliced {e : ∀ n : ℕ, Ext.{w} (T.cycles (n+1)) (T.homology 1) n}
    (he : Spliced e)
    (hd : Spliced (shiftClass.{r} (shifted_onlyFirst J)))
    (a : F.obj (T.homology 1) ⟶ Q)
    (h : homologyMap φ 1 ≫ (shiftedFirst J).hom = ((T.sc 1).mapHomologyIso F).hom ≫ a)
    (n : ℕ) (s : P ⟶ F.obj (T.cycles (n+1))) :
    ((Ext.mk₀ (s ≫ mapCycle F φ (n+1))).comp (shiftClass (shifted_onlyFirst J) n)
      (zero_add n)).comp (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) =
      carry F (e n) s a := by
  rw [← Ext.mk₀_comp_mk₀_assoc, ← spliced_map F φ he hd n,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Category.assoc, h, Iso.inv_hom_id_assoc,
    ← Ext.comp_assoc_of_third_deg_zero]
  rfl
end

variable (m : ℕ) (X : Scheme.{0})
local notation "B" => (big m : CochainComplex BigAb ℕ)
local notation "G" => atScheme (op X)

/-- A section of big cycles as a class of the actual punctured cochains. -/
@[expose] def representative (n : ℕ) :
    (G).obj ((B).cycles (n+1)) ⟶ ((ProperPunctured.sections m).obj (op X)).homology (n+1) :=
  evalClass G B (n+1) ≫ homologyMap (sectionsIso m (op X)).hom (n+1)

theorem representative_surjective (n : ℕ) : Function.Surjective (representative m X n) :=
  ((AddCommGrpCat.epi_iff_surjective (homologyMap (sectionsIso m (op X)).hom (n+1))).mp
    inferInstance).comp (evalClass_surjective G B (n+1))

/-- The only change of cochain coordinates in the source is evaluation on kernels. -/
theorem representative_apply (n : ℕ) :
    representative m X n =
      (evalClass G B (n+1) ≫ homologyMap (torsionMap G m integers.cocomplex) (n+1)) ≫
        homologyMap ((TorsionTotal.part m _).map (valueIso integers.cocomplex (op X)).inv)
          (n+1) := by
  rw [representative, sectionsIso_hom]
  erw [homologyMap_comp, Category.assoc]

section
variable {D : Type 2} [Category.{1} D] [Abelian D]
  (F : BigAb ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [NeZero m] {Q : D} (c : F.obj (coefficients m) ≅ Q) (J : InjectiveResolution Q)
  (E : D ⥤ Ab₁) [E.Additive] (t : atScheme (op X) ⟶ F ⋙ E)

/-- The comparison takes representatives to the image cycles in the fixed resolution. -/
theorem onSections_representative (n : ℕ) :
    representative m X n ≫ homologyMap (onSections (X := X) F m c J E t) (n+1) =
      t.app ((B).cycles (n+1)) ≫ E.map (mapCycle F (toResolution F m c J) (n+1)) ≫
        evalClass E (shifted J.cocomplex) (n+1) := by
  rw [representative, Category.assoc, ← homologyMap_comp, onSections, Iso.hom_inv_id_assoc]
  exact evalClass_natural E _ G F (toResolution F m c J) t _

/-- The first cohomology coordinate used in the transport formula. -/
@[expose] def coefficientMap : F.obj ((B).homology 1) ⟶ Q :=
  F.map (bigFirst m).hom ≫ c.hom

/-- Any resolution comparison with the prescribed map on first cohomology transports
the spliced extension in the same way. -/
theorem normalized_carry (φ : (F.mapHomologicalComplex _).obj B ⟶ shifted J.cocomplex)
    (hφ : homologyMap φ 1 ≫ (shiftedFirst J).hom = (mappedFirst F m c).hom)
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J)))
    (n : ℕ) {P : D} (s : P ⟶ F.obj ((B).cycles (n+1))) :
    ((Ext.mk₀ (s ≫ mapCycle F φ (n+1))).comp (shiftClass (shifted_onlyFirst J) n)
      (zero_add n)).comp (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) =
      carry F (shiftClass.{2} (big_onlyFirst m) n) s (coefficientMap m F c) :=
  carry_spliced J F φ hb hj _ hφ n s
end

section
variable {D : Type 1} [Category.{0} D] (L : GrothendieckTopology D) {V : D}
  (v : IsTerminal V)
local notation "E" => Functor.obj (sheafSections L Ab₁) (op V)
local notation "P" => Functor.obj (constantSheaf L Ab₁) ℤ₁

local instance terminalAdditive : (E).Additive := ⟨by intros; rfl⟩
local instance terminalLimits : PreservesFiniteLimits E :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation L Ab₁).symm

/-- Terminal evaluation represented by the constant integers. -/
@[expose] def terminalEvaluation (v : IsTerminal V) : Evaluation E P := by
  have : (constantSheaf L Ab₁).Additive := (constantSheafAdj L Ab₁ v).left_adjoint_additive
  refine ⟨fun Y ↦ ((constantSheafAdj L Ab₁ v).homAddEquiv ℤ₁ Y).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _), ?_⟩
  intro Y Z f g
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj L Ab₁ v).homEquiv _ _ (f ≫ g)) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

variable (F : BigAb ⥤ Sheaf L Ab₁) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [NeZero m] {Q : Sheaf L Ab₁}
  (c : F.obj (coefficients m) ≅ Q) (J : InjectiveResolution Q) (t : atScheme (op X) ⟶ F ⋙ (sheafSections L Ab₁).obj (op V))

/-- The morphism from the constant integers classified by the given section. -/
@[expose] def sectionMap (v : IsTerminal V) (F : BigAb ⥤ Sheaf L Ab₁)
    (t : G ⟶ F ⋙ E) {Y : BigAb} (z : (G).obj Y) : P ⟶ F.obj Y :=
  ((terminalEvaluation L v).ev _).symm (t.app Y z)

/-- Cohomology in the coordinates of the actual shifted resolution. -/
def terminalClasses (v : IsTerminal V) (n : ℕ) :
    (((E).mapHomologicalComplex _).obj (shifted J.cocomplex)).homology (n+1) ≃+
      Sheaf.H.{2} Q n :=
  resolutionEquiv E (terminalEvaluation L v) J n

theorem terminalClasses_apply (n : ℕ) (z : (E).obj ((shifted J.cocomplex).cycles (n+1))) :
    terminalClasses L J v n (evalClass E (shifted J.cocomplex) (n+1) z) =
      ((Ext.mk₀ (((terminalEvaluation L v).ev _).symm z)).comp
        (shiftClass.{2} (shifted_onlyFirst J) n) (zero_add n)).comp
        (Ext.mk₀ (shiftedFirst J).hom) (add_zero n) :=
  resolutionEquiv_apply E (terminalEvaluation L v) J n z

/-- Paper: Complete I.3.5.3.2, p. 103. The cochain comparison on a section of cycles
is transport of the big extension with the prescribed coefficient identification. -/
theorem onSections_carry (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (z : (G).obj ((B).cycles (n+1))) :
    terminalClasses L J v n (homologyMap (onSections (X := X) F m c J E t) (n+1)
      (representative m X n z)) =
    carry F (shiftClass.{2} (big_onlyFirst m) n) (sectionMap X L v F t z)
      (coefficientMap m F c) := by
  rw [← AddCommGrpCat.comp_apply, onSections_representative, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply, terminalClasses_apply, ← normalized_carry m F c J _
      (toResolution_homology F m c J) hb hj n]
  have h := (terminalEvaluation L v).natural (sectionMap X L v F t z)
    (mapCycle F (toResolution F m c J) (n+1))
  unfold sectionMap at h ⊢
  rw [AddEquiv.apply_symm_apply] at h
  rw [← h, AddEquiv.symm_apply_apply]
end

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
