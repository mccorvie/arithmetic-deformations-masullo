module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Sections
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Points
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Homology.Factorizations.CM5a

/-!
Derived sections with large coefficients. This compares a source calculation
in small modules and an ambient calculation in large modules in a common
category of diagrams, keeping the exact coefficient action.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open StacksDraft.StupidFiltration
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u
local notation "upZ" => ComplexShape.up ℤ

section Abstract

variable {D E M B : Type*} [Category* D] [Category* E] [Category* M] [Category* B]
  [Abelian D] [Abelian E] [Abelian M] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
  (T : D ⥤ M) [T.Additive] (V : D ⥤ E) [V.Additive] (L : E ⥤ B) [L.Additive]
  (H : M ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

private def compute (K : CochainComplex.Plus D) (I : CochainComplex.Plus D)
    (a : K.obj ⟶ I.obj) (ha : QuasiIso a) (hi : ∀ n, Injective (I.obj.X n)) :
    derivedObj T K.obj K.property ≅ Q.obj ((T.mapHomologicalComplex upZ).obj I.obj) := by
  let i : Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj K) ≅
      Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj I) :=
    Plus.ι.preimageIso ((quotientCompQhIso D).app _ ≪≫ asIso (Q.map a) ≪≫
      (quotientCompQhIso D).symm.app _)
  let Y := (HomotopyCategory.Plus.quotient _).obj I
  have := T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic Y
    (fun n => T.rightAcyclic_of_injective (I.obj.X n))
  exact Plus.ι.mapIso (T.rightDerivedFunctorPlus.mapIso i ≪≫
    (asIso (T.rightDerivedFunctorPlusUnith.app Y)).symm) ≪≫
    T.mapHomologicalComplexQhIso I.property

/-- Derive a comparison with a diagram of restrictions. It suffices to
compare sections on injectives, and to compute restrictions of the given
complex by termwise restriction. -/
public def deriveDiagram (t : T ⋙ H ⟶ V ⋙ L)
    (ht : ∀ I, Injective I → IsIso (t.app I))
    (hv : ∀ I, Injective I → Injective (V.obj I))
    (K : CochainComplex.Plus D)
    (hk : ∀ (I : CochainComplex.Plus D) (a : K.obj ⟶ I.obj), QuasiIso a →
      (∀ n, Injective (I.obj.X n)) → QuasiIso ((V.mapHomologicalComplex upZ).map a)) :
    H.mapDerivedCategory.obj (derivedObj T K.obj K.property) ≅
      derivedObj L (V.mapCochainComplexPlus.obj K).obj (V.mapCochainComplexPlus.obj K).property := by
  let n := K.property.choose
  have hn : K.obj.IsStrictlyGE n := K.property.choose_spec
  have res := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K.obj n
  let J := res.choose
  let a : K.obj ⟶ J := res.choose_spec.choose
  have ha : QuasiIso a := res.choose_spec.choose_spec.choose
  have hj : ∀ j, Injective (J.X j) := res.choose_spec.choose_spec.choose_spec.choose
  have hb : J.IsStrictlyGE n := res.choose_spec.choose_spec.choose_spec.choose_spec
  let I : CochainComplex.Plus D := ⟨J,n,hb⟩
  let g := (NatTrans.mapHomologicalComplex t upZ).app J
  have (j : ℤ) : IsIso (g.f j) := ht (J.X j) (hj j)
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  let i := compute L (V.mapCochainComplexPlus.obj K) (V.mapCochainComplexPlus.obj I)
    ((V.mapHomologicalComplex upZ).map a) (hk I a ha hj) (fun j => hv _ (hj j))
  exact H.mapDerivedCategory.mapIso (compute T K I a ha hj) ≪≫
    H.mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (asIso g) ≪≫ i.symm

end Abstract

section Large

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]

/-- Derived limit for a bounded-below chart complex in the coefficient
universe used by the crystalline site. -/
@[expose] public def chartLimit (K : CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R)) :
    DerivedCategory (ModuleCat.{u+1} R) :=
  letI : EnoughInjectives (C ⥤ ModuleCat.{u+1} R) := CoefficientReduction.enoughDiagrams
  letI : (Functor.const C (C := ModuleCat.{u+1} R)).Additive := ⟨by intros; rfl⟩
  let L := lim (J := C) (C := ModuleCat.{u+1} R)
  letI : L.Additive := constLimAdj.right_adjoint_additive
  derivedObj L K.obj K.property

/-- The lifted diagram, formed before taking derived sections. -/
@[expose] public def largeDiagram (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ) :
    CochainComplex.Plus (C ⥤ ModuleCat.{u+1} R) :=
  let U := (Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  U.mapCochainComplexPlus.obj ⟨K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

/-- Raising the module universe commutes with derived sections of a chart diagram. -/
public def largeSectionsIso (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℕ) :
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.obj (sectionsOfComplex K) ≅
      chartLimit (largeDiagram K) := by
  letI := CoefficientReduction.diagram_injectives C R
  letI : EnoughInjectives (C ⥤ ModuleCat.{u+1} R) := CoefficientReduction.enoughDiagrams
  letI : (Functor.const C (C := ModuleCat.{u} R)).Additive := ⟨by intros; rfl⟩
  letI : (Functor.const C (C := ModuleCat.{u+1} R)).Additive := ⟨by intros; rfl⟩
  let T := lim (J := C) (C := ModuleCat.{u} R)
  let L := lim (J := C) (C := ModuleCat.{u+1} R)
  letI : T.Additive := constLimAdj.right_adjoint_additive
  letI : L.Additive := constLimAdj.right_adjoint_additive
  let H := ModuleCat.uliftFunctor.{u+1,u} R
  let V := (Functor.whiskeringRight C _ _).obj H
  have : V.PreservesInjectiveObjects := CoefficientReduction.whisker_injectives H
  let t : T ⋙ H ≅ V ⋙ L := preservesLimitNatIso H
  refine deriveDiagram T V L H t.hom (fun _ _ => inferInstance)
    (fun I _ => V.injective_obj I) ⟨K.extend ComplexShape.embeddingUpNat,0,inferInstance⟩ ?_
  intro I a ha _
  apply (quasiIso_iff_evaluation _).mpr
  intro c
  let W := (evaluation C (ModuleCat.{u} R)).obj c
  have : QuasiIso ((W.mapHomologicalComplex upZ).map a) :=
    (quasiIso_iff_evaluation a).mp ha c
  exact inferInstanceAs (QuasiIso ((H.mapHomologicalComplex upZ).map
    ((W.mapHomologicalComplex upZ).map a)))

end Large

section Resolution

variable {D E M : Type*} [Category* D] [Category* E] [Category* M]
  [Abelian D] [Abelian E] [Abelian M] [EnoughInjectives D] [EnoughInjectives E]
  (T : D ⥤ M) [T.Additive] (V : D ⥤ E) [V.Additive]

/-- Injective complexes are acyclic for the bounded-below derived unit. -/
public theorem derivedUnit_of_injective (P : CochainComplex.Plus D)
    (hp : ∀ n, Injective (P.obj.X n)) :
    IsIso (T.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj P)) :=
  T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic _
    (fun n => T.rightAcyclic_of_injective (P.obj.X n))

/-- The comparison read on a specified complex of injectives. -/
@[expose] public def computeOnInjectives {X P : CochainComplex.Plus D} (i : X ⟶ P)
    (hi : QuasiIso i.hom) (hp : ∀ n, Injective (P.obj.X n)) :
    derivedObj T X.obj X.property ≅ Q.obj ((T.mapHomologicalComplex upZ).obj P.obj) := by
  let a : Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj X) ≅
      Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj P) :=
    Plus.ι.preimageIso ((quotientCompQhIso D).app _ ≪≫ asIso (Q.map i.hom) ≪≫
      (quotientCompQhIso D).symm.app _)
  let Y := (HomotopyCategory.Plus.quotient _).obj P
  have := derivedUnit_of_injective T P hp
  exact Plus.ι.mapIso (T.rightDerivedFunctorPlus.mapIso a ≪≫
    (asIso (T.rightDerivedFunctorPlusUnith.app Y)).symm) ≪≫
    T.mapHomologicalComplexQhIso P.property

/-- Paper: Complete, II.3.8.2.1, pp. 208–209. In the case of an equivalence
and identity coefficients the comparison is calculated on one common
chosen resolution. Its existence proof does not affect the choice. -/
public theorem deriveDiagram_resolution [V.IsEquivalence] (G : E ⥤ M) [G.Additive]
    (t : T ⋙ 𝟭 M ≅ V ⋙ G) (K : CochainComplex.Plus D)
    (res : ∃ (P : CochainComplex D ℤ) (i : K.obj ⟶ P) (_ : QuasiIso i)
      (_ : ∀ j, Injective (P.X j)), P.IsStrictlyGE K.property.choose) :
    let P : CochainComplex.Plus D :=
      ⟨res.choose, K.property.choose, res.choose_spec.choose_spec.choose_spec.choose_spec⟩
    let i : K ⟶ P := ObjectProperty.homMk res.choose_spec.choose
    let hi : QuasiIso i.hom := res.choose_spec.choose_spec.choose
    let hp : ∀ j, Injective (P.obj.X j) := res.choose_spec.choose_spec.choose_spec.choose
    let g := (NatTrans.mapHomologicalComplex t.hom upZ).app P.obj
    letI : ∀ j, IsIso (g.f j) := fun j => inferInstanceAs (IsIso (t.hom.app (P.obj.X j)))
    letI : IsIso g := HomologicalComplex.Hom.isIso_of_components g
    let b := computeOnInjectives G (V.mapCochainComplexPlus.map i)
      (quasiIso_map_of_preservesHomology i.hom V) (fun j => V.injective_obj_of_injective (hp j))
    deriveDiagram T V G (𝟭 M) t.hom (fun _ _ => inferInstance)
      (fun _ h => V.injective_obj_of_injective h) K
      (fun _ a ha _ => quasiIso_map_of_preservesHomology a V (hφ := ha)) =
    (𝟭 M).mapDerivedCategory.mapIso (computeOnInjectives T i hi hp) ≪≫
      (𝟭 M).mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (asIso g) ≪≫ b.symm := by
  rfl

end Resolution

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
