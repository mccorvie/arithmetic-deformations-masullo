module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Resolution
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Rows
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechExact
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Descent of the abelian diagram on the actual thickenings

Paper: Complete Theorem II.3.8.2.1, p. 208. Identify the two descriptions of sections
over a chart by evaluation on the elements of its open subobject. In particular the
degree zero augmentation evaluates at the very same simplex in both descriptions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open ChartThickening OpenDescent
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive
attribute [local instance high] instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Derived

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]

private theorem single_iso (F G : A ⥤ C) [F.Additive] [G.Additive] (t : F ⟶ G) (X : A)
    (h : IsIso (Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X)))) : IsIso (t.app X) := by
  let g := (NatTrans.mapHomologicalComplex t (.up ℤ)).app
    ((HomologicalComplex.single A (.up ℤ) 0).obj X)
  have : IsIso (Q.map g) := (NatIso.isIso_map_iff (quotientCompQhIso C) g).mp
    (Plus.ι.map_isIso (Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatTrans t).app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X))))
  have e : (HomologicalComplex.single C (.up ℤ) 0).map (t.app X) =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X ≫
        g ≫ (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app X := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [g, HomologicalComplex.single_map_f_self, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      NatTrans.mapHomologicalComplex_app_f, Category.assoc, t.naturality_assoc,
      ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
  have : IsIso ((singleFunctor C 0).map (t.app X)) := by
    apply (NatIso.isIso_map_iff (singleFunctorIsoCompQ C 0) _).mpr
    change IsIso (Q.map ((HomologicalComplex.single C (.up ℤ) 0).map (t.app X)))
    rw [e, Q.map_comp, Q.map_comp]
    infer_instance
  exact isIso_of_reflects_iso _ (singleFunctor C 0)

private theorem strict_of_derived (F : A ⥤ C) (V : A ⥤ B) (L : B ⥤ C)
    [F.Additive] [V.Additive] [L.Additive] (t : F ⟶ V ⋙ L)
    (h : IsIso (Finite.chartDerivedRestriction F V L t))
    (hv : ∀ I, Injective I → L.rightAcyclic (V.obj I)) (X : A) [Injective X] :
    IsIso (t.app X) := by
  let K := (HomotopyCategory.Plus.singleFunctor A 0).obj X
  have hinj (i : ℤ) : Injective (K.obj.as.X i) := by
    by_cases hi : i = 0
    · subst i
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi).injective
  have := L.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic
    (V.mapHomotopyCategoryPlus.obj K) (fun i => hv _ (hinj i))
  have hi : IsIso (F.rightDerivedFunctorPlusUnith.app K ≫
      (Finite.chartDerivedRestriction F V L t).app K) := by infer_instance
  rw [Finite.chartDerivedRestriction_unit] at hi
  rw [isIso_comp_right_iff] at hi
  exact single_iso F _ t X hi

end Derived


section Sections

variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u+1}] (I : Sheaf J AddCommGrpCat.{u+1}) (P : Cᵒᵖ ⥤ Type (u+1))

private def readValues : SiteCech.sectionsOn P I ⟶ (sectionsOn.obj I.obj).obj (op P) :=
  AddCommGrpCat.ofHom
    { toFun := fun a => ⟨fun _ x => SiteCech.valueAt I x a,
        fun _ _ k x => SiteCech.valueAt_restrict k x a⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private theorem readValues_iso : IsIso (readValues I P) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun a b h => ?_, fun s => ?_⟩
  · exact SiteCech.free_hom_ext fun V x => congrArg (evalAt I.obj (P := P) V x) h
  · let t : sectionsGroup I.obj P := s
    obtain ⟨a, ha⟩ := SiteCech.free_hom_exists (P := P) (I := I) t.val t.property
    exact ⟨a, sectionsOn_ext I.obj ha⟩

end Sections

section Charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S)) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "site" n:arg => @finiteSite S _ p (crystallineBaseAlgebra p N) γ _ special n
local notation:max "Cr" n:arg => CrystallineThickening
  (@finiteSite S _ p (crystallineBaseAlgebra p N) γ _ special n)

variable (n : ℕ)
local notation "T" => finiteThickenings p N f n

private def readChart (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    (cechChartSections I).obj C ≅ ((chartSections p N f n).obj I).obj C :=
  @asIso _ _ _ _ (readValues I (chartSheaf N n C)) (readValues_iso _ _)

private theorem readChart_eval (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    (C : DiagonalChart f) :
    (readChart p N f n I C).hom ≫ ((simplexEvaluation p N f n).app I).app (C,⦋0⦌) =
      ((chartAugmentation I).app C).f 0 :=
  (chartAugmentation_zero I C).symm

private theorem strict (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) [Injective I] :
    IsIso ((restriction T).app I) := by
  have := strict_of_derived (globalSections (site n)) (chartSections p N f n) lim
    (chartRestriction p N f n) (chartOpenRestriction_isIso p N f n)
    (fun Y _ => (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).mpr
      (chart_higherLimits_isZero Y)) I
  refine rows_isIso ((simplexEvaluation p N f n).app I) ((chartRestriction p N f n).app I)
    _ (fun C k => ?_) (fun C => ?_) (fun C x hx => ?_)
  · rw [← Category.assoc, chartRestriction_π]
    refine (chartCone_simplexEvaluation p N f n I (C,k)).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (limit.pre_π I.obj T (C,k)))).symm
  · let e := readChart p N f n I C
    have ht : Function.Surjective e.hom := ((ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso e.hom)).surjective
    intro x y h
    obtain ⟨a, rfl⟩ := ht x
    obtain ⟨b, rfl⟩ := ht y
    exact congrArg e.hom (chartValue_zero_injective I C h)
  · obtain ⟨a, ha⟩ := (chartSections_exact_zero I C x).mp hx
    exact ⟨(readChart p N f n I C).hom a, ha⟩

private theorem abelian_acyclic (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1})
    [Injective I] : lim.rightAcyclic (T ⋙ I.obj) := by
  refine rows_acyclic ((simplexEvaluation p N f n).app I)
    ((Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).mpr
      (chart_higherLimits_isZero I)) fun C => ?_
  let e := readChart p N f n I C
  have := chartAugmentation_quasiIso I C
  refine ⟨(CochainComplex.single₀ _).map e.inv ≫ (chartAugmentation I).app C, ?_,
    quasiIso_comp ((CochainComplex.single₀ _).map e.inv) ((chartAugmentation I).app C)⟩
  erw [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    ← readChart_eval, Iso.inv_hom_id_assoc]

/-- The map from global sections to the ordinary limit is the restriction map. -/
theorem chart_isIso (I : Sheaf (smallTopology (site n)) AddCommGrpCat.{u+1}) :
    IsIso ((restriction T).app I) :=
  restriction_isIso T (fun Y _ => strict p N f n Y) I

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluation of an injective module
sheaf on all the finite thickenings gives a limit-acyclic diagram of abelian groups. -/
theorem chart_acyclic (M : ModuleSheaf (site n)) [Injective M] :
    lim.rightAcyclic (T ⋙ ((toAbelianSheaf (site n)).obj M).obj) :=
  restriction_acyclic T (fun Y _ => strict p N f n Y)
    (fun Y _ => abelian_acyclic p N f n Y) M

end Charts
end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
