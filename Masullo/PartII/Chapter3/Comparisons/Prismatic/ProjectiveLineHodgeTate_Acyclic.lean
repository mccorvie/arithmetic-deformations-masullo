module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Cech
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorExtendHomology
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Sections
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingOnCofinalCoveringsLargeCoefficients
import StacksFrontier.Homology.DerivedIndexing.Extend
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite

/-!
# Derived sections of sheaves of modules and of abelian groups

The cohomology of the derived sections `chartSections X S V` of one sheaf placed in degree zero is
the classical right derived functor of sections over `V`. It vanishes in positive degrees as soon
as the cohomology of the underlying sheaf of abelian groups does.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits Opposite

universe u

section DerivedFunctor

variable {A : Type*} [Category* A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
  [TauCeti.HasKInjectiveResolutions A]

/-- The cohomology of the total right derived functor of one object in degree zero is the
classical right derived functor. -/
private def homologyDerivedIso (F : A ⥤ B) [F.Additive] (X : A) (n : ℕ) :
    (DerivedCategory.homologyFunctor B n).obj
        (F.rightDerivedFunctor.obj ((DerivedCategory.singleFunctor A 0).obj X)) ≅
      (F.rightDerived n).obj X :=
  let I := injectiveResolution X
  have : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  (DerivedCategory.homologyFunctor B n).mapIso
      (F.rightDerivedFunctor.mapIso
        ((DerivedCategory.singleFunctorIsoCompQ A 0).app X ≪≫ asIso (DerivedCategory.Q.map I.ι')) ≪≫
        F.rightDerivedFunctorObjIso I.cochainComplex) ≪≫
    (DerivedCategory.homologyFunctorFactors B n).app _ ≪≫
    (HomologicalComplex.homologyFunctor B _ (n : ℤ)).mapIso
      (Stacks.DerivedIndexing.mapExtendIsoSymm F ComplexShape.embeddingUpNat I.cocomplex) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (by simp) ≪≫
    (I.isoRightDerivedObj F n).symm

end DerivedFunctor

section Site

variable {D : Type (u + 1)} [SmallCategory D] (J : GrothendieckTopology D)

section Sections

variable (S : Type u) [CommRing S]

/-- Sections over an object of sheaves of modules. -/
@[expose] def sectionsAt (V : D) : Sheaf J (ModuleCat.{u + 1} S) ⥤ ModuleCat.{u + 1} S :=
  sheafToPresheaf J (ModuleCat.{u + 1} S) ⋙ (evaluation _ _).obj (op V)

instance sectionsAtAdditive (V : D) : (sectionsAt J S V).Additive where
  map_add := rfl

instance sectionsAtLimits (V : D) : PreservesFiniteLimits (sectionsAt J S V) := by
  unfold sectionsAt
  infer_instance

end Sections

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A : Type (u + 1)) [CommRing A]

/-- The underlying sheaf of abelian groups of a sheaf of modules. -/
private def toAb {S : Type*} [CommRing S] (J : GrothendieckTopology D) :
    Sheaf J (ModuleCat.{u + 1} S) ⥤ Sheaf J Ab.{u + 1} :=
  sheafCompose J (forget₂ (ModuleCat.{u + 1} S) Ab.{u + 1})

private theorem forget_exact : PreservesFiniteLimits (toAb (S := A) J) ∧
    PreservesFiniteColimits (toAb (S := A) J) := by
  let e := constantModuleSheafEquivalence.{u + 1} A J
  let H := SheafOfModules.toSheaf.{u + 1} (constantRingSheaf A J)
  have h : e.inverse ⋙ H ≅ toAb J := Functor.isoWhiskerRight e.counitIso (toAb J)
  have : PreservesFiniteColimits H :=
    ObjectSections.toSheaf_preservesFiniteColimits J (constantRingSheaf A J)
  exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩

private theorem injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

private theorem forget_acyclic (U : D) (X : Sheaf J (ModuleCat.{u + 1} A)) (hX : Injective X)
    (q : ℕ) : IsZero ((((sheafSections J Ab.{u + 1}).obj (op U)).rightDerived (q + 1)).obj
      ((toAb J).obj X)) := by
  let e := constantModuleSheafEquivalence.{u + 1} A J
  have : Injective (e.inverse.obj X) := injective_equiv e.symm X hX
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{u + 1}
      J (constantRingSheaf A J) (e.inverse.obj X) U q)
    (((sheafSections J Ab.{u + 1}).obj (op U)).rightDerived (q + 1) |>.mapIso
      ((toAb J).mapIso (e.counitIso.app X).symm))

end Coefficients

section Transfer

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Higher sections over `V` vanish for a sheaf of modules if they vanish for the underlying sheaf
of abelian groups. -/
private theorem sectionsAt_isZero (S : Type u) [CommRing S] (V : D)
    (F : Sheaf J (ModuleCat.{u + 1} S))
    (h : ∀ q : ℕ, IsZero ((((sheafSections J Ab.{u + 1}).obj (op V)).rightDerived (q + 1)).obj
      ((sheafCompose J (forget₂ (ModuleCat.{u + 1} S) Ab.{u + 1})).obj F))) (q : ℕ) :
    IsZero (((sectionsAt J S V).rightDerived (q + 1)).obj F) := by
  let A := ULift.{u + 1} S
  let E : ModuleCat.{u + 1} S ≌ ModuleCat.{u + 1} A :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  let e : Sheaf J (ModuleCat.{u + 1} S) ≌ Sheaf J (ModuleCat.{u + 1} A) :=
    Stacks.EtaleCohomology.sheafComposeEquivalence J E
  obtain ⟨h₁, h₂⟩ := forget_exact J A
  let L : Sheaf J (ModuleCat.{u + 1} S) ⥤ Sheaf J Ab.{u + 1} := e.functor ⋙ toAb J
  let G : Sheaf J Ab.{u + 1} ⥤ Ab.{u + 1} := (sheafSections J Ab.{u + 1}).obj (op V)
  let W := forget₂ (ModuleCat.{u + 1} S) Ab.{u + 1}
  have hL : PreservesFiniteLimits L := inferInstance
  have : PreservesFiniteColimits L := inferInstance
  have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hL
  have hi : ∀ I : Sheaf J (ModuleCat.{u + 1} S), Injective I → G.rightAcyclic (L.obj I) := by
    intro I hI
    apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mpr
    rintro (_ | q) hp
    · exact (Nat.lt_irrefl _ hp).elim
    · exact forget_acyclic J A V _ (injective_equiv e I hI) q
  have i : sectionsAt J S V ⋙ W ≅ L ⋙ G := Iso.refl _
  have hz : IsZero (W.obj (((sectionsAt J S V).rightDerived (q + 1)).obj F)) := (h q).of_iso
    ((((sectionsAt J S V).rightDerivedCompIso W (q + 1)).app F).symm ≪≫
      (Functor.rightDerivedIsoOfNatIso i (q + 1)).app F ≪≫
      Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso L G hi F
        (L.rightAcyclic_of_exact F) (q + 1))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply W.map_injective
  rw [W.map_id, W.map_zero]
  exact hz.eq_of_src _ _

end Transfer

end Site

section Charts

open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
open AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  (S : Type u) [CommRing S]

/-- Čech criterion on the formal étale site. If the positive Čech cohomology of the underlying
abelian sheaf vanishes on finite affine covers of affine charts, then the higher derived sections
over affine charts vanish. -/
theorem sectionsAt_isZero_of_cech (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S))
    (h : ∀ (V : FormalEt Y) (E : PreZeroHypercover.{u} V), AffineCover V E → ∀ m : ℕ,
      letI := fun q i => formalEt_hasProduct E q i
      IsZero (Stacks.CechSite.cechCohomology E
        (F.obj ⋙ forget₂ (ModuleCat.{u + 1} S) AddCommGrpCat.{u + 1}) (m + 1)))
    {V : FormalEt Y} (hV : V ∈ affineCharts Y) (q : ℕ) :
    IsZero (((sectionsAt (JEt Y) S V).rightDerived (q + 1)).obj F) := by
  apply sectionsAt_isZero
  intro q
  exact Stacks.CechSite.isZero_rightDerived_sheafSections_of_cechCohomology_isZero.{u + 1, u}
    (JEt Y) (affineCharts Y) (fun V => {E | AffineCover V E.val})
    (fun E _ m i => formalEt_hasProduct E.val m i)
    (fun E hE => ⟨hE.target, hE.source, hE.product_mem⟩)
    (fun V hV R hR => by
      obtain ⟨E, hE, hR⟩ := exists_affineCover V hV R hR
      exact ⟨⟨E, hE.sieve_mem⟩, hE, hR⟩)
    _ (fun E hE m hm => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact h _ E.val hE m) V hV (q + 1) (Nat.succ_pos _)

/-- The cohomology of the derived sections over a chart of one sheaf in degree zero is the
classical right derived functor of sections. -/
def chartCohomologyIso (V : FormalEt Y) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) n).obj
        ((chartSections Y S V).obj ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      ((sectionsAt (JEt Y) S V).rightDerived n).obj F :=
  let T := (evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
  let U := sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)
  (T.mapDerivedCategoryHomologyIso n).app
      (U.rightDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj F)) ≪≫
    T.mapIso (homologyDerivedIso U F n) ≪≫ ((U.rightDerivedCompIso T n).app F).symm

/-- The derived sections over a chart of a sheaf in degree zero have no negative cohomology. -/
theorem chartCohomology_negative (V : FormalEt Y) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S))
    (n : ℤ) (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) n).obj
      ((chartSections Y S V).obj ((DerivedCategory.singleFunctor _ 0).obj F))) := by
  have := HodgeTateChart.chartSections_ge Y S V ((DerivedCategory.singleFunctor _ 0).obj F) 0
    inferInstance
  exact DerivedCategory.isZero_of_isGE _ 0 n hn

/-- The chart comparison evaluated on the chosen injective resolution. -/
theorem chartCohomologyIso_formula (V : FormalEt Y)
    (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (n : ℕ) :
    chartCohomologyIso S V F n =
      let T := (evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op V)
      let U := sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)
      let I := injectiveResolution F
      have : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
      (T.mapDerivedCategoryHomologyIso n).app
          (U.rightDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj F)) ≪≫
        T.mapIso ((DerivedCategory.homologyFunctor _ n).mapIso
          (U.rightDerivedFunctor.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app F ≪≫
            asIso (DerivedCategory.Q.map I.ι')) ≪≫ U.rightDerivedFunctorObjIso I.cochainComplex) ≪≫
          (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
          (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
            (Stacks.DerivedIndexing.mapExtendIsoSymm U ComplexShape.embeddingUpNat I.cocomplex) ≪≫
          HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (by simp) ≪≫
          (I.isoRightDerivedObj U n).symm) ≪≫ ((U.rightDerivedCompIso T n).app F).symm := by
  rfl

end Charts

end Masullo.ADIV.PrimeComparison.LineCohomology
