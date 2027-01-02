module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Formal
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Push
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Witt

/-!
# Pullback along the identity of a model is invertible

Paper: Complete, Theorem I.3.5.3.1, p. 102. For the identity map of a separated model the change
of pro-étale sites is an equivalence, and the maps of Witt sheaves, of completed period complexes
and of décalages are isomorphisms. Hence so is the pullback on formal sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification AnalyticEtale PullbackClosure PullbackFinal ProperPullback
open PushComposition FixedCech.Rigid
open Stacks.DerivedFunctor
open scoped NormedField Valued
open AlgebraicGeometry (Scheme Spec)
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify

section General

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞}

private theorem unit_map_isIso (a : L ⊣ R) [L.IsEquivalence] {X : 𝒞} {Y Z : 𝒟}
    (f : L.obj X ⟶ Y) (g : Y ⟶ Z) (hf : IsIso f) (hg : IsIso g) :
    IsIso (a.unit.app X ≫ R.map (f ≫ g)) := by
  infer_instance

private theorem isIso_of_square (U : 𝒞 ⥤ 𝒟) {X X' : 𝒞} {Z Z' : 𝒟} {i : Z ⟶ U.obj X}
    {j : Z' ⟶ U.obj X'} {k : Z ⟶ Z'} (a : X ⟶ X') (hi : IsIso i) (hj : IsIso j)
    (ha : IsIso a) (h : k ≫ j = i ≫ U.map a) : IsIso k := by
  have : IsIso (k ≫ j) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right k j

private theorem map_hom_isIso (U : 𝒞 ⥤ 𝒟) {X X' : 𝒞} (a : X ≅ X') : IsIso (U.map a.hom) :=
  inferInstance

end General

section Sites

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B)
    [u.IsContinuous J K] [RepresentablyFlat u]

private theorem etaPush_isIso [(derivedPush J K A u).IsEquivalence]
    (N : DerivedCategory (Sheaf K (ModuleCat.{1} A))) :
    IsIso ((sheafifiedEtaPush J K A x u).app N) := by
  let a := siteAdjunction J K A u
  have := a.isEquivalence_left_of_isEquivalence_right
  have h := sheafifiedEtaPull_transpose J K A x u (a.counit.app N)
  have e : (a.homEquiv _ _) (a.counit.app N) = 𝟙 _ := by
    rw [Adjunction.homEquiv_unit]
    exact a.right_triangle_components N
  rw [e, (sheafifiedEta J A x).map_id, Category.id_comp, Adjunction.homEquiv_unit] at h
  change IsIso ((sheafifiedEtaPush J K A x u).app ((𝟭 _).obj N))
  rw [← h]
  have i := sheafifiedEtaPull_isIso J K A x u
  exact unit_map_isIso a _ _ (NatIso.isIso_app_of_isIso _ _)
    (Functor.map_isIso (sheafifiedEta K A x) (a.counit.app N))

private theorem identityPush_equivalence : (derivedPush J J A (𝟭 C)).IsEquivalence := by
  have : (derivedPull J J A (𝟭 C)).IsEquivalence :=
    Functor.isEquivalence_of_iso (derivedPullId J A).symm
  exact (siteAdjunction J J A (𝟭 C)).isEquivalence_right_of_isEquivalence_left

private theorem sectionsMap_isIso {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))} (f : X ⟶ (derivedPush J K A u).obj Y)
    [IsIso f] : IsIso (sectionsMap J K A u f) := by
  unfold sectionsMap
  infer_instance

end Sites

section Models

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "m" => (formalMap D D (𝟙 Y) (Category.id_comp p) :
  ModelCover.rigid D ⟶ ModelCover.rigid D)
local notation "ι" => Category.id_comp p

private theorem identityMap_isIso : IsIso m := by
  rw [formalMap_id]
  infer_instance

private theorem identityModule_isIso :
    IsIso (periodModule_pullback c D D (𝟙 Y) (Category.id_comp p)) := by
  have := identityMap_isIso c D
  have := wittChange_iso (X := D.rigid) (Y := D.rigid) m (rigid_analytic D) (rigid_analytic D) l.val
  exact scalarModuleMap_iso (formalWittBase c D) _ _ _

private theorem identityComplex_isIso :
    IsIso (formalPeriodComplex_pullback c D D (𝟙 Y) (Category.id_comp p)) := by
  have := identityMap_isIso c D
  have := identityModule_isIso c D
  have := proPushEquivalence (X := D.rigid) (Y := D.rigid) m (rigid_analytic D) (rigid_analytic D)
    (ModuleCat.{1} A)
  rw [formalPeriodComplex_pullback_eq]
  have := koszulCompletionPush_isIso (ProEtale.analyticTopology D.rigid (rigid_analytic D))
    (ProEtale.analyticTopology D.rigid (rigid_analytic D)) A
    (proChange (X := D.rigid) (Y := D.rigid) m (rigid_analytic D) (rigid_analytic D)) l.val
    (periodModule_pullback c D D (𝟙 Y) (Category.id_comp p))
  infer_instance

variable [AlgebraicGeometry.IsSeparated p]

private theorem identityTransfer_isIso :
    IsIso (etaTransfer c D D (𝟙 Y) (Category.id_comp p)) := by
  have := identityComplex_isIso c D
  have : IsIso (beforeEtaPush c D D (𝟙 Y) (Category.id_comp p)) := by
    unfold beforeEtaPush
    infer_instance
  have : (derivedPush (formalZariski p) (formalZariski p) A
      (formalOpenMap (𝟙 Y) (Category.id_comp p))).IsEquivalence :=
    identityPush_equivalence (formalZariski p) A
  have := etaPush_isIso (formalZariski p) (formalZariski p) A (periodMu c)
    (formalOpenMap (𝟙 Y) (Category.id_comp p))
    ((RνFormal A D).obj (formalPeriodComplex c D))
  exact sectionsMap_isIso _ _ _ _ _

/-- Pullback on formal sections along the identity of a separated model is an isomorphism. -/
theorem formalSections_pullback_id_isIso :
    IsIso (formalSections_pullback c D D (𝟙 Y) (Category.id_comp p)) := by
  have := identityTransfer_isIso c D
  exact isIso_of_square (Functor.mapDerivedCategory (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := Ainf c)).symm.toRingHom))
    (etaTransfer c D D (𝟙 Y) (Category.id_comp p))
    (map_hom_isIso _ (etaPresentation c D)) (map_hom_isIso _ (etaPresentation c D)) this
    (formalSections_pullback_transfer c D D (𝟙 Y) (Category.id_comp p))

end Models

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
