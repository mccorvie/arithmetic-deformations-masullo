module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.BoundedBelowRestriction
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.Algebra.Homology.Single
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusExactSquare
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactDerivedHomologyComposition

/-!
# Adjunction coherence and derived inverse-limit transposes (Strip 3a)

Abstract `rightAdjointUniq` pentagon, compatibility of bounded-below and unbounded derived
adjunctions (`derivedAdjPlus` vs `exactLeftAdjunctionModel`), and transposes of
`boundedSquareModel` and `singleMap`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus Stacks.DerivedFunctor ConstantsArrow ConstantsAssembly PullbackFinal

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Section 1: Abstract `rightAdjointUniq` pentagon -/

section AbstractAdj

/-- Coherence pentagon for five `rightAdjointUniq` isomorphisms induced by a commuting
pentagon of left adjoints. -/
theorem rightAdjointUniq_pentagon
    {A B C D E F : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* F]
    {ΔM : A ⥤ B} {limM : B ⥤ A} (aΔM : ΔM ⊣ limM)
    {ΔE : C ⥤ D} {limE : D ⥤ C} (aΔE : ΔE ⊣ limE)
    {ΔD : E ⥤ F} {limD : F ⥤ E} (aΔD : ΔD ⊣ limD)
    {FE : A ⥤ C} {GE : C ⥤ A} (aE : FE ⊣ GE)
    {FD : A ⥤ E} {GD : E ⥤ A} (aD : FD ⊣ GD)
    {L : C ⥤ E} {V : E ⥤ C} (aV : L ⊣ V)
    {wFE : B ⥤ D} {wGE : D ⥤ B} (awE : wFE ⊣ wGE)
    {wFD : B ⥤ F} {wGD : F ⥤ B} (awD : wFD ⊣ wGD)
    {wL : D ⥤ F} {wV : F ⥤ D} (awV : wL ⊣ wV)
    (eE : ΔM ⋙ wFE ≅ FE ⋙ ΔE)
    (eD : ΔM ⋙ wFD ≅ FD ⋙ ΔD)
    (eV : ΔE ⋙ wL ≅ L ⋙ ΔD)
    (lam : FE ⋙ L ≅ FD)
    (wlam : wFE ⋙ wL ≅ wFD)
    (hpent : (Functor.associator ΔM wFE wL).hom ≫ Functor.whiskerLeft ΔM wlam.hom ≫ eD.hom =
      Functor.whiskerRight eE.hom wL ≫ (Functor.associator FE ΔE wL).hom ≫
        Functor.whiskerLeft FE eV.hom ≫ (Functor.associator FE L ΔD).inv ≫
        Functor.whiskerRight lam.hom ΔD)
    (Z : F) :
    let cE := ((aΔM.comp awE).ofNatIsoLeft eE).rightAdjointUniq (aE.comp aΔE)
    let cD := ((aΔM.comp awD).ofNatIsoLeft eD).rightAdjointUniq (aD.comp aΔD)
    let cV := ((aΔE.comp awV).ofNatIsoLeft eV).rightAdjointUniq (aV.comp aΔD)
    let τ := ((awE.comp awV).ofNatIsoLeft wlam).rightAdjointUniq awD
    let ρ := ((aE.comp aV).ofNatIsoLeft lam).rightAdjointUniq aD
    limM.map (τ.hom.app Z) ≫ cD.hom.app Z =
      cE.hom.app (wV.obj Z) ≫ GE.map (cV.hom.app Z) ≫ ρ.hom.app (limD.obj Z) := by
  intro cE cD cV τ ρ
  apply ((aD.comp aΔD).homEquiv _ _).symm.injective
  have hL : ((aD.comp aΔD).homEquiv (limM.obj (wGE.obj (wV.obj Z))) Z).symm
        (limM.map (τ.hom.app Z) ≫ cD.hom.app Z) =
      eD.inv.app (limM.obj (wGE.obj (wV.obj Z))) ≫
        wFD.map (aΔM.counit.app (wGE.obj (wV.obj Z))) ≫
        wlam.inv.app (wGE.obj (wV.obj Z)) ≫
        wL.map (awE.counit.app (wV.obj Z)) ≫ awV.counit.app Z := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hcD : (FD ⋙ ΔD).map (cD.hom.app Z) ≫ (aD.comp aΔD).counit.app Z =
        eD.inv.app (limM.obj (wGD.obj Z)) ≫ (aΔM.comp awD).counit.app Z :=
      Adjunction.rightAdjointUniq_hom_app_counit ((aΔM.comp awD).ofNatIsoLeft eD)
        (aD.comp aΔD) Z
    rw [hcD, ← Category.assoc, eD.inv.naturality, Category.assoc]
    dsimp only [Functor.comp_map]
    rw [Adjunction.comp_counit_app, ← Category.assoc (wFD.map _), ← wFD.map_comp]
    erw [aΔM.counit.naturality]
    dsimp only [Functor.id_map]
    rw [wFD.map_comp, Category.assoc]
    have hτ : wFD.map (τ.hom.app Z) ≫ awD.counit.app Z =
        wlam.inv.app (wGE.obj (wV.obj Z)) ≫ (awE.comp awV).counit.app Z :=
      Adjunction.rightAdjointUniq_hom_app_counit ((awE.comp awV).ofNatIsoLeft wlam) awD Z
    rw [hτ, Adjunction.comp_counit_app]
  have hR : ((aD.comp aΔD).homEquiv (limM.obj (wGE.obj (wV.obj Z))) Z).symm
        (cE.hom.app (wV.obj Z) ≫ GE.map (cV.hom.app Z) ≫ ρ.hom.app (limD.obj Z)) =
      (Functor.whiskerRight lam.inv ΔD ≫ (Functor.associator FE L ΔD).hom ≫
        Functor.whiskerLeft FE eV.inv ≫ (Functor.associator FE ΔE wL).inv ≫
        Functor.whiskerRight eE.inv wL ≫ (Functor.associator ΔM wFE wL).inv).app
          (limM.obj (wGE.obj (wV.obj Z))) ≫
        wL.map (wFE.map (aΔM.counit.app (wGE.obj (wV.obj Z)))) ≫
        wL.map (awE.counit.app (wV.obj Z)) ≫ awV.counit.app Z := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc]
    have hρ : FD.map (ρ.hom.app (limD.obj Z)) ≫ aD.counit.app (limD.obj Z) =
        lam.inv.app (GE.obj (V.obj (limD.obj Z))) ≫ (aE.comp aV).counit.app (limD.obj Z) :=
      Adjunction.rightAdjointUniq_hom_app_counit ((aE.comp aV).ofNatIsoLeft lam) aD (limD.obj Z)
    have hρ' : (FD ⋙ ΔD).map (ρ.hom.app (limD.obj Z)) ≫ (aD.comp aΔD).counit.app Z =
        ΔD.map (lam.inv.app (GE.obj (V.obj (limD.obj Z)))) ≫
          ΔD.map (L.map (aE.counit.app (V.obj (limD.obj Z)))) ≫
          ΔD.map (aV.counit.app (limD.obj Z)) ≫ aΔD.counit.app Z := by
      dsimp only [Functor.comp_map]
      rw [Adjunction.comp_counit_app, ← Category.assoc, ← ΔD.map_comp, hρ,
        Adjunction.comp_counit_app, ΔD.map_comp, ΔD.map_comp, Category.assoc, Category.assoc]
    rw [hρ']
    dsimp only [Functor.comp_map]
    rw [← Category.assoc (ΔD.map (FD.map (GE.map (cV.hom.app Z)))), ← ΔD.map_comp]
    erw [lam.inv.naturality]
    rw [ΔD.map_comp, Category.assoc]
    dsimp only [Functor.comp_map]
    rw [← Category.assoc (ΔD.map (L.map (FE.map (GE.map (cV.hom.app Z))))),
      ← ΔD.map_comp, ← L.map_comp]
    erw [aE.counit.naturality]
    dsimp only [Functor.id_map]
    rw [L.map_comp, ΔD.map_comp, Category.assoc]
    have hcV : (L ⋙ ΔD).map (cV.hom.app Z) ≫ (aV.comp aΔD).counit.app Z =
        eV.inv.app (limE.obj (wV.obj Z)) ≫ (aΔE.comp awV).counit.app Z :=
      Adjunction.rightAdjointUniq_hom_app_counit ((aΔE.comp awV).ofNatIsoLeft eV) (aV.comp aΔD) Z
    dsimp only [Functor.comp_map] at hcV
    rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hcV
    rw [hcV]
    rw [← Category.assoc (ΔD.map (FD.map (cE.hom.app (wV.obj Z)))), ← ΔD.map_comp]
    erw [lam.inv.naturality]
    rw [ΔD.map_comp, Category.assoc]
    dsimp only [Functor.comp_map]
    have hnat3 : ΔD.map (L.map (FE.map (cE.hom.app (wV.obj Z)))) ≫
        ΔD.map (L.map (aE.counit.app (limE.obj (wV.obj Z)))) ≫
        eV.inv.app (limE.obj (wV.obj Z)) =
        eV.inv.app (FE.obj (limM.obj (wGE.obj (wV.obj Z)))) ≫
        wL.map (ΔE.map (FE.map (cE.hom.app (wV.obj Z))) ≫
          ΔE.map (aE.counit.app (limE.obj (wV.obj Z)))) := by
      rw [← Category.assoc, ← ΔD.map_comp, ← L.map_comp]
      erw [eV.inv.naturality]
      dsimp only [Functor.comp_map]
      rw [ΔE.map_comp]
      rfl
    rw [← Category.assoc (ΔD.map (L.map (FE.map _))),
      ← Category.assoc (ΔD.map (L.map (FE.map _)) ≫ _), Category.assoc (ΔD.map (L.map (FE.map _)))]
    erw [hnat3]
    rw [Category.assoc]
    have hcE : (FE ⋙ ΔE).map (cE.hom.app (wV.obj Z)) ≫ (aE.comp aΔE).counit.app (wV.obj Z) =
        eE.inv.app (limM.obj (wGE.obj (wV.obj Z))) ≫ (aΔM.comp awE).counit.app (wV.obj Z) :=
      Adjunction.rightAdjointUniq_hom_app_counit ((aΔM.comp awE).ofNatIsoLeft eE) (aE.comp aΔE)
        (wV.obj Z)
    dsimp only [Functor.comp_map] at hcE
    rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hcE
    rw [← Category.assoc (wL.map _), ← wL.map_comp, Category.assoc (ΔE.map (FE.map _)), hcE,
      wL.map_comp, wL.map_comp, Category.assoc, Category.assoc]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.assoc]
    erw [Category.id_comp]
    rfl
  dsimp only [Functor.comp_obj]
  rw [hL, hR]
  have hpent_inv :
      (Functor.whiskerRight lam.inv ΔD ≫ (Functor.associator FE L ΔD).hom ≫
        Functor.whiskerLeft FE eV.inv ≫ (Functor.associator FE ΔE wL).inv ≫
        Functor.whiskerRight eE.inv wL ≫ (Functor.associator ΔM wFE wL).inv).app
          (limM.obj (wGE.obj (wV.obj Z))) =
      eD.inv.app (limM.obj (wGE.obj (wV.obj Z))) ≫
        wlam.inv.app (ΔM.obj (limM.obj (wGE.obj (wV.obj Z)))) := by
    let X := limM.obj (wGE.obj (wV.obj Z))
    change (Functor.whiskerRight lam.inv ΔD ≫ (Functor.associator FE L ΔD).hom ≫
        Functor.whiskerLeft FE eV.inv ≫ (Functor.associator FE ΔE wL).inv ≫
        Functor.whiskerRight eE.inv wL ≫ (Functor.associator ΔM wFE wL).inv).app X =
      eD.inv.app X ≫ wlam.inv.app (ΔM.obj X)
    have hp := NatTrans.congr_app hpent X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at hp ⊢
    rw [← cancel_epi (eD.hom.app X), Iso.hom_inv_id_app_assoc,
      ← cancel_epi (wlam.hom.app (ΔM.obj X)), Iso.hom_inv_id_app, ← Category.assoc, hp]
    simp only [Category.assoc, ← ΔD.map_comp_assoc,
      Iso.hom_inv_id_app, ΔD.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
    erw [Category.comp_id, ← wL.map_comp, Iso.hom_inv_id_app, wL.map_id]
    rfl
  rw [hpent_inv, Category.assoc]
  erw [wlam.inv.naturality_assoc]
  rfl

end AbstractAdj

/-! ### Section 2: Public mirrors of derived adjunctions and `boundedSquare` -/

section DerivedAdj

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]

/-- Public mirror of `ConstantsAssembly.derivedAdj` (using only public StacksFrontier/Mathlib API). -/
@[expose] def derivedAdjPlus {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [EnoughInjectives D] (a : L ⊣ R) :
    L.mapDerivedCategoryPlus ⊣ R.rightDerivedFunctorPlus := by
  let V := HomotopyCategory.Plus.quasiIso C
  let W := HomotopyCategory.Plus.quasiIso D
  let α := L.mapDerivedCategoryPlusFactorsh
  let β := R.rightDerivedFunctorPlusUnith
  have : L.mapDerivedCategoryPlus.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategoryPlus ⋙ R.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom R.rightDerivedFunctorPlus) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α R.rightDerivedFunctorPlus)
  have : (R.rightDerivedFunctorPlus ⋙ L.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategoryPlus ≫ (Functor.associator _ _ _).hom) W := by
    apply (HomotopyCategory.Plus.localizerMorphism_derives
      ((R.mapHomotopyCategoryPlus ⋙ Qh) ⋙ L.mapDerivedCategoryPlus)).isRightDerivedFunctor_of_isIso
    intro K
    dsimp [β]
    infer_instance
  exact a.mapHomotopyCategoryPlus.derived V W α.hom β

/-- Unit factorization of `derivedAdjPlus` on `Qh.obj K`. -/
theorem derivedAdjPlus_unit_app_Qh {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [EnoughInjectives D] (a : L ⊣ R)
    (K : HomotopyCategory.Plus C) :
    (derivedAdjPlus a).unit.app (Qh.obj K) ≫
        R.rightDerivedFunctorPlus.map (L.mapDerivedCategoryPlusFactorsh.hom.app K) =
      Qh.map (a.mapHomotopyCategoryPlus.unit.app K) ≫
        R.rightDerivedFunctorPlusUnith.app (L.mapHomotopyCategoryPlus.obj K) := by
  let V := HomotopyCategory.Plus.quasiIso C
  let W := HomotopyCategory.Plus.quasiIso D
  let α := L.mapDerivedCategoryPlusFactorsh
  let β := R.rightDerivedFunctorPlusUnith
  have : L.mapDerivedCategoryPlus.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategoryPlus ⋙ R.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom R.rightDerivedFunctorPlus) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α R.rightDerivedFunctorPlus)
  have : (R.rightDerivedFunctorPlus ⋙ L.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategoryPlus ≫ (Functor.associator _ _ _).hom) W := by
    apply (HomotopyCategory.Plus.localizerMorphism_derives
      ((R.mapHomotopyCategoryPlus ⋙ Qh) ⋙ L.mapDerivedCategoryPlus)).isRightDerivedFunctor_of_isIso
    intro X
    dsimp [β]
    infer_instance
  have h := Adjunction.derivedη_fac_app a.mapHomotopyCategoryPlus V α.hom β K
  exact h

/-- Counit factorization of `derivedAdjPlus` on `Qh.obj K`. -/
theorem derivedAdjPlus_counit_app_Qh {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [EnoughInjectives D] (a : L ⊣ R)
    (K : HomotopyCategory.Plus D) :
    L.mapDerivedCategoryPlus.map (R.rightDerivedFunctorPlusUnith.app K) ≫
        (derivedAdjPlus a).counit.app (Qh.obj K) =
      L.mapDerivedCategoryPlusFactorsh.hom.app (R.mapHomotopyCategoryPlus.obj K) ≫
        Qh.map (a.mapHomotopyCategoryPlus.counit.app K) := by
  let V := HomotopyCategory.Plus.quasiIso C
  let W := HomotopyCategory.Plus.quasiIso D
  let α := L.mapDerivedCategoryPlusFactorsh
  let β := R.rightDerivedFunctorPlusUnith
  have : L.mapDerivedCategoryPlus.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategoryPlus ⋙ R.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom R.rightDerivedFunctorPlus) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α R.rightDerivedFunctorPlus)
  have : (R.rightDerivedFunctorPlus ⋙ L.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategoryPlus ≫ (Functor.associator _ _ _).hom) W := by
    apply (HomotopyCategory.Plus.localizerMorphism_derives
      ((R.mapHomotopyCategoryPlus ⋙ Qh) ⋙ L.mapDerivedCategoryPlus)).isRightDerivedFunctor_of_isIso
    intro X
    dsimp [β]
    infer_instance
  have h := Adjunction.derivedε_fac_app a.mapHomotopyCategoryPlus W α.hom β K
  exact h

/-- Public mirror of `FormalAOmegaPullback.exactLeftAdjunction`. -/
@[expose] def exactLeftAdjunctionModel [IsGrothendieckAbelian.{1} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R) :
    L.mapDerivedCategory ⊣ totalRightDerived R := by
  let H := homotopyMap R
  let V := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso D (ComplexShape.up ℤ)
  let α := L.mapDerivedCategoryFactorsh
  let β := H.totalRightDerivedUnit DerivedCategory.Qh W
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
    Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp H _
  exact (a.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).derived V W α.hom β

/-- Compatibility of `derivedAdjPlus` and `exactLeftAdjunctionModel` across `ι` and
`rightDerivedFunctorPlusCompιIso`. -/
theorem derivedAdjPlus_unit_comp_ι [IsGrothendieckAbelian.{1} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R)
    (X : DerivedCategory.Plus C) :
    have : EnoughInjectives D := IsGrothendieckAbelian.enoughInjectives.{1}
    ι.map ((derivedAdjPlus a).unit.app X) ≫
        (rightDerivedFunctorPlusCompιIso R).hom.app (L.mapDerivedCategoryPlus.obj X) =
      (exactLeftAdjunctionModel L R a).unit.app (ι.obj X) := by
  have : EnoughInjectives D := IsGrothendieckAbelian.enoughInjectives.{1}
  let e : Qh.obj (Qh.objPreimage X) ≅ X := Qh.objObjPreimageIso X
  apply (cancel_epi (ι.map e.hom)).mp
  have h1 := congrArg ι.map ((derivedAdjPlus a).unit.naturality e.hom)
  have h2 := (exactLeftAdjunctionModel L R a).unit.naturality (ι.map e.hom)
  have h3 := (rightDerivedFunctorPlusCompιIso R).hom.naturality
    (L.mapDerivedCategoryPlus.map e.hom)
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, Functor.id_map] at h1 h2 h3
  rw [← Category.assoc, ← ι.map_comp, h1, ι.map_comp, Category.assoc, h3,
    ← Category.assoc]
  erw [h2]
  apply congrArg (· ≫ (totalRightDerived R).map (L.mapDerivedCategory.map (ι.map e.hom)))
  let K := Qh.objPreimage X
  let αL := L.mapDerivedCategoryFactorsh.hom.app K.obj
  have : IsIso ((totalRightDerived R).map αL) := inferInstance
  apply (cancel_mono ((totalRightDerived R).map αL)).mp
  have hunb : (exactLeftAdjunctionModel L R a).unit.app (DerivedCategory.Qh.obj K.obj) ≫
      (totalRightDerived R).map (L.mapDerivedCategoryFactorsh.hom.app K.obj) =
      DerivedCategory.Qh.map ((a.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K.obj) ≫
        ((homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso D (.up ℤ))).app
          ((L.mapHomotopyCategory (.up ℤ)).obj K.obj) := by
    let H := homotopyMap R
    let V := HomotopyCategory.quasiIso C (.up ℤ)
    let W := HomotopyCategory.quasiIso D (.up ℤ)
    let α := L.mapDerivedCategoryFactorsh
    let β := H.totalRightDerivedUnit DerivedCategory.Qh W
    have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
      Functor.isLeftDerivedFunctor_of_inverts _ _ α
    have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
        ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
      Functor.isLeftDerivedFunctor_of_inverts _ _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
    have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
        (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
      Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp H _
    have h := Adjunction.derivedη_fac_app (a.mapHomotopyCategoryAdjunction (.up ℤ)) V α.hom β K.obj
    exact h
  have hnat := (rightDerivedFunctorPlusCompιIso R).hom.naturality
    (L.mapDerivedCategoryPlusFactorsh.hom.app K)
  dsimp only [Functor.comp_map] at hnat
  have hunit_eq : (a.mapHomotopyCategoryPlus.unit.app K).hom =
      (a.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K.obj := by
    apply HomotopyCategory.eq_of_homotopy
    exact Homotopy.ofEq (by
      ext n
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
        Functor.mapHomologicalComplex_map_f]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, R.map_id, Category.comp_id,
        Category.comp_id]
      rfl)
  have hQh : ι.map (Qh.map (a.mapHomotopyCategoryPlus.unit.app K)) =
      DerivedCategory.Qh.map ((a.mapHomotopyCategoryAdjunction (.up ℤ)).unit.app K.obj) := by
    change DerivedCategory.Qh.map (a.mapHomotopyCategoryPlus.unit.app K).hom = _
    rw [hunit_eq]
  erw [Category.assoc, ← hnat, ← Category.assoc, ← ι.map_comp, derivedAdjPlus_unit_app_Qh a K,
    ι.map_comp, Category.assoc, rightDerivedFunctorPlusCompιIso_hom_app R
      (L.mapHomotopyCategoryPlus.obj K)]
  change ι.map (Qh.map (a.mapHomotopyCategoryPlus.unit.app K)) ≫
      ((homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso D (.up ℤ))).app ((L.mapHomotopyCategory (.up ℤ)).obj K.obj) =
      (exactLeftAdjunctionModel L R a).unit.app (DerivedCategory.Qh.obj K.obj) ≫
        (totalRightDerived R).map (L.mapDerivedCategoryFactorsh.hom.app K.obj)
  rw [hQh]
  exact hunb.symm

/-- `homEquiv` version of `derivedAdjPlus_unit_comp_ι`. -/
theorem derivedAdjPlus_homEquiv_comp_ι [IsGrothendieckAbelian.{1} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R)
    {X : DerivedCategory.Plus C} {Y : DerivedCategory.Plus D}
    (f : L.mapDerivedCategoryPlus.obj X ⟶ Y) :
    have : EnoughInjectives D := IsGrothendieckAbelian.enoughInjectives.{1}
    ((exactLeftAdjunctionModel L R a).homEquiv (ι.obj X) (ι.obj Y)) (ι.map f) =
      ι.map (((derivedAdjPlus a).homEquiv X Y) f) ≫
        (rightDerivedFunctorPlusCompιIso R).hom.app Y := by
  have : EnoughInjectives D := IsGrothendieckAbelian.enoughInjectives.{1}
  dsimp only
  erw [Adjunction.homEquiv_unit]
  rw [Adjunction.homEquiv_unit, ι.map_comp, Category.assoc]
  have hnat := (rightDerivedFunctorPlusCompιIso R).hom.naturality f
  dsimp only [Functor.comp_map] at hnat
  erw [hnat, ← Category.assoc, derivedAdjPlus_unit_comp_ι L R a X]
  rfl

/-- Characterizing equation for `InvertMu.derivedIso` on `DerivedCategory.Q.obj K`. -/
@[expose] def DerivedIsoAppQ (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) : Prop :=
  ∀ (K : CochainComplex C ℤ),
    (InvertMu.derivedIso F G e).hom.app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((e.hom.mapHomologicalComplex (.up ℤ)).app K) ≫
        G.mapDerivedCategoryFactors.inv.app K

/-- Public mirror of `ConstantsAssembly.derivedIso` on `DerivedCategory.Plus`. -/
@[expose] def derivedIsoPlus {L R : C ⥤ D} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (e : L ≅ R) :
    L.mapDerivedCategoryPlus ≅ R.mapDerivedCategoryPlus :=
  (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft ι (InvertMu.derivedIso L R e))

theorem ι_map_derivedIsoPlus_hom_app {L R : C ⥤ D} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (e : L ≅ R)
    (X : DerivedCategory.Plus C) :
    ι.map ((derivedIsoPlus e).hom.app X) =
      (InvertMu.derivedIso L R e).hom.app (ι.obj X) := by
  have h : Functor.whiskerRight (derivedIsoPlus e).hom ι =
      (Functor.isoWhiskerLeft ι (InvertMu.derivedIso L R e)).hom :=
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).map_preimage _
  exact NatTrans.congr_app h X

theorem ι_map_derivedIsoPlus_inv_app {L R : C ⥤ D} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (e : L ≅ R)
    (X : DerivedCategory.Plus C) :
    ι.map ((derivedIsoPlus e).inv.app X) =
      (InvertMu.derivedIso L R e).inv.app (ι.obj X) := by
  have h : Functor.whiskerRight (derivedIsoPlus e).inv ι =
      (Functor.isoWhiskerLeft ι (InvertMu.derivedIso L R e)).inv :=
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).map_preimage _
  exact NatTrans.congr_app h X

private theorem ι_map_mapDerivedCategoryPlusCompIso_inv_app
    {E : Type 2} [Category.{1} E] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (X : DerivedCategory.Plus C) :
    ι.map ((mapDerivedCategoryPlusCompIso F G).inv.app X) =
      (mapDerivedCategoryCompIso F G).inv.app (ι.obj X) := by
  apply (cancel_mono (ι.map ((mapDerivedCategoryPlusCompIso F G).hom.app X))).mp
  rw [← ι.map_comp, Iso.inv_hom_id_app, ι.map_id]
  erw [ι_map_mapDerivedCategoryPlusCompIso_hom_app, Iso.inv_hom_id_app]
  rfl

/-- Public mirror of `FormalAOmegaPullback.boundedSquare`. -/
@[expose] def boundedSquareModel
    {M N P Q' : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P] [Category.{1} Q']
    [Abelian M] [Abelian N] [Abelian P] [Abelian Q']
    [EnoughInjectives M] [EnoughInjectives P]
    (F : M ⥤ N) (G : P ⥤ Q') (U : M ⥤ P) (V : N ⥤ Q')
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G) :
    F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ⟶
      U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedDesc (L := Qh)
    (F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus)
    (Functor.whiskerRight F.rightDerivedFunctorPlusUnith V.mapDerivedCategoryPlus)
    (HomotopyCategory.Plus.quasiIso M) _
    ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapHomotopyCategoryPlus V.mapDerivedCategoryPlusFactorsh.hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom Qh ≫
      Functor.whiskerRight (NatTrans.mapHomotopyCategoryPlus e) Qh ≫
      Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).inv Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft U.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight U.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom)

/-- Factorization of `boundedSquareModel` on `Qh.obj K`. -/
theorem boundedSquareModel_fac_app
    {M N P Q' : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P] [Category.{1} Q']
    [Abelian M] [Abelian N] [Abelian P] [Abelian Q']
    [EnoughInjectives M] [EnoughInjectives P]
    (F : M ⥤ N) (G : P ⥤ Q') (U : M ⥤ P) (V : N ⥤ Q')
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G)
    (K : HomotopyCategory.Plus M) :
    V.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        (boundedSquareModel F G U V e).app (Qh.obj K) ≫
        G.rightDerivedFunctorPlus.map (U.mapDerivedCategoryPlusFactorsh.hom.app K) =
      V.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom.app K ≫
          (NatTrans.mapHomotopyCategoryPlus e).app K ≫
          (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnith.app (U.mapHomotopyCategoryPlus.obj K) := by
  let β : (F.mapHomotopyCategoryPlus ⋙ Qh) ⋙ V.mapDerivedCategoryPlus ⟶
      Qh ⋙ U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapHomotopyCategoryPlus V.mapDerivedCategoryPlusFactorsh.hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom Qh ≫
      Functor.whiskerRight (NatTrans.mapHomotopyCategoryPlus e) Qh ≫
      Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (U ⋙ G))).inv Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft U.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight U.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom
  have h : V.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
      (boundedSquareModel F G U V e).app (Qh.obj K) = β.app K :=
    Functor.rightDerived_fac_app (L := Qh)
      (F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus)
      (Functor.whiskerRight F.rightDerivedFunctorPlusUnith V.mapDerivedCategoryPlus)
      (HomotopyCategory.Plus.quasiIso M) (U.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus)
      β K
  rw [← Category.assoc, h]
  dsimp only [β, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map]
  simp only [Category.id_comp, Category.comp_id, Category.assoc,
    ← G.rightDerivedFunctorPlus.map_comp, Iso.inv_hom_id_app, Qh.map_comp]
  erw [G.rightDerivedFunctorPlus.map_id, Category.comp_id]

/-- Public mirror of `FormalAOmegaPullback.towerComparison`. -/
@[expose] def towerComparisonModel
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N] (F : M ⥤ N) :
    (lim : (ℕᵒᵖ ⥤ M) ⥤ M) ⋙ F ⟶ levelwise F ⋙ lim where
  app T := limit.post T F
  naturality _ _ a := limit.map_post a F

/-- Public mirror of the diagonal commutation iso `e` inside `ConstantsAssembly.commuteLimit`. -/
@[expose] def diagCommIso
    {M N : Type 2} [Category.{1} M] [Category.{1} N] (F : M ⥤ N) :
    (Functor.const ℕᵒᵖ : M ⥤ _) ⋙ levelwise F ≅ F ⋙ (Functor.const ℕᵒᵖ : N ⥤ _) :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    change F.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [F.map_id])) (by
    intro X Y f
    apply NatTrans.ext
    funext i
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Public mirror of `ConstantsAssembly.commuteLimit`. -/
@[expose] def commuteLimitModel
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)] [EnoughInjectives N]
    (F : M ⥤ N) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : N ⥤ M) [G.Additive] (a : F ⊣ G) :
    have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
    (levelwise G).rightDerivedFunctorPlus ⋙ lim.rightDerivedFunctorPlus ≅
      lim.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  have : PreservesFiniteLimits (levelwise F) := levelLex F
  have : PreservesFiniteColimits (levelwise F) := levelRex F
  have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
  have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
  have : (Functor.const ℕᵒᵖ : M ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  have : (Functor.const ℕᵒᵖ : N ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  let t : levelwise F ⊣ levelwise G := a.whiskerRight ℕᵒᵖ
  let h := (derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := M))).comp (derivedAdjPlus t)
  let k := (derivedAdjPlus a).comp (derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := N)))
  let E := mapDerivedCategoryPlusCompIso (Functor.const ℕᵒᵖ : M ⥤ _) (levelwise F) ≪≫
    derivedIsoPlus (diagCommIso F) ≪≫
    (mapDerivedCategoryPlusCompIso F (Functor.const ℕᵒᵖ : N ⥤ _)).symm
  exact (h.ofNatIsoLeft E).rightAdjointUniq k

private theorem mapDerivedCategoryFactorsh_hom_app_quot
    {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex A ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient A (.up ℤ)).obj K) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K ≫
        (DerivedCategory.quotientCompQhIso B).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [Functor.mapDerivedCategoryFactorsh_hom_app]
  have hlift : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := by
    rw [← cancel_epi ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app K),
      Iso.hom_inv_id_app, Functor.mapHomotopyCategoryFactors_hom_app, Category.id_comp]
    rfl
  rw [hlift]
  erw [DerivedCategory.Qh.map_id, Category.comp_id]

/-- Transpose of `boundedSquareModel` for `towerComparisonModel` across `derivedAdjPlus`
equals `lim.R^+(unit) ≫ commuteLimitModel`. -/
theorem boundedSquare_transpose
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
    [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)] [EnoughInjectives N]
    (L : M ⥤ N) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (R : N ⥤ M) [R.Additive] (a : L ⊣ R)
    (hdi :
      have : (Functor.const ℕᵒᵖ : M ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
      have : (Functor.const ℕᵒᵖ : N ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
      have : PreservesFiniteLimits (levelwise L) := levelLex L
      have : PreservesFiniteColimits (levelwise L) := levelRex L
      have : PreservesFiniteLimits ((Functor.const ℕᵒᵖ : M ⥤ _) ⋙ levelwise L) :=
        comp_preservesFiniteLimits _ _
      have : PreservesFiniteColimits ((Functor.const ℕᵒᵖ : M ⥤ _) ⋙ levelwise L) :=
        comp_preservesFiniteColimits _ _
      have : PreservesFiniteLimits (L ⋙ (Functor.const ℕᵒᵖ : N ⥤ _)) :=
        comp_preservesFiniteLimits _ _
      have : PreservesFiniteColimits (L ⋙ (Functor.const ℕᵒᵖ : N ⥤ _)) :=
        comp_preservesFiniteColimits _ _
      DerivedIsoAppQ ((Functor.const ℕᵒᵖ : M ⥤ _) ⋙ levelwise L)
        (L ⋙ (Functor.const ℕᵒᵖ : N ⥤ _)) (diagCommIso L))
    (K : DerivedCategory.Plus (ℕᵒᵖ ⥤ M)) :
    have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
    have : PreservesFiniteLimits (levelwise L) := levelLex L
    have : PreservesFiniteColimits (levelwise L) := levelRex L
    let t : levelwise L ⊣ levelwise R := a.whiskerRight ℕᵒᵖ
    ((derivedAdjPlus a).homEquiv _ _)
      ((boundedSquareModel lim lim (levelwise L) L (towerComparisonModel L)).app K) =
      lim.rightDerivedFunctorPlus.map ((derivedAdjPlus t).unit.app K) ≫
        (commuteLimitModel L R a).hom.app ((levelwise L).mapDerivedCategoryPlus.obj K) := by
  have : (lim : (ℕᵒᵖ ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _
  have : (lim : (ℕᵒᵖ ⥤ N) ⥤ N).Additive := Functor.additive_of_preserves_binary_products _
  have : (Functor.const ℕᵒᵖ : M ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  have : (Functor.const ℕᵒᵖ : N ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  have : PreservesFiniteLimits (levelwise L) := levelLex L
  have : PreservesFiniteColimits (levelwise L) := levelRex L
  let ΔM : M ⥤ ℕᵒᵖ ⥤ M := Functor.const ℕᵒᵖ
  let ΔN : N ⥤ ℕᵒᵖ ⥤ N := Functor.const ℕᵒᵖ
  let t : levelwise L ⊣ levelwise R := a.whiskerRight ℕᵒᵖ
  let aM := derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := M))
  let aN := derivedAdjPlus (constLimAdj (J := ℕᵒᵖ) (C := N))
  let aW := derivedAdjPlus t
  let h := aM.comp aW
  let k := (derivedAdjPlus a).comp aN
  let E : ΔM.mapDerivedCategoryPlus ⋙ (levelwise L).mapDerivedCategoryPlus ≅
      L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus :=
    mapDerivedCategoryPlusCompIso ΔM (levelwise L) ≪≫
      derivedIsoPlus (diagCommIso L) ≪≫
      (mapDerivedCategoryPlusCompIso L ΔN).symm
  let b := boundedSquareModel lim lim (levelwise L) L (towerComparisonModel L)
  change ((derivedAdjPlus a).homEquiv _ _) (b.app K) =
    lim.rightDerivedFunctorPlus.map (aW.unit.app K) ≫
      (commuteLimitModel L R a).hom.app ((levelwise L).mapDerivedCategoryPlus.obj K)
  apply (k.homEquiv _ _).symm.injective
  have hLHS : (k.homEquiv _ _).symm (((derivedAdjPlus a).homEquiv _ _) (b.app K)) =
      ΔN.mapDerivedCategoryPlus.map (b.app K) ≫
        aN.counit.app ((levelwise L).mapDerivedCategoryPlus.obj K) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit]
    dsimp only [k, Functor.comp_map]
    rw [Adjunction.comp_counit_app, L.mapDerivedCategoryPlus.map_comp]
    change ΔN.mapDerivedCategoryPlus.map (L.mapDerivedCategoryPlus.map
        ((derivedAdjPlus a).unit.app (lim.rightDerivedFunctorPlus.obj K)) ≫
        L.mapDerivedCategoryPlus.map (R.rightDerivedFunctorPlus.map (b.app K))) ≫
      ΔN.mapDerivedCategoryPlus.map ((derivedAdjPlus a).counit.app
        (lim.rightDerivedFunctorPlus.obj ((levelwise L).mapDerivedCategoryPlus.obj K))) ≫
      aN.counit.app ((levelwise L).mapDerivedCategoryPlus.obj K) = _
    rw [ΔN.mapDerivedCategoryPlus.map_comp, Category.assoc]
    have htri : ΔN.mapDerivedCategoryPlus.map (L.mapDerivedCategoryPlus.map
        ((derivedAdjPlus a).unit.app (lim.rightDerivedFunctorPlus.obj K))) ≫
        ΔN.mapDerivedCategoryPlus.map (L.mapDerivedCategoryPlus.map
          (R.rightDerivedFunctorPlus.map (b.app K))) ≫
        ΔN.mapDerivedCategoryPlus.map ((derivedAdjPlus a).counit.app
          (lim.rightDerivedFunctorPlus.obj ((levelwise L).mapDerivedCategoryPlus.obj K))) =
        ΔN.mapDerivedCategoryPlus.map (b.app K) := by
      rw [← ΔN.mapDerivedCategoryPlus.map_comp, ← ΔN.mapDerivedCategoryPlus.map_comp]
      erw [(derivedAdjPlus a).counit.naturality]
      dsimp only [Functor.id_map]
      rw [← Category.assoc]
      erw [(derivedAdjPlus a).left_triangle_components, Category.id_comp]
    rw [← Category.assoc (ΔN.mapDerivedCategoryPlus.map _),
      ← Category.assoc (ΔN.mapDerivedCategoryPlus.map _ ≫ _),
      Category.assoc (ΔN.mapDerivedCategoryPlus.map _), htri]
  have hRHS : (k.homEquiv _ _).symm
      (lim.rightDerivedFunctorPlus.map (aW.unit.app K) ≫
        (commuteLimitModel L R a).hom.app ((levelwise L).mapDerivedCategoryPlus.obj K)) =
      E.inv.app (lim.rightDerivedFunctorPlus.obj K) ≫
        (levelwise L).mapDerivedCategoryPlus.map (aM.counit.app K) := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have huniq : (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus).map
        ((commuteLimitModel L R a).hom.app ((levelwise L).mapDerivedCategoryPlus.obj K)) ≫
        k.counit.app ((levelwise L).mapDerivedCategoryPlus.obj K) =
        E.inv.app (lim.rightDerivedFunctorPlus.obj
          ((levelwise R).rightDerivedFunctorPlus.obj ((levelwise L).mapDerivedCategoryPlus.obj K))) ≫
          h.counit.app ((levelwise L).mapDerivedCategoryPlus.obj K) :=
      Adjunction.rightAdjointUniq_hom_app_counit (h.ofNatIsoLeft E) k
        ((levelwise L).mapDerivedCategoryPlus.obj K)
    erw [huniq, ← Category.assoc, E.inv.naturality, Category.assoc]
    dsimp only [Functor.comp_map, h]
    rw [Adjunction.comp_counit_app, ← Category.assoc ((levelwise L).mapDerivedCategoryPlus.map _),
      ← (levelwise L).mapDerivedCategoryPlus.map_comp]
    erw [aM.counit.naturality]
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [(levelwise L).mapDerivedCategoryPlus.map_comp, Category.assoc,
      aW.left_triangle_components, Category.comp_id]
  dsimp only [Functor.comp_obj, Functor.id_obj] at hLHS hRHS ⊢
  rw [hLHS, hRHS]
  let α₁ : lim.rightDerivedFunctorPlus ⋙ (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus) ⟶
      (levelwise L).mapDerivedCategoryPlus :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight b ΔN.mapDerivedCategoryPlus ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (levelwise L).mapDerivedCategoryPlus aN.counit
  let α₂ : lim.rightDerivedFunctorPlus ⋙ (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus) ⟶
      (levelwise L).mapDerivedCategoryPlus :=
    Functor.whiskerLeft lim.rightDerivedFunctorPlus E.inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight aM.counit (levelwise L).mapDerivedCategoryPlus
  suffices hnat : α₁ = α₂ by
    have hK := NatTrans.congr_app hnat K
    simpa only [α₁, α₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
      Category.assoc] using hK
  apply Functor.rightDerived_ext
    (lim.rightDerivedFunctorPlus ⋙ (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus))
    (Functor.whiskerRight lim.rightDerivedFunctorPlusUnith
      (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus))
    (HomotopyCategory.Plus.quasiIso (ℕᵒᵖ ⥤ M))
  apply NatTrans.ext
  funext X
  obtain ⟨T, hT⟩ := HomotopyCategory.quotient_obj_surjective X.obj
  have hTprop : CochainComplex.plus (ℕᵒᵖ ⥤ M) T := by
    have hprop := X.property
    rw [← hT] at hprop
    exact (HomotopyCategory.plus_quotient_obj_iff T).mp hprop
  have hX : X = (HomotopyCategory.Plus.quotient (ℕᵒᵖ ⥤ M)).obj ⟨T, hTprop⟩ := by
    apply ObjectProperty.FullSubcategory.ext; exact hT.symm
  subst hX
  let T' : CochainComplex.Plus (ℕᵒᵖ ⥤ M) := ⟨T, hTprop⟩
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, α₁, α₂]
  have hfac := boundedSquareModel_fac_app lim lim (levelwise L) L (towerComparisonModel L)
    ((HomotopyCategory.Plus.quotient (ℕᵒᵖ ⥤ M)).obj T')
  have hcN := derivedAdjPlus_counit_app_Qh (constLimAdj (J := ℕᵒᵖ) (C := N))
    ((levelwise L).mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient (ℕᵒᵖ ⥤ M)).obj T'))
  have hcM := derivedAdjPlus_counit_app_Qh (constLimAdj (J := ℕᵒᵖ) (C := M))
    ((HomotopyCategory.Plus.quotient (ℕᵒᵖ ⥤ M)).obj T')
  let Y := (HomotopyCategory.Plus.quotient (ℕᵒᵖ ⥤ M)).obj T'
  have hLHS_plus :
      (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus).map
          (lim.rightDerivedFunctorPlusUnith.app Y) ≫
        ΔN.mapDerivedCategoryPlus.map (b.app (Qh.obj Y)) ≫
        aN.counit.app ((levelwise L).mapDerivedCategoryPlus.obj (Qh.obj Y)) =
      ΔN.mapDerivedCategoryPlus.map
          (L.mapDerivedCategoryPlusFactorsh.hom.app (lim.mapHomotopyCategoryPlus.obj Y)) ≫
        ΔN.mapDerivedCategoryPlusFactorsh.hom.app
          (L.mapHomotopyCategoryPlus.obj (lim.mapHomotopyCategoryPlus.obj Y)) ≫
        Qh.map (ΔN.mapHomotopyCategoryPlus.map
            ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (lim ⋙ L))).hom.app Y ≫
              (NatTrans.mapHomotopyCategoryPlus (towerComparisonModel L)).app Y ≫
              (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (levelwise L ⋙ lim))).inv.app Y) ≫
          (constLimAdj (J := ℕᵒᵖ) (C := N)).mapHomotopyCategoryPlus.counit.app
            ((levelwise L).mapHomotopyCategoryPlus.obj Y)) ≫
        (levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y := by
    rw [← cancel_mono ((levelwise L).mapDerivedCategoryPlusFactorsh.hom.app Y)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id, ← aN.counit.naturality ((levelwise L).mapDerivedCategoryPlusFactorsh.hom.app Y)]
    dsimp only [Functor.comp_map]
    rw [← Category.assoc (ΔN.mapDerivedCategoryPlus.map _),
      ← Category.assoc (ΔN.mapDerivedCategoryPlus.map _),
      ← ΔN.mapDerivedCategoryPlus.map_comp, ← Category.assoc (ΔN.mapDerivedCategoryPlus.map _)]
    erw [← ΔN.mapDerivedCategoryPlus.map_comp]
    rw [Category.assoc (L.mapDerivedCategoryPlus.map _), hfac,
      ΔN.mapDerivedCategoryPlus.map_comp, ΔN.mapDerivedCategoryPlus.map_comp,
      Category.assoc, Category.assoc]
    erw [hcN]
    rw [← Category.assoc (ΔN.mapDerivedCategoryPlus.map (Qh.map _))]
    erw [ΔN.mapDerivedCategoryPlusFactorsh.hom.naturality, Category.assoc, ← Qh.map_comp]
    exact (Category.assoc _ _ _).symm
  have hRHS_plus :
      (L.mapDerivedCategoryPlus ⋙ ΔN.mapDerivedCategoryPlus).map
          (lim.rightDerivedFunctorPlusUnith.app Y) ≫
        E.inv.app (lim.rightDerivedFunctorPlus.obj (Qh.obj Y)) ≫
        (levelwise L).mapDerivedCategoryPlus.map (aM.counit.app (Qh.obj Y)) =
      E.inv.app (Qh.obj (lim.mapHomotopyCategoryPlus.obj Y)) ≫
        (levelwise L).mapDerivedCategoryPlus.map
          (ΔM.mapDerivedCategoryPlusFactorsh.hom.app (lim.mapHomotopyCategoryPlus.obj Y)) ≫
        (levelwise L).mapDerivedCategoryPlusFactorsh.hom.app
          (ΔM.mapHomotopyCategoryPlus.obj (lim.mapHomotopyCategoryPlus.obj Y)) ≫
        Qh.map ((levelwise L).mapHomotopyCategoryPlus.map
            ((constLimAdj (J := ℕᵒᵖ) (C := M)).mapHomotopyCategoryPlus.counit.app Y)) ≫
        (levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y := by
    rw [← Category.assoc]
    erw [E.inv.naturality]
    rw [Category.assoc]
    dsimp only [Functor.comp_map]
    rw [← (levelwise L).mapDerivedCategoryPlus.map_comp, hcM,
      (levelwise L).mapDerivedCategoryPlus.map_comp]
    rw [← cancel_mono ((levelwise L).mapDerivedCategoryPlusFactorsh.hom.app Y)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id, (levelwise L).mapDerivedCategoryPlusFactorsh.hom.naturality]
    rfl
  rw [hLHS_plus, hRHS_plus]
  let limT := (lim.mapHomologicalComplex (.up ℤ)).obj T
  let qM := DerivedCategory.quotientCompQhIso M
  let qN := DerivedCategory.quotientCompQhIso N
  let qFM := DerivedCategory.quotientCompQhIso (ℕᵒᵖ ⥤ M)
  let qFN := DerivedCategory.quotientCompQhIso (ℕᵒᵖ ⥤ N)
  let eUnb : L.mapDerivedCategory ⋙ ΔN.mapDerivedCategory ≅
      ΔM.mapDerivedCategory ⋙ (levelwise L).mapDerivedCategory :=
    mapDerivedCategoryCompIso L ΔN ≪≫
      (InvertMu.derivedIso (ΔM ⋙ levelwise L) (L ⋙ ΔN) (diagCommIso L)).symm ≪≫
      (mapDerivedCategoryCompIso ΔM (levelwise L)).symm
  have hE_inv_Q :
      eUnb.hom.app (DerivedCategory.Q.obj limT) =
      ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app limT) ≫
        ΔN.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        DerivedCategory.Q.map (((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT) ≫
        (levelwise L).mapDerivedCategoryFactors.inv.app
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.inv.app limT) := by
    have hdi_inv : (InvertMu.derivedIso (ΔM ⋙ levelwise L) (L ⋙ ΔN) (diagCommIso L)).inv.app
        (DerivedCategory.Q.obj limT) =
        (L ⋙ ΔN).mapDerivedCategoryFactors.hom.app limT ≫
          DerivedCategory.Q.map (((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT) ≫
          (ΔM ⋙ levelwise L).mapDerivedCategoryFactors.inv.app limT := by
      rw [← cancel_mono ((InvertMu.derivedIso (ΔM ⋙ levelwise L) (L ⋙ ΔN)
        (diagCommIso L)).hom.app (DerivedCategory.Q.obj limT)),
        Iso.inv_hom_id_app, hdi limT]
      simp only [Category.assoc]
      erw [Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc]
      have hinv : ((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT ≫
          ((diagCommIso L).hom.mapHomologicalComplex (.up ℤ)).app limT = 𝟙 _ := by
        ext n i
        exact Category.id_comp _
      rw [hinv, DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
      rfl
    have hcomp1_inv : (mapDerivedCategoryCompIso ΔM (levelwise L)).inv.app
        (DerivedCategory.Q.obj limT) =
        (ΔM ⋙ levelwise L).mapDerivedCategoryFactors.hom.app limT ≫
          (levelwise L).mapDerivedCategoryFactors.inv.app
            ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT) ≫
          (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.inv.app limT) := by
      rw [← cancel_mono ((mapDerivedCategoryCompIso ΔM (levelwise L)).hom.app
        (DerivedCategory.Q.obj limT)), Iso.inv_hom_id_app,
        mapDerivedCategoryCompIso_hom_app_Q ΔM (levelwise L) limT]
      simp only [Category.assoc, ← (levelwise L).mapDerivedCategory.map_comp_assoc,
        Iso.inv_hom_id_app]
      erw [(levelwise L).mapDerivedCategory.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
        Iso.hom_inv_id_app]
      rfl
    dsimp only [eUnb, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [mapDerivedCategoryCompIso_hom_app_Q L ΔN limT, hdi_inv, hcomp1_inv]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hE_inv :
      ι.map (E.inv.app (Qh.obj (lim.mapHomotopyCategoryPlus.obj Y))) =
      ΔN.mapDerivedCategory.map (L.mapDerivedCategory.map (qM.hom.app limT)) ≫
        ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app limT) ≫
        ΔN.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        DerivedCategory.Q.map (((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT) ≫
        (levelwise L).mapDerivedCategoryFactors.inv.app
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.inv.app limT) ≫
        (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategory.map (qM.inv.app limT)) := by
    have hE_unb : ι.map (E.inv.app (Qh.obj (lim.mapHomotopyCategoryPlus.obj Y))) =
        eUnb.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient M (.up ℤ)).obj limT)) := by
      dsimp only [E, eUnb, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
        NatTrans.comp_app]
      rw [ι.map_comp, ι.map_comp, ι_map_mapDerivedCategoryPlusCompIso_hom_app,
        ι_map_derivedIsoPlus_inv_app, ι_map_mapDerivedCategoryPlusCompIso_inv_app]
      erw [Category.assoc]
      rfl
    rw [hE_unb]
    change eUnb.hom.app ((HomotopyCategory.quotient M (.up ℤ) ⋙ DerivedCategory.Qh).obj limT) = _
    have hnat_e := eUnb.hom.naturality (qM.hom.app limT)
    dsimp only [Functor.comp_map] at hnat_e
    rw [← cancel_mono ((levelwise L).mapDerivedCategory.map
      (ΔM.mapDerivedCategory.map (qM.hom.app limT)))]
    simp only [Category.assoc, ← (levelwise L).mapDerivedCategory.map_comp,
      ← ΔM.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, ΔM.mapDerivedCategory.map_id]
    rw [← hnat_e, hE_inv_Q]
    erw [Category.comp_id]
  have hQeq :
      DerivedCategory.Q.map
        ((ΔN.mapHomologicalComplex (.up ℤ)).map (((towerComparisonModel L).mapHomologicalComplex (.up ℤ)).app T) ≫
          ((constLimAdj (J := ℕᵒᵖ) (C := N)).counit.mapHomologicalComplex (.up ℤ)).app
            ((levelwise L).mapHomologicalComplex (.up ℤ) |>.obj T)) =
      DerivedCategory.Q.map
        (((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT ≫
          ((levelwise L).mapHomologicalComplex (.up ℤ)).map
            (((constLimAdj (J := ℕᵒᵖ) (C := M)).counit.mapHomologicalComplex (.up ℤ)).app T)) := by
    apply congrArg DerivedCategory.Q.map
    apply HomologicalComplex.Hom.ext
    funext n
    apply NatTrans.ext
    funext i
    change limit.post (T.X n) L ≫ limit.π (T.X n ⋙ L) i =
      𝟙 _ ≫ L.map (limit.π (T.X n) i)
    rw [Category.id_comp, limit.post_π]
  have hLHS_unb :
      ι.map (ΔN.mapDerivedCategoryPlus.map
            (L.mapDerivedCategoryPlusFactorsh.hom.app (lim.mapHomotopyCategoryPlus.obj Y)) ≫
          ΔN.mapDerivedCategoryPlusFactorsh.hom.app
            (L.mapHomotopyCategoryPlus.obj (lim.mapHomotopyCategoryPlus.obj Y)) ≫
          Qh.map (ΔN.mapHomotopyCategoryPlus.map
              ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (lim ⋙ L))).hom.app Y ≫
                (NatTrans.mapHomotopyCategoryPlus (towerComparisonModel L)).app Y ≫
                (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (levelwise L ⋙ lim))).inv.app Y) ≫
            (constLimAdj (J := ℕᵒᵖ) (C := N)).mapHomotopyCategoryPlus.counit.app
              ((levelwise L).mapHomotopyCategoryPlus.obj Y)) ≫
          (levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y) =
      ΔN.mapDerivedCategory.map (L.mapDerivedCategory.map (qM.hom.app limT)) ≫
        ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app limT) ≫
        ΔN.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        qFN.inv.app ((ΔN.mapHomologicalComplex (.up ℤ)).obj
          ((L.mapHomologicalComplex (.up ℤ)).obj limT)) ≫
        DerivedCategory.Qh.map (ΔN.mapHomotopyCategoryPlus.map
            ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (lim ⋙ L))).hom.app Y ≫
              (NatTrans.mapHomotopyCategoryPlus (towerComparisonModel L)).app Y ≫
              (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (levelwise L ⋙ lim))).inv.app Y) ≫
          (constLimAdj (J := ℕᵒᵖ) (C := N)).mapHomotopyCategoryPlus.counit.app
            ((levelwise L).mapHomotopyCategoryPlus.obj Y)).hom ≫
        ι.map ((levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y) := by
    simp only [ι.map_comp]
    change ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient M (.up ℤ)).obj limT)) ≫
        ΔN.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient N (.up ℤ)).obj ((L.mapHomologicalComplex (.up ℤ)).obj limT)) ≫
        _ = _
    rw [mapDerivedCategoryFactorsh_hom_app_quot L limT,
      mapDerivedCategoryFactorsh_hom_app_quot ΔN ((L.mapHomologicalComplex (.up ℤ)).obj limT)]
    simp only [ΔN.mapDerivedCategory.map_comp, Category.assoc]
    rw [← ΔN.mapDerivedCategory.map_comp_assoc
        ((DerivedCategory.quotientCompQhIso N).inv.app
          ((L.mapHomologicalComplex (.up ℤ)).obj limT)),
      Iso.inv_hom_id_app, ΔN.mapDerivedCategory.map_id, Category.id_comp]
    rfl
  have hRHS_unb :
      ι.map (E.inv.app (Qh.obj (lim.mapHomotopyCategoryPlus.obj Y)) ≫
          (levelwise L).mapDerivedCategoryPlus.map
            (ΔM.mapDerivedCategoryPlusFactorsh.hom.app (lim.mapHomotopyCategoryPlus.obj Y)) ≫
          (levelwise L).mapDerivedCategoryPlusFactorsh.hom.app
            (ΔM.mapHomotopyCategoryPlus.obj (lim.mapHomotopyCategoryPlus.obj Y)) ≫
          Qh.map ((levelwise L).mapHomotopyCategoryPlus.map
              ((constLimAdj (J := ℕᵒᵖ) (C := M)).mapHomotopyCategoryPlus.counit.app Y)) ≫
          (levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y) =
      ΔN.mapDerivedCategory.map (L.mapDerivedCategory.map (qM.hom.app limT)) ≫
        ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app limT) ≫
        ΔN.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        DerivedCategory.Q.map (((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT) ≫
        qFN.inv.app (((levelwise L).mapHomologicalComplex (.up ℤ)).obj
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT)) ≫
        DerivedCategory.Qh.map ((levelwise L).mapHomotopyCategoryPlus.map
            ((constLimAdj (J := ℕᵒᵖ) (C := M)).mapHomotopyCategoryPlus.counit.app Y)).hom ≫
        ι.map ((levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y) := by
    simp only [ι.map_comp]
    rw [hE_inv]
    change (ΔN.mapDerivedCategory.map (L.mapDerivedCategory.map (qM.hom.app limT)) ≫
        ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app limT) ≫
        ΔN.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        DerivedCategory.Q.map (((diagCommIso L).inv.mapHomologicalComplex (.up ℤ)).app limT) ≫
        (levelwise L).mapDerivedCategoryFactors.inv.app
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT) ≫
        (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactors.inv.app limT) ≫
        (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategory.map (qM.inv.app limT))) ≫
        (levelwise L).mapDerivedCategory.map (ΔM.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient M (.up ℤ)).obj limT)) ≫
        (levelwise L).mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient (ℕᵒᵖ ⥤ M) (.up ℤ)).obj
            ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT)) ≫ _ = _
    simp only [Category.assoc]
    rw [mapDerivedCategoryFactorsh_hom_app_quot ΔM limT,
      mapDerivedCategoryFactorsh_hom_app_quot (levelwise L)
        ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT)]
    simp only [(levelwise L).mapDerivedCategory.map_comp, Category.assoc]
    rw [← (levelwise L).mapDerivedCategory.map_comp_assoc
        (ΔM.mapDerivedCategory.map (qM.inv.app limT)),
      ← ΔM.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, ΔM.mapDerivedCategory.map_id,
      (levelwise L).mapDerivedCategory.map_id, Category.id_comp,
      ← (levelwise L).mapDerivedCategory.map_comp_assoc
        (ΔM.mapDerivedCategoryFactors.inv.app limT),
      Iso.inv_hom_id_app, (levelwise L).mapDerivedCategory.map_id, Category.id_comp,
      ← (levelwise L).mapDerivedCategory.map_comp_assoc
        ((DerivedCategory.quotientCompQhIso (ℕᵒᵖ ⥤ M)).inv.app
          ((ΔM.mapHomologicalComplex (.up ℤ)).obj limT)),
      Iso.inv_hom_id_app, (levelwise L).mapDerivedCategory.map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc]
    rfl
  rw [hLHS_unb, hRHS_unb]
  apply congrArg (ΔN.mapDerivedCategory.map (L.mapDerivedCategory.map (qM.hom.app limT)) ≫
    ΔN.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app limT) ≫
    ΔN.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj limT) ≫ ·)
  rw [← Category.assoc (qFN.inv.app _), ← Category.assoc (DerivedCategory.Q.map _),
    ← Category.assoc (DerivedCategory.Q.map _ ≫ _)]
  apply congrArg (· ≫ ι.map ((levelwise L).mapDerivedCategoryPlusFactorsh.inv.app Y))
  have hQ1 : (ΔN.mapHomotopyCategoryPlus.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (lim ⋙ L))).hom.app Y ≫
            (NatTrans.mapHomotopyCategoryPlus (towerComparisonModel L)).app Y ≫
            (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (levelwise L ⋙ lim))).inv.app Y) ≫
        (constLimAdj (J := ℕᵒᵖ) (C := N)).mapHomotopyCategoryPlus.counit.app
          ((levelwise L).mapHomotopyCategoryPlus.obj Y)).hom =
      (HomotopyCategory.quotient (ℕᵒᵖ ⥤ N) (.up ℤ)).map
        ((ΔN.mapHomologicalComplex (.up ℤ)).map
            (((towerComparisonModel L).mapHomologicalComplex (.up ℤ)).app T) ≫
          ((constLimAdj (J := ℕᵒᵖ) (C := N)).counit.mapHomologicalComplex (.up ℤ)).app
            ((levelwise L).mapHomologicalComplex (.up ℤ) |>.obj T)) := by
    apply HomotopyCategory.eq_of_homotopy
    exact Homotopy.ofEq (by
      ext n i
      simp [constLimAdj, towerComparisonModel]
      erw [ΔN.map_id, ΔN.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp,
        Category.id_comp, Category.id_comp, Category.id_comp]
      rfl)
  have hQ2 : ((levelwise L).mapHomotopyCategoryPlus.map
        ((constLimAdj (J := ℕᵒᵖ) (C := M)).mapHomotopyCategoryPlus.counit.app Y)).hom =
      (HomotopyCategory.quotient (ℕᵒᵖ ⥤ N) (.up ℤ)).map
        (((levelwise L).mapHomologicalComplex (.up ℤ)).map
          (((constLimAdj (J := ℕᵒᵖ) (C := M)).counit.mapHomologicalComplex (.up ℤ)).app T)) := by
    apply HomotopyCategory.eq_of_homotopy
    exact Homotopy.ofEq (by
      ext n i
      simp [constLimAdj]
      erw [(levelwise L).map_id, NatTrans.id_app, Category.id_comp, Category.id_comp]
      rfl)
  rw [hQ1, hQ2, Category.assoc (DerivedCategory.Q.map _),
    ← DerivedCategory.quotientCompQhIso_inv_naturality,
    ← DerivedCategory.quotientCompQhIso_inv_naturality, ← DerivedCategory.Q.map_comp_assoc, hQeq]
  rfl

/-- Transpose of a degree-zero morphism `L.obj X ⟶ Y` under `derivedAdjPlus` equals
`Q.map (ConstantsAssembly.singleMap R a) ≫ R.mapCochainComplexPlusDerivedUnit`. -/
theorem singleMap_transpose
    {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [EnoughInjectives M] [EnoughInjectives N]
    (L : M ⥤ N) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (R : N ⥤ M) [R.Additive] (adj : L ⊣ R)
    {X : M} {Y : N} (a : X ⟶ R.obj Y) :
    let a' : L.obj X ⟶ Y := (adj.homEquiv X Y).symm a
    let h : L.mapDerivedCategoryPlus.obj (Q.obj ((ConstantsArrow.inDegreeZero M).obj X)) ⟶
        Q.obj (L.mapCochainComplexPlus.obj ((ConstantsArrow.inDegreeZero M).obj X)) :=
      ObjectProperty.homMk
        (L.mapDerivedCategoryFactors.hom.app ((ConstantsArrow.inDegreeZero M).obj X).obj)
    let s : L.mapCochainComplexPlus.obj ((ConstantsArrow.inDegreeZero M).obj X) ⟶
        (ConstantsArrow.inDegreeZero N).obj Y :=
      ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app X ≫
          (CochainComplex.singleFunctor N 0).map a')
    ((derivedAdjPlus adj).homEquiv (Q.obj ((ConstantsArrow.inDegreeZero M).obj X))
        (Q.obj ((ConstantsArrow.inDegreeZero N).obj Y))) (h ≫ Q.map s) =
      Q.map (ConstantsAssembly.singleMap R a) ≫
        R.mapCochainComplexPlusDerivedUnit.app ((ConstantsArrow.inDegreeZero N).obj Y) := by
  intro a' h s
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
  rw [Adjunction.homEquiv_unit]
  have hunit := derivedAdjPlus_unit_app_Qh adj
    ((HomotopyCategory.Plus.quotient M).obj ((ConstantsArrow.inDegreeZero M).obj X))
  have hfac : L.mapDerivedCategoryPlus.map
      ((DerivedCategory.Plus.quotientCompQhIso M).inv.app ((ConstantsArrow.inDegreeZero M).obj X)) ≫
      L.mapDerivedCategoryPlusFactorsh.hom.app
        ((HomotopyCategory.Plus.quotient M).obj ((ConstantsArrow.inDegreeZero M).obj X)) =
      h ≫ (DerivedCategory.Plus.quotientCompQhIso N).inv.app
        (L.mapCochainComplexPlus.obj ((ConstantsArrow.inDegreeZero M).obj X)) := by
    apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_injective
    change L.mapDerivedCategory.map
        ((DerivedCategory.quotientCompQhIso M).inv.app ((ConstantsArrow.inDegreeZero M).obj X).obj) ≫
      L.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient M (.up ℤ)).obj ((ConstantsArrow.inDegreeZero M).obj X).obj) = _
    rw [Functor.mapDerivedCategoryFactorsh_hom_app, ← L.mapDerivedCategory.map_comp_assoc,
      Iso.inv_hom_id_app, L.mapDerivedCategory.map_id, Category.id_comp]
    have hlift : (L.mapHomotopyCategoryFactors (.up ℤ)).inv.app
        ((ConstantsArrow.inDegreeZero M).obj X).obj = 𝟙 _ := by
      rw [← cancel_epi ((L.mapHomotopyCategoryFactors (.up ℤ)).hom.app _),
        Iso.hom_inv_id_app, Functor.mapHomotopyCategoryFactors_hom_app, Category.id_comp]
      rfl
    rw [hlift]
    erw [DerivedCategory.Qh.map_id, Category.comp_id]
    rfl
  have hs_nat := R.mapCochainComplexPlusDerivedUnit.naturality s
  dsimp only [Functor.comp_map] at hs_nat
  have hunit_Q : (derivedAdjPlus adj).unit.app (Q.obj ((ConstantsArrow.inDegreeZero M).obj X)) ≫
      R.rightDerivedFunctorPlus.map h =
      Q.map (ObjectProperty.homMk ((adj.unit.mapHomologicalComplex (.up ℤ)).app
        ((ConstantsArrow.inDegreeZero M).obj X).obj)) ≫
      R.mapCochainComplexPlusDerivedUnit.app
        (L.mapCochainComplexPlus.obj ((ConstantsArrow.inDegreeZero M).obj X)) := by
    rw [← cancel_mono (R.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.quotientCompQhIso N).inv.app
        (L.mapCochainComplexPlus.obj ((ConstantsArrow.inDegreeZero M).obj X))))]
    rw [Category.assoc, ← R.rightDerivedFunctorPlus.map_comp, ← hfac,
      R.rightDerivedFunctorPlus.map_comp, ← Category.assoc]
    have hnat_u := (derivedAdjPlus adj).unit.naturality
      ((DerivedCategory.Plus.quotientCompQhIso M).inv.app ((ConstantsArrow.inDegreeZero M).obj X))
    dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
    rw [← hnat_u, Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [hunit, R.mapCochainComplexPlusDerivedUnit_app]
    simp only [Category.assoc]
    rw [← R.rightDerivedFunctorPlus.map_comp, Iso.hom_inv_id_app]
    erw [R.rightDerivedFunctorPlus.map_id, Category.comp_id]
    let u0 : (ConstantsArrow.inDegreeZero M).obj X ⟶
        R.mapCochainComplexPlus.obj (L.mapCochainComplexPlus.obj
          ((ConstantsArrow.inDegreeZero M).obj X)) :=
      ObjectProperty.homMk ((adj.unit.mapHomologicalComplex (.up ℤ)).app
        ((ConstantsArrow.inDegreeZero M).obj X).obj)
    have hu_eq : adj.mapHomotopyCategoryPlus.unit.app
          ((HomotopyCategory.Plus.quotient M).obj ((ConstantsArrow.inDegreeZero M).obj X)) =
        (HomotopyCategory.Plus.quotient M).map u0 := by
      apply ObjectProperty.hom_ext
      apply HomotopyCategory.eq_of_homotopy
      exact Homotopy.ofEq (by
        ext n
        simp only [u0, HomologicalComplex.comp_f, HomologicalComplex.id_f,
          Functor.mapHomologicalComplex_map_f]
        erw [Category.id_comp, Category.id_comp, Category.id_comp, R.map_id, Category.comp_id,
          Category.comp_id]
        rfl)
    have hnat_q := (DerivedCategory.Plus.quotientCompQhIso M).inv.naturality u0
    dsimp only [Functor.comp_map] at hnat_q
    rw [hu_eq, ← Category.assoc, ← hnat_q, Category.assoc]
    rfl
  rw [R.rightDerivedFunctorPlus.map_comp, ← Category.assoc, hunit_Q, Category.assoc, ← hs_nat,
    ← Category.assoc, ← Q.map_comp]
  apply congrArg (fun z => ι.map (Q.map z ≫
    R.mapCochainComplexPlusDerivedUnit.app ((ConstantsArrow.inDegreeZero N).obj Y)))
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst hi
    rw [ConstantsAssembly.singleMap_zero]
    have hs0 : s.hom.f 0 =
        (L.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (L.obj X)).inv) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (L.obj X)).hom ≫
          a' ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv := by
      change ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).hom.app X ≫
        (HomologicalComplex.single N (.up ℤ) 0).map a').f 0 = _
      rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.single_map_f_self]
    change adj.unit.app (((HomologicalComplex.single M (.up ℤ) 0).obj X).X 0) ≫ R.map (s.hom.f 0) = a
    rw [hs0]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change adj.unit.app (((HomologicalComplex.single M (.up ℤ) 0).obj X).X 0) ≫
      R.map (L.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫
        a' ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv) = a
    rw [R.map_comp, R.map_comp, ← Category.assoc]
    have hnat_u := adj.unit.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
    dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
    rw [← hnat_u, Category.assoc, ← Category.assoc (adj.unit.app X)]
    have ha : adj.unit.app X ≫ R.map a' = a := by
      rw [← Adjunction.homEquiv_unit adj X Y a']
      exact (adj.homEquiv X Y).apply_symm_apply a
    rw [ha]
    have hX0 : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom = 𝟙 X := rfl
    have hY0 : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv = 𝟙 Y := rfl
    rw [hX0, hY0, R.map_id]
    erw [Category.id_comp, Category.comp_id]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi).eq_of_src _ _

end DerivedAdj

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
