module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Sites.LeftExact
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafAcyclicity
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Derived_Imports

/-!
# Analytic AΩ and change of site

Paper: Complete Theorem I.3.5.3.1, p. 102, BMS Definitions 5.4 and 9.1.
Use the same constant-system functor as the abelian projection. The
coefficient category is now modules over the period ring. Reindexing
by AsSmall allows the small-diagram décalage to apply unchanged.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open Stacks.DerivedFunctor
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A]

local instance moduleGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

section Derived

/-- Paper: BMS Definition 5.4(vi). Derived p-completion in sheaves. The two-term
tower is formed before taking the right derived limit, even when products
of sheaves fail to be exact. -/
def completeDerived (p : ℕ) (M : Sheaf J (ModuleCat.{1} A)) :
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) := by
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} A)) := has_smallest_products_of_hasProducts
  let : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) :=
    Masullo.ADIV.CoefficientReduction.enoughDiagrams
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact DerivedCategory.Plus.ι.obj
    (lim.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (pKoszulTower p M)))

/-- Paper: BMS Definition 9.1. Apply the existing derived décalage to the
diagram of derived sections, then sheafify. The two reindexings along
AsSmall only change the universe of the morphisms in the diagram. -/
def Lη (x : A) : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} A)).obj AsSmall.up
  exact totalRightDerived (sheafToPresheaf J _) ⋙ i.mapDerivedCategory ⋙
    derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) x ⋙ r.mapDerivedCategory ⋙
    (presheafToSheaf J _).mapDerivedCategory

/-- Unbounded derived sections with all restriction maps. -/
def Rsections : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A) :=
  totalRightDerived (sheafToPresheaf J _)

/-- Derived global sections of sheaves on a site of the given size. -/
def RΓ : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (ModuleCat.{1} A) := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact totalRightDerived (sheafToPresheaf J _ ⋙ lim)

variable (u : C ⥤ B) [u.IsContinuous J K]

/-- Derived direct image with coefficients in A, using K-injectives. -/
@[expose] def derivedPush : DerivedCategory (Sheaf K (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) :=
  totalRightDerived (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)

section

private theorem lanLex (v : C ⥤ B) [RepresentablyFlat v] :
    PreservesFiniteLimits (v.op.lan : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ Bᵒᵖ ⥤ ModuleCat.{1} A) := by
  let U := forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}
  let R₁ := (Functor.whiskeringRight Cᵒᵖ _ _).obj U
  let R₂ := (Functor.whiskeringRight Bᵒᵖ _ _).obj U
  let : U.PreservesPointwiseLeftKanExtensions v.op := fun _ => by infer_instance
  let : PreservesFiniteLimits (v.op.lan : (Cᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ Bᵒᵖ ⥤ _) :=
    Stacks.Sites.LowerShriek.preservesFiniteLimits_lan_ab_of_representablyFlat.{1} v
  let : PreservesFiniteLimits (R₁ ⋙ v.op.lan) := comp_preservesFiniteLimits _ _
  let : PreservesFiniteLimits ((v.op.lan :
      (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ Bᵒᵖ ⥤ ModuleCat.{1} A) ⋙ R₂) :=
    preservesFiniteLimits_of_natIso (Functor.lanCompIsoOfPreserves U v.op).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ R₂

end

/-- Inverse image is exact on modules for representably flat site functors. -/
theorem inverseImageLex [RepresentablyFlat u] :
    PreservesFiniteLimits (u.sheafPullback (ModuleCat.{1} A) J K) := by
  have := lanLex A u
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- Derived inverse image induced by the exact sheaf pullback. -/
def derivedPull [RepresentablyFlat u] : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf K (ModuleCat.{1} A)) := by
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact (u.sheafPullback _ J K).mapDerivedCategory

section

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
  [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} N]

private def liftAdjunction (L : M ⥤ N) (R : N ⥤ M) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (a : L ⊣ R) :
    L.mapDerivedCategory ⊣ totalRightDerived R := by
  let H := homotopyMap R
  let V := HomotopyCategory.quasiIso M (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso N (ComplexShape.up ℤ)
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

end

/-- Derived adjunction for module sheaves over the constant coefficient ring. -/
def siteAdjunction [RepresentablyFlat u] : derivedPull J K A u ⊣ derivedPush J K A u := by
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact liftAdjunction _ _ (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K)

/-- Compute completion by the right derived limit on the Koszul tower. -/
theorem completeDerived_eq (p : ℕ) (M : Sheaf J (ModuleCat.{1} A))
    [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A))]
    [(lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive] :
    completeDerived J A p M = DerivedCategory.Plus.ι.obj
      (lim.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (pKoszulTower p M))) := by rfl

/-- Compute the sheaf décalage by the diagram construction. -/
theorem Lη_eq (x : A) :
    Lη J A x =
      totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
      ((Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} A)).obj
        AsSmall.down).mapDerivedCategory ⋙
      derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) x ⋙
      ((Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} A)).obj
        AsSmall.up).mapDerivedCategory ⋙
      (presheafToSheaf J _).mapDerivedCategory := by rfl

/-- The formula for derived global sections. -/
theorem RΓ_def :
    RΓ J A = (by
      letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
        hasLimitsOfShape_of_essentiallySmall.{1} _ _
      let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
        Functor.additive_of_preserves_binary_products _
      exact totalRightDerived (sheafToPresheaf J _ ⋙ lim)) := by rfl

/-- The derived sections diagram is the derived inclusion. -/
theorem Rsections_eq :
    Rsections J A = totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) := by rfl

/-- The derived inverse image is the functor induced by the exact sheaf pullback. -/
theorem derivedPull_eq [RepresentablyFlat u] :
    have := inverseImageLex J K A u
    have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
      Functor.additive_of_preserves_binary_products _
    derivedPull J K A u = (u.sheafPullback (ModuleCat.{1} A) J K).mapDerivedCategory := by rfl

/-- The unit of `siteAdjunction` on the image of the homotopy category: it is the
underived unit followed by the derived unit of the direct image. -/
theorem siteAdjunction_unit_app [RepresentablyFlat u]
    (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    letI := inverseImageLex J K A u
    letI : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
      Functor.additive_of_preserves_binary_products _
    (siteAdjunction J K A u).unit.app (DerivedCategory.Qh.obj X) ≫
      (derivedPush J K A u).map ((eqToIso (derivedPull_eq J K A u)).hom.app
          (DerivedCategory.Qh.obj X) ≫
        (u.sheafPullback (ModuleCat.{1} A) J K).mapDerivedCategoryFactorsh.hom.app X) =
    DerivedCategory.Qh.map
        (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).mapHomotopyCategoryAdjunction
          (.up ℤ)).unit.app X) ≫
      ((homotopyMap (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
          (((u.sheafPullback (ModuleCat.{1} A) J K).mapHomotopyCategory (.up ℤ)).obj X)  := by
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let V := HomotopyCategory.quasiIso (Sheaf J (ModuleCat.{1} A)) (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso (Sheaf K (ModuleCat.{1} A)) (ComplexShape.up ℤ)
  let α := L.mapDerivedCategoryFactorsh
  let β := (homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh W
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
    Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp _ _
  have h := Adjunction.derivedη_fac_app
    ((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).mapHomotopyCategoryAdjunction (.up ℤ))
    V α.hom β X
  rw [show (eqToIso (derivedPull_eq J K A u)).hom.app (DerivedCategory.Qh.obj X) = 𝟙 _ from rfl]
  erw [Category.id_comp]
  exact h

end Derived

section Projection

open Stacks.Cohomology.SiteCohomologyPresheaf

section

variable {M N P Q : Type*} [Category* M] [Category* N] [Category* P] [Category* Q]
  [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
  [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} P]

private def deriveSquare (F : M ⥤ N) (G : P ⥤ Q) (U : M ⥤ P) (V : N ⥤ Q)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G) :
    totalRightDerived F ⋙ V.mapDerivedCategory ⟶ U.mapDerivedCategory ⋙ totalRightDerived G := by
  let β := (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso P (ComplexShape.up ℤ))
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedDesc _ (totalRightDerivedCompUnit (homotopyMap F)
    V.mapDerivedCategory) (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)) _ ?_
  exact (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ)) V.mapDerivedCategoryFactorsh.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) (.up ℤ)).hom
      DerivedCategory.Qh ≫
    Functor.whiskerRight (NatTrans.mapHomotopyCategory e (.up ℤ)) DerivedCategory.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv
      DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (U.mapHomotopyCategory (.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight U.mapDerivedCategoryFactorsh.inv (totalRightDerived G) ≫
    (Functor.associator _ _ _).hom


private theorem deriveSquare_fac_app (F : M ⥤ N) (G : P ⥤ Q) (U : M ⥤ P) (V : N ⥤ Q)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (e : F ⋙ V ⟶ U ⋙ G)
    (X : HomotopyCategory M (ComplexShape.up ℤ)) :
    V.mapDerivedCategory.map (((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso M (ComplexShape.up ℤ))).app X) ≫
      (deriveSquare F G U V e).app (DerivedCategory.Qh.obj X) =
    V.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (.up ℤ)).obj X) ≫
      DerivedCategory.Qh.map
        ((Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) (.up ℤ)).hom.app X ≫
          (NatTrans.mapHomotopyCategory e (.up ℤ)).app X ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv.app X) ≫
      ((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso P (ComplexShape.up ℤ))).app ((U.mapHomotopyCategory (.up ℤ)).obj X) ≫
      (totalRightDerived G).map (U.mapDerivedCategoryFactorsh.inv.app X) := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  have h := Functor.rightDerived_fac_app _ (totalRightDerivedCompUnit (homotopyMap F)
    V.mapDerivedCategory) (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)) _ ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ)) V.mapDerivedCategoryFactorsh.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) (.up ℤ)).hom
      DerivedCategory.Qh ≫
    Functor.whiskerRight (NatTrans.mapHomotopyCategory e (.up ℤ)) DerivedCategory.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (U ⋙ G)) (.up ℤ)).inv
      DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (U.mapHomotopyCategory (.up ℤ)) ((homotopyMap G).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso P (ComplexShape.up ℤ))) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight U.mapDerivedCategoryFactorsh.inv (totalRightDerived G) ≫
    (Functor.associator _ _ _).hom) X
  rw [totalRightDerivedCompUnit_app] at h
  refine h.trans ?_
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Functor.map_comp,
    Category.assoc]
  erw [Category.comp_id]

end

/-- Restriction of scalars to abelian groups. -/
@[expose] def underlying : Sheaf J (ModuleCat.{1} A) ⥤ Sheaf J AddCommGrpCat.{1} :=
  sheafCompose J (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1})

local instance underlyingLex : PreservesFiniteLimits (underlying J A) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{1} J A

local instance underlyingRex : PreservesFiniteColimits (underlying J A) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{1} J A

local instance underlyingAdditive : (underlying J A).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The exact forgetful functor on derived categories. -/
@[expose] def forgetDerived : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf J AddCommGrpCat.{1}) :=
  (underlying J A).mapDerivedCategory

variable [HasFiniteLimits C] (S : Data C)

/-- The A-linear version of the projection of the analytic pro-étale site. -/
@[expose] def RνModules : DerivedCategory (Sheaf (ProEtaleSite S) (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf (EtaleSite S) (ModuleCat.{1} A)) :=
  derivedPush _ _ A (ν S)

/-- Canonical comparison with the abelian Rν, derived from the commuting
square on sheaves. This does not assume that forgetting scalars preserves
K-injectives. -/
def toAbelianRν :
    RνModules A S ⋙ forgetDerived (EtaleSite S) A ⟶
      forgetDerived (ProEtaleSite S) A ⋙ ProEtale.Rν S :=
  deriveSquare ((ν S).sheafPushforwardContinuous (ModuleCat.{1} A) (EtaleSite S)
    (ProEtaleSite S)) (ProEtale.pushforward S) (underlying _ A) (underlying _ A) (𝟙 _)

end Projection

section Pullback

variable (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]

section

variable [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A)]
  [HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A)]

private def sectionsUnit :
    (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ⋙ 𝟭 _ ⟶
    u.sheafPullback (ModuleCat.{1} A) J K ⋙ sheafToPresheaf K _ ⋙ lim := by
  let L := u.sheafPullback (ModuleCat.{1} A) J K
  let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
  let η := (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).unit
  let : u.Final := final_of_representablyFlat u
  let t : R ⋙ sheafToPresheaf J _ ⋙ lim ⟶ sheafToPresheaf K _ ⋙ lim :=
    Functor.whiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso
      (E := ModuleCat.{1} A) u.op).hom
  exact (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight η _ ≫ (Functor.associator L R _).hom ≫ Functor.whiskerLeft L t

end

/-- Pullback of derived global sections along the site morphism. The source
complex is pulled back by the exact inverse image functor. -/
def pullSections : RΓ J A ⟶ derivedPull J K A u ⋙ RΓ K A := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  letI : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := deriveSquare (sheafToPresheaf J _ ⋙ lim) (sheafToPresheaf K _ ⋙ lim)
    (u.sheafPullback (ModuleCat.{1} A) J K) (𝟭 _) (sectionsUnit J K A u)
  exact (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft _ (Functor.mapDerivedCategoryIdIso _).inv ≫ e


section

variable {N : Type 2} [Category.{1} N] [Abelian N]

private theorem idDerived_inv_factorsh (K : CochainComplex N ℤ) :
    (Functor.mapDerivedCategoryIdIso N).inv.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient N (.up ℤ)).obj K)) ≫
      (𝟭 N).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient N (.up ℤ)).obj K) =
    DerivedCategory.Qh.map ((HomotopyCategory.quotient N (.up ℤ)).map
      ((Functor.mapHomologicalComplexIdIso N (.up ℤ)).inv.app K)) := by
  have h₁ := Functor.mapDerivedCategoryIdIso_hom_app (C₁ := N) K
  have h₂ := (Functor.mapDerivedCategoryIdIso N).inv.naturality
    ((DerivedCategory.quotientCompQhIso N).hom.app K)
  have h₃ : (Functor.mapDerivedCategoryIdIso N).inv.app (DerivedCategory.Q.obj K) ≫
      (𝟭 N).mapDerivedCategoryFactors.hom.app K =
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexIdIso N (.up ℤ)).inv.app K) := by
    rw [← cancel_epi ((Functor.mapDerivedCategoryIdIso N).hom.app (DerivedCategory.Q.obj K)),
      Iso.hom_inv_id_app_assoc, h₁, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, ← Category.assoc]
  erw [← h₂]
  rw [Category.assoc, reassoc_of% h₃]
  erw [DerivedCategory.quotientCompQhIso_inv_naturality_assoc, Iso.hom_inv_id_app_assoc]
  rw [show ((𝟭 N).mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ from rfl]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end


/-- The unit equation of `pullSections` on the homotopy category: after the derived
units, it is the underived pullback of sections, given by the adjunction unit and
restriction of limits along the initial functor `u.op`. -/
theorem pullSections_unit_app (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
    letI : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
    letI : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    letI : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    letI := inverseImageLex J K A u
    letI : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
      Functor.additive_of_preserves_binary_products _
    letI : u.op.Initial := initial_of_representablyCoflat _
    let L := u.sheafPullback (ModuleCat.{1} A) J K
    let R := u.sheafPushforwardContinuous (ModuleCat.{1} A) J K
    let t : R ⋙ sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim ≅
        sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim :=
      Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso u.op)
    let s : sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim ⟶
        L ⋙ sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim :=
      (Functor.leftUnitor _).inv ≫
        Functor.whiskerRight (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).unit _ ≫
        (Functor.associator L R _).hom ≫ Functor.whiskerLeft L t.hom
    ((homotopyMap (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (eqToIso (RΓ_def J A)).inv.app (DerivedCategory.Qh.obj X) ≫
      (pullSections J K A u).app (DerivedCategory.Qh.obj X) ≫
      (eqToIso (RΓ_def K A)).hom.app ((derivedPull J K A u).obj (DerivedCategory.Qh.obj X)) ≫
      (totalRightDerived (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)).map
        ((eqToIso (derivedPull_eq J K A u)).hom.app (DerivedCategory.Qh.obj X) ≫
          L.mapDerivedCategoryFactorsh.hom.app X) =
    DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory s (.up ℤ)).app X ≫
        (Functor.mapHomotopyCategoryCompIso
          (Iso.refl (L ⋙ sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)) (.up ℤ)).inv.app X) ≫
      ((homotopyMap (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app
          ((L.mapHomotopyCategory (.up ℤ)).obj X) := by
  have : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
  have : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
  have : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := inverseImageLex J K A u
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  obtain ⟨X₀⟩ := X
  intro L R t s
  have hp : (pullSections J K A u).app (DerivedCategory.Qh.obj ⟨X₀⟩) = 𝟙 _ ≫
      (Functor.mapDerivedCategoryIdIso _).inv.app _ ≫
      (deriveSquare (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim)
        (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim) (u.sheafPullback (ModuleCat.{1} A) J K)
        (𝟭 _) (sectionsUnit J K A u)).app (DerivedCategory.Qh.obj ⟨X₀⟩) := rfl
  rw [hp, show (eqToIso (RΓ_def J A)).inv.app (DerivedCategory.Qh.obj ⟨X₀⟩) = 𝟙 _ from rfl,
    show (eqToIso (derivedPull_eq J K A u)).hom.app (DerivedCategory.Qh.obj ⟨X₀⟩) = 𝟙 _ from rfl,
    show (eqToIso (RΓ_def K A)).hom.app ((derivedPull J K A u).obj
      (DerivedCategory.Qh.obj ⟨X₀⟩)) = 𝟙 _ from rfl]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
  have hn := (Functor.mapDerivedCategoryIdIso (ModuleCat.{1} A)).inv.naturality
    (((homotopyMap (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app ⟨X₀⟩)
  erw [Category.assoc, reassoc_of% hn, reassoc_of% (deriveSquare_fac_app
    (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) (sheafToPresheaf K (ModuleCat.{1} A) ⋙ lim)
    (u.sheafPullback (ModuleCat.{1} A) J K) (𝟭 _) (sectionsUnit J K A u) ⟨X₀⟩)]
  erw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  erw [reassoc_of% (idDerived_inv_factorsh _)]
  have hc : (HomotopyCategory.quotient (ModuleCat.{1} A) (.up ℤ)).map
        ((Functor.mapHomologicalComplexIdIso (ModuleCat.{1} A) (.up ℤ)).inv.app
          (((sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim).mapHomologicalComplex (.up ℤ)).obj X₀)) ≫
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl ((sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ⋙ 𝟭 (ModuleCat.{1} A)))
          (.up ℤ)).hom.app ⟨X₀⟩ = 𝟙 _ := by
    change (HomotopyCategory.quotient (ModuleCat.{1} A) (.up ℤ)).map _ ≫
      (HomotopyCategory.quotient (ModuleCat.{1} A) (.up ℤ)).map
        ((Functor.mapHomologicalComplexCompIso
          (Iso.refl ((sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) ⋙ 𝟭 (ModuleCat.{1} A)))
          (.up ℤ)).hom.app X₀) = _
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    congr 1
  erw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, hc,
    Category.id_comp]

end Pullback

section Analytic

variable [HasFiniteLimits C] (S : Data C) (Γ : Cᵒᵖ ⥤ CommRingCat.{0})
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

/-- Paper: BMS Definition 5.4(vi), p. 46. The derived period sheaf. -/
@[expose] def periodComplex :
    DerivedCategory (Sheaf (ProEtaleSite S) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  completeDerived _ _ p.val (periodModule S Γ c b)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The analytic étale version of
BMS Definition 9.1, before the further specialization to a formal model. -/
@[expose] def AOmega_X :
    DerivedCategory (Sheaf (EtaleSite S) (ModuleCat.{1} (ULift.{1} (Ainf c)))) :=
  (Lη _ (ULift.{1} (Ainf c)) (ULift.up ((QBase.period c).q -
    (1 : (QBase.period c).P.obj.carrier)))).obj
      ((RνModules _ S).obj (periodComplex S Γ c b))

/-- Derived sections of the analytic complex over the original Witt ring. -/
@[expose] def sections : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (RΓ (EtaleSite S) (ULift.{1} (Ainf c)) ⋙
    (ModuleCat.restrictScalars.{1}
      (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj
        (AOmega_X S Γ c b)

end Analytic

section Geometry

open AnalyticSite
open AnalyticSite.AnalyticEtale

variable {X Y : AdicSpace.{0}}

/-- Cancellation on the small analytic étale site makes every arrow étale. -/
theorem allEtale (hx : X.IsLocallyNoetherianAnalytic) : adicEtale (toAdic X) = ⊤ :=
  top_unique fun _ _ f _ => etale_map hx f

variable [(adicFiniteEtale (toAdic X)).IsMultiplicative]
    [(adicFiniteEtale (toAdic X)).IsStableUnderBaseChange]

/-- The analytic input only needs stability laws for finite étale morphisms.
Stability for the étale predicate itself follows by cancellation. -/
@[expose] def analyticData (hx : X.IsLocallyNoetherianAnalytic) :
    Data (AnalyticEtale X) := by
  let : (adicEtale (toAdic X)).IsMultiplicative := by rw [allEtale hx]; infer_instance
  let : (adicEtale (toAdic X)).IsStableUnderBaseChange := by rw [allEtale hx]; infer_instance
  exact adicData (toAdic X)

/-- The target topology is the analytic étale topology defined using adic points. -/
theorem analyticTopology (hx : X.IsLocallyNoetherianAnalytic) :
    EtaleSite (analyticData hx) = topology X := by
  change ((adicEtale (toAdic X)).precoverage ⊓ precoverage X).toGrothendieck = _
  rw [allEtale hx, MorphismProperty.precoverage_top, top_inf_eq]
  rfl

variable [(adicFiniteEtale (toAdic Y)).IsMultiplicative]
    [(adicFiniteEtale (toAdic Y)).IsStableUnderBaseChange]

/-- The base change on analytic charts defines a morphism of the target sites. -/
theorem analyticContinuous (f : Y ⟶ X) (hx : X.IsLocallyNoetherianAnalytic)
    (hy : Y.IsLocallyNoetherianAnalytic) :
    (baseChange f hy).IsContinuous (EtaleSite (analyticData hx))
      (EtaleSite (analyticData hy)) := by
  rw [analyticTopology, analyticTopology]
  exact baseChange_continuous f hx hy

/-- Derived inverse image along an adic morphism, including morphisms
of formal generic fibres. -/
def analyticPull (f : Y ⟶ X) (hx : X.IsLocallyNoetherianAnalytic)
    (hy : Y.IsLocallyNoetherianAnalytic) :
    DerivedCategory (Sheaf (EtaleSite (analyticData hx)) (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf (EtaleSite (analyticData hy)) (ModuleCat.{1} A)) := by
  let := finiteLimits hx
  let := analyticContinuous f hx hy
  let := baseChange_preservesFiniteLimits f hx hy
  let := flat_of_preservesFiniteLimits (baseChange f hy)
  exact derivedPull (EtaleSite (analyticData hx)) (EtaleSite (analyticData hy)) A
    (baseChange f hy)

/-- Derived direct image along the same adic morphism. -/
def analyticPush (f : Y ⟶ X) (hx : X.IsLocallyNoetherianAnalytic)
    (hy : Y.IsLocallyNoetherianAnalytic) :
    DerivedCategory (Sheaf (EtaleSite (analyticData hy)) (ModuleCat.{1} A)) ⥤
    DerivedCategory (Sheaf (EtaleSite (analyticData hx)) (ModuleCat.{1} A)) := by
  let := analyticContinuous f hx hy
  exact derivedPush (EtaleSite (analyticData hx)) (EtaleSite (analyticData hy)) A
    (baseChange f hy)

/-- The base change map to the derived global sections of the pulled-back complex. -/
def analyticPullSections (f : Y ⟶ X) (hx : X.IsLocallyNoetherianAnalytic)
    (hy : Y.IsLocallyNoetherianAnalytic) :
    RΓ (EtaleSite (analyticData hx)) A ⟶
      analyticPull A f hx hy ⋙ RΓ (EtaleSite (analyticData hy)) A := by
  let := finiteLimits hx
  let := analyticContinuous f hx hy
  let := baseChange_preservesFiniteLimits f hx hy
  let := flat_of_preservesFiniteLimits (baseChange f hy)
  exact pullSections _ _ A (baseChange f hy)

/-- Analytic AΩ with the valuation-defined plus rings on the actual étale charts. -/
def adicAOmega (hx : X.IsLocallyNoetherianAnalytic)
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (b : 𝒪[c.C] →+* adicPlus.obj (op X)) :
    DerivedCategory (Sheaf (EtaleSite (analyticData hx))
      (ModuleCat.{1} (ULift.{1} (Ainf c)))) := by
  let := finiteLimits hx
  let U := ⊤_ (AnalyticEtale X)
  exact AOmega_X (analyticData hx) ((toAdic X).op ⋙ adicPlus) c
    ((adicPlus.map U.π.op).hom.comp b)

/-- Derived pullback and pushforward along an analytic map form an adjoint pair. -/
def analyticAdjunction (f : Y ⟶ X) (hx : X.IsLocallyNoetherianAnalytic)
    (hy : Y.IsLocallyNoetherianAnalytic) :
    analyticPull A f hx hy ⊣ analyticPush A f hx hy := by
  let := finiteLimits hx
  let := analyticContinuous f hx hy
  let := baseChange_preservesFiniteLimits f hx hy
  let := flat_of_preservesFiniteLimits (baseChange f hy)
  exact siteAdjunction _ _ A (baseChange f hy)

end Geometry

section Models

open AnalyticSite.AnalyticEtale Analytification
open AlgebraicGeometry (Scheme Spec)

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[k])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[k])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsProper p] [AlgebraicGeometry.IsProper q]
    [(adicFiniteEtale (toAdic D.rigid)).IsMultiplicative]
    [(adicFiniteEtale (toAdic D.rigid)).IsStableUnderBaseChange]
    [(adicFiniteEtale (toAdic E.rigid)).IsMultiplicative]
    [(adicFiniteEtale (toAdic E.rigid)).IsStableUnderBaseChange]

/-- The adjunction for the map of rigid generic fibres attached to a
morphism of proper models, including a change of the chosen cover. -/
def formalAdjunction (f : Y ⟶ Z) (hf : f ≫ q = p)
    (hz : E.rigid.IsLocallyNoetherianAnalytic) (hy : D.rigid.IsLocallyNoetherianAnalytic) :
    analyticPull (X := E.rigid) (Y := D.rigid) A (D.map E .formal f hf) hz hy ⊣
      analyticPush (X := E.rigid) (Y := D.rigid) A (D.map E .formal f hf) hz hy :=
  analyticAdjunction (X := E.rigid) (Y := D.rigid) A (D.map E .formal f hf) hz hy

end Models

end Masullo.Foundations.PrismaticSite.AOmega
