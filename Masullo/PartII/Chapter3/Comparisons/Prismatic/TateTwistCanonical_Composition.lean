module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Completion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Classes
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-!
# Base change of classes in two steps

Complete, §II.3.7.1, p. 200, and Proposition II.3.8.3.2, p. 210 (setup). Let `B` be the completed base at `p`,
let `C = B/J`, and let `X` be a smooth scheme over `A/I`. The reduction of a class of `C_A(X)` has two
descriptions.

* The base change `1 ⊗ x` in `C ⊗ᴸ_Â C_A(X)`, followed by `C ⊗ᴸ_Â C_A(X) → C ⊗ᴸ_B K_p(X)`.
* The image of `x` in `K_p(X)`, read as a class over `B`, followed by `K_p(X) → C ⊗ᴸ_B K_p(X)`, read as a
  class over `C`.

We prove that they agree (`reductionHom_class`).
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.ADIV.StringCobar
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.LineConormal (extendRaise reducedHomology cohomologyAt)
open CochainComplex.DerivedExtensionScalars
open Masullo.ADIV.UncompletedSiteCompletion
open TauCeti

attribute [local instance] HasDerivedCategory.standard

universe u

section Single

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] (F : D ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem single_inv_factors (Z : D) (q : ℤ) :
    (F.mapDerivedCategorySingleFunctor q).inv.app Z ≫
        F.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single D (.up ℤ) q).obj Z) =
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app Z) := by
  simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ]

private theorem chain_comp {E : Type*} [Category* E] [Abelian E] (F' : E ⥤ D) [F'.Additive] {H : E ⥤ C}
    [H.Additive] (e : F' ⋙ F ≅ H) {X : C} {Y : D} {Z : E} (g : X ⟶ F.obj Y) (g' : Y ⟶ F'.obj Z) (q : ℤ) :
    ((HomologicalComplex.single _ (.up ℤ) q).map g ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) q).inv.app Y) ≫
      (F.mapHomologicalComplex (.up ℤ)).map ((HomologicalComplex.single _ (.up ℤ) q).map g' ≫
        (HomologicalComplex.singleMapHomologicalComplex F' (.up ℤ) q).inv.app Z) ≫
      (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app _ =
    (HomologicalComplex.single _ (.up ℤ) q).map (g ≫ F.map g' ≫ e.hom.app Z) ≫
      (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) q).inv.app Z := by
  refine HomologicalComplex.from_single_hom_ext ?_
  have n := e.hom.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) q Z).inv
  simp only [Functor.comp_map] at n
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← F.map_comp_assoc (HomologicalComplex.singleObjXSelf (.up ℤ) q Y).inv, Iso.inv_hom_id,
    F.map_id, Category.id_comp, ← F.map_comp_assoc (HomologicalComplex.singleObjXSelf (.up ℤ) q _).inv,
    Iso.inv_hom_id, F.map_id, Category.id_comp, n]

end Single

section Compose

private theorem paste {K D : Type*} [Category* K] [Category* D] (Q : K ⥤ D) {X₀ X₁ X₂ X₃ : K}
    {Y₁ Y₂ Y₃ Y₄ : D} {a : Q.obj X₀ ⟶ Y₁} {v : Y₁ ⟶ Y₂} {κ : Y₂ ⟶ Y₃} {t : Y₃ ⟶ Q.obj X₃}
    {w : Y₂ ⟶ Y₄} {f : Y₄ ⟶ Q.obj X₂} {c : X₂ ⟶ X₃} {d : Y₁ ⟶ Y₄} {f' : Y₁ ⟶ Q.obj X₁}
    {m : X₁ ⟶ X₂} {s : X₀ ⟶ X₁} {r : X₀ ⟶ X₃} (h₁ : κ ≫ t = w ≫ f ≫ Q.map c) (h₂ : v ≫ w = d)
    (h₃ : d ≫ f = f' ≫ Q.map m) (h₄ : a ≫ f' = Q.map s) (h₅ : s ≫ m ≫ c = r) :
    (a ≫ v ≫ κ) ≫ t = Q.map r := by
  rw [Category.assoc, Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, ← h₅,
    Q.map_comp, Q.map_comp]

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)

private theorem along_factors (q : ℤ) : classAlong φ q ≫
    (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.hom.app
      ((HomologicalComplex.single _ (.up ℤ) q).obj (freeOne S)) =
    DerivedCategory.Q.map ((HomologicalComplex.single _ (.up ℤ) q).map (freeAlong φ) ≫
      (HomologicalComplex.singleMapHomologicalComplex
        (ModuleCat.restrictScalars.{u + 1} φ) (.up ℤ) q).inv.app (freeOne S)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (single_inv_factors _ (freeOne S) q)).trans
    (DerivedCategory.Q.map_comp _ _).symm)

private theorem freeAlong_comp : freeAlong φ ≫ (ModuleCat.restrictScalars.{u + 1} φ).map (freeAlong ψ) ≫
    (ModuleCat.restrictScalarsComp.{u + 1} φ ψ).symm.hom.app (freeOne T) = freeAlong (ψ.comp φ) := by
  refine freeOne_ext (Eq.trans ?_ (freeAlong_gen (ψ.comp φ)).symm)
  exact (congrArg (freeAlong ψ).hom (freeAlong_gen φ)).trans (freeAlong_gen ψ)

private theorem comp_factors (X : CochainComplex (ModuleCat.{u + 1} T) ℤ) :
    (derivedRestrictScalarsCompIso.{u, u + 1} φ ψ).hom.app (DerivedCategory.Q.obj X) ≫
        (ModuleCat.restrictScalars.{u + 1} (ψ.comp φ)).mapDerivedCategoryFactors.hom.app X =
      (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map
          ((ModuleCat.restrictScalars.{u + 1} ψ).mapDerivedCategoryFactors.hom.app X) ≫
        (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
            (ModuleCat.restrictScalarsComp.{u + 1} φ ψ).symm (ComplexShape.up ℤ)).hom.app X) := by
  refine (congrArg (· ≫ _) (Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u + 1} T) (ComplexShape.up ℤ)) _ _ _ _ _ X)).trans ?_
  simp

/-- The maps `R[-q] ⟶ S[-q] ⟶ T[-q]` given by two ring maps compose to the map of the composite. -/
theorem classAlong_comp (q : ℤ) : classAlong φ q ≫
    (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map (classAlong ψ q) ≫
      (derivedRestrictScalarsCompIso.{u, u + 1} φ ψ).hom.app _ = classAlong (ψ.comp φ) q := by
  let V := ModuleCat.restrictScalars.{u + 1} φ
  let X := (HomologicalComplex.single (ModuleCat.{u + 1} T) (.up ℤ) q).obj (freeOne T)
  let m := (HomologicalComplex.single _ (.up ℤ) q).map (freeAlong ψ) ≫
      (HomologicalComplex.singleMapHomologicalComplex
        (ModuleCat.restrictScalars.{u + 1} ψ) (.up ℤ) q).inv.app (freeOne T)
  let c := (Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp.{u + 1} φ ψ).symm (ComplexShape.up ℤ)).hom.app X
  let t := (ModuleCat.restrictScalars.{u + 1} (ψ.comp φ)).mapDerivedCategoryFactors.hom.app X
  have h₁ : (derivedRestrictScalarsCompIso.{u, u + 1} φ ψ).hom.app
      ((DerivedCategory.singleFunctor _ q).obj (freeOne T)) ≫ t = _ := comp_factors φ ψ X
  have h₂ : V.mapDerivedCategory.map (classAlong ψ q) ≫ V.mapDerivedCategory.map
      ((ModuleCat.restrictScalars.{u + 1} ψ).mapDerivedCategoryFactors.hom.app X) =
        V.mapDerivedCategory.map (DerivedCategory.Q.map m) :=
    (V.mapDerivedCategory.map_comp _ _).symm.trans (congrArg _ (along_factors ψ q))
  have h₃ := V.mapDerivedCategoryFactors.hom.naturality m
  have h₄ := along_factors φ q
  have h₅ := (chain_comp V (ModuleCat.restrictScalars.{u + 1} ψ)
    (ModuleCat.restrictScalarsComp.{u + 1} φ ψ).symm (freeAlong φ) (freeAlong ψ) q).trans
      (congrArg (fun g => (HomologicalComplex.single _ (.up ℤ) q).map g ≫ _) (freeAlong_comp φ ψ))
  refine (cancel_mono t).mp ?_
  refine Eq.trans ?_ (along_factors (ψ.comp φ) q).symm
  exact paste DerivedCategory.Q h₁ h₂ h₃ h₄ h₅

end Compose

section Scheme

private theorem paste_left {K D : Type*} [Category* K] [Category* D] (V : D ⥤ K) {R₀ R₁ : K} {S₀ Y₀ Y₁ : D}
    {a : R₀ ⟶ V.obj S₀} {y : S₀ ⟶ Y₀} {x : R₀ ⟶ R₁} {η : R₁ ⟶ V.obj Y₀} {r : Y₀ ⟶ Y₁} {w : R₁ ⟶ V.obj Y₁}
    (h : a ≫ V.map y = x ≫ η) (h' : η ≫ V.map r = w) : a ≫ V.map (y ≫ r) = x ≫ w := by
  rw [V.map_comp, reassoc_of% h, h']

private theorem paste_right {K K' D : Type*} [Category* K] [Category* K'] [Category* D] (V : K' ⥤ K)
    (V' : D ⥤ K') (H : D ⥤ K) (κ : V' ⋙ V ≅ H) {R₀ R₁ : K} {B₀ B₁ : K'} {S₀ Y₁ : D}
    {a : R₀ ⟶ V.obj B₀} {b : B₀ ⟶ V'.obj S₀} {a' : R₀ ⟶ H.obj S₀} (ha : a ≫ V.map b ≫ κ.hom.app S₀ = a')
    {x : R₀ ⟶ R₁} {t : R₁ ⟶ V.obj B₁} {z : B₀ ⟶ B₁} (hz : a ≫ V.map z = x ≫ t) {η : B₁ ⟶ V'.obj Y₁}
    {y : S₀ ⟶ Y₁} (hy : b ≫ V'.map y = z ≫ η) :
    a' ≫ H.map y = x ≫ t ≫ V.map η ≫ κ.hom.app Y₁ := by
  have n := κ.hom.naturality y
  simp only [Functor.comp_map] at n
  rw [← ha, Category.assoc, Category.assoc, ← n, ← V.map_comp_assoc, hy, V.map_comp, Category.assoc,
    reassoc_of% hz]

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N) [Smooth f]

local notation "Â" => AdicCompletion G.I A
local notation "φ" => toCompletedBase (JointCompletion.prism J) p
local notation "M" => DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete, §II.3.7.1, p. 200, and Proposition II.3.8.3.2, p. 210. Let `x` be a class of `C_A(X)`, let
`z` be its image in `K_p(X)`, as a class over `B`, and let `y` be the image of `z` in `C ⊗ᴸ_B K_p(X)`, as a
class over `C`. Then the map `C ⊗ᴸ_Â C_A(X) → C ⊗ᴸ_B K_p(X)` sends the base change of `x` to `y`. -/
theorem reductionHom_class (q : ℤ) (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶ M)
    (z : classModule (KpB f N k p J) q) (y : classModule (hodgeTateFibre f N k p J) q)
    (hz : classAlong φ q ≫ (restrictBase J.prism p).map z = raiseClass M q x ≫ toKpB f N k p J)
    (hy : classAlong (baseQuotient N p J) q ≫
        (ModuleCat.restrictScalars.{u + 1} (baseQuotient N p J)).mapDerivedCategory.map y =
      z ≫ (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).adjunction.unit.app
        (KpB f N k p J)) :
    ((cohomologyAt Ā q).map (LineConormal.reductionHom f N k p J)).hom
      (baseChangeClass (LineConormal.residueMap N p J) M q (ringClassEquiv M q x)) =
        classEquiv (hodgeTateFibre f N k p J) q y := by
  obtain ⟨y₀, h₀, -⟩ := baseChangeClass_unique (LineConormal.residueMap N p J) M q x
  rw [baseChangeClass_unit (LineConormal.residueMap N p J) M q x y₀ h₀]
  refine (classEquiv_natural (LineConormal.reductionHom f N k p J) q y₀).symm.trans ?_
  refine congrArg (classEquiv (hodgeTateFibre f N k p J) q) ?_
  have hr := (LineConormal.reductionHom_unique f N k p J (LineConormal.reductionHom f N k p J)).mpr rfl
  refine (classAlong_universal (LineConormal.residueMap N p J) q).ext ?_
  refine (paste_left _ h₀ hr).trans (paste_right _ _ _
    (derivedRestrictScalarsCompIso.{u, u + 1} φ (baseQuotient N p J))
      (classAlong_comp φ (baseQuotient N p J) q) hz hy).symm

end Scheme

end Masullo.ADIV.TateTwist
