module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sections_Imports

/-!
# Derived global sections of a direct image

Paper: Complete, Theorem I.3.5.3.2, p. 103. The formal projection is
representably flat. Finality gives the comparison of limits, and the
exact left adjoint allows one K-injective resolution to compute both sides.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor Analytification ProEtale
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard

section

variable {M N P : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P]
  [Abelian M] [Abelian N] [Abelian P]
  [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} N]
  (F : M ⥤ N) (G : N ⥤ P) (H : M ⥤ P) [F.Additive] [G.Additive] [H.Additive]

private def deriveComposite (e : F ⋙ G ≅ H)
    (hF : ∀ I : CochainComplex M ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) :
    totalRightDerived F ⋙ totalRightDerived G ≅ totalRightDerived H := by
  let W := HomotopyCategory.quasiIso M (.up ℤ)
  let α := (homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh W
  let β := (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso N (.up ℤ))
  let γ : homotopyMap H ⟶ DerivedCategory.Qh ⋙ totalRightDerived F ⋙ totalRightDerived G :=
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).inv
      DerivedCategory.Qh ≫
    Functor.whiskerLeft (F.mapHomotopyCategory (.up ℤ)) β ≫
    Functor.whiskerRight α (totalRightDerived G)
  have : (totalRightDerived F ⋙ totalRightDerived G).IsRightDerivedFunctor γ W := by
    apply Stacks.Injectives.KInjectiveResolution.isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
      (Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian M)
    intro I hI
    have := hF I hI
    have : IsIso (α.app ((HomotopyCategory.quotient M (.up ℤ)).obj I)) :=
      isIso_totalRightDerivedUnit_app_of_isKInjective F I
    have : IsIso (β.app ((F.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.quotient M (.up ℤ)).obj I))) :=
      isIso_totalRightDerivedUnit_app_of_isKInjective G ((F.mapHomologicalComplex (.up ℤ)).obj I)
    dsimp only [γ, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    infer_instance
  exact Functor.rightDerivedUnique _ _ γ
    ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh W) W

end

section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
  (T : GrothendieckTopology B) (A : Type 1) [CommRing A]

local instance sheafGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

/-- Unbounded right derived functor of the limit of the underlying presheaf. -/
@[expose] def globalSections : DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤
    DerivedCategory (ModuleCat.{1} A) := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact totalRightDerived (sheafToPresheaf J _ ⋙ lim)

/-- The global sections comparison for any representably flat continuous functor. -/
def pushSections (u : C ⥤ B) [u.IsContinuous J T] [RepresentablyFlat u] :
    derivedPush J T A u ⋙ globalSections J A ≅ globalSections T A := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  letI : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : u.op.Initial := initial_of_representablyCoflat _
  have := inverseImageLex J T A u
  let L := u.sheafPullback (ModuleCat.{1} A) J T
  let F := u.sheafPushforwardContinuous (ModuleCat.{1} A) J T
  let adj : L ⊣ F := u.sheafAdjunctionContinuous _ _ _
  have : L.Additive := adj.left_adjoint_additive
  have := adj.isLeftAdjoint
  refine deriveComposite F (sheafToPresheaf J _ ⋙ lim) (sheafToPresheaf T _ ⋙ lim) ?_ ?_
  · exact Functor.isoWhiskerLeft (sheafToPresheaf T _) (Functor.Initial.limIso u.op)
  · intro I hI
    exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact F L adj I

/-- Restricting limits along the opposite functor computes the inverse
comparison on the unit of derived global sections. -/
theorem pushSections_inv_unit (u : C ⥤ B) [u.IsContinuous J T] [RepresentablyFlat u]
    (X : HomotopyCategory (Sheaf T (ModuleCat.{1} A)) (.up ℤ)) :
    have : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    have : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    have : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    have : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    have : u.op.Initial := initial_of_representablyCoflat _
    let F := u.sheafPushforwardContinuous (ModuleCat.{1} A) J T
    let G := sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim
    let H := sheafToPresheaf T (ModuleCat.{1} A) ⋙ lim
    let e : F ⋙ G ≅ H := Functor.isoWhiskerLeft (sheafToPresheaf T _) (Functor.Initial.limIso u.op)
    ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
      (pushSections J T A u).inv.app (DerivedCategory.Qh.obj X) =
    DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e (.up ℤ)).inv.app X) ≫
      ((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app ((F.mapHomotopyCategory (.up ℤ)).obj X) ≫
      (totalRightDerived G).map (((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app X) := by
  intro _ _ _ _ _ F G H e
  dsimp only [pushSections, deriveComposite, Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
  erw [Functor.rightDerivedNatTrans_app, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  rfl

end

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y : AlgebraicGeometry.Scheme.{0}} {p : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of 𝒪[K])}
  (A : Type 1) [CommRing A] (D : ModelCover p) [AlgebraicGeometry.IsSeparated p]

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. Global sections of the
formal projection, natural in the unbounded pro-étale complex. -/
def formalPushSections :
    RνFormal A D ⋙ globalSections (formalZariski p) A ≅
      globalSections (ProEtale.analyticTopology D.rigid (rigid_analytic D)) A :=
  pushSections _ _ _ (ν_formal D)

/-- Unfolding of `formalPushSections` as `pushSections` along `ν_formal D`. -/
theorem formalPushSections_eq :
    formalPushSections A D = pushSections _ _ _ (ν_formal D) := by
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
