module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_DirectImage
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Unconditional

/-!
# Restriction of terminal sections

Paper: Complete I.3.5.3.1, p. 102. Compare the actual morphism on derived global sections to the restriction of a presheaf along the map of terminal objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf ProperPullback
attribute [local instance] HasDerivedCategory.standard

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "κ" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)
local notation "χ" e:max => Iso.hom (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))

open PullbackClosure PullbackFinal GlobalComparison Masullo.ADI.Scholze Opposite
attribute [local instance 10000] directSheafify
variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    {s : C} {t : B}

attribute [local instance] pushModuleGrothendieck

local instance terminalLimits {D₀ : Type 1} [Category.{0} D₀] (P : Type 1) [CommRing P] :
    HasLimitsOfShape D₀ᵒᵖ (ModuleCat.{1} P) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance terminalAdd {D₀ : Type 1} [Category.{0} D₀] (P : Type 1) [CommRing P] :
    (lim : (D₀ᵒᵖ ⥤ ModuleCat.{1} P) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "S" N:max => sheafToPresheaf N (ModuleCat A : Type 2)
local notation "Γ" N:max => (S N ⋙ lim)
local notation "E" w:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) (op w)
local notation "U" => Functor.sheafPushforwardContinuous u (ModuleCat A : Type 2) J K
local notation "V" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u.op

@[expose] def terminalMap (hs : IsTerminal s) : Γ J ≅ (S J ⋙ E s) :=
  NatIso.ofComponents (fun L =>
    have : IsIso (limit.π L.obj (op s)) :=
      (limit.isLimit L.obj).isIso_π_app_of_isInitial _ (IsTerminal.op C hs)
    asIso (limit.π L.obj (op s))) (fun {_ _} f => limMap_π f.hom _)

private theorem adjust_domain {C₀ : Type*} [Category* C₀] {X Y Z : C₀} (h : X = Y) (f : Y ≅ Z) :
    Eq.mpr (congrArg (fun W => W ≅ Z) h) f = eqToIso h ≪≫ f := by
  subst Y
  exact (Iso.refl_trans _).symm

theorem terminalProjection_eq (hs : IsTerminal s) :
    terminalProjection J A hs =
      eqToIso (RΓ_def J A) ≪≫ terminalIso (Γ J) (S J) (E s) (terminalMap J A hs) := by
  exact adjust_domain (RΓ_def J A) (terminalIso (Γ J) (S J) (E s) (terminalMap J A hs))

@[expose] def initialSections : U ⋙ Γ J ≅ Γ K := by
  have : u.op.Initial := initial_of_representablyCoflat _
  exact Functor.isoWhiskerLeft (S K) (Functor.Initial.limIso u.op)

@[expose] def terminalArrow (s : C) (ht : IsTerminal t) : E t ⟶ V ⋙ E s where
  app N := N.map (ht.from (u.obj s)).op
  naturality _ _ f := (f.naturality _).symm

theorem terminal_restriction (hs : IsTerminal s) (ht : IsTerminal t)
    (X : Sheaf K (ModuleCat.{1} A)) :
    (terminalMap K A ht).hom.app X ≫ (terminalArrow A u s ht).app ((S K).obj X) =
      (initialSections J K A u).inv.app X ≫ (terminalMap J A hs).hom.app ((U).obj X) ≫
        (E s).map ((Iso.refl ((S K) ⋙ V)).hom.app X) := by
  change limit.π X.obj (op t) ≫ X.obj.map _ =
    limit.pre X.obj u.op ≫ limit.π (u.op ⋙ X.obj) (op s) ≫ 𝟙 _
  rw [Category.comp_id, limit.pre_π, limit.w]

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
