module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeScalarPoint
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactCompositionQhComparison

/-!
# The unit of the projection onto a row of a cover

Paper: Complete I.3.5.3.2, pp. 103–104. Work on the homotopy category
to compare the two units before applying the right derived property.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "T" F:max => totalRightDerived F
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "β" F:max => Iso.inv (Functor.mapDerivedCategoryFactorsh F)
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G

section Exact

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z]

theorem comp_refl_id (F : X ⥤ Y) (G : Y ⥤ Z)
    [F.Additive] [G.Additive] (K : HomotopyCategory X (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K = 𝟙 _ := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact (HomotopyCategory.quotient _ _).map_id _

variable (F : X ⥤ Y) (G : Y ⥤ Z) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Apply an exact functor to a comparison map, keeping its source on the homotopy category. -/
@[expose] def passUnit
    {K : HomotopyCategory Y (.up ℤ)} {M : DerivedCategory Y} (f : Qh.obj K ⟶ M) :
    Qh.obj ((H G).obj K) ⟶ (D G).obj M :=
  (β G).app K ≫ (D G).map f

theorem passUnit_map {K : HomotopyCategory Y (.up ℤ)} {M N : DerivedCategory Y}
    (f : Qh.obj K ⟶ M) (g : M ⟶ N) :
    passUnit G f ≫ (D G).map g = passUnit G (f ≫ g) := by
  rw [passUnit, passUnit, Category.assoc, Functor.map_comp]

theorem passUnit_Qh {K L : HomotopyCategory Y (.up ℤ)} {N : DerivedCategory Y}
    (f : K ⟶ L) (g : Qh.obj L ⟶ N) :
    passUnit G (Qh.map f ≫ g) = Qh.map ((H G).map f) ≫ passUnit G g := by
  rw [passUnit, passUnit, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (D G).map g) ((β G).naturality f).symm |>.trans (Category.assoc _ _ _)

theorem passUnit_post [IsGrothendieckAbelian.{1} X] (K : HomotopyCategory X (.up ℤ)) :
    (η (F ⋙ G)).app K ≫ (coverPostExact F G).hom.app (Qh.obj K) =
      passUnit G ((η F).app K) := by
  erw [← cancel_mono ((coverPostExact F G).inv.app (Qh.obj K)), Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id, passUnit, Category.assoc, coverPostExact_inv_unit_app,
    Iso.inv_hom_id_app_assoc, comp_refl_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : HomotopyCategory X (.up ℤ)} {M : DerivedCategory X}

theorem passUnit_comp (f : Qh.obj K ⟶ M) :
    passUnit G (passUnit F f) ≫ (cmp F G).hom.app M = passUnit (F ⋙ G) f := by
  have hn : (D G).map ((D F).map f) ≫ (cmp F G).hom.app M =
      (cmp F G).hom.app (Qh.obj K) ≫ (D (F ⋙ G)).map f := (cmp F G).hom.naturality f
  erw [passUnit, passUnit, passUnit, Functor.map_comp, Category.assoc, Category.assoc, hn, exactComp_eq,
    Stacks.DerivedFunctor.mapDerivedCategoryCompIso_hom_app_Qh, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]

theorem passUnit_ext [IsGrothendieckAbelian.{1} X]
    (B : X ⥤ Y) [B.Additive] {L : DerivedCategory X ⥤ DerivedCategory Z}
    (a b : T B ⋙ D G ⟶ L)
    (h : ∀ U : HomotopyCategory X (.up ℤ),
      passUnit G ((η B).app U) ≫ a.app (Qh.obj U) =
      passUnit G ((η B).app U) ≫ b.app (Qh.obj U)) : a = b := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap B) (D G)
  refine Functor.rightDerived_ext _ (totalRightDerivedCompUnit (homotopyMap B) (D G))
    (HomotopyCategory.quasiIso _ (.up ℤ)) _ a b ?_
  apply NatTrans.ext
  funext U
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, totalRightDerivedCompUnit_app]
  apply (cancel_epi ((β G).app ((H B).obj U))).mp
  simpa only [passUnit, Category.assoc] using h U

end Exact

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (φ : C ⥤ B) [φ.IsContinuous J K] [RepresentablyFlat φ]
  {I L : Type} [SmallCategory I] [SmallCategory L]
  (t : I ⥤ Cᵒᵖ) (v : L ⥤ Bᵒᵖ) (w : L ⥤ I) (θ : w ⋙ t ⋙ φ.op ⟶ v)
  {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "S" J:max => sheafToPresheaf J (ModuleCat A : Type 2)
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "M" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "L₀" => (ModuleCat.restrictScalars ψ.toRingHom : M ⥤ N)
local notation "e" i:max => Functor.obj (CategoryTheory.evaluation _ M) i
local notation "f" i:max => Functor.obj (CategoryTheory.evaluation _ N) i
local notation "G" => coverDerivedSections J A t ψ

/-- Evaluate the formal diagram at one vertex and then change coefficients. -/
@[expose] def evalCover (i : I) : G ⋙ D (f i) ≅ (sectionsOn A J t ⋙ D (e i)) ⋙ D L₀ :=
  Functor.isoWhiskerRight ((coverSectionsIso J A t ψ) ≪≫ (Functor.associator _ _ _).symm) (D (f i)) ≪≫
    Functor.associator (sectionsOn A J t) (D (E I)) (D (f i)) ≪≫
    Functor.isoWhiskerLeft (sectionsOn A J t) (scalarAt ψ i) ≪≫ (Functor.associator _ _ _).symm

theorem cover_unit (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    (η (coverSiteSections J A t ψ)).app X ≫ (coverSectionsIso J A t ψ).hom.app (Qh.obj X) =
      passUnit (E I) (passUnit (P t) ((η (S J)).app X)) := by
  change _ ≫ (coverPostExact (S J ⋙ P t) (E I)).hom.app (Qh.obj X) ≫
    (D (E I)).map ((coverPostExact (S J) (P t)).hom.app (Qh.obj X)) ≫ 𝟙 _ = _
  erw [Category.comp_id]
  erw [← Category.assoc, passUnit_post (S J ⋙ P t) (E I), passUnit_map, passUnit_post]

theorem evalCover_hom (i : I) (X : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    (evalCover J A t ψ i).hom.app X =
      (D (f i)).map ((coverSectionsIso J A t ψ).hom.app X) ≫
        (scalarAt ψ i).hom.app ((sectionsOn A J t).obj X) := by
  change (D (f i)).map ((coverSectionsIso J A t ψ).hom.app X ≫ 𝟙 _) ≫
    𝟙 _ ≫ (scalarAt ψ i).hom.app ((sectionsOn A J t).obj X) ≫ 𝟙 _ = _
  erw [Category.comp_id, Category.id_comp, Category.comp_id]

theorem evalCover_unit (i : I) (X : HomotopyCategory (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) :
    passUnit (f i) ((η (coverSiteSections J A t ψ)).app X) ≫
      (evalCover J A t ψ i).hom.app (Qh.obj X) =
    passUnit L₀ (passUnit (e i) (passUnit (P t) ((η (S J)).app X))) := by
  erw [evalCover_hom, ← Category.assoc, passUnit_map, cover_unit]
  apply (cancel_mono ((cmp (e i) L₀).hom.app ((sectionsOn A J t).obj (Qh.obj X)))).mp
  erw [Category.assoc, scalarAt, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Category.assoc ((cmp (E I) (f i)).hom.app _), Iso.inv_hom_id_app, Category.comp_id,
    passUnit_comp (E I), passUnit_comp (e i)]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
