module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeUniversal
import StacksFrontier.CategoryTheory.Localization.MapHomotopyCategoryAdjunctionCounit

/-!
# Computing the descent mapping property on representatives

Paper: Complete I.3.5.3.2, p. 104. The transpose of an augmentation
is computed on any complex by the ordinary transpose followed by the
unit of the total right derived functor.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Effective

open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor ProperPullback
attribute [local instance] HasDerivedCategory.standard

section

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {X Y : C} {A B : D} {a : L.obj X ⟶ A} {b : L.obj Y ⟶ B}

private theorem post {E : Type*} [Category* E] {U V : E} (W : E) (e : U ≅ V) :
      Function.Bijective (fun f : W ⟶ U => f ≫ e.hom) := by
    have z : (fun f : W ⟶ U => f ≫ e.hom) = (Iso.homCongr (Iso.refl W) e : (W ⟶ U) → _) :=
      funext fun _ => (Category.id_comp _).symm
    rw [z]
    exact Equiv.bijective _

theorem transport (i : X ≅ Y) (j : A ≅ B) (h : L.map i.hom ≫ b = a ≫ j.hom)
    (ha : Effective L a) : Effective L b := by
  intro T
  rw [← Function.Bijective.of_comp_iff _ (post T i)]
  have eq : (fun f : T ⟶ Y => L.map f ≫ b) ∘ (fun f : T ⟶ X => f ≫ i.hom) =
      (fun f : L.obj T ⟶ A => f ≫ j.hom) ∘ (fun f : T ⟶ X => L.map f ≫ a) := by
    funext f
    simp only [Function.comp_apply, L.map_comp, Category.assoc, h]
  rw [eq]
  exact (post (L.obj T) j).comp (ha T)

end

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
  [IsGrothendieckAbelian.{1} D] {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ G)

local notation "Z" => ComplexShape.up ℤ
local notation "q" A:max => HomotopyCategory.quotient A (ComplexShape.up ℤ)
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))

variable {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
  (f : (L.mapHomologicalComplex (.up ℤ)).obj X ⟶ Y)

theorem transpose :
    (exactLeftAdjunctionModel L G adj).homEquiv _ _
        (L.mapDerivedCategoryFactorsh.hom.app ((q C).obj X) ≫ Qh.map ((q D).map f)) =
      Qh.map ((q C).map ((adj.mapHomologicalComplexAdjunction Z).homEquiv X Y f)) ≫
        (η G).app ((q D).obj Y) := by
  have h := (η G).naturality ((q D).map f)
  dsimp only [Functor.comp_map] at h
  erw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    exactLeftAdjunctionModel_unit_app_Qh, Category.assoc, ← h,
    Adjunction.mapHomotopyCategoryAdjunction_unit_app_quotient,
    Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

theorem from_strict
    (h : IsIso (Qh.map ((q C).map ((adj.mapHomologicalComplexAdjunction Z).homEquiv X Y f)) ≫
      (η G).app ((q D).obj Y))) :
    Effective L.mapDerivedCategory (L.mapDerivedCategoryFactors.hom.app X ≫ Q.map f) := by
  apply transport (L := L.mapDerivedCategory) (X := Qh.obj ((q C).obj X)) (a := L.mapDerivedCategoryFactorsh.hom.app ((q C).obj X) ≫
    Qh.map ((q D).map f)) ((quotientCompQhIso C).app X) ((quotientCompQhIso D).app Y)
  · have e : (L.mapHomotopyCategoryFactors Z).inv.app X = 𝟙 _ := by
      rw [← cancel_epi ((L.mapHomotopyCategoryFactors Z).hom.app X), Iso.hom_inv_id_app,
        Category.comp_id, Functor.mapHomotopyCategoryFactors_hom_app]
    erw [Functor.mapDerivedCategoryFactorsh_hom_app, e, Qh.map_id, Category.comp_id]
    erw [Category.assoc, Category.assoc, Category.assoc, quotientCompQhIso_hom_naturality,
      Iso.inv_hom_id_app_assoc]
    rfl
  · rw [iff_transpose (exactLeftAdjunctionModel L G adj), transpose]
    exact h

theorem from_injective [Y.IsKInjective]
    (h : QuasiIso ((adj.mapHomologicalComplexAdjunction Z).homEquiv X Y f)) :
    Effective L.mapDerivedCategory (L.mapDerivedCategoryFactors.hom.app X ≫ Q.map f) := by
  apply from_strict adj f
  let g := (adj.mapHomologicalComplexAdjunction Z).homEquiv X Y f
  have hq : IsIso (Q.map g) := by
    unfold g
    infer_instance
  have hg : IsIso (Qh.map ((q C).map g)) := by
    rw [← isIso_comp_right_iff _ ((quotientCompQhIso C).hom.app _),
      quotientCompQhIso_hom_naturality]
    infer_instance
  exact IsIso.comp_isIso' hg (isIso_totalRightDerivedUnit_app_of_isKInjective G Y)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Effective
