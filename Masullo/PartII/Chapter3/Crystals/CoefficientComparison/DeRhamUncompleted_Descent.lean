module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Sections
public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import Mathlib.CategoryTheory.Sites.LeftExact
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-!
# The derived limit over affine étale presentations

Apply the filtered comma category argument of II.2.3.1 to the reduced
base ring. It identifies étale hypercohomology with the derived limit of
the diagram of derived sections over the presentations. On the PD side
we first take the derived limit in the simplex direction.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Masullo.PartII.Chapter2
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard ChartComparison.smallPairs
universe u

open Precision
variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "Pairs" => Chart f × SimplexCategory
local notation "A₀" => A ⧸ G.I
local notation "J" => Scheme.AffineEtale.topology X
local notation "F" => Precision.fibreLimit (Chart f) SimplexCategory A₀

/-- Taking the simplex limit preserves addition. -/
public theorem addF : (F).Additive :=
  (fibreAdjunction (Chart f) SimplexCategory A₀).right_adjoint_additive

attribute [local instance] addF

/-- Derived limit in the simplex variable, retaining every presentation. -/
@[expose] public def simplex :
    DerivedCategory.Plus (Pairs ⥤ ModuleCat.{u} A₀) ⥤
      DerivedCategory.Plus (Chart f ⥤ ModuleCat.{u} A₀) :=
  (F).rightDerivedFunctorPlus

/-- Iterated derived limits over charts and simplices. -/
public def simplexLimit :
    derivedLimit A₀ (Pairs) ≅ simplex f ⋙ derivedLimit A₀ (Chart f) := by
  let a := fibreAdjunction (Chart f) SimplexCategory A₀
  have : (F).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  let e : (lim : (Pairs ⥤ ModuleCat.{u} A₀) ⥤ ModuleCat.{u} A₀) ≅ (F) ⋙ lim :=
    Adjunction.rightAdjointUniq constLimAdj (constLimAdj.comp a)
  exact Functor.rightDerivedFunctorPlusNatIso e ≪≫
    Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (F)
      (lim : (Chart f ⥤ ModuleCat.{u} A₀) ⥤ ModuleCat.{u} A₀)
      (fun X hX => by
        have : Injective ((F).obj X) := (F).injective_obj_of_injective hX
        exact Functor.rightAcyclic_of_injective _ _)

section
-- The manuscript's enlargement, applied to two objects at once.
private theorem gm336_join [Smooth f] {U : X.AffineEtale}
    (P Q : CostructuredArrow (Chart.toAffineEtale f) (op U)) :
    ∃ R : CostructuredArrow (Chart.toAffineEtale f) (op U),
      IsIso R.hom ∧ Nonempty (P ⟶ R) ∧ Nonempty (Q ⟶ R) := by
  classical
  obtain ⟨V⟩ : Nonempty (GeneratingSet f U) := (generatingSet_isFiltered U).nonempty
  let W := V.val ∪ (P.left.V.image P.hom.unop.left.unop ∪ Q.left.V.image Q.hom.unop.left.unop)
  have hW : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : W → U.left.unop)) := by
    intro y
    obtain ⟨x, rfl⟩ := V.property y
    refine ⟨MvPolynomial.rename (fun v : V.val => (⟨v.val, Finset.mem_union_left _ v.2⟩ : W)) x, ?_⟩
    exact MvPolynomial.eval₂Hom_rename _ _ _ _
  let C : Chart f := ⟨U, W, hW⟩
  let p : P.left ⟶ C := ⟨P.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  let q : Q.left ⟶ C := ⟨Q.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  exact ⟨CostructuredArrow.mk (Y := C) (𝟙 (op U)), IsIso.id _,
    ⟨CostructuredArrow.homMk p (Category.comp_id _)⟩,
    ⟨CostructuredArrow.homMk q (Category.comp_id _)⟩⟩

private theorem gm336_filtered [Smooth f] (Y : X.AffineEtaleᵒᵖ) :
    IsFiltered (CostructuredArrow (Chart.toAffineEtale f) Y) := by
  obtain ⟨C, e⟩ := exists_chart (f := f) Y.unop
  have ne : Nonempty (CostructuredArrow (Chart.toAffineEtale f) Y) :=
    ⟨CostructuredArrow.mk (Y := C) (eqToHom (congrArg op e))⟩
  have h : IsFilteredOrEmpty (CostructuredArrow (Chart.toAffineEtale f) Y) := by
    constructor
    · intro P Q
      obtain ⟨R, _, ⟨p⟩, ⟨q⟩⟩ := gm336_join f P Q
      exact ⟨R, p, q, trivial⟩
    · intro P Q a b
      obtain ⟨R, hR, ⟨p⟩, _⟩ := gm336_join f Q Q
      refine ⟨R, p, CostructuredArrow.hom_ext _ _ (Chart.Hom.ext ?_)⟩
      have e' := (cancel_mono R.hom).mp
        ((CostructuredArrow.w (a ≫ p)).trans (CostructuredArrow.w (b ≫ p)).symm)
      exact congrArg Quiver.Hom.unop e'
  exact IsFiltered.mk

-- A pointwise filtered left Kan extension preserves monomorphisms.
private theorem gm336_lan_mono {C D : Type*} [Category* C] [Category* D] (v : C ⥤ D)
    [∀ Y, HasColimitsOfShape (CostructuredArrow v Y) (ModuleCat.{u} A)]
    [∀ H₁ : C ⥤ ModuleCat.{u} A, v.HasLeftKanExtension H₁]
    [∀ Y, EssentiallySmall.{u} (CostructuredArrow v Y)]
    (hf : ∀ Y, IsFiltered (CostructuredArrow v Y)) :
    (v.lan : (C ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms where
  preserves {H₁ G} φ _ := by
    have aux (Y : D) : Mono ((v.lan.map φ).app Y) := by
      let e := equivSmallModel.{u} (CostructuredArrow v Y)
      have := IsFiltered.of_equivalence e
      have : HasExactColimitsOfShape (CostructuredArrow v Y) (ModuleCat.{u} A) :=
        HasExactColimitsOfShape.of_domain_equivalence _ e.symm
      have : Mono (Functor.whiskerLeft (CostructuredArrow.proj v Y) φ) :=
        (NatTrans.mono_iff_mono_app _).mpr fun j => inferInstanceAs (Mono (φ.app j.left))
      refine colim.map_mono' (Functor.whiskerLeft (CostructuredArrow.proj v Y) φ)
        (v.isPointwiseLeftKanExtensionLeftKanExtensionUnit H₁ Y)
        (v.isPointwiseLeftKanExtensionLeftKanExtensionUnit G Y) _ (fun j => ?_)
      have h : φ.app j.left ≫ (v.lanUnit.app G).app j.left =
          (v.lanUnit.app H₁).app j.left ≫ (v.lan.map φ).app (v.obj j.left) :=
        NatTrans.congr_app (v.lanUnit.naturality φ) j.left
      calc
        ((v.lanUnit.app H₁).app j.left ≫ (v.lan.obj H₁).map j.hom) ≫ (v.lan.map φ).app Y =
            (v.lanUnit.app H₁).app j.left ≫ (v.lan.map φ).app (v.obj j.left) ≫
              (v.lan.obj G).map j.hom := by rw [Category.assoc, NatTrans.naturality]
        _ = φ.app j.left ≫ (v.lanUnit.app G).app j.left ≫ (v.lan.obj G).map j.hom := by
          rw [← Category.assoc, ← h, Category.assoc]
    exact NatTrans.mono_of_mono_app _


/-- Restriction of an étale sheaf to the underlying affine étale objects of
the presentations. -/
@[expose] public def sections : Sheaf J (ModuleCat.{u} A₀) ⥤ Chart f ⥤ ModuleCat.{u} A₀ :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (Chart.toAffineEtale f)

/-- Restriction of a sheaf preserves addition. -/
public theorem additive : (sections f).Additive :=
  inferInstanceAs (sheafToPresheaf J (ModuleCat.{u} A₀) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Chart.toAffineEtale f)).Additive

attribute [local instance] additive

/-- The diagram of derived sections over the affine étale presentations. -/
@[expose] public def derivedSections :
    DerivedCategory.Plus (Sheaf J (ModuleCat.{u} A₀)) ⥤
      DerivedCategory.Plus (Chart f ⥤ ModuleCat.{u} A₀) :=
  (sections f).rightDerivedFunctorPlus

/-- Restriction followed by the derived limit computes étale hypercohomology.
The comma categories are filtered by adjoining finitely many generators. -/
public def etaleLimit [Smooth f] : derivedGlobalSections A₀ J ≅
    derivedSections f ⋙ derivedLimit A₀ (Chart f) := by
  have hI : (Chart.toAffineEtale f).Initial := ⟨fun Y => by
    have := gm336_filtered f Y
    exact IsFiltered.isConnected _⟩
  have : ∀ Y, HasColimitsOfShape (CostructuredArrow (Chart.toAffineEtale f) Y) (ModuleCat.{u} A₀) :=
    fun _ => hasColimitsOfShape_of_essentiallySmall.{u} _ _
  have : ∀ H : Chart f ⥤ ModuleCat.{u} A₀, (Chart.toAffineEtale f).HasLeftKanExtension H :=
    fun H => Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ H)
  have hL : ((Chart.toAffineEtale f).lan : (Chart f ⥤ ModuleCat.{u} A₀) ⥤ _).PreservesMonomorphisms := gm336_lan_mono (A := A₀) (Chart.toAffineEtale f) (gm336_filtered f)
  let e : globalSections A₀ J ≅ sections f ⋙ lim :=
    Functor.isoWhiskerLeft (sheafToPresheaf J (ModuleCat.{u} A₀))
      (Functor.Initial.limIso (Chart.toAffineEtale f)).symm
  exact Functor.rightDerivedFunctorPlusNatIso e ≪≫
    Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (sections f)
      (lim : (Chart f ⥤ ModuleCat.{u} A₀) ⥤ ModuleCat.{u} A₀)
      (fun M hM => by
        have : Injective ((sections f).obj M) :=
          ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A₀)).map_injective _
            ((sheafificationAdjunction J (ModuleCat.{u} A₀)).map_injective _ hM)
        exact Functor.rightAcyclic_of_injective _ _)
end

end Masullo.ADIV.UncompletedCoefficientComparison.Descent
