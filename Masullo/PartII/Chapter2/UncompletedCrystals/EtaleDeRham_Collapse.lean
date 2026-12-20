module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Rows
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_PDComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import StacksFrontier.Homology.CompositeCollapse
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Projection

/-! # The crystalline reduction as a complex on the category of charts

The projection to the closed fibre is an objectwise quasi-isomorphism.
There the simplex coordinate is constant, so one can drop it using the
right adjoint to the first projection, given by the terminal simplex.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDNerve
open CategoryTheory Limits HomologicalComplex AlgebraicGeometry ADIV.AllOrders
open ADIV.Interpolation.HodgeTateSpectral
universe u
attribute [local instance] diagram_injectives HasDerivedCategory.standard
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

private def terminalAdj (I : Type u) [SmallCategory I] :
    CategoryTheory.Prod.fst I SimplexCategory ⊣
      (𝟭 I).prod' ((Functor.const I).obj (SimplexCategory.mk 0)) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun x _ => {
      toFun := fun g => (g, (default : x.2 ⟶ SimplexCategory.mk 0))
      invFun := fun g => g.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (SimplexCategory.isTerminalZero.hom_ext _ _) }
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => Prod.ext rfl (SimplexCategory.isTerminalZero.hom_ext _ _) }

local notation "emb" => ComplexShape.embeddingUpNat

private theorem collapse (P : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    Nonempty (derivedDiagram P ≅ derivedDiagram (CategoryTheory.Prod.fst I SimplexCategory ⋙ P)) := by
  let W := CategoryTheory.Prod.fst I SimplexCategory
  let T := (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj W
  let L := lim (J := I × SimplexCategory) (C := ModuleCat.{u} R)
  have : W.Initial := Functor.initial_of_adjunction (terminalAdj I)
  have : T.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((terminalAdj I).whiskerLeft (ModuleCat.{u} R))
  have hi (Z) (hz : Injective Z) : L.rightAcyclic (T.obj Z) := by
    have : Injective (T.obj Z) := T.injective_obj_of_injective hz
    exact L.rightAcyclic_of_injective _
  let K := diagramComplex P
  let K' : CochainComplex.Plus (I ⥤ ModuleCat.{u} R) := ⟨K.extend emb, 0, inferInstance⟩
  let V := DerivedCategory.Plus.Q.obj K'
  let g : lim (J := I) (C := ModuleCat.{u} R) ≅ T ⋙ L := (Functor.Initial.limIso W).symm
  let a := (Functor.rightDerivedFunctorPlusNatIso g).app V
  let b := (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic T L hi).app V
  have hu : IsIso (T.rightDerivedFunctorPlusUnit.app K') :=
    GlobalCris.ADIVComparison.derivedUnit_of_acyclic T K' (fun _ => T.rightAcyclic_of_exact _)
  let d : T.mapCochainComplexPlus.obj K' ≅
      (⟨(diagramComplex (W ⋙ P)).extend emb, 0, inferInstance⟩ :
        CochainComplex.Plus (I × SimplexCategory ⥤ ModuleCat.{u} R)) :=
    ObjectProperty.isoMk _ (Functor.mapExtendIso T K emb)
  let v := (@asIso _ _ _ _ (T.rightDerivedFunctorPlusUnit.app K') hu).symm ≪≫
    DerivedCategory.Plus.Q.mapIso d
  exact ⟨DerivedCategory.Plus.ι.mapIso (a ≪≫ b ≪≫ L.rightDerivedFunctorPlus.mapIso v)⟩

end

variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : Normalized G) (k : Choice) (F : (IsFacCrystal f N k).FullSubcategory)

public theorem cohomology (hc : G.IsICrystalline) :
    Nonempty ((reduceToBase G.I).obj (facCohomology f N k F) ≅
      derivedDiagram ((equivSmallModel.{u} (Chart f)).inverse ⋙ bottom f N k F)) := by
  obtain ⟨a⟩ := ordinary_comparison f N k F hc
  obtain ⟨b⟩ := project_iso f N k F
  obtain ⟨c⟩ := PDProjection.derivedDiagram_quasiIso
    (Functor.whiskerLeft (smallPairs f).functor (augment f N k F))
    (fun i => augment_quasiIso f N k F _)
  obtain ⟨d⟩ := collapse ((equivSmallModel.{u} (Chart f)).inverse ⋙ bottom f N k F)
  exact ⟨a ≪≫ b ≪≫ c ≪≫ d.symm⟩

end Masullo.PartII.Chapter2.PDNerve
