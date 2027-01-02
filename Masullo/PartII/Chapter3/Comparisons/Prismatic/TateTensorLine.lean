module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Twist
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTensorInsertion
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Conormal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite

/-!
# Insertion of a section of a line into sheaf cohomology

Complete II.3.8.1.2, p. 207. The tensor product comparison of the
projective line takes the map induced by tensoring sections with a
fixed element to tensoring cohomology with that element.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Stacks.Cohomology.AffineComparison
open scoped TensorProduct

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal

variable (M : ModuleCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
  [Module.Invertible (P.obj.carrier ⧸ P.obj.prism.ideal) M]

private def insertModule {R : Type u} [CommRing R] (A : ModuleCat.{u} R) (l : A) :
    𝟭 (ModuleCat.{u + 1} R) ⟶ tensorFunctor A where
  app X := ModuleCat.ofHom ((TensorProduct.mk R X A).flip l)
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => rfl

/-- Tensoring by an element of the line on each chart. -/
def insertSheaf (l : M) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)) :
    F ⟶ tensorLine F M :=
  ⟨Functor.whiskerLeft F.obj (insertModule M l)⟩

theorem insertSheaf_apply (l : M) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)) (V : FormalEt Y)
    (x : F.obj.obj (op V)) :
    (insertSheaf M l F).hom.app (op V) x = x ⊗ₜ[C₀] l := by
  rfl

private theorem collapse_hom {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (L : C ⥤ C) (G : C ⥤ D)
    [L.Additive] [G.Additive] (F : C) (n : ℕ)
    (h : ∀ I, Injective I → G.rightAcyclic (L.obj I)) (hF : L.rightAcyclic F)
    [IsIso (L.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor _ 0).obj F))] :
    (rightDerivedCollapseIso L G h F hF n).hom =
      (Stacks.DerivedIndexing.rightDerivedIso (L ⋙ G) n).hom.app F ≫
      (DerivedCategory.Plus.homologyFunctor _ (n : ℤ)).map
        ((L.rightDerivedFunctorPlusComp G).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
          G.rightDerivedFunctorPlus.map
            (L.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh 0).hom.app F) ≫
              inv (L.rightDerivedFunctorPlusUnith.app
                ((HomotopyCategory.Plus.singleFunctor _ 0).obj F)) ≫
              L.mapSingleFunctorCompQhIso.hom.app F)) ≫
      (Stacks.DerivedIndexing.rightDerivedIso G n).inv.app (L.obj F) := by
  rfl

private theorem tensor_formula (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)) (V : FormalEt Y)
    (n : ℕ) [hT : (tensorFunctor M).IsEquivalence]
    [_hL : (sheafCompose (JEt Y) (tensorFunctor M)).IsEquivalence] :
    let T := tensorFunctor M
    let L := sheafCompose (JEt Y) T
    let G := sectionsAt (JEt Y) C₀ V
    have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits L)
    ∀ (hi : ∀ I, Injective I → G.rightAcyclic (L.obj I)) (hF : L.rightAcyclic F),
    (tensorCohomology F M V n).inv =
      (G.rightDerivedCompIso T n).inv.app F ≫
      (Functor.rightDerivedIsoOfNatIso (show G ⋙ T ≅ L ⋙ G from Iso.refl _) n).hom.app F ≫
      (rightDerivedCollapseIso L G hi F hF n).hom := by
  intro T L G _ hi hF
  have : IsIso (L.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor _ 0).obj F)) :=
    L.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic _ fun _ => L.rightAcyclic_of_exact _
  rw [collapse_hom]
  exact tensorCohomology_inv F M V n

private theorem inv_equal {D : Type*} [Category* D] {X Y : D} {i j : X ≅ Y}
    (h : i.inv = j.inv) : i = j :=
  congrArg Iso.symm (Iso.ext (α := i.symm) (β := j.symm) h)

theorem tensor_insert (l : M) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))
    (V : FormalEt Y) (n : ℕ) (x : cohomologyAt V F n) :
    (tensorCohomology F M V n).hom
      (((sectionsAt (JEt Y) C₀ V).rightDerived n).map (insertSheaf M l F) x) =
        x ⊗ₜ[C₀] l := by
  let T := tensorFunctor M
  have : T.IsEquivalence := tensorFunctor_isEquivalence M
  let L := sheafCompose (JEt Y) T
  have : L.IsEquivalence :=
    (Stacks.EtaleCohomology.sheafComposeEquivalence (JEt Y) T.asEquivalence).isEquivalence_functor
  have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits L)
  have : L.PreservesInjectiveObjects := ⟨fun {X} h => (L.asEquivalence.map_injective_iff X).mpr h⟩
  let G := sectionsAt (JEt Y) C₀ V
  have hi : ∀ I, Injective I → G.rightAcyclic (L.obj I) := fun I hI => by
    have : Injective (L.obj I) := L.injective_obj_of_injective hI
    exact G.rightAcyclic_of_injective _
  let η : 𝟭 _ ⟶ L := sheafCompose_map (JEt Y) (insertModule M l)
  let i : G ⋙ T ≅ L ⋙ G := Iso.refl _
  have e : tensorCohomology F M V n =
      (((G.rightDerivedCompIso T n).app F).symm ≪≫
        (Functor.rightDerivedIsoOfNatIso i n).app F ≪≫
        rightDerivedCollapseIso L G hi F (L.rightAcyclic_of_exact F) n).symm :=
    inv_equal (tensor_formula M F V n hi (L.rightAcyclic_of_exact F))
  rw [e]
  exact ConcreteCategory.congr_hom
    (coefficient_insertion G T (insertModule M l) L η i
      (fun _ => Category.comp_id _) hi F (L.rightAcyclic_of_exact F) n) x

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
