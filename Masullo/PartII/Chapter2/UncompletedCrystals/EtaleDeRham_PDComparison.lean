module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Coefficients
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLimit.Projection
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Tensor
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.RingTheory.Regular.IsSMulRegular
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Models
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Precision
import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLefflerDerivedVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import StacksFrontier.Homology.CompositeCollapse
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicGeometry.Modules.Tilde
import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ComparisonAndDegreeZero
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Masullo.Foundations.ChartSite.FibreAcyclicity
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Comma
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Reduction of the derived limit with coefficients

Evaluate a finite cartesian sheaf on whole charts by affine acyclicity.
Surjective precision transitions let us take a plain limit in that
direction. Regularity of the generator on this limit permits derived
reduction termwise. The resulting tower compares to ordinary PD
coefficients by the I-crystalline hypothesis.
-/

noncomputable section
namespace Masullo.Foundations.ChartSite
open AlgebraicGeometry CategoryTheory Opposite Limits EtaleChart
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

section
variable (P : PresheafOfModulesOfCommRing.{u} (sections D))

private theorem chartSection_component (hP : ADIV.FiniteCartesian (sections D) P) (i : I)
    (U : (Spec (CommRingCat.of (D.obj i))).AffineEtale) :
    let B := U.left.unop
    let M : ModuleCat.{u} (CommRingCat.of (D.obj i)) := P.obj (op (whole D i))
    let W := (atIndex D i).obj U
    let L : ModuleCat.{u} B := P.obj (op W)
    let v : M → L := fun m => P.map W.toWhole.op m
    let V : (Spec (CommRingCat.of (D.obj i))).Etale := (Scheme.AffineEtale.Spec _).obj U
    let s := fun b m => fibreQCSection M V ((Scheme.ΓSpecIso B).inv b) m
    ∃ e : (fibreQC M).obj.obj (op V) ≅ P.presheaf.obj (op W),
      (∀ b m, e.hom (s b m) = b • v m) ∧
      ∀ (E : Ab.{u}) (p q : (fibreQC M).obj.obj (op V) ⟶ E),
        (∀ b m, p (s b m) = q (s b m)) → p = q := by
  intro B M W L v V s
  let R := CommRingCat.of (D.obj i)
  let f := Spec.preimage U.hom
  let := f.hom.toAlgebra
  have : Etale U.hom := U.prop
  obtain ⟨e, h⟩ := fibreQC_tensor M f U.hom (Spec.map_preimage _)
  let p : (ModuleCat.extendScalars f.hom).obj M ⟶ L :=
    ADIV.chartPullback (sections D) P W.toWhole.op
  have : IsIso p := hP.2 W.toWhole.op
  let t : AddCommGrpCat.of (B ⊗[R] M) ≅ P.presheaf.obj (op W) :=
    (forget₂ (ModuleCat B) Ab).mapIso (asIso p)
  refine ⟨e.symm ≪≫ t, fun b m => ?_, ?_⟩
  · have hm : p ((1 : B) ⊗ₜ[R, f.hom] m) = v m :=
      ADIV.chartPullback_one_tmul (sections D) P W.toWhole.op m
    have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M) f.hom b 1 m).trans
      (congrArg (fun y : B => y ⊗ₜ[R, f.hom] m) (mul_one b))
    refine (congrArg (fun z => t.hom (e.inv z)) (h b m).symm).trans ?_
    refine (congrArg t.hom (e.hom_inv_id_apply _)).trans ?_
    exact (congrArg p ht.symm).trans ((p.hom.map_smul _ _).trans
      (congrArg (fun z : L => b • z) hm))
  · intro E a b hab
    apply (cancel_epi e.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    induction (z : B ⊗[R] M) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul r m =>
      exact (congrArg a (h r m)).trans ((hab r m).trans (congrArg b (h r m)).symm)

private theorem chartSection_natural (hP : ADIV.FiniteCartesian (sections D) P) (i : I) :
    let M : ModuleCat.{u} (CommRingCat.of (D.obj i)) := P.obj (op (whole D i))
    Nonempty ((Scheme.AffineEtale.Spec (chartScheme D i)).op ⋙ (fibreQC M).obj ≅
      (atIndex D i).op ⋙ P.presheaf) := by
  intro M
  choose e he hex using chartSection_component D P hP i
  refine ⟨NatIso.ofComponents (fun X => e X.unop) ?_⟩
  intro X Y g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let f := g.unop.left.unop
  let W := (atIndex D i).obj X.unop
  let Z := (atIndex D i).obj Y.unop
  let k : Z ⟶ W := (atIndex D i).map g.unop
  have hc : W.toWhole.op ≫ k.op = Z.toWhole.op := by
    apply Quiver.Hom.unop_inj
    apply hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (chartScheme D i))))
    exact Category.id_comp _
  apply hex X.unop
  intro b m
  have h := fibreQCSection_map M u ((Scheme.ΓSpecIso X.unop.left.unop).inv b) m
  have h' : u.left.appTop ((Scheme.ΓSpecIso X.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso Y.unop.left.unop).inv (f b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
  rw [h'] at h
  refine (congrArg (e Y.unop).hom h).trans ((he Y.unop (f b) m).trans ?_)
  refine Eq.trans ?_ (congrArg (P.presheaf.map k.op) (he X.unop b m)).symm
  let L : ModuleCat.{u} Y.unop.left.unop := P.obj (op Z)
  have hk : (show L from P.map Z.toWhole.op m) = P.map k.op (P.map W.toWhole.op m) :=
    (P.congr_map_apply hc.symm m).trans (P.map_comp_apply _ _ m)
  exact (congrArg (fun z : L => f b • z) hk).trans
    (P.map_smul k.op b (P.map W.toWhole.op m)).symm
end

section
variable [EssentiallySmall.{u} I]
private theorem chartSection_transfer (P : SheafOfModules.{u} (ringSheaf D))
    (hP : ADIV.FiniteCartesian (sections D) P.val) (i : I) :
    let M : ModuleCat.{u} (CommRingCat.of (D.obj i)) := P.val.obj (op (whole D i))
    Nonempty ((fibreTransfer D i).obj ((scalarAction D).sheaf.obj P) ≅ fibreQC M) := by
  let S := chartScheme D i
  let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D)
  let e := Scheme.AffineEtale.sheafEquiv S (ModuleCat.{u} A)
  let G := sheafToPresheaf (Scheme.AffineEtale.topology S) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let H := (Scheme.AffineEtale.sheafEquiv S Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let X := (scalarAction D).sheaf.obj P
  let u : (F ⋙ G).obj X ≅ H.obj ((fibreTransfer D i).obj X) := G.mapIso (e.unitIso.app (F.obj X))
  obtain ⟨t⟩ := chartSection_natural D P.val hP i
  exact ⟨H.preimageIso (u.symm ≪≫ t.symm)⟩

private theorem chartSection_acyclic (P : SheafOfModules.{u} (ringSheaf D))
    (hP : ADIV.FiniteCartesian (sections D) P.val) (W : EtaleChart D) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic ((scalarAction D).sheaf.obj P) :=
  chartSite_fibreTransfer_rightAcyclic D W _ _ (chartSection_transfer D P hP W.index).some
end

private def chartSection_whole : I ⥤ (EtaleChart D)ᵒᵖ where
  obj i := op (whole D i)
  map g := (wholeMap D g).op
  map_id i := Quiver.Hom.unop_inj (hom_ext_of_open
    (inferInstanceAs (IsOpenImmersion (𝟙 (chartScheme D i)))) rfl)
  map_comp {i _ _} _ _ := Quiver.Hom.unop_inj (hom_ext_of_open
    (inferInstanceAs (IsOpenImmersion (𝟙 (chartScheme D i)))) rfl)

private def chartSection_index : (EtaleChart D)ᵒᵖ ⥤ I where
  obj W := W.unop.index
  map g := g.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private def chartSection_adj : chartSection_whole D ⊣ chartSection_index D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun i W =>
        { toFun := fun g => g.unop.indices
          invFun := fun a => (W.unop.toWhole ≫ wholeMap D a).op
          left_inv := fun g => Quiver.Hom.unop_inj (hom_ext_of_open
            (inferInstanceAs (IsOpenImmersion (𝟙 (chartScheme D i)))) (Category.comp_id _))
          right_inv := fun a => Category.comp_id a }
      homEquiv_naturality_left_symm := fun {i j W} a b => by
        apply Quiver.Hom.unop_inj
        apply hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (chartScheme D i))))
        exact (Category.comp_id (a ≫ b)).trans (congrArg (a ≫ ·) (Category.comp_id b).symm)
      homEquiv_naturality_right := fun _ _ => rfl }

attribute [local instance 2000] instGrothendieckDiagram instLimAdditive instGlobalSectionsAdditive

section
variable {C B : Type*} [Category* C] [Abelian C] [Category* B] [Abelian B]
    [EnoughInjectives C]

private theorem chartSection_single (T : C ⥤ B) [T.Additive] (X : C) (h : T.rightAcyclic X) :
    Nonempty (T.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (inDegreeZero X)) ≅
      DerivedCategory.Plus.Q.obj (inDegreeZero (T.obj X))) := by
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj X
  let U := T.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let u := U.totalRightDerivedUnit DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
  have : IsIso (u.app K) := h
  let e := Functor.rightDerivedUnique T.rightDerivedFunctorPlus
    (U.totalRightDerived DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))
    T.rightDerivedFunctorPlusUnith u (HomotopyCategory.Plus.quasiIso C)
  exact ⟨T.rightDerivedFunctorPlus.mapIso ((DerivedCategory.Plus.quotientCompQhIso C).app
    (inDegreeZero X)).symm ≪≫ e.app (DerivedCategory.Plus.Qh.obj K) ≪≫ (asIso (u.app K)).symm ≪≫
    DerivedCategory.Plus.Qh.mapIso (T.mapSinglePlusIso.app X) ≪≫
    (DerivedCategory.Plus.quotientCompQhIso B).app (inDegreeZero (T.obj X))⟩

variable [EssentiallySmall.{u} I]
private theorem chartSection_eval_acyclic (T : C ⥤ I ⥤ ModuleCat.{u} A) [T.Additive]
    [PreservesFiniteLimits T] (X : C)
    (h : ∀ i : I, ((T ⋙ (evaluation I _).obj i) ⋙ forget₂ _ Ab.{u}).rightAcyclic X) :
    T.rightAcyclic X := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext i
  let E := (evaluation I (ModuleCat.{u} A)).obj i
  let U := forget₂ (ModuleCat.{u} A) Ab.{u}
  let V := E ⋙ U
  have hz : IsZero (((T ⋙ V).rightDerived n).obj X) :=
    (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (T ⋙ V) X).mp (h i) n hn
  obtain ⟨e⟩ := Stacks.Cohomology.rightDerived_comp_iso_of_preservesHomology T V n X
  apply U.map_injective
  exact (hz.of_iso e).eq_of_src _ _

end

section
variable {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C] [EssentiallySmall.{u} I]
    (J : GrothendieckTopology C) (W : I ⥤ Cᵒᵖ)

private theorem chartSection_sections (V : Cᵒᵖ ⥤ I) (adj : W ⊣ V)
    (X : Sheaf J (ModuleCat.{u} A))
    (h : ∀ i : I, ((sheafToPresheaf J (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (W.obj i)) ⋙ forget₂ _ Ab.{u}).rightAcyclic X) :
    Nonempty ((derivedGlobalSections A J).obj (DerivedCategory.Plus.Q.obj (inDegreeZero X)) ≅
      (derivedLimit A I).obj (DerivedCategory.Plus.Q.obj (inDegreeZero (W ⋙ X.obj)))) := by
  let H := sheafToPresheaf J (ModuleCat.{u} A)
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj W
  let T := H ⋙ F
  let L := lim (J := I) (C := ModuleCat.{u} A)
  have : W.Initial := Functor.initial_of_adjunction adj
  have : H.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J _)
  have : F.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (adj.whiskerLeft (ModuleCat.{u} A))
  have ha : T.rightAcyclic X := chartSection_eval_acyclic T X h
  let e : globalSections A J ≅ T ⋙ L :=
    Functor.isoWhiskerLeft H (Functor.Initial.limIso W).symm ≪≫ (Functor.associator H F L).symm
  let Y := DerivedCategory.Plus.Q.obj (inDegreeZero X)
  have hi (Z) (hz : Injective Z) : L.rightAcyclic (T.obj Z) := by
    have : Injective (T.obj Z) := T.injective_obj_of_injective hz
    exact L.rightAcyclic_of_injective _
  exact ⟨(Functor.rightDerivedFunctorPlusNatIso e).app Y ≪≫
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic T L hi).app Y ≪≫
    L.rightDerivedFunctorPlus.mapIso (chartSection_single T X ha).some⟩
end

private theorem chartSection_coefficient_limit [EssentiallySmall.{u} I] (P : SheafOfModules.{u} (ringSheaf D))
    (hP : ADIV.FiniteCartesian (sections D) P.val) :
    let X := (scalarAction D).sheaf.obj P
    Nonempty ((derivedGlobalSections A (topology D)).obj (DerivedCategory.Plus.Q.obj (inDegreeZero X)) ≅
      (derivedLimit A I).obj (DerivedCategory.Plus.Q.obj (inDegreeZero (chartSection_whole D ⋙ X.obj)))) :=
  chartSection_sections _ _ _ (chartSection_adj D) _ fun i => chartSection_acyclic D P hP (whole D i)

section
open Masullo.PartII
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

private theorem chartSection_fac_limit (F : (Chapter2.IsFacCrystal f N k).FullSubcategory) :
    Nonempty (Chapter2.facCohomology f N k F ≅
      (Chapter2.derivedLimit A (Chapter2.Index f)).obj (DerivedCategory.Plus.Q.obj
        (Chapter2.inDegreeZero (chartSection_whole (Chapter2.levelFunctor f N k) ⋙
          (Chapter2.crystalSheaf f N k F).obj)))) :=
  chartSection_coefficient_limit (Chapter2.levelFunctor f N k) ⟨F.obj, F.property.1⟩ F.property.2
end
end Masullo.Foundations.ChartSite

namespace Masullo.PartII.Chapter2
universe u
open AlgebraicGeometry CategoryTheory Opposite Limits ADIV.CoefficientReduction
open Masullo.Foundations.ChartSite (chartSection_whole chartSection_fac_limit chartSection_single)
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

section
variable (C : Type (u+1)) [Category.{u} C] [EssentiallySmall.{u} C]
variable {A : Type u} [CommRing A]
local notation "Prec" => ℕ+ᵒᵈ
local notation "Fgt" => (forget₂ (ModuleCat A) AddCommGrpCat)

private theorem precision_index :
    ∃ (d : ℕᵒᵖ ⥤ Prec) (m : Prec ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) := by
  let l (n : ℕᵒᵈ) : Prec := OrderDual.toDual (OrderDual.ofDual n).succPNat
  let r (p : Prec) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩⟩

private theorem precision_inj (A : Type u) [CommRing A] : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u, u} (Prec ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Prec ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence (Prec)).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (Prec ⥤ ModuleCat.{u} A) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

attribute [local instance] precision_inj
private theorem precision_vanish [IsAddTorsionFree A] (T : Prec ⥤ ModuleCat.{u} A)
    (hT : ∀ {i j} (g : i ⟶ j), Function.Surjective (T.map g)) :
    let L := lim (J := Prec) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products _
    ∀ n : ℕ, 0 < n → IsZero ((L.rightDerived n).obj T) := by
  intro L n hn
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := precision_inj A
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨d, m, ⟨adj⟩⟩ := precision_index
  have : d.Initial := Functor.initial_of_adjunction adj
  let W := (Functor.whiskeringLeft ℕᵒᵖ Prec (ModuleCat.{u} A)).obj d
  let U := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat.{u} A) Ab.{u}).obj Fgt
  let G := W ⋙ U
  let LA : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u} := lim
  have : U.PreservesInjectiveObjects := forgetTower_preservesInjectives
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (adj.whiskerLeft (ModuleCat.{u} A))
  have : G.PreservesInjectiveObjects := inferInstanceAs ((W ⋙ U).PreservesInjectiveObjects)
  let k : W ⋙ (lim (J := ℕᵒᵖ) (C := ModuleCat.{u} A)) ≅ L := Functor.Initial.limIso d
  let α : G ⋙ LA ≅ L ⋙ Fgt :=
    (Functor.associator _ _ _)
      ≪≫ Functor.isoWhiskerLeft W (preservesLimitNatIso Fgt).symm
      ≪≫ (Functor.associator _ _ _).symm
      ≪≫ Functor.isoWhiskerRight k Fgt
  have hML : ((G.obj T) ⋙ forget Ab.{u}).IsMittagLeffler :=
    Functor.isMittagLeffler_of_surjective _ (fun {_ _} g => hT (d.map g))
  have ha : IsZero ((LA.rightDerived n).obj (G.obj T)) :=
    Rlim.acyclic_lim_of_isMittagLeffler _ hML n hn
  let β := (Functor.rightDerivedIsoOfNatIso α n).app T
  let comp := (L.rightDerivedCompIso Fgt n).app T
  let pre := G.rightDerivedCompIsoOfPreservesInjectiveObjects LA T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (Fgt).map_injective
  exact (ha.of_iso (comp.symm ≪≫ β.symm ≪≫ pre)).eq_of_src _ _

variable (A)
private def precision_limit :
    (C × Prec ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight C _ _).obj lim

/-- Taking the precision limit is right adjoint to ignoring the precision indices. -/
private def precision_adj :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.fst C Prec) ⊣
      precision_limit C A := by
  let a := (constLimAdj (J := Prec) (C := ModuleCat.{u} A)).whiskerRight C
  let b : (Functor.uncurry : (C ⥤ Prec ⥤ ModuleCat.{u} A) ⥤ _) ⊣ Functor.curry :=
    Functor.currying.toAdjunction
  refine (a.comp b).ofNatIsoLeft (NatIso.ofComponents (fun M =>
    NatIso.ofComponents (fun i => Iso.refl (M.obj i.1)) ?_) ?_)
  · intro i j g
    exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · intro M M' g
    ext i : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem precision_eval_inj (c : C) :
    ((evaluation C (Prec ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (Prec ⥤ ModuleCat.{u} A) c).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint (Prec ⥤ ModuleCat.{u} A) c).map g).app j) := by
      let D := Discrete (c ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := Prec ⥤ ModuleCat.{u} A)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ c)

/-- A global injective diagram restricts to an injective tower at each
chart and simplex. This is evaluation in a category of tower-valued functors. -/
private theorem precision_tower_inj (c : C) :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (CategoryTheory.Prod.sectR c Prec)).PreservesInjectiveObjects := by
  have : (Functor.curry : (C × Prec ⥤ ModuleCat.{u} A) ⥤ _).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      Functor.currying.toAdjunction
  have := precision_eval_inj C A c
  exact inferInstanceAs (((Functor.curry : (C × Prec ⥤ ModuleCat.{u} A) ⥤ _) ⋙
    (evaluation C (Prec ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects)

private theorem precision_lim_additive : (precision_limit C A).Additive :=
  (precision_adj C A).right_adjoint_additive

private theorem precision_lim_right : (precision_limit C A).IsRightAdjoint :=
  (precision_adj C A).isRightAdjoint

attribute [local instance] precision_lim_additive precision_lim_right precision_tower_inj

variable [EssentiallySmall.{u} (C × Prec)]
private theorem precision_acyclic [IsAddTorsionFree A] (T : C × Prec ⥤ ModuleCat.{u} A)
    (hs : ∀ (c : C) {i j : Prec} (g : i ⟶ j), Function.Surjective (T.map (X := (c,i)) (Y := (c,j)) (𝟙 c, g))) :
    (precision_limit C A).rightAcyclic T := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  apply (CategoryTheory.Functor.isZero_iff _).mpr
  intro c
  let E := (evaluation C (ModuleCat.{u} A)).obj c
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.sectR c Prec)
  let L := lim (J := Prec) (C := ModuleCat.{u} A)
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have hz : IsZero ((L.rightDerived n).obj (V.obj T)) := precision_vanish (V.obj T) (hs c) n hn
  let e := V.rightDerivedCompIsoOfPreservesInjectiveObjects L T n
  let a := ((precision_limit C A).rightDerivedCompIso E n).app T
  exact hz.of_iso (a.symm ≪≫ e)

private theorem precision_fubini [IsAddTorsionFree A] (T : C × Prec ⥤ ModuleCat.{u} A)
    (hs : ∀ (c : C) {i j : Prec} (g : i ⟶ j), Function.Surjective (T.map (X := (c,i)) (Y := (c,j)) (𝟙 c, g))) :
    Nonempty ((derivedLimit A (C × Prec)).obj (DerivedCategory.Plus.Q.obj (inDegreeZero T)) ≅
      (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj (inDegreeZero ((precision_limit C A).obj T)))) := by
  let L := lim (J := C) (C := ModuleCat.{u} A)
  let V := precision_limit C A
  have : V.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (precision_adj C A)
  let a : (Functor.const (C × Prec) : ModuleCat.{u} A ⥤ _) ⊣ V ⋙ L :=
    (constLimAdj.comp (precision_adj C A)).ofNatIsoLeft (Iso.refl _)
  let e := Adjunction.rightAdjointUniq constLimAdj a
  let Y := DerivedCategory.Plus.Q.obj (inDegreeZero T)
  have hi (Z) (hz : Injective Z) : L.rightAcyclic (V.obj Z) := by
    have : Injective (V.obj Z) := V.injective_obj_of_injective hz
    exact L.rightAcyclic_of_injective _
  exact ⟨(Functor.rightDerivedFunctorPlusNatIso e).app Y ≪≫
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic V L hi).app Y ≪≫
    L.rightDerivedFunctorPlus.mapIso (chartSection_single V T (precision_acyclic C A T hs)).some⟩

end
open ADIV.AllOrders
section
private theorem transition_projective {B B' : Type u} [CommRing B] [CommRing B']
    {M : ModuleCat.{u} B} {M' : ModuleCat.{u} B'} [Module.Finite B M] [Module.Projective B M]
    (g : B →+* B') (t : M →ₛₗ[g] M') (h : B)
    (hg : ∀ b : B, h * b = 0 → g b = 0) (v : M) (hv : h • v = 0) : t v = 0 := by
  obtain ⟨n, b, d, hd⟩ := ADIV.dual_frame M
  rw [← hd v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : h * d i v = 0 := by
    rw [← smul_eq_mul, ← map_smul (d i).hom, hv, map_zero]
  rw [map_smulₛₗ, hg _ hi, zero_smul]
end

variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : Normalized G) (k : Choice)

private theorem transition_level_torsion [Smooth f] (C : Chart f) (a : ℕ) (r : ℕ+)
    (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (x : C.Level N k a (r+1))
    (hx : algebraMap A (C.Level N k a (r+1)) h * x = 0) :
    (Chart.levelMap N k (𝟙 C) (𝟙 (SimplexCategory.mk a)) (PNat.lt_add_right r 1).le).hom x = 0 := by
  let := (chartScalars f C.U).toAlgebra
  let P := Masullo.ADIV.CompletionBridge.coefficientPresentation f (C, SimplexCategory.mk a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : algebraMap A (adams N (C.Variables a) k (C.kernel a)) h * y ∈
      N.factorialLevel k (C.ideal_le_kernel a) (r+1) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    exact hx
  have hy' : algebraMap A (adams N (C.Variables a) k (C.kernel a)) (h ^ 1) * y ∈
      P.weighted N k (r.val + 1) := by
    rw [pow_one]
    have he : P.weighted N k (r.val + 1) =
        N.factorialLevel k (C.ideal_le_kernel a) (r+1) := P.weighted_eq_factorialLevel N k (r+1)
    rw [he]
    exact hy
  have hz := P.fac_colon_h_mem N k h hh hI r.val 1 r.pos le_rfl y hy'
  rw [P.weighted_eq_factorialLevel N k r] at hz
  refine (Chart.levelMap_mk N k (𝟙 C) (𝟙 (SimplexCategory.mk a)) (PNat.lt_add_right r 1).le y).trans ?_
  refine (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a)) y.val

private theorem transition_crystal_torsion [Smooth f]
    (F : (IsFacCrystal f N k).FullSubcategory) (C : Chart f) (a : ℕ) (r : ℕ+)
    (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    let i : (Chart f × ℕ+ᵒᵈ) × SimplexCategory := ((C, OrderDual.toDual (r+1)), .mk a)
    let j : (Chart f × ℕ+ᵒᵈ) × SimplexCategory := ((C, OrderDual.toDual r), .mk a)
    let g : i ⟶ j := ((𝟙 C, homOfLE (PNat.lt_add_right r 1).le), 𝟙 _)
    let M := (facRestrict f N k).obj F.obj
    ∀ v : M.obj (op (op i)),
      (show (levelRings f N k).obj (op (op i)) from
        algebraMap A (C.Level N k a (r+1)) h) • v = 0 → M.map g.op.op v = 0 := by
  intro i j g M v hv
  obtain ⟨hf, hp⟩ := (facRestrict_finiteCartesian f N k F.property).1 (op (op i))
  exact @transition_projective ((levelRings f N k).obj (op (op i)))
    ((levelRings f N k).obj (op (op j))) _ _ (M.obj (op (op i))) (M.obj (op (op j))) hf hp
    _ (M.restrictₛₗ g.op.op) _
    (fun b hb => transition_level_torsion f N k C a r h hh hI b hb) v hv

private theorem precision_small : EssentiallySmall.{u} (Chart f × SimplexCategory) := by
  let e := equivSmallModel.{u} (Chart f)
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} (Chart f) × ℕ) : Chart f × SimplexCategory :=
    (e.inverse.obj x.1, .mk x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (Chart f × SimplexCategory)).obj y
  refine ⟨(e.functor.obj i.1, i.2.len), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

attribute [local instance] precision_small
variable (F : (IsFacCrystal f N k).FullSubcategory)
local notation "Pairs" => (Chart f × SimplexCategory)
local notation "Prec" => ℕ+ᵒᵈ

private def precision_diagram : (Pairs) × Prec ⥤ ModuleCat.{u} A :=
  chartSection_whole (levelFunctor f N k) ⋙ (crystalSheaf f N k F).obj

private theorem precision_surj (c : Pairs) {i j : Prec} (g : i ⟶ j) :
    Function.Surjective ((precision_diagram f N k F).map (X := (c,i)) (Y := (c,j)) (𝟙 c,g)) := by
  let t : ((c,i) : Index f) ⟶ (c,j) := (𝟙 c, g)
  refine restriction_surjective F.property.2 (EtaleChart.wholeMap N k t).op ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective
    (show c.1.Level N k c.2.len (OrderDual.ofDual j) from y)
  refine ⟨Ideal.Quotient.mk (N.factorialLevel k (c.1.ideal_le_kernel c.2.len)
    (OrderDual.ofDual i)) x, ?_⟩
  refine (Chart.levelMap_mk N k (𝟙 c.1) (𝟙 c.2) (leOfHom g) x).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := c.1.Variables c.2.len)) x.val

private def precision_completed : Pairs ⥤ ModuleCat.{u} A :=
  (precision_limit (Pairs) A).obj (precision_diagram f N k F)

private theorem precision_fac :
    Nonempty (facCohomology f N k F ≅
      (derivedLimit A (Pairs)).obj (DerivedCategory.Plus.Q.obj
        (inDegreeZero (precision_completed f N k F)))) := by
  have : IsAddTorsionFree A := N.torsionFree
  obtain ⟨e⟩ := chartSection_fac_limit f N k F
  obtain ⟨a⟩ := precision_fubini (Pairs) A (precision_diagram f N k F) (precision_surj f N k F)
  exact ⟨e ≪≫ a⟩

private theorem precision_regular_aux (T : Prec ⥤ ModuleCat.{u} A) (h : A)
    (hs : ∀ (r : ℕ+) (x : T.obj (OrderDual.toDual (r+1))), h • x = 0 →
      T.map (homOfLE (show OrderDual.toDual (r+1) ≤ OrderDual.toDual r from
        (PNat.lt_add_right r 1).le)) x = 0) : IsSMulRegular (limit T : ModuleCat.{u} A) h := by
  intro x y he
  apply sub_eq_zero.mp
  have hz : h • (x-y) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr he
  refine Concrete.limit_ext T _ _ (fun i => ?_)
  let r := OrderDual.ofDual i
  let g : OrderDual.toDual (r+1) ⟶ i := homOfLE (PNat.lt_add_right r 1).le
  let p := limit.π T (OrderDual.toDual (r+1))
  have hu := hs r (p (x-y)) ((p.hom.map_smul h (x-y)).symm.trans
    ((congrArg p hz).trans (map_zero p.hom)))
  exact (ConcreteCategory.congr_hom (limit.w T g).symm (x-y)).trans
    (hu.trans (map_zero (limit.π T i).hom).symm)

private theorem precision_regular [Smooth f] (c : Pairs) (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) : IsSMulRegular ((precision_completed f N k F).obj c) h := by
  refine precision_regular_aux ((Functor.curry.obj (precision_diagram f N k F)).obj c) h ?_
  intro r x hx
  let i : Index f := (c, OrderDual.toDual (r+1))
  let M : ModuleCat.{u} ((levelFunctor f N k).obj i) := F.obj.obj (op (EtaleChart.whole N k i))
  have hx' : (show (levelFunctor f N k).obj i from EtaleChart.scalars N k (.whole N k i) h) • (show M from x) = 0 := hx
  have he := RingHom.congr_fun (EtaleChart.scalars_whole N k i) h
  have hy := (congrArg (fun z : (levelFunctor f N k).obj i => z • (show M from x)) he.symm).trans hx'
  exact transition_crystal_torsion f N k F c.1 c.2.len r h hh hI x hy

open CochainComplex.DerivedExtensionScalars
private theorem precision_single_regular (M : ModuleCat.{u} A)
    {c : A} (hc : IsSMulRegular M c) (i : ℤ) :
    IsSMulRegular (((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M).X i) c := by
  by_cases hi : i = 0
  · subst i
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
    exact (e.toLinearEquiv.isSMulRegular_congr c).mpr hc
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem precision_comparison_zero (I : Ideal A) (hI : I = ⊥) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).comparison.app K) := by
  have hf : (Ideal.Quotient.mk I).Flat := RingHom.Flat.of_bijective
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans hI),
      Ideal.Quotient.mk_surjective⟩
  let q := Ideal.Quotient.mk I
  let W := totalDerivedExtensionScalars.{u,u,0} q
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.extendScalars.{u,u,u} q).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  have : (ModuleCat.extendScalars.{u,u,u} q).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have hinv : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,0,u} q) := by
    intro Y Z g hg
    have : QuasiIso g := hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology g (ModuleCat.extendScalars q))
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts W.functor W.comparison hinv
  exact NatIso.isIso_app_of_isIso _ _

private theorem precision_discrete [Smooth f] (c : Pairs) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
        ((precision_completed f N k F).obj c))) := by
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact precision_comparison_zero G.I hI _
  · exact ADIV.PrimeComparison.isIso_quotientComparison_of_regular G.I h hI
      (isLeftRegular_iff_isRegular.mp hh) _
      (precision_single_regular _ (precision_regular f N k F c h hh hI))

section
open ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] ADIV.Interpolation.HodgeTateSpectral.diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C] {J : Type u} [SmallCategory J]

private theorem reduction_small (e : J ≌ C) (P : C ⥤ ModuleCat.{u} A) :
    Nonempty (DerivedCategory.Plus.ι.obj ((derivedLimit A C).obj
      (DerivedCategory.Plus.Q.obj (inDegreeZero P))) ≅ derivedRow (e.functor ⋙ P)) := by
  let T := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj e.functor
  let L := lim (J := J) (C := ModuleCat.{u} A)
  have : T.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (e.toAdjunction.whiskerLeft (ModuleCat.{u} A))
  have hi (Z) (hz : Injective Z) : L.rightAcyclic (T.obj Z) := by
    have : Injective (T.obj Z) := T.injective_obj_of_injective hz
    exact L.rightAcyclic_of_injective _
  let a : lim (J := C) (C := ModuleCat.{u} A) ≅ T ⋙ L :=
    (Functor.Initial.limIso e.functor).symm
  let Y := DerivedCategory.Plus.Q.obj (inDegreeZero P)
  let X := T.obj P
  let b : DerivedCategory.Plus.Q.obj (inDegreeZero X) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj X :=
    DerivedCategory.Plus.ι.preimageIso
      ((DerivedCategory.Plus.QCompιIso _).app (inDegreeZero X) ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app X).symm ≪≫
        ((DerivedCategory.Plus.singleFunctorιIso _ 0).app X).symm)
  exact ⟨DerivedCategory.Plus.ι.mapIso
    ((Functor.rightDerivedFunctorPlusNatIso a).app Y ≪≫
      (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic T L hi).app Y ≪≫
      L.rightDerivedFunctorPlus.mapIso ((chartSection_single T P (T.rightAcyclic_of_exact P)).some ≪≫ b))⟩

private theorem reduction_reduce_small (I : Ideal A)
    (hp : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h})
    (P : J ⥤ ModuleCat.{u} A)
    (hi : ∀ i, IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (P.obj i)))) :
    Nonempty ((derivedBaseChange (Ideal.Quotient.mk I)).obj (derivedRow P) ≅
      derivedRow (P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk I))) := by
  let q := Ideal.Quotient.mk I
  let L := InjectiveResolution.of P
  let K := InjectiveResolution.of (P ⋙ ModuleCat.extendScalars q)
  have hiq := ADIV.PrimeComparison.DiagramLimit.comparison_isIso q P L K (quotient_perfect hp) hi
  exact ⟨(derivedBaseChange q).mapIso (derivedRow_resolution P L).some ≪≫
    @asIso _ _ _ _ (ADIV.PrimeComparison.DiagramLimit.comparison q P L K) hiq ≪≫
    (derivedRow_resolution _ K).some.symm⟩

private theorem reduction_reduce (I : Ideal A)
    (hp : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h})
    (P : C ⥤ ModuleCat.{u} A)
    (hi : ∀ i, IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (P.obj i)))) :
    Nonempty ((reduceToBase I).obj ((derivedLimit A C).obj (DerivedCategory.Plus.Q.obj
      (inDegreeZero P))) ≅ DerivedCategory.Plus.ι.obj ((derivedLimit (A ⧸ I) C).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (P ⋙ ModuleCat.extendScalars
          (Ideal.Quotient.mk I)))))) := by
  let e := (equivSmallModel.{u} C).symm
  let q := Ideal.Quotient.mk I
  obtain ⟨a⟩ := reduction_small e P
  obtain ⟨b⟩ := reduction_reduce_small I hp (e.functor ⋙ P) (fun i => hi (e.functor.obj i))
  obtain ⟨c⟩ := reduction_small e (P ⋙ ModuleCat.extendScalars q)
  exact ⟨(derivedBaseChange q).mapIso a ≪≫ b ≪≫ c.symm⟩
end

private def reduction_reduced : Pairs ⥤ ModuleCat.{u} (A ⧸ G.I) :=
  precision_completed f N k F ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I)

private theorem reduction_fac [Smooth f] :
    Nonempty ((reduceToBase G.I).obj (facCohomology f N k F) ≅
      DerivedCategory.Plus.ι.obj ((derivedLimit (A ⧸ G.I) (Pairs)).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (reduction_reduced f N k F))))) := by
  obtain ⟨e⟩ := precision_fac f N k F
  obtain ⟨a⟩ := reduction_reduce G.I N.principal (precision_completed f N k F) (precision_discrete f N k F)
  exact ⟨(reduceToBase G.I).mapIso e ≪≫ a⟩

section
open ADIV.Interpolation.HodgeTateSpectral AlgebraicTopology
attribute [local instance] ADIV.Interpolation.HodgeTateSpectral.diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

@[expose] public def chartSimplices :
    SmallModel.{u} (Chart f) × SimplexCategory ≌ (Pairs) :=
  (equivSmallModel.{u} (Chart f)).symm.prod (CategoryTheory.Equivalence.refl)

end
section
open scoped Pointwise
open OrderDual
variable (T : Prec ⥤ ModuleCat.{u} A)
private def reduction_step (r : ℕ+) : toDual (r+1) ⟶ toDual r :=
  homOfLE (PNat.lt_add_right r 1).le

private theorem reduction_lift (x : ∀ r : ℕ+, T.obj (toDual r))
    (hx : ∀ r : ℕ+, T.map (reduction_step r) (x (r+1)) = x r) :
    ∃ v : (limit T : ModuleCat.{u} A), ∀ i : Prec, limit.π T i v = x (ofDual i) := by
  have hall (n m : ℕ+) (g : toDual n ⟶ toDual m) : T.map g (x n) = x m := by
    induction n using PNat.recOn with
    | one =>
      have he : m = 1 := le_antisymm (leOfHom g) one_le
      subst m
      exact ConcreteCategory.congr_hom ((congrArg T.map (Subsingleton.elim g (𝟙 _))).trans
        (T.map_id _)) _
    | succ n ih =>
      rcases lt_or_eq_of_le (show m ≤ n + 1 from leOfHom g) with hm | hm
      · let a : toDual n ⟶ toDual m := homOfLE (show toDual n ≤ toDual m from PNat.lt_add_one_iff.mp hm)
        have he : T.map g = T.map (reduction_step n) ≫ T.map a :=
          (congrArg T.map (Subsingleton.elim g (reduction_step n ≫ a))).trans (T.map_comp _ _)
        rw [he, ModuleCat.comp_apply, hx, ih a]
      · subst m
        exact ConcreteCategory.congr_hom ((congrArg T.map (Subsingleton.elim g (𝟙 _))).trans
          (T.map_id _)) _
  let c := isLimitOfPreserves (forget (ModuleCat.{u} A)) (limit.isLimit T)
  let w : ↥((T ⋙ forget (ModuleCat.{u} A)).sections) :=
    ⟨fun i => x (ofDual i), fun {i j} g => hall (ofDual i) (ofDual j) g⟩
  exact ⟨(Types.isLimitEquivSections c).symm w, fun i => Types.isLimitEquivSections_symm_apply c w i⟩

private theorem reduction_divisible (h : A)
    (ht : h = 0 ∨ ∀ (r : ℕ+) (x : T.obj (toDual (r+1))),
      h • x = 0 → T.map (reduction_step r) x = 0)
    (x : (limit T : ModuleCat.{u} A)) (hx : ∀ i : Prec, ∃ y : T.obj i, h • y = limit.π T i x) :
    ∃ y : (limit T : ModuleCat.{u} A), h • y = x := by
  choose z hz using hx
  rcases ht with rfl | ht
  · refine ⟨0, Concrete.limit_ext T _ _ fun i => ?_⟩
    exact ((limit.π T i).hom.map_smul 0 0).trans
      ((zero_smul A _).trans ((zero_smul A (z i)).symm.trans (hz i)))
  let b (r : ℕ+) := T.map (reduction_step r) (z (toDual (r+1)))
  have hb (r : ℕ+) : h • b r = limit.π T (toDual r) x := by
    exact ((T.map (reduction_step r)).hom.map_smul h _).symm.trans
      ((congrArg (T.map (reduction_step r)) (hz _)).trans
        (ConcreteCategory.congr_hom (limit.w T (reduction_step r)) x))
  have he (r : ℕ+) : T.map (reduction_step r) (b (r+1)) = b r := by
    have hz' : h • (b (r+1) - z (toDual (r+1))) = 0 := by
      rw [smul_sub, hb, hz, sub_self]
    exact sub_eq_zero.mp (((T.map (reduction_step r)).hom.map_sub _ _).symm.trans (ht r _ hz'))
  obtain ⟨y, hy⟩ := reduction_lift T b he
  exact ⟨y, Concrete.limit_ext T _ _ fun i =>
    ((limit.π T i).hom.map_smul h y).trans ((congrArg (h • ·) (hy i)).trans (hb (ofDual i)))⟩

variable (I : Ideal A)
local notation "qI" => Ideal.Quotient.mk I
local notation "ExtI" => (ModuleCat.extendScalars (Ideal.Quotient.mk I))

private theorem reduction_gen_surj (L : ModuleCat.{u} A) : Function.Surjective (pullGen qI L) := by
  intro z
  refine pull_induction qI L (P := fun y => ∃ x, pullGen qI L x = y)
    (fun b v => ?_) (fun x y hx hy => ?_) z
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b • v, map_smulₛₗ (pullGen qI L) b v⟩
  · obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x+y, map_add _ _ _⟩

private theorem reduction_gen_ker (h : A) (hI : I = Ideal.span {h}) (L : ModuleCat.{u} A)
    (x : L) : pullGen qI L x = 0 ↔ ∃ y : L, h • y = x := by
  let e := TensorProduct.quotTensorEquivQuotSMul L I
  have he : e (pullGen qI L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  have heq : pullGen qI L x = 0 ↔ e (pullGen qI L x) = 0 := (e.map_eq_zero_iff).symm
  rw [heq, he, Submodule.Quotient.mk_eq_zero, hI, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

private theorem reduction_projection (x : (limit T : ModuleCat.{u} A)) (i : Prec) :
    limit.π (T ⋙ ExtI) i (limit.post T ExtI (pullGen qI (limit T) x)) =
      pullGen qI (T.obj i) (limit.π T i x) :=
  (ConcreteCategory.congr_hom (limit.post_π T ExtI i) (pullGen qI (limit T) x)).trans
    (pullMap_gen qI (limit.π T i) x)

private theorem reduction_post_surj (h : A) (hI : I = Ideal.span {h})
    (hs : ∀ r : ℕ+, Function.Surjective (T.map (reduction_step r))) :
    Function.Surjective (limit.post T ExtI) := by
  intro z
  let P (r : ℕ+) := {x : T.obj (toDual r) //
    pullGen qI (T.obj (toDual r)) x = limit.π (T ⋙ ExtI) (toDual r) z}
  have hp (r : ℕ+) : Nonempty (P r) := by
    obtain ⟨y, hy⟩ := reduction_gen_surj I (T.obj (toDual r)) (limit.π (T ⋙ ExtI) (toDual r) z)
    exact ⟨⟨y, hy⟩⟩
  have step (r : ℕ+) (u : P r) : ∃ v : P (r+1), T.map (reduction_step r) v.val = u.val := by
    let v := (hp (r+1)).some
    let a := reduction_step r
    let t := T.map a
    have ht : pullGen qI (T.obj (toDual r)) (t v.val) = pullGen qI (T.obj (toDual r)) u.val :=
      (pullMap_gen qI t v.val).symm.trans ((congrArg (pullMap qI t) v.property).trans
        ((ConcreteCategory.congr_hom (limit.w (T ⋙ ExtI) a) z).trans u.property.symm))
    obtain ⟨w, hw⟩ := (reduction_gen_ker I h hI (T.obj (toDual r)) (t v.val - u.val)).mp
      ((map_sub _ _ _).trans (sub_eq_zero.mpr ht))
    obtain ⟨b, hb⟩ := hs r w
    have hz : pullGen qI (T.obj (toDual (r+1))) (h • b) = 0 :=
      (reduction_gen_ker I h hI (T.obj (toDual (r+1))) _).mpr ⟨b, rfl⟩
    refine ⟨⟨v.val - h • b, (map_sub _ _ _).trans (by rw [hz, sub_zero]; exact v.property)⟩, ?_⟩
    have he : t (h • b) = t v.val - u.val :=
      (t.hom.map_smul h b).trans ((congrArg (h • ·) hb).trans hw)
    exact (t.hom.map_sub _ _).trans ((congrArg (t v.val - ·) he).trans (sub_sub_cancel _ _))
  choose s hs' using step
  let y (r : ℕ+) : P r := PNat.recOn r (p := P) (hp 1).some s
  have hy (r : ℕ+) : T.map (reduction_step r) (y (r+1)).val = (y r).val := by
    dsimp only [y]
    rw [PNat.recOn_succ]
    exact hs' r _
  obtain ⟨x, hx⟩ := reduction_lift T (fun r => (y r).val) hy
  refine ⟨pullGen qI (limit T) x, Concrete.limit_ext (T ⋙ ExtI) _ _ fun i => ?_⟩
  exact (reduction_projection T I x i).trans
    ((congrArg (pullGen qI (T.obj i)) (hx i)).trans (y (ofDual i)).property)

private theorem reduction_post (h : A) (hI : I = Ideal.span {h})
    (hs : ∀ r : ℕ+, Function.Surjective (T.map (reduction_step r)))
    (ht : h = 0 ∨ ∀ (r : ℕ+) (x : T.obj (toDual (r+1))),
      h • x = 0 → T.map (reduction_step r) x = 0) : IsIso (limit.post T ExtI) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(injective_iff_map_eq_zero (limit.post T ExtI).hom).mpr ?_, reduction_post_surj T I h hI hs⟩
  intro v hv
  obtain ⟨x, hx⟩ := reduction_gen_surj I (limit T) v
  have hv' : limit.post T ExtI (pullGen qI (limit T) x) = 0 :=
    (congrArg (limit.post T ExtI) hx).trans hv
  refine hx.symm.trans ?_
  apply (reduction_gen_ker I h hI (limit T) x).mpr
  refine reduction_divisible T h ht x (fun i => (reduction_gen_ker I h hI (T.obj i) _).mp ?_)
  exact (reduction_projection T I x i).symm.trans
    ((congrArg (limit.π (T ⋙ ExtI) i) hv').trans (map_zero (limit.π (T ⋙ ExtI) i).hom))

end

private def reduction_termwise : Pairs ⥤ ModuleCat.{u} (A ⧸ G.I) :=
  (precision_limit (Pairs) (A ⧸ G.I)).obj
    (precision_diagram f N k F ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I))

private theorem reduction_post_at [Smooth f] (c : Pairs) :
    IsIso (limit.post ((Functor.curry.obj (precision_diagram f N k F)).obj c)
      (ModuleCat.extendScalars (Ideal.Quotient.mk G.I))) := by
  let T := (Functor.curry.obj (precision_diagram f N k F)).obj c
  have hs (r) : Function.Surjective (T.map (reduction_step r)) := precision_surj f N k F c _
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact reduction_post T G.I 0 (hI.trans Ideal.span_singleton_zero.symm) hs (.inl rfl)
  refine reduction_post T G.I h hI hs (.inr ?_)
  intro r x hx
  let i : Index f := (c, OrderDual.toDual (r+1))
  let M : ModuleCat.{u} ((levelFunctor f N k).obj i) := F.obj.obj (op (EtaleChart.whole N k i))
  have hx' : (show (levelFunctor f N k).obj i from EtaleChart.scalars N k (.whole N k i) h) • (show M from x) = 0 := hx
  have he := RingHom.congr_fun (EtaleChart.scalars_whole N k i) h
  have hy := (congrArg (fun z : (levelFunctor f N k).obj i => z • (show M from x)) he.symm).trans hx'
  exact transition_crystal_torsion f N k F c.1 c.2.len r h hh hI x hy

private def reduction_towerIso [Smooth f] : reduction_reduced f N k F ≅ reduction_termwise f N k F :=
  NatIso.ofComponents (fun c => @asIso _ _ _ _ _ (reduction_post_at f N k F c))
    (fun {_ _} g => limit.map_post ((Functor.curry.obj (precision_diagram f N k F)).map g)
      (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)))

open PDCoefficients
open ADIV.Interpolation.HodgeTateSpectral AlgebraicTopology
attribute [local instance] ADIV.Interpolation.HodgeTateSpectral.diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

variable [Smooth f]

@[expose] public def ordinaryPD : (Pairs) ⥤ ModuleCat.{u} (A ⧸ G.I) :=
  Functor.curry.obj (PDCoefficients.diagram f N k F) ⋙ lim

private def comparisonIso (hc : G.IsICrystalline) :
    reduction_reduced f N k F ≅ ordinaryPD f N k F := by
  let U := Functor.curry.obj (precision_diagram f N k F ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I))
  let d := OrderIso.pnatIsoNat.symm.dual.equivalence.functor
  let α := Functor.whiskerRight (Functor.curry.map (PDCoefficients.compare f N k F)) lim
  have hα : IsIso α := (NatTrans.isIso_iff_isIso_app α).mpr (compare_iso f N k F hc)
  let e : reduction_termwise f N k F ≅
      Functor.curry.obj (original f N k F ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I)) ⋙ lim :=
    Functor.isoWhiskerLeft U (Functor.Initial.limIso d).symm
  exact reduction_towerIso f N k F ≪≫ e ≪≫ @asIso _ _ _ _ α hα

public theorem ordinary_comparison (hc : G.IsICrystalline) :
    Nonempty ((reduceToBase G.I).obj (facCohomology f N k F) ≅
      derivedRow ((chartSimplices f).functor ⋙ ordinaryPD f N k F)) := by
  obtain ⟨a⟩ := reduction_fac f N k F
  obtain ⟨b⟩ := reduction_small (chartSimplices f) (reduction_reduced f N k F)
  let e := Functor.isoWhiskerLeft (chartSimplices f).functor (comparisonIso f N k F hc)
  exact ⟨a ≪≫ b ≪≫ derivedRowIso e⟩
end Masullo.PartII.Chapter2
