module

public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import Masullo.Foundations.ChartSite.FibreAcyclicity
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-! # Acyclicity from tensor products on the affine étale basis

For each affine étale object U, suppose the restriction is naturally given by
tensoring a module over U with the coordinate rings of affine schemes étale over U.
We show this gives a sheaf acyclic for the inclusion into presheaves. In particular
the coefficients can have a different action from the one defining the tensor products.

We adapt the fibre argument of `Foundations.ChartSite.FibreAcyclicity` and the
pointwise vanishing test of `Foundations.ChartSite.Comparison` to an arbitrary base
scheme. Restriction to U preserves injectives by exactness of its left adjoint.
The proof uses initial objects in components of the comma categories.
-/

noncomputable section
namespace Masullo.PartII.Chapter3.EtaleRestriction.Affine

open AlgebraicGeometry CategoryTheory Opposite Limits
open Masullo.Foundations.ChartSite
open scoped AlgebraicGeometry
universe u
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

section
variable {A : Type u} [CommRing A]

local instance colimits {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    {B : Type*} [Category.{u} B] [HasColimitsOfSize.{u, u} B] : HasColimitsOfShape C B :=
  hasColimitsOfShape_of_essentiallySmall.{u} C B

private theorem exact_colim {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    (h : ∀ x : C, ∃ w : C, (∀ y : C, (y ⟶ x) → Nonempty (w ⟶ y)) ∧
      ∀ z : C, Subsingleton (w ⟶ z)) :
    HasExactColimitsOfShape Cᵒᵖ (ModuleCat.{u} A) := by
  let e := equivSmallModel.{u} C
  have he (x : SmallModel.{u} C) :
      ∃ w : SmallModel.{u} C, (∀ y, (y ⟶ x) → Nonempty (w ⟶ y)) ∧
        ∀ z, Subsingleton (w ⟶ z) := by
    obtain ⟨w, hw, hu⟩ := h (e.inverse.obj x)
    refine ⟨e.functor.obj w, fun y f => ?_, fun z => ⟨fun a b => ?_⟩⟩
    · exact ⟨e.toAdjunction.homEquiv _ _ |>.symm <| (hw _ (e.inverse.map f)).some⟩
    · exact (e.toAdjunction.homEquiv _ _).injective ((hu _).elim _ _)
  have : HasExactColimitsOfShape (SmallModel.{u} C)ᵒᵖ (ModuleCat.{u} A) := by
    apply CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered
    · intro x y z a b
      obtain ⟨w, hw, hu⟩ := he x.unop
      exact ⟨op w, (hw _ a.unop).some.op, (hw _ b.unop).some.op,
        Quiver.Hom.unop_inj ((hu _).elim _ _)⟩
    · intro x y a b
      obtain ⟨w, hw, hu⟩ := he x.unop
      exact ⟨op w, (hw _ a.unop).some.op, Quiver.Hom.unop_inj ((hu _).elim _ _)⟩
  exact HasExactColimitsOfShape.of_domain_equivalence _ e.symm.op

variable {R : CommRingCat.{u}} {X : Scheme.{u}}
  (G : (Spec R).AffineEtale ⥤ X.AffineEtale)
local notation "J" => Scheme.AffineEtale.topology (Spec R)
local notation "K" => Scheme.AffineEtale.topology X

private theorem exact_injective [G.IsContinuous J K] [G.IsCocontinuous J K]
    (h : ∀ (V : X.AffineEtale) (x : StructuredArrow V G), ∃ w : StructuredArrow V G,
      (∀ y, (y ⟶ x) → Nonempty (w ⟶ y)) ∧ ∀ z, Subsingleton (w ⟶ z)) :
    let F := G.sheafPushforwardContinuous (ModuleCat.{u} A) J K
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∀ X, Injective X → Injective ((F).obj X) := by
  intro F
  have : ∀ P : (Spec R).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      G.op.HasPointwiseLeftKanExtension P := fun _ _ => inferInstance
  have : ∀ P : (Spec R).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      G.op.HasPointwiseRightKanExtension P := by
    intro P V
    have : HasLimitsOfShape (StructuredArrow V G.op) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    infer_instance
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{u} A) J K
  let adj' := G.sheafAdjunctionCocontinuous (ModuleCat.{u} A) J K
  have := adj.isRightAdjoint
  have := adj'.isLeftAdjoint
  refine ⟨inferInstance, inferInstance, ?_⟩
  have : PreservesFiniteLimits (G.op.lan : (_ ⥤ ModuleCat.{u} A) ⥤ _) := by
    apply preservesFiniteLimits_of_evaluation
    intro V
    have : HasExactColimitsOfShape (StructuredArrow V.unop G)ᵒᵖ (ModuleCat.{u} A) :=
      exact_colim (h V.unop)
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) (ModuleCat.{u} A) :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence G V.unop)
    exact preservesFiniteLimits_of_natIso
      (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := ModuleCat.{u} A) G.op V).symm
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback G (ModuleCat.{u} A) J K) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
      G.op.lan ⋙ presheafToSheaf K (ModuleCat.{u} A)))
  exact adj.map_injective
end

variable {A : Type u} [CommRing A]
private theorem injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A) {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u})]

private theorem forget_exact :
    let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let e := constantModuleSheafEquivalence.{u} A J
  let H := SheafOfModules.toSheaf.{u} (constantRingSheaf A J)
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have h : e.inverse ⋙ H ≅ F :=
    Functor.isoWhiskerRight e.counitIso F
  have : PreservesFiniteColimits H :=
    ObjectSections.toSheaf_preservesFiniteColimits J (constantRingSheaf A J)
  exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩

variable [HasSheafify J (ModuleCat.{u} A)]
variable [CategoryTheory.HasExt.{u} (Sheaf J Ab.{u})] [EnoughInjectives (Sheaf J Ab.{u})]

private theorem forget_acyclic (U : C) (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})).obj X) := by
  let e := constantModuleSheafEquivalence.{u} A J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have : Injective (e.inverse.obj X) := injective_equiv e.symm X hX
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  rintro (_ | q) hp
  · exact (Nat.lt_irrefl _ hp).elim
  exact IsZero.of_iso
    (InjectiveModuleSheafAcyclicity.isZero_rightDerived_sections_toSheaf_succAtMorphismUniverse.{u}
      J (constantRingSheaf A J) (e.inverse.obj X) U q)
    (((sheafSections J Ab.{u}).obj (op U)).rightDerived (q + 1) |>.mapIso
      (F.mapIso (e.counitIso.app X).symm))

end Coefficients

section Transfer

local instance compose (S : Scheme.{u}) :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{u})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} A)) P hP)

private theorem transfer {B E H : Type*} [Category* B] [Category* E] [Category* H]
    [Abelian B] [Abelian E] [Abelian H] [EnoughInjectives B] [EnoughInjectives E]
    (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : E ⥤ H) [G.Additive] [PreservesFiniteLimits G]
    (T : B ⥤ H) [T.Additive] [PreservesFiniteLimits T] (e : T ≅ F ⋙ G)
    (hF : ∀ X, Injective X → G.rightAcyclic (F.obj X))
    (M : B) (hM : G.rightAcyclic (F.obj M)) : T.rightAcyclic M := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T M).mpr
  intro n hn
  let iso : T.rightDerived n ≅ (F ⋙ G).rightDerived n :=
    ⟨e.hom.rightDerived n, e.inv.rightDerived n,
      by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id],
      by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]⟩
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived G _).mp hM n hn).of_iso
    (iso.app M ≪≫ Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso F G hF M
      (F.rightAcyclic_of_exact M) n)

variable {R : CommRingCat.{u}} {X : Scheme.{u}}
  (G : (Spec R).AffineEtale ⥤ X.AffineEtale)
local notation "J" => Scheme.AffineEtale.topology (Spec R)
local notation "K" => Scheme.AffineEtale.topology X

private theorem local_sheaf (L : (Spec R).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)
    (N : ModuleCat.{u} R) (e : L ⋙ forget₂ _ Ab.{u} ≅
      (Scheme.AffineEtale.Spec _).op ⋙ (fibreQC N).obj) :
    IsIso ((sheafificationAdjunction J (ModuleCat.{u} A)).unit.app L) := by
  have h : Presheaf.IsSheaf J L := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ _ Ab.{u})
    exact (Presheaf.isSheaf_of_iso_iff e).mpr
      (((Scheme.AffineEtale.sheafEquiv _ Ab.{u}).inverse.obj (fibreQC N)).property)
  exact (sheafificationAdjunction J (ModuleCat.{u} A)).isIso_unit_app_of_iso
    (X := ⟨L, h⟩) (Iso.refl _)

private theorem local_section [G.IsContinuous J K] [G.IsCocontinuous J K]
    [∀ P : (Spec R).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A, G.op.HasPointwiseRightKanExtension P]
    (h : ∀ (V : X.AffineEtale) (x : StructuredArrow V G), ∃ w : StructuredArrow V G,
      (∀ y, (y ⟶ x) → Nonempty (w ⟶ y)) ∧ ∀ z, Subsingleton (w ⟶ z))
    (H : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)
    (N : ModuleCat.{u} R) (e : (G.op ⋙ H) ⋙ forget₂ _ Ab.{u} ≅
      (Scheme.AffineEtale.Spec _).op ⋙ (fibreQC N).obj) (V : (Spec R).AffineEtale) :
    IsIso (((sheafificationAdjunction K (ModuleCat.{u} A)).unit.app H).app (op (G.obj V))) ∧
    ((sheafToPresheaf K (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op (G.obj V))) ⋙
      forget₂ _ Ab.{u}).rightAcyclic ((presheafToSheaf K (ModuleCat.{u} A)).obj H) := by
  let F := G.sheafPushforwardContinuous (ModuleCat.{u} A) J K
  let P := (presheafToSheaf K (ModuleCat.{u} A)).obj H
  let W := (Functor.whiskeringRight (Spec R).AffineEtaleᵒᵖ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let α := G.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} A) J K
  let u := (sheafificationAdjunction J (ModuleCat.{u} A)).unit.app (G.op ⋙ H)
  have hu : IsIso u := local_sheaf _ N e
  let v : G.op ⋙ H ≅ (F.obj P).obj :=
    asIso u ≪≫ (sheafToPresheaf J _).mapIso (α.app H)
  constructor
  · have hv : v.hom = Functor.whiskerLeft G.op
        ((sheafificationAdjunction K (ModuleCat.{u} A)).unit.app H) :=
      G.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{u} A) J K H
    have : IsIso ((Functor.whiskerLeft G.op
        ((sheafificationAdjunction K (ModuleCat.{u} A)).unit.app H)).app (op V)) := by
      rw [← hv]
      exact (v.app (op V)).isIso_hom
    exact this
  let E := Scheme.AffineEtale.sheafEquiv (Spec R) (ModuleCat.{u} A)
  let B := sheafCompose (Spec R).smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})
  let D := F ⋙ E.functor ⋙ B
  let U := (Scheme.AffineEtale.Spec _).obj V
  let T := sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙ (evaluation _ _).obj (op U)
  let L := (Scheme.AffineEtale.sheafEquiv (Spec R) Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let i : G.op ⋙ H ⋙ forget₂ _ Ab.{u} ≅ L.obj (D.obj P) :=
    W.mapIso (v ≪≫ (sheafToPresheaf J _).mapIso (E.unitIso.app (F.obj P)))
  let a : D.obj P ≅ fibreQC N := L.preimageIso (i.symm ≪≫ e)
  obtain ⟨h₁, h₂, h₃⟩ := exact_injective (A := A) G h
  obtain ⟨h₄, h₅⟩ := forget_exact A (Spec R).smallEtaleTopology
  have hd : PreservesFiniteLimits D := by unfold D E F B; infer_instance
  have hd' : PreservesFiniteColimits D := by unfold D E F B; infer_instance
  have : D.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ hd
  refine transfer D T _ ?_ ?_ P (T.rightAcyclic.prop_of_iso a.symm
    (fibreQC_rightAcyclic N U (inferInstanceAs (IsAffine (Spec V.left.unop)))))
  · exact Functor.isoWhiskerLeft F (Functor.isoWhiskerRight E.unitIso
      (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V) ⋙ forget₂ _ Ab.{u}))
  · exact fun Q hQ => forget_acyclic A _ U _ (injective_equiv E _ (h₃ Q hQ))

end Transfer
section
open TensorProduct
variable {R : CommRingCat.{u}} (H : (Spec R).AffineEtaleᵒᵖ ⥤ Ab.{u})

/-- On affine schemes étale over `Spec R` the values are tensor products with
a single `R`-module, naturally in the affine scheme. Only the abelian group
structure is prescribed. -/
@[expose] public def IsTensor : Prop :=
  ∃ (N : ModuleCat.{u} R)
    (e : ∀ W : (Spec R).AffineEtale, letI := (Spec.preimage W.hom).hom.toAlgebra
      AddCommGrpCat.of (W.left.unop ⊗[R] N) ≅ H.obj (op W)),
    ∀ {W V : (Spec R).AffineEtale} (g : V ⟶ W) (b : W.left.unop) (m : N),
      letI := (Spec.preimage W.hom).hom.toAlgebra
      letI := (Spec.preimage V.hom).hom.toAlgebra
      H.map g.op ((e W).hom (b ⊗ₜ[R] m)) = (e V).hom ((g.left.unop b) ⊗ₜ[R] m)

private theorem geometric (h : IsTensor H) :
    ∃ N : ModuleCat.{u} R, Nonempty (H ≅ (Scheme.AffineEtale.Spec _).op ⋙ (fibreQC N).obj) := by
  obtain ⟨N, d, hd⟩ := h
  have h' (W : (Spec R).AffineEtale) :
      let B := W.left.unop
      letI := (Spec.preimage W.hom).hom.toAlgebra
      let V := (Scheme.AffineEtale.Spec _).obj W
      ∃ e : AddCommGrpCat.of (B ⊗[R] N) ≅ (fibreQC N).obj.obj (op V),
        ∀ b m, e.hom (b ⊗ₜ[R] m) =
          fibreQCSection N V ((Scheme.ΓSpecIso B).inv b) m :=
    @fibreQC_tensor _ _ N (Spec.preimage W.hom) W.hom W.prop (Spec.map_preimage _)
  choose e he using h'
  refine ⟨N, ⟨NatIso.ofComponents (fun W => (d W.unop).symm ≪≫ e W.unop) ?_⟩⟩
  intro W V g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let f := g.unop.left.unop
  rw [← cancel_epi (d W.unop).hom]
  change (d W.unop).hom ≫ H.map g ≫ (d V.unop).inv ≫ (e V.unop).hom =
    (d W.unop).hom ≫ ((d W.unop).inv ≫ (e W.unop).hom) ≫ (fibreQC N).obj.map u.op
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  let := (Spec.preimage W.unop.hom).hom.toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    have h := fibreQCSection_map N u ((Scheme.ΓSpecIso W.unop.left.unop).inv b) m
    have h' : u.left.appTop ((Scheme.ΓSpecIso W.unop.left.unop).inv b) =
        (Scheme.ΓSpecIso V.unop.left.unop).inv (f b) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
    rw [h'] at h
    change (e V.unop).hom ((d V.unop).inv (H.map g ((d W.unop).hom (b ⊗ₜ[R] m)))) =
      (fibreQC N).obj.map u.op ((e W.unop).hom (b ⊗ₜ[R] m))
    refine (congrArg (fun z => (e V.unop).hom ((d V.unop).inv z)) (hd g.unop b m)).trans ?_
    let := (Spec.preimage V.unop.hom).hom.toAlgebra
    refine (congrArg (fun z => (e V.unop).hom z) (ConcreteCategory.congr_hom
      (d V.unop).hom_inv_id (f b ⊗ₜ[R] m))).trans ?_
    exact (he V.unop (f b) m).trans
      (h.symm.trans (congrArg ((fibreQC N).obj.map u.op) (he W.unop b m).symm))
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
end

section
variable {X : Scheme.{u}}
local notation "K" => Scheme.AffineEtale.topology X
variable (H : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)

-- Forgetting coefficients is exact and faithful, so it detects vanishing of derived sections.
private theorem detectVanishing {C B E : Type*} [Category* C] [Category* B] [Category* E]
    [Abelian C] [Abelian B] [Abelian E] [EnoughInjectives C]
    (F : C ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (U : B ⥤ E) [U.Additive] [U.Faithful] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (P : C) (h : (F ⋙ U).rightAcyclic P) (p : ℕ) (hp : 0 < p) :
    IsZero ((F.rightDerived p).obj P) := by
  have h' := (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived (F ⋙ U) P).mp h p hp
  have hz : IsZero (U.obj ((F.rightDerived p).obj P)) :=
    h'.of_iso ((F.rightDerivedCompIso U p).app P).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply U.map_injective
  rw [U.map_id, U.map_zero]
  exact hz.eq_of_src _ _

/-- Paper: Complete (II.3.7.1.14), pp. 205–206. The affine local tensor condition
implies the sheaf condition and acyclicity for the inclusion in presheaves. -/
public theorem of_tensor
    (G : ∀ U : X.AffineEtale, (Spec U.left.unop).AffineEtale ⥤ X.AffineEtale)
    [∀ U, (G U).IsContinuous (Scheme.AffineEtale.topology _) K]
    [∀ U, (G U).IsCocontinuous (Scheme.AffineEtale.topology _) K]
    [∀ U, ∀ P : (Spec U.left.unop).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      (G U).op.HasPointwiseRightKanExtension P]
    (h : ∀ U (V : X.AffineEtale) (x : StructuredArrow V (G U)), ∃ w : StructuredArrow V (G U),
      (∀ y, (y ⟶ x) → Nonempty (w ⟶ y)) ∧ ∀ z, Subsingleton (w ⟶ z))
    (ht : ∀ U, ∃ W, Nonempty (U ≅ (G U).obj W))
    (hq : ∀ U, IsTensor (((G U).op ⋙ H) ⋙ forget₂ _ Ab.{u})) :
    IsIso ((sheafificationAdjunction K (ModuleCat.{u} A)).unit.app H) ∧
      (sheafToPresheaf K (ModuleCat.{u} A)).rightAcyclic
        ((presheafToSheaf K (ModuleCat.{u} A)).obj H) := by
  choose W hw using ht
  choose M hm using fun U => geometric _ (hq U)
  have hs (U : X.AffineEtale) :=
    local_section (G U) (h U) H (M U) (hm U).some (W U)
  constructor
  · rw [NatTrans.isIso_iff_isIso_app]
    intro U
    exact (NatTrans.isIso_app_iff_of_iso ((sheafificationAdjunction K (ModuleCat.{u} A)).unit.app H)
      (hw U.unop).some.op).mp (hs U.unop).1
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  apply Functor.isZero
  intro U
  let F := sheafToPresheaf K (ModuleCat.{u} A)
  let P := (presheafToSheaf K (ModuleCat.{u} A)).obj H
  let E := (evaluation _ (ModuleCat.{u} A)).obj (op ((G U.unop).obj (W U.unop)))
  have hz := detectVanishing (F ⋙ E) (forget₂ _ Ab.{u}) P (hs U.unop).2 p hp
  exact hz.of_iso (((F.rightDerived p).obj P).mapIso (hw U.unop).some.op.symm ≪≫
    ((F.rightDerivedCompIso E p).app P).symm)

end
end Masullo.PartII.Chapter3.EtaleRestriction.Affine
