module

public import Masullo.Foundations.ChartSite.Cohomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import StacksFrontier.AlgebraicGeometry.Topologies.FpqcQuasicoherentAffine
import Masullo.Foundations.ChartSite.FibreAcyclicity_Imports

/-!
# Acyclicity on affine étale charts

Complete, Lemmas II.2.1.2.1 (p. 159) and I.3.2.1.1 (p. 83).

For a fixed index `i`, restriction of module sheaves is exact and preserves injectives.
Its left adjoint is the sheafified left Kan extension. At a chart over `j` the comma
category splits according to the arrow `i ⟶ j`. The proof of exactness uses pullbacks
and equalization within these components, so it applies even for parallel index arrows.

`fibreTransfer` then passes from the affine basis to the small étale site and forgets
scalars. We use the acyclicity of the underlying abelian sheaf of an injective module
sheaf. This works for arbitrary commutative coefficient rings.

`chartSite_fibreTransfer_rightAcyclic` only requires a quasi-coherent description on
the fibre of the given chart. The two applications identify the structure sheaf and
its scalar kernels by the same flat base change argument.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite Limits
open scoped AlgebraicGeometry
universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

section Geometry

open EtaleChart

private theorem fa352_vertical {i : I} {U V : (chartScheme D i).AffineEtale}
    (f : (atIndex D i).obj U ⟶ (atIndex D i).obj V) (hf : f.indices = 𝟙 i) :
    ∃ g : U ⟶ V, (atIndex D i).map g = f := by
  have w := f.w
  erw [hf, chartSchemeMap_id D i, Category.comp_id] at w
  exact ⟨MorphismProperty.CostructuredArrow.homMk f.pullback.op trivial w, Hom.ext hf.symm rfl⟩

private theorem fa352_faithful (i : I) : (atIndex D i).Faithful where
  map_injective h := MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (congrArg Hom.pullback h))

private theorem fa352_reflect {i : I} {P X Y Z : (chartScheme D i).AffineEtale}
    (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsPullback ((atIndex D i).map p) ((atIndex D i).map q)
      ((atIndex D i).map f) ((atIndex D i).map g)) : IsPullback p q f g := by
  let F := atIndex D i
  have : F.Faithful := fa352_faithful D i
  have w : p ≫ f = q ≫ g := F.map_injective (by rw [F.map_comp, F.map_comp]; exact h.w)
  have lift (s : PullbackCone f g) : ∃ l : s.pt ⟶ P, l ≫ p = s.fst ∧ l ≫ q = s.snd := by
    have e : F.map s.fst ≫ F.map f = F.map s.snd ≫ F.map g := by
      rw [← F.map_comp, ← F.map_comp, s.condition]
    let t := h.lift _ _ e
    have ht : t ≫ F.map p = F.map s.fst := h.lift_fst _ _ e
    have hi : t.indices = 𝟙 i := (Category.id_comp _).symm.trans (congrArg Hom.indices ht)
    obtain ⟨l, hl⟩ := fa352_vertical D t hi
    refine ⟨l, F.map_injective ?_, F.map_injective ?_⟩
    · rw [F.map_comp, hl]; exact ht
    · rw [F.map_comp, hl]; exact h.lift_snd _ _ e
  choose l hl hr using lift
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _ l hl hr ?_)
  intro s m hm hn
  apply F.map_injective
  apply h.hom_ext
  · exact (F.map_comp _ p).symm.trans ((congrArg F.map (hm.trans (hl s).symm)).trans
      (F.map_comp _ p))
  · exact (F.map_comp _ q).symm.trans ((congrArg F.map (hn.trans (hr s).symm)).trans
      (F.map_comp _ q))

private theorem fa352_pullbacks (i : I) : PreservesLimitsOfShape WalkingCospan (atIndex D i) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro X Y Z f g _
  obtain ⟨P, q, l, h, _⟩ := exists_isPullback ((atIndex D i).map g) f
  have hi : l.indices = 𝟙 i :=
    (Category.id_comp _).symm.trans ((congrArg Hom.indices h.w).trans (Category.id_comp _))
  obtain ⟨p, rfl⟩ := fa352_vertical D l hi
  exact ⟨P, p, q, fa352_reflect D p q f g h, h⟩

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Restriction to a fixed index sends sheaves
to sheaves. Coverings stay covering and fibre products of vertical arrows are unchanged. -/
instance instAtIndexContinuous (i : I) : (atIndex D i).IsContinuous
    (Scheme.AffineEtale.topology _) (topology D) := by
  have : PreservesLimitsOfShape WalkingCospan (atIndex D i) := fa352_pullbacks D i
  have hc : CoverPreserving (Scheme.AffineEtale.topology _) (topology D) (atIndex D i) := by
    constructor
    intro X S hS
    apply (mem_topology_iff _ _).mpr
    exact GrothendieckTopology.superset_covering _ (fun _ _ h =>
      Presieve.image_mem_functorPushforward _ _ h) hS
  have : (atIndex D i).PreservesOneHypercovers.{u + 1} (Scheme.AffineEtale.topology _)
      (topology D) := Functor.PreservesOneHypercovers.of_coverPreserving hc
  exact Functor.isContinuous_of_preservesOneHypercovers.{u + 1} _ _ _

private theorem fa352_cocontinuous (i : I) : (atIndex D i).IsCocontinuous
    (Scheme.AffineEtale.topology _) (topology D) :=
  ⟨fun {_ _} h => (mem_topology_iff _ _).mp h⟩

end Geometry

section ExactColimits

local instance fa352_colimits {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    {B : Type*} [Category.{u} B] [HasColimitsOfSize.{u, u} B] : HasColimitsOfShape C B :=
  hasColimitsOfShape_of_essentiallySmall.{u} C B

-- Use the graph of (a,b) and the diagonal in the fibre product over T.
private theorem fa352_equalize {C : Type*} [Category* C] [HasPullbacks C]
    {X Y T : C} (a b : X ⟶ Y) (t : Y ⟶ T) (w : a ≫ t = b ≫ t) :
    ∃ (Z : C) (f : Z ⟶ X), f ≫ a = f ≫ b := by
  let g := pullback.lift a b w
  let d := pullback.lift (𝟙 Y) (𝟙 Y) (f := t) (g := t) rfl
  have e := pullback.condition (f := g) (g := d)
  refine ⟨_, pullback.fst g d, ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst t t) e
  have h₂ := congrArg (· ≫ pullback.snd t t) e
  simp only [g, d, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.trans h₂.symm

-- Only the AB5 argument uses a small model. Both sites retain their original categories.
private theorem fa352_exact {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C]
    [HasPullbacks C] (h : ∀ {X Y : C} (a b : X ⟶ Y), ∃ (T : C) (t : Y ⟶ T), a ≫ t = b ≫ t)
    (B : Type*) [Category.{u} B] [Abelian B] [HasColimitsOfSize.{u, u} B] [AB5OfSize.{u, u} B] :
    HasExactColimitsOfShape Cᵒᵖ B := by
  let e := equivSmallModel.{u} C
  have : HasPullbacks (SmallModel.{u} C) := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasExactColimitsOfShape (SmallModel.{u} C)ᵒᵖ B := by
    apply CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered
    · intro x y z a b
      exact ⟨op (pullback a.unop b.unop), (pullback.fst _ _).op, (pullback.snd _ _).op,
        Quiver.Hom.unop_inj pullback.condition⟩
    · intro x y a b
      obtain ⟨T, t, ht⟩ := h (e.inverse.map a.unop) (e.inverse.map b.unop)
      let s := e.inverse.preimage (t ≫ (e.unitIso.app T).hom)
      have hs : a.unop ≫ s = b.unop ≫ s := by
        apply e.inverse.map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← Category.assoc,
          ht, Category.assoc]
      obtain ⟨Z, f, hf⟩ := fa352_equalize _ _ _ hs
      exact ⟨op Z, f.op, Quiver.Hom.unop_inj hf⟩
  exact HasExactColimitsOfShape.of_domain_equivalence B e.symm.op

private theorem fa352_terminal {S : CommRingCat.{u}} (X : (Spec S).AffineEtale) :
    ∃ t : X ⟶ AffineEtale.whole S, ∀ {Y} (a b : Y ⟶ X), a ≫ t = b ≫ t := by
  let t : X ⟶ AffineEtale.whole S := MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage X.hom).op trivial ((Category.comp_id _).trans (Spec.map_preimage _))
  refine ⟨t, fun {Y} a b => ?_⟩
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  exact (Category.comp_id _).symm.trans ((EtaleChart.affineEtale_w (a ≫ t)).trans
    ((EtaleChart.affineEtale_w (b ≫ t)).symm.trans (Category.comp_id _)))

private theorem fa352_comma (i : I) (V : EtaleChart D) :
    HasExactColimitsOfShape (StructuredArrow V (EtaleChart.atIndex D i))ᵒᵖ
      (ModuleCat.{u} A) := by
  have := fa352_pullbacks D i
  apply fa352_exact
  intro X Y a b
  obtain ⟨t, ht⟩ := fa352_terminal (S := CommRingCat.of (D.obj i)) Y.right
  exact ⟨StructuredArrow.mk (Y.hom ≫ (EtaleChart.atIndex D i).map t),
    StructuredArrow.homMk t rfl, StructuredArrow.hom_ext _ _ (ht a.right b.right)⟩

variable [EssentiallySmall.{u} I]

open EtaleChart

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Restriction to the affine étale basis
of one fibre is exact and takes injective module sheaves to injective module sheaves.
Deviation: the proof works with arbitrary constant coefficients `A`. -/
theorem atIndex_exact_and_injective (i : I) :
    let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
      (Scheme.AffineEtale.topology _) (topology D)
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∀ X, Injective X → Injective (F.obj X) := by
  let G := atIndex D i
  let J := Scheme.AffineEtale.topology (chartScheme D i)
  let K := topology D
  have : G.IsContinuous J K := instAtIndexContinuous D i
  have : G.IsCocontinuous J K := fa352_cocontinuous D i
  have : ∀ P : (chartScheme D i).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      G.op.HasPointwiseLeftKanExtension P := fun _ _ => inferInstance
  have : ∀ P : (chartScheme D i).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A,
      G.op.HasPointwiseRightKanExtension P := fun _ _ => inferInstance
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (ModuleCat.{u} A) J K
  let adj' := G.sheafAdjunctionCocontinuous (ModuleCat.{u} A) J K
  have := adj.isRightAdjoint
  have := adj'.isLeftAdjoint
  refine ⟨inferInstance, inferInstance, ?_⟩
  -- The span and coequalizer criterion for left Kan extension, with the
  -- universe-general evaluation formula for these essentially small sites.
  have : PreservesFiniteLimits (G.op.lan : (_ ⥤ ModuleCat.{u} A) ⥤ _) := by
    apply preservesFiniteLimits_of_evaluation
    intro V
    have : HasExactColimitsOfShape (StructuredArrow V.unop G)ᵒᵖ (ModuleCat.{u} A) :=
      fa352_comma D i V.unop
    have : HasExactColimitsOfShape (CostructuredArrow G.op V) (ModuleCat.{u} A) :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence G V.unop)
    exact preservesFiniteLimits_of_natIso
      (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := ModuleCat.{u} A) G.op V).symm
  have : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback G (ModuleCat.{u} A) J K) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
      G.op.lan ⋙ presheafToSheaf K (ModuleCat.{u} A)))
  exact adj.map_injective

end ExactColimits

private theorem fa352_injective_equiv {B C : Type*} [Category* B] [Category* C]
    (e : B ≌ C) (X : B) (hX : Injective X) : Injective (e.functor.obj X) :=
  e.symm.toAdjunction.map_injective X hX

section Coefficients

open Stacks.ConstantRingModules Stacks.Cohomology

variable (A) {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J RingCat.{u}] [J.WEqualsLocallyBijective RingCat.{u}]
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u})]

private theorem fa352_forget_exact :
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

private theorem fa352_forget_acyclic (U : C) (X : Sheaf J (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})).obj X) := by
  let e := constantModuleSheafEquivalence.{u} A J
  let F := sheafCompose J (forget₂ (ModuleCat.{u} A) Ab.{u})
  have : Injective (e.inverse.obj X) := fa352_injective_equiv e.symm X hX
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

local instance fa352_compose (S : Scheme.{u}) :
    S.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} A) Ab.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab.{u})
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{u} A)) P hP)

open EtaleChart

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Restrict a sheaf to the fibre over `i`,
extend from the affine basis and forget the module structure.
Deviation: we retain the coefficient ring through the change of basis. -/
@[expose] def fibreTransfer (i : I) :
    Sheaf (topology D) (ModuleCat.{u} A) ⥤ Sheaf (chartScheme D i).smallEtaleTopology Ab.{u} :=
  (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D) ⋙
  (Scheme.AffineEtale.sheafEquiv (chartScheme D i) (ModuleCat.{u} A)).functor ⋙
  sheafCompose (chartScheme D i).smallEtaleTopology (forget₂ (ModuleCat.{u} A) Ab.{u})

/-- The comparison on sections is natural in the input sheaf. -/
@[expose] def fibreTransfer_sections (i : I) (U : (chartScheme D i).AffineEtale) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op ((atIndex D i).obj U))) ⋙ forget₂ _ Ab.{u}) ≅
    fibreTransfer D i ⋙ sheafToPresheaf _ _ ⋙
      (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec _).obj U)) :=
  let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D)
  let e := Scheme.AffineEtale.sheafEquiv (chartScheme D i) (ModuleCat.{u} A)
  Functor.isoWhiskerLeft F (Functor.isoWhiskerRight e.unitIso
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U) ⋙ forget₂ _ Ab.{u}))

variable [EssentiallySmall.{u} I]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Fibre restriction preserves finite limits. -/
instance instFibreTransferLimits (i : I) : PreservesFiniteLimits (fibreTransfer D i) := by
  have := (atIndex_exact_and_injective D i).1
  have := (fa352_forget_exact A (chartScheme D i).smallEtaleTopology).1
  dsimp only [fibreTransfer]
  infer_instance

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Fibre restriction preserves finite colimits. -/
instance instFibreTransferColimits (i : I) : PreservesFiniteColimits (fibreTransfer D i) := by
  have := (atIndex_exact_and_injective D i).2.1
  have := (fa352_forget_exact A (chartScheme D i).smallEtaleTopology).2
  dsimp only [fibreTransfer]
  infer_instance

/-- Fibre transfer is additive. -/
instance instFibreTransferAdditive (i : I) : (fibreTransfer D i).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (instFibreTransferLimits D i)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. An injective module sheaf restricts to a
section-acyclic abelian sheaf, even on non-affine objects of the small étale site. -/
theorem fibreTransfer_injective_rightAcyclic (i : I) (U : (chartScheme D i).Etale)
    (X : Sheaf (topology D) (ModuleCat.{u} A)) (hX : Injective X) :
    (sheafToPresheaf _ Ab.{u} ⋙ (evaluation _ _).obj (op U)).rightAcyclic
      ((fibreTransfer D i).obj X) := by
  let e := Scheme.AffineEtale.sheafEquiv (chartScheme D i) (ModuleCat.{u} A)
  exact fa352_forget_acyclic A _ U _ (fa352_injective_equiv e _
    ((atIndex_exact_and_injective D i).2.2 X hX))

end Transfer

section Vanishing

open Stacks.Cohomology Stacks.Cohomology.FreeYonedaUnivLE EtaleChart

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The abelian sheaf of pullback sections of
the quasi-coherent module associated to `M` on the small étale site of its spectrum.
Deviation: the module is arbitrary, including the scalar kernels in Lemma I.3.2.1.1. -/
@[expose] def fibreQC {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    Sheaf (Spec R).smallEtaleTopology Ab.{u} :=
  ((Scheme.Etale.forget (Spec R)).sheafPushforwardContinuous Ab.{u}
    (Spec R).smallEtaleTopology (Scheme.fpqcTopology.over (Spec R))).obj
    (fpqcOverAssociatedSheaf (Spec R) (tilde M))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. A quasi-coherent sheaf on an affine scheme
is acyclic for sections over each affine object of its small étale site. -/
theorem fibreQC_rightAcyclic {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (U : (Spec R).Etale) (hU : IsAffine U.left) :
    (sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
      (evaluation _ _).obj (op U)).rightAcyclic (fibreQC M) := by
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro p hp
  have h : IsZero (Sheaf.H'.{u} (fibreQC M) p U) :=
    isZero_sheafCohomology_succ_smallEtaleAffine (Spec R) (tilde M) U hU p hp
  exact h.of_iso (rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
    (Spec R).smallEtaleTopology (fibreQC M) p U)

private theorem fa352_transfer {B E H : Type*} [Category* B] [Category* E] [Category* H]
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
    (iso.app M ≪≫ AffineComparison.rightDerivedCollapseIso F G hF M (F.rightAcyclic_of_exact M) n)

variable [EssentiallySmall.{u} I]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Sections over `W` are acyclic on a module
sheaf whose underlying abelian sheaf on this fibre is associated to `M`.
Deviation: only one fibre is constrained and the diagram and module are arbitrary. -/
theorem chartSite_fibreTransfer_rightAcyclic (W : EtaleChart D)
    (X : Sheaf (topology D) (ModuleCat.{u} A))
    (M : ModuleCat.{u} (CommRingCat.of (D.obj W.index)))
    (e : (fibreTransfer D W.index).obj X ≅ fibreQC M) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic X := by
  let U := (Scheme.AffineEtale.Spec _).obj W.W
  let G := sheafToPresheaf (chartScheme D W.index).smallEtaleTopology Ab.{u} ⋙
    (evaluation _ _).obj (op U)
  exact fa352_transfer (fibreTransfer D W.index) G _ (fibreTransfer_sections D W.index W.W)
    (fibreTransfer_injective_rightAcyclic D W.index U) X (G.rightAcyclic.prop_of_iso e.symm
      (fibreQC_rightAcyclic M U (inferInstanceAs (IsAffine (Spec W.W.left.unop)))))

end Vanishing

section AffineSections

open TensorProduct Stacks.Sites Stacks.AlgebraicGeometry.SectionsColimit
open scoped ChangeOfRings

variable {R B : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- The section obtained by multiplying the pullback of `m` by the function `r`. -/
@[expose] def fibreQCSection (U : (Spec R).Etale) (r : Γ(U.left, ⊤)) (m : M) :
    (fibreQC M).obj.obj (op U) :=
  r • sectionsPullbackMap U.hom (tilde M) (tilde.toOpen M ⊤ m)

/-- Restricting a pure tensor pulls back its function coefficient. -/
theorem fibreQCSection_map {U V : (Spec R).Etale} (g : V ⟶ U)
    (r : Γ(U.left, ⊤)) (m : M) :
    (fibreQC M).obj.map g.op (fibreQCSection M U r m) =
      fibreQCSection M V (g.left.appTop r) m := by
  have h {S : Scheme.{u}} (F : S.Modules) {X Y : Over S} (f : X ⟶ Y)
      (b : Γ(Y.left, ⊤)) (s : Γ(F, ⊤)) :
      pullbackSectionsMap F f (b • sectionsPullbackMap Y.hom F s) =
        f.left.appTop b • sectionsPullbackMap X.hom F s := by
    rw [pullbackSectionsMap_smul, pullbackSectionsMap_sectionsPullbackMap]
  exact h (tilde M) ((Scheme.Etale.forget (Spec R)).map g) r (tilde.toOpen M ⊤ m)

private theorem fa352_tmul {N : ModuleCat.{u} B} (f : R ⟶ B)
    (e : N ≅ (ModuleCat.extendScalars f.hom).obj M) (b : B) (m : M) (x : N)
    (hx : e.hom x = (1 : B) ⊗ₜ[R, f.hom] m) :
    e.inv (b ⊗ₜ[R, f.hom] m) = b • x := by
  have hu : e.inv ((1 : B) ⊗ₜ[R, f.hom] m) = x :=
    (congrArg (fun y => e.inv y) hx.symm).trans (ConcreteCategory.congr_hom e.hom_inv_id x)
  have ht := (ModuleCat.ExtendScalars.smul_tmul (M := M) f.hom b 1 m).trans
    (congrArg (fun y : B => y ⊗ₜ[R, f.hom] m) (mul_one b))
  exact (congrArg (fun y => e.inv y) ht.symm).trans
    ((e.inv.hom.map_smul b ((1 : B) ⊗ₜ[R, f.hom] m)).trans (congrArg (fun y => b • y) hu))

/-- Sections on an affine object are the tensor product with its ring of functions.
The isomorphism sends pure tensors to the corresponding geometric sections. -/
theorem fibreQC_tensor (f : R ⟶ B) (p : Spec B ⟶ Spec R) [Etale p]
    (hp : Spec.map f = p) :
    letI := f.hom.toAlgebra
    ∃ e : AddCommGrpCat.of (B ⊗[R] M) ≅ (fibreQC M).obj.obj (op (Scheme.Etale.mk p)),
      ∀ b m, e.hom (b ⊗ₜ[R] m) =
        fibreQCSection M (Scheme.Etale.mk p) ((Scheme.ΓSpecIso B).inv b) m := by
  subst p
  let := f.hom.toAlgebra
  refine ⟨(forget₂ (ModuleCat B) Ab).mapIso (tildeSectionsPullbackIso f M).symm, fun b m => ?_⟩
  exact fa352_tmul M f (tildeSectionsPullbackIso f M) b m
    (specSectionsMap f ((tilde.functor R).obj M) (tilde.adjunction.unit.app M m))
    (tildeSectionsPullbackIso_specSectionsMap f M m)

-- After identifying B ⊗[R] R with B, the base changed inclusion has image
-- precisely the annihilator of the image of a.
private theorem fa352_flat {S : Type u} [CommRing S] {N : Type u} [AddCommGroup N] [Module S N]
    {T : Type u} [CommRing T] [Algebra S T] [Module.Flat S T]
    (a : S) (j : N →ₗ[S] S) (hj : Function.Injective j)
    (he : Function.Exact j (LinearMap.mul S S a)) :
    let p := (TensorProduct.rid S T).toLinearMap.comp (j.lTensor T)
    Function.Injective p ∧ ∀ x : T, algebraMap S T a * x = 0 ↔ ∃ y, p y = x := by
  have e := Module.Flat.lTensor_exact T he
  let r := TensorProduct.rid S T
  have h (x : T) : (LinearMap.mul S S a).lTensor T (r.symm x) = r.symm (algebraMap S T a * x) := by
    apply r.injective
    rw [LinearEquiv.apply_symm_apply]
    change (a * 1) • x = _
    rw [mul_one, Algebra.smul_def]
  refine ⟨r.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap j hj), fun x => ?_⟩
  rw [← r.symm.map_eq_zero_iff, ← h, e (r.symm x)]
  exact exists_congr fun y => r.eq_symm_apply

private theorem fa352_component (U : (Spec R).AffineEtale)
    (a : R) (j : M →ₗ[R] R) (hj : Function.Injective j)
    (he : Function.Exact j (LinearMap.mul R R a)) :
    let B := U.left.unop
    let f := Spec.preimage U.hom
    let V := (Scheme.AffineEtale.Spec _).obj U
    let s := fun b m => fibreQCSection M V ((Scheme.ΓSpecIso B).inv b) m
    ∃ t : (fibreQC M).obj.obj (op V) ⟶ AddCommGrpCat.of B,
      Function.Injective t ∧
      (∀ x : B, f a * x = 0 ↔ ∃ y, t y = x) ∧
      (∀ b m, t (s b m) = f (j m) * b) ∧
      ∀ (E : Ab.{u}) (p q : (fibreQC M).obj.obj (op V) ⟶ E),
        (∀ b m, p (s b m) = q (s b m)) → p = q := by
  let B := U.left.unop
  let f := Spec.preimage U.hom
  have : Etale U.hom := U.prop
  have hf : f.hom.Flat := Flat.SpecMap_iff.mp ((Spec.map_preimage U.hom).symm ▸
    (Etale.iff_flat_and_formallyUnramified.mp (U.prop : Etale U.hom)).1)
  let := f.hom.toAlgebra
  let : Module.Flat R B := hf
  obtain ⟨e, h⟩ := fibreQC_tensor M f U.hom (Spec.map_preimage _)
  let l := (TensorProduct.rid R B).toLinearMap.comp (j.lTensor B)
  obtain ⟨hi, hr⟩ := fa352_flat (T := B) a j hj he
  refine ⟨e.inv ≫ AddCommGrpCat.ofHom l.toAddMonoidHom,
    hi.comp (ConcreteCategory.bijective_of_isIso e.inv).1, ?_, ?_, ?_⟩
  · intro x
    exact (hr x).trans ⟨fun ⟨y, hy⟩ => ⟨e.hom y, (congrArg l
        (ConcreteCategory.congr_hom e.hom_inv_id y)).trans hy⟩,
      fun ⟨y, hy⟩ => ⟨e.inv y, hy⟩⟩
  · intro b m
    exact (congrArg (fun z => l (e.inv z)) (h b m).symm).trans
      ((congrArg l (ConcreteCategory.congr_hom e.hom_inv_id _)).trans
        (Algebra.smul_def (j m) b))
  · intro E p q hp
    apply (cancel_epi e.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    induction (z : B ⊗[R] M) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul b m =>
      exact (congrArg p (h b m)).trans ((hp b m).trans (congrArg q (h b m)).symm)

private theorem fa352_natural (a : R) (j : M →ₗ[R] R) (hj : Function.Injective j)
    (he : Function.Exact j (LinearMap.mul R R a)) :
    ∃ t : (Scheme.AffineEtale.Spec (Spec R)).op ⋙ (fibreQC M).obj ⟶
        affineEtaleRings (Spec R) ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab,
      ∀ U : (Spec R).AffineEtale, Function.Injective (t.app (op U)) ∧
        ∀ x : U.left.unop, (Spec.preimage U.hom) a * x = 0 ↔ ∃ y, t.app (op U) y = x := by
  choose t ht hr hs hex using fun U => fa352_component M U a j hj he
  refine ⟨{ app := fun X => t X.unop, naturality := ?_ }, fun U => ⟨ht U, hr U⟩⟩
  intro X Y g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let f := g.unop.left.unop
  have hf : Spec.preimage X.unop.hom ≫ f = Spec.preimage Y.unop.hom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact EtaleChart.affineEtale_w g.unop
  apply hex X.unop
  intro b m
  have h := fibreQCSection_map M u ((Scheme.ΓSpecIso X.unop.left.unop).inv b) m
  have h' : u.left.appTop ((Scheme.ΓSpecIso X.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso Y.unop.left.unop).inv (f b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) b).symm
  rw [h'] at h
  refine (congrArg (t Y.unop) h).trans ((hs Y.unop (f b) m).trans ?_)
  refine Eq.trans ?_ (congrArg f (hs X.unop b m)).symm
  exact (congrArg (· * f b) (ConcreteCategory.congr_hom hf (j m)).symm).trans
    (map_mul f.hom _ _).symm

end AffineSections

section Kernels

private theorem fa352_kernel {C : Type*} [Category* C] {P Q : C ⥤ Ab.{u}}
    (t : P ⟶ Q) (f : Q ⟶ Q)
    (h : ∀ U, Function.Injective (t.app U) ∧ ∀ x,
      f.app U x = 0 ↔ ∃ y, t.app U y = x) :
    ∃ w : t ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι t w)) := by
  have w : t ≫ f = 0 := by
    refine NatTrans.ext (funext fun U => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_))
    exact ((h U).2 _).mpr ⟨x, rfl⟩
  refine ⟨w, ⟨evaluationJointlyReflectsLimits _ fun U =>
    ((KernelFork.ofι t w).isLimitMapConeEquiv ((evaluation _ _).obj U)).symm ?_⟩⟩
  have e : t.app U ≫ f.app U = 0 := congr_app w U
  let S := ShortComplex.mk _ _ e
  have : Mono S.f := (AddCommGrpCat.mono_iff_injective (t.app U)).mpr (h U).1
  have he : S.Exact := (ShortComplex.ab_exact_iff S).mpr fun x hx => ((h U).2 x).mp hx
  exact he.fIsKernel

open EtaleChart

variable [EssentiallySmall.{u} I]

-- Identify any presentation of the kernel, including the identity fork at zero.
private theorem fa352_identify (i : I) (a : A)
    (M : ModuleCat.{u} (CommRingCat.of (D.obj i)))
    (j : M →ₗ[D.obj i] (D.obj i)) (hj : Function.Injective j)
    (he : Function.Exact j (LinearMap.mul (D.obj i) (D.obj i) (algebraMap A (D.obj i) a)))
    {X : Sheaf (topology D) (ModuleCat.{u} A)} (ι : X ⟶ structureSheaf D)
    (w : ι ≫ (a • 𝟙 (structureSheaf D)) = 0) (h : IsLimit (KernelFork.ofι ι w)) :
    Nonempty ((fibreTransfer D i).obj X ≅ fibreQC M) := by
  let S := chartScheme D i
  let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D)
  let e := Scheme.AffineEtale.sheafEquiv S (ModuleCat.{u} A)
  let G := sheafToPresheaf (Scheme.AffineEtale.topology S) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let L := F ⋙ G
  have : PreservesFiniteLimits F := (atIndex_exact_and_injective D i).1
  have : F.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ this
  have : PreservesFiniteLimits L := by dsimp only [L, G]; infer_instance
  have : L.Additive := by dsimp only [L, G]; infer_instance
  let H := (Scheme.AffineEtale.sheafEquiv S Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let u : L.obj X ≅ H.obj ((fibreTransfer D i).obj X) := G.mapIso (e.unitIso.app (F.obj X))
  obtain ⟨t, ht⟩ := fa352_natural M (algebraMap A (D.obj i) a) j hj he
  let f := L.map (a • 𝟙 (structureSheaf D))
  obtain ⟨_, ⟨hk⟩⟩ := fa352_kernel (P := H.obj (fibreQC M)) (Q := L.obj (structureSheaf D))
    t f (fun U => ht U.unop)
  exact ⟨H.preimageIso (u.symm ≪≫ (KernelFork.mapIsLimit _ h L).conePointUniqueUpToIso hk)⟩

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. On the fibre the structure sheaf is the
quasi-coherent sheaf associated to the ring itself. -/
theorem fibreTransfer_structureSheaf (i : I) :
    let R := CommRingCat.of (D.obj i)
    Nonempty ((fibreTransfer D i).obj (structureSheaf D) ≅ fibreQC (ModuleCat.of R R)) := by
  let R := CommRingCat.of (D.obj i)
  have h : (0 : A) • 𝟙 (structureSheaf D) = 0 := zero_smul _ _
  refine fa352_identify D i 0 (ModuleCat.of R R) LinearMap.id Function.injective_id ?_
    (𝟙 _) (by rw [h, comp_zero]) (KernelFork.IsLimit.ofId _ h)
  intro x
  rw [map_zero, map_zero]
  exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. On an étale fibre the kernel of scalar
multiplication is associated to the corresponding kernel on the base ring.
Deviation: this holds for an arbitrary scalar in place of `h ^ s`. -/
theorem fibreTransfer_kernel_mul_structureSheaf (i : I) (a : A) :
    let R := CommRingCat.of (D.obj i)
    let g := LinearMap.mul R R (algebraMap A (D.obj i) a)
    Nonempty ((fibreTransfer D i).obj (kernel (a • 𝟙 (structureSheaf D))) ≅
      fibreQC (ModuleCat.of R (LinearMap.ker g))) := by
  let R := CommRingCat.of (D.obj i)
  let g := LinearMap.mul R R (algebraMap A (D.obj i) a)
  let f := a • 𝟙 (structureSheaf D)
  exact fa352_identify D i a (ModuleCat.of R (LinearMap.ker g)) g.ker.subtype
    Subtype.val_injective (LinearMap.exact_subtype_ker_map g) (kernel.ι f)
    (kernel.condition f) (kernelIsKernel f)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The structure sheaf is acyclic for
sections on every affine étale chart of the total site. -/
theorem structureSheaf_rightAcyclic (W : EtaleChart D) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic (structureSheaf D) :=
  chartSite_fibreTransfer_rightAcyclic D W _ _ (fibreTransfer_structureSheaf D W.index).some

/-- Paper: Complete Lemma I.3.2.1.1, p. 83. Scalar kernels in the structure sheaf are
acyclic for sections on every affine étale chart of the total site.
Deviation: the diagram and the scalar are arbitrary. -/
theorem kernel_mul_structureSheaf_rightAcyclic (W : EtaleChart D) (a : A) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic
        (kernel (a • 𝟙 (structureSheaf D))) :=
  chartSite_fibreTransfer_rightAcyclic D W _ _
    (fibreTransfer_kernel_mul_structureSheaf D W.index a).some

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The exact functor and both identifications
at a whole chart, together with acyclicity of images of injectives. -/
theorem nc346_transfer (i : I) :
    let R := CommRingCat.of (D.obj i)
    let Γ := sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
      (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 (Spec R))))
    ∃ F : Sheaf (topology D) (ModuleCat.{u} A) ⥤ Sheaf (Spec R).smallEtaleTopology Ab.{u},
      ∃ _hF : F.Additive, F.PreservesHomology ∧
        Nonempty (((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
          (evaluation _ _).obj (op (whole D i))) ⋙ forget₂ _ Ab.{u}) ≅ F ⋙ Γ) ∧
        Nonempty (F.obj (structureSheaf D) ≅ fibreQC (ModuleCat.of R R)) ∧
        ∀ X, Injective X → Γ.rightAcyclic (F.obj X) :=
  ⟨fibreTransfer D i, instFibreTransferAdditive D i,
    Functor.preservesHomologyOfExact (fibreTransfer D i),
    ⟨fibreTransfer_sections D i (AffineEtale.whole _)⟩, fibreTransfer_structureSheaf D i,
    fibreTransfer_injective_rightAcyclic D i _⟩

end Kernels

end Masullo.Foundations.ChartSite
