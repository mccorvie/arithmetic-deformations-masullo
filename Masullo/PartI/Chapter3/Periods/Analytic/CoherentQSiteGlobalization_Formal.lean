module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Descent

/-!
# Integral models for the comparison with formal sections

The integral scheme may be given by any pullback square over the
integers. This includes the tensor product on an affine and the model
formed over the open arithmetic base in the proper comparison.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices
open Analytification AOmega AOmega.IntegralQPeriod AOmega.PullbackClosure AOmega.GlobalComparison
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "O" => 𝒪[Cyclo.C c]
local notation "S" => Spec (CommRingCat.of O)

/-- An integral model with both projections and a choice of affine atlas.
Separatedness is needed to form the existing formal AΩ sections. -/
structure QIntegralModel (Y : SmSch) where
  Z : Scheme.{0}
  π : Z ⟶ Y.obj
  a : Z ⟶ S
  square : IsPullback π a (specZIsTerminal.from Y.obj) (specZIsTerminal.from S)
  [separated : IsSeparated a]
  atlas : ModelCover a

attribute [instance] QIntegralModel.separated

section Scheme

private def affineChart {Z : Scheme.{0}} (a : Z ⟶ S) [LocallyOfFiniteType a]
    (R : CommRingCat.{0}) (j : Spec R ⟶ Z) [IsOpenImmersion j] : ModelOpen a := by
  letI : Algebra O R := (Spec.preimage (j ≫ a)).hom.toAlgebra
  have he : j ≫ a = sp (algebraMap O R) := (Spec.map_preimage (j ≫ a)).symm
  have hft : LocallyOfFiniteType (sp (algebraMap O R)) := he ▸ inferInstanceAs
    (LocallyOfFiniteType (j ≫ a))
  have : Algebra.FiniteType O R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{0})).mp hft)
  have h : TauCeti.Huber.IsPseudoUniformizer ((p.val : O) : c.C) := by
    rw [Subring.coe_natCast]
    exact Period.pseudo c
  exact ModelOpen.ofFiniteType a p.val h R j he

private def affineAtlas {Z : Scheme.{0}} (a : Z ⟶ S) [LocallyOfFiniteType a] :
    ModelCover a where
  I := Z.affineOpenCover.I₀
  U i := affineChart c a _ (Z.affineOpenCover.f i)
  cover x := ⟨Z.affineOpenCover.idx x, Z.affineOpenCover.covers x⟩

/-- The atlas for the base change of a smooth integral scheme, without
any choice of a finite cover or a separatedness assumption. -/
def schemeModel (Y : SmSch) : ModelCover (integralProjection c Y) := by
  have : Smooth (specZIsTerminal.from Y.obj) := Y.property
  exact affineAtlas c (pullback.snd (specZIsTerminal.from Y.obj) (specZIsTerminal.from S))

/-- The canonical integral model when the projection is separated. -/
@[expose] def QIntegralModel.ofScheme (Y : SmSch) [IsSeparated (integralProjection c Y)] :
    QIntegralModel c Y where
  Z := pullback (specZIsTerminal.from Y.obj) (specZIsTerminal.from S)
  π := pullback.fst _ _
  a := integralProjection c Y
  square := IsPullback.of_hasPullback _ _
  atlas := schemeModel c Y

/-- Base change of a morphism between smooth integral schemes. -/
@[expose] def schemeModelMap {X Y : SmSch} (f : X ⟶ Y) :
    pullback (specZIsTerminal.from X.obj) (specZIsTerminal.from S) ⟶
    pullback (specZIsTerminal.from Y.obj) (specZIsTerminal.from S) :=
  pullback.lift (pullback.fst _ _ ≫ f.hom) (pullback.snd _ _) (specZIsTerminal.hom_ext _ _)

theorem schemeModelMap_over {X Y : SmSch} (f : X ⟶ Y) :
    schemeModelMap c f ≫ integralProjection c Y = integralProjection c X :=
  pullback.lift_snd _ _ _

end Scheme

section Affine
local notation "Raw" R:max => O ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj (R : SmoothZ))

/-- The projection of the tensor product model to the original affine. -/
@[expose] def affineIntegralProjection (R : SmoothZ) : Spec (CommRingCat.of (Raw R)) ⟶ (Sp(R)).obj :=
  sp (Algebra.TensorProduct.includeRight.toRingHom : R.obj →+* Raw R)

theorem affineIntegralPullback (R : SmoothZ) :
    IsPullback (affineIntegralProjection c R) (sp (algebraMap O (Raw R)))
      (specZIsTerminal.from (Sp(R)).obj) (specZIsTerminal.from S) := by
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct ℤ O R.obj)).flip
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Sp(R)).obj)
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ R.obj))),
    specZIsTerminal.hom_ext (specZIsTerminal.from S)
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ O)))]
  exact h

/-- The original single-chart atlas, with the tensor product pullback
square over the integers. -/
@[expose] def QIntegralModel.ofAffine (R : SmoothZ) : QIntegralModel c Sp(R) where
  Z := Spec (CommRingCat.of (Raw R))
  π := affineIntegralProjection c R
  a := sp (algebraMap O (Raw R))
  square := affineIntegralPullback c R
  atlas := smoothModel c R

theorem smoothModelMap_projection {R T : SmoothZ} (f : R ⟶ T) :
    smoothModelMap c f ≫ affineIntegralProjection c R =
      affineIntegralProjection c T ≫ (smoothSpec.map f.op).hom := by
  change sp _ ≫ sp _ = sp _ ≫ sp f.hom.hom
  erw [← sp_comp, ← sp_comp]
  apply congrArg sp
  exact RingHom.ext fun r =>
    Algebra.TensorProduct.map_tmul (AlgHom.id O O) f.hom.hom.toIntAlgHom 1 r

end Affine

/-- Paper: BS Theorem 17.2, pp. 118–119. The global comparison and its
pullbacks on integral models on which formal sections are defined.
This record is an input, with no assertion of existence. -/
structure GlobalPrismaticAOmegaComparisonData where
  comparison : ∀ (Y : SmSch) (D : QIntegralModel c Y),
    (qGlobalSections (.period c)).obj (op Y) ≅ formalSections c D.atlas
  natural : ∀ {X Y : SmSch} (f : X ⟶ Y) (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (_ : v ≫ E.π = D.π ≫ f.hom),
    (qGlobalSections (.period c)).map f.op ≫ (comparison X D).hom =
      (comparison Y E).hom ≫ formalSections_pullback c D.atlas E.atlas v ha

namespace GlobalPrismaticAOmegaComparisonData

variable {c} (d : GlobalPrismaticAOmegaComparisonData c)

/-- Comparison at the canonical scheme model. -/
def schemeIso (Y : SmSch) [IsSeparated (integralProjection c Y)] :
    (qGlobalSections (.period c)).obj (op Y) ≅ formalSections c (schemeModel c Y) :=
  d.comparison Y (.ofScheme c Y)

/-- Comparison on a smooth algebra using exactly the original affine site. -/
def iso (R : SmoothZ) : (qSections (.period c)).obj R ≅ formalSections c (smoothModel c R) :=
  (qGlobalAffine (.period c) (period_V_regular_and_complete c).1).symm.app R ≪≫
    d.comparison Sp(R) (.ofAffine c R)

/-- The global comparison restricts to the prescribed pullbacks on affines. -/
theorem iso_natural {R T : SmoothZ} (f : R ⟶ T) :
    (qSections (.period c)).map f ≫ (d.iso T).hom =
      (d.iso R).hom ≫ integralPullback c f := by
  have h := d.natural (smoothSpec.map f.op) (.ofAffine c T) (.ofAffine c R)
    (smoothModelMap c f) (smoothModelMap_over c f) (smoothModelMap_projection c f)
  let e := qGlobalAffine (.period c) (period_V_regular_and_complete c).1
  unfold iso
  erw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, e.inv.naturality f,
    Category.assoc, h, Category.assoc]
  rfl

/-- On the canonical models the naturality square is for base change
of the original scheme map. -/
theorem schemeIso_natural {X Y : SmSch}
    [IsSeparated (integralProjection c X)] [IsSeparated (integralProjection c Y)]
    (f : X ⟶ Y) :
    (qGlobalSections (.period c)).map f.op ≫ (d.schemeIso X).hom =
      (d.schemeIso Y).hom ≫ formalSections_pullback c (schemeModel c X) (schemeModel c Y)
        (schemeModelMap c f) (schemeModelMap_over c f) :=
  d.natural f (.ofScheme c X) (.ofScheme c Y) (schemeModelMap c f)
    (schemeModelMap_over c f) (pullback.lift_fst _ _ _)

/-- Express the comparison on the two derived limits, conditional on
Zariski descent of the q-site augmentation. -/
def coverIso (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y)
    (h : IsIso (qCoverAugmentation (.period c) Y U (period_V_regular_and_complete c).1)) :
    (qDerivedLimit (QBase.period c).ring U.intersections).obj (qDiagramPlus (.period c) Y U) ≅
      (modelLimit c D.atlas).obj (formalDiagram c D.atlas) :=
  (@asIso _ _ _ _ _ h).symm ≪≫ d.comparison Y D ≪≫ formalSectionsDescent c D.atlas

theorem coverIso_fac (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y)
    (h : IsIso (qCoverAugmentation (.period c) Y U (period_V_regular_and_complete c).1)) :
    qCoverAugmentation (.period c) Y U (period_V_regular_and_complete c).1 ≫
        (d.coverIso Y U D h).hom =
      (d.comparison Y D).hom ≫ (formalSectionsDescent c D.atlas).hom :=
  (@asIso _ _ _ _ _ h).hom_inv_id_assoc _

end GlobalPrismaticAOmegaComparisonData
end Masullo.Foundations.PrismaticSite
