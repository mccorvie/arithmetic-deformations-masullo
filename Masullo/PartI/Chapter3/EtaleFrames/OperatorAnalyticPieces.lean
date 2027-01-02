module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Restriction
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_FiniteEtale
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Site
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Witt

/-!
# Analytic realization of framed principal pieces

Paper: Complete I.3.5.3.1, pp. 102–103. The generic fibre of the localized ring
defines an étale object via its actual map to the base. Its constant pro-object
corresponds to the principal formal open under specialization. Restrictions
use the localized ring maps even when the principal opens are empty.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory TauCeti Analytification AnalyticSite AnalyticEtale ProEtale
open AOmega.GlobalComparison AOmega.PrincipalOpens AOmega.FormalLeg.PushComposition
open LocalizedTower affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R S T : smoothZ.FullSubcategory}

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "hD" B:max => rigid_analytic (smoothModel c B)
local notation "rig" B:max => Iso.hom (smoothModelRigidIso c B)

namespace Piece

section Constants

private theorem constantUnique {A : AdicSpace.{0}} (h : A.IsLocallyNoetherianAnalytic)
    {U V : AnalyticEtale A} (uniq : ∀ a b : U ⟶ V, a = b)
    (a b : (ν_X A h).obj U ⟶ (ν_X A h).obj V) : a = b := by
  apply InducedCategory.hom_ext
  let φ := constProFullyFaithful (AnalyticEtale A)
  rw [← φ.map_preimage a.hom, ← φ.map_preimage b.hom]
  exact congrArg (constPro _).map (uniq _ _)

end Constants

section Objects

variable (X : Piece R)

/-- Equation of the principal open before completion of the integral model. -/
@[expose] def equation : 𝒪[c.C] ⊗[ℤ] R.obj := 1 ⊗ₜ[ℤ] X.a

theorem equation_completed :
    modelTensor c R (X.equation c) = modelFunction c R X.a := rfl

/-- The localization itself, with its structure map over the affine generic fibre. -/
@[expose] def analyticObject : AnalyticEtale (affineGeneric c R) :=
  AnalyticEtale.mk (affineGenericMap c X.base) (toAway_isEtale c R X.a)

/-- The analytic localization identifies the actual structure map with the open inclusion. -/
theorem analytic_inclusion :
    (principalAdicIso c R X.a).hom ≫ openInclusion c (X.equation c) =
      affineGenericMap c X.base :=
  principalAdicIso_hom_comp c R X.a

/-- Paper: Complete I.3.5.3.1, p. 102. The localized affine and the rational
open over the original affine are isomorphic on the small étale site. -/
@[expose] def analyticOpenIso : X.analyticObject c ≅ openObject c (X.equation c) where
  hom := homMk (principalAdicIso c R X.a).hom (X.analytic_inclusion c)
  inv := homMk (principalAdicIso c R X.a).inv
    ((principalAdicIso c R X.a).inv_comp_eq.mpr (X.analytic_inclusion c).symm)
  hom_inv_id := by
    apply (toAdic _).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (principalAdicIso c R X.a).hom_inv_id
  inv_hom_id := by
    apply (toAdic _).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (principalAdicIso c R X.a).inv_hom_id

/-- Forgetting the site structure gives the comparison of rational localizations. -/
theorem analyticOpenIso_hom :
    (toAdic _).map (X.analyticOpenIso c).hom = (principalAdicIso c R X.a).hom := rfl

/-- The formal open of the smooth model cut out by the equation of the piece. -/
@[expose] def principalFormalOpen := principalFormal c (X.equation c)

/-- Empty formal intersections have empty localized generic fibre. -/
theorem analytic_isEmpty (h : (X.principalFormalOpen c).down = ⊥) :
    IsEmpty (affineGeneric c X.ring).obj :=
  ⟨fun x => (openFibre_isEmpty c (E := R) (f := X.equation c) h).false
    ((principalAdicIso c R X.a).hom.hom.base x)⟩

/-- The constant pro-object associated to the actual localization. -/
@[expose] def analyticProObject := (ν_X _ (hA R)).obj (X.analyticObject c)

/-- The comparison of constant objects on the affine pro-étale site. -/
@[expose] def analyticProIso :
    X.analyticProObject c ≅ (affineProOpens c R).obj (X.principalFormalOpen c) :=
  (ν_X _ (hA R)).mapIso (X.analyticOpenIso c ≪≫ openObjectIso c (X.equation c))

/-- The étale localization transported to the generic fibre of the smooth model. -/
@[expose] def analyticModelIso :
    (baseChange (rig R) (hD R)).obj (X.analyticObject c) ≅
      (AOmega.sp (smoothModel c R)).obj (X.principalFormalOpen c) :=
  (baseChange (rig R) (hD R)).mapIso (X.analyticOpenIso c) ≪≫ modelEtaleIso c (X.equation c)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. On the smooth model the constant
localization represents the value of the formal specialization functor. -/
@[expose] def analyticFormalIso :
    (proChange (rig R) (hA R) (hD R)).obj (X.analyticProObject c) ≅
      (ν_formal (smoothModel c R)).obj (X.principalFormalOpen c) :=
  (proChange (rig R) (hA R) (hD R)).mapIso (X.analyticProIso c) ≪≫
    (affineProIso c R).app (X.principalFormalOpen c)

/-- Transporting the étale comparison by the constant embedding gives
the same identification as the comparison on all formal opens. -/
theorem analyticFormalIso_constant :
    (νChange (rig R) (hA R) (hD R)).hom.app (X.analyticObject c) ≫
      (ν_X _ (hD R)).map (X.analyticModelIso c).hom = (X.analyticFormalIso c).hom := by
  apply (cancel_epi (X.analyticFormalIso c).inv).mp
  exact constantUnique (hD R) (U := (AOmega.sp (smoothModel c R)).obj (X.principalFormalOpen c))
    (sp_unique c (E := R) (U := X.principalFormalOpen c)) _ _

theorem analytic_ident : affineGenericMap c X.ident.map = 𝟙 (affineGeneric c X.ring) := by
  rw [map_ident, affineGenericMap_id]

end Objects

namespace Over

variable {X : Piece R} {Y : Piece S} {Z : Piece T} {f : R ⟶ S} {g : S ⟶ T}

/-- The localized ring map gives a morphism over the given change of base. -/
theorem analytic_square (h : Over f X Y) :
    affineGenericMap c h.map ≫ affineGenericMap c X.base =
      affineGenericMap c Y.base ≫ affineGenericMap c f := by
  rw [← affineGenericMap_comp, h.square, affineGenericMap_comp]

theorem analytic_comp (h : Over f X Y) (k : Over g Y Z) :
    affineGenericMap c (h.comp k).map = affineGenericMap c k.map ≫ affineGenericMap c h.map := by
  rw [map_comp, affineGenericMap_comp]

/-- Restriction to the source piece, as an arrow into the analytic pullback. -/
@[expose] def analyticRestriction (h : Over f X Y) :
    Y.analyticObject c ⟶ (baseChange (affineGenericMap c f) (hA S)).obj (X.analyticObject c) :=
  homMk _ ((changeSquare (affineGenericMap c f) (hA S) (X.analyticObject c)).lift_fst
    (affineGenericMap c Y.base) (affineGenericMap c h.map) (h.analytic_square c).symm)

/-- Projection recovers the actual map of localized affines. -/
theorem analyticRestriction_proj (h : Over f X Y) :
    (toAdic _).map (h.analyticRestriction c) ≫
      proj (affineGenericMap c f) (hA S) (X.analyticObject c) = affineGenericMap c h.map :=
  (changeSquare (affineGenericMap c f) (hA S) (X.analyticObject c)).lift_snd _ _ _

/-- There is at most one arrow into the pullback of the open localization. -/
theorem analyticRestriction_unique {V : AnalyticEtale (affineGeneric c S)}
    (a b : V ⟶ (baseChange (affineGenericMap c f) (hA S)).obj (X.analyticObject c)) :
    a = b := by
  have : PreAdicSpace.IsOpenImmersion (X.analyticObject c).π.hom :=
    isOpenImmersion_toAway c R X.a
  have : Mono ((baseChange (affineGenericMap c f) (hA S)).obj (X.analyticObject c)).π :=
    (changeSquare (affineGenericMap c f) (hA S) (X.analyticObject c)).mono_fst_of_mono
  apply (toAdic _).map_injective
  exact (cancel_mono _).mp ((AnalyticEtale.w a).trans (AnalyticEtale.w b).symm)

/-- The lift of a composite agrees with the two successive pullback arrows. -/
theorem analyticRestriction_comp (h : Over f X Y) (k : Over g Y Z) :
    k.analyticRestriction c ≫
      (baseChange (affineGenericMap c g) (hA T)).map (h.analyticRestriction c) ≫
      (baseChangeComp (affineGenericMap c f) (affineGenericMap c g) (hA S) (hA T) ≪≫
        eqToIso (congrArg (fun m => baseChange m (hA T))
          (affineGenericMap_comp c f g).symm)).hom.app (X.analyticObject c) =
        (h.comp k).analyticRestriction c :=
  analyticRestriction_unique c _ _

/-- Transport of restriction along the constant embedding. -/
@[expose] def analyticProRestriction (h : Over f X Y) :
    Y.analyticProObject c ⟶
      (proChange (affineGenericMap c f) (hA R) (hA S)).obj (X.analyticProObject c) :=
  (ν_X _ (hA S)).map (h.analyticRestriction c) ≫
    (νChange (affineGenericMap c f) (hA R) (hA S)).inv.app (X.analyticObject c)

/-- Successive restrictions of constant pro-objects agree with restriction
along the composite, via the site comparison for iterated base change. -/
theorem analyticProRestriction_comp (h : Over f X Y) (k : Over g Y Z) :
    k.analyticProRestriction c ≫
      (proChange (affineGenericMap c g) (hA S) (hA T)).map (h.analyticProRestriction c) ≫
      (proChangeOf (affineGenericMap c f) (affineGenericMap c g) (affineGenericMap c (f ≫ g))
        (hA R) (hA S) (hA T) (affineGenericMap_comp c f g).symm).hom.app (X.analyticProObject c) =
        (h.comp k).analyticProRestriction c := by
  apply (cancel_mono ((νChange (affineGenericMap c (f ≫ g)) (hA R) (hA T)).app
    (X.analyticObject c)).hom).mp
  exact constantUnique (hA T) (U := Z.analyticObject c)
    (analyticRestriction_unique c (X := X) (f := f ≫ g)) _ _

end Over

section Specialization

variable (f : R ⟶ S)

local notation "r" => affineGenericMap c f
local notation "n" => smoothFormalMap c f
local notation "pull" => formalOpenMap (smoothModelMap c f) (smoothModelMap_over c f)

/-- The square of pullback functors induced by naturality of the rigid comparison. -/
@[expose] def analyticChangeIso :
    baseChange r (hA S) ⋙ baseChange (rig S) (hD S) ≅
      baseChange (rig R) (hD R) ⋙ baseChange n (hD S) :=
  baseChangeComp r (rig S) (hA S) (hD S) ≪≫
    eqToIso (congrArg (fun m => baseChange m (hD S)) (smoothModelRigidIso_natural c f).symm) ≪≫
    (baseChangeComp (rig R) n (hD R) (hD S)).symm

/-- The same square on pro-étale objects, using the comparison of iterated pullbacks. -/
@[expose] def analyticProChangeIso :
    proChange r (hA R) (hA S) ⋙ proChange (rig S) (hA S) (hD S) ≅
      proChange (rig R) (hA R) (hD R) ⋙ proChange n (hD R) (hD S) :=
  proChangeComp r (rig S) (hA R) (hA S) (hD S) ≪≫
    (proChangeOf (rig R) n (rig S ≫ r) (hA R) (hD R) (hD S)
      (smoothModelRigidIso_natural c f)).symm

variable {f} {X : Piece R} {Y : Piece S}

/-- Transporting the lift to the smooth model and specializing gives the
arrow of the formal inclusion into the inverse image open. -/
theorem Over.analyticRestriction_sp (h : Over f X Y)
    (i : Y.principalFormalOpen c ⟶ (pull).obj (X.principalFormalOpen c)) :
    (baseChange (rig S) (hD S)).map (h.analyticRestriction c) ≫
      (analyticChangeIso c f).hom.app (X.analyticObject c) ≫
      (baseChange n (hD S)).map (X.analyticModelIso c).hom ≫
      (formalMap_spChange (smoothModel c S) (smoothModel c R)
        (smoothModelMap c f) (smoothModelMap_over c f)).hom.app (X.principalFormalOpen c) =
    (Y.analyticModelIso c).hom ≫ (AOmega.sp (smoothModel c S)).map i :=
  sp_unique c (E := S) (U := (pull).obj (X.principalFormalOpen c)) _ _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The pro-étale arrow obtained
from the localized map agrees with restriction via formal specialization. -/
theorem Over.analyticProRestriction_formal (h : Over f X Y)
    (i : Y.principalFormalOpen c ⟶ (pull).obj (X.principalFormalOpen c)) :
    (proChange (rig S) (hA S) (hD S)).map (h.analyticProRestriction c) ≫
      (analyticProChangeIso c f).hom.app (X.analyticProObject c) ≫
      (proChange n (hD R) (hD S)).map (X.analyticFormalIso c).hom ≫
      (formalMap_νChange (smoothModel c S) (smoothModel c R)
        (smoothModelMap c f) (smoothModelMap_over c f)).hom.app (X.principalFormalOpen c) =
    (Y.analyticFormalIso c).hom ≫ (ν_formal (smoothModel c S)).map i := by
  apply (cancel_epi (Y.analyticFormalIso c).inv).mp
  exact constantUnique (hD S) (U := (AOmega.sp (smoothModel c S)).obj (Y.principalFormalOpen c))
    (sp_unique c (E := S) (U := (pull).obj (X.principalFormalOpen c))) _ _

end Specialization
end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
