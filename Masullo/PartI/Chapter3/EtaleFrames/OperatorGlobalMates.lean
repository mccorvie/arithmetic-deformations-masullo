module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPostMates
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTowerPost
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlasOpens

/-!
# Changes of the Kummer nerve on a principal open

Paper: Complete I.3.5.3.1, pp. 102–103. The map on each localized tower is
transported to a map over the ambient base by the adjunction for the open
immersion. For restrictions in the same affine we remove the identity pullback.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Piece.Over

open CategoryTheory Opposite TauCeti AnalyticSite ProEtale affineGeneric
open DirectComparison.Refinement Masullo.Foundations.ChartSite
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic analyticPowerLimits analyticPowerPreserves

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {R S T : smoothZ.FullSubcategory} {X : Piece R} {Y : Piece S} {Z : Piece T}
  {f : R ⟶ S} {g : S ⟶ T}

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "m" f:max => affineGenericMap c f
local notation "pc" f:max => proChange (m f) (hA _) (hA _)
local notation "j" U:max => m (Piece.base U)
local notation "N" U:max => Piece.chartNerve c U ⊥

local instance postImmersion (X : Piece R) :
    PreAdicSpace.IsOpenImmersion (j X).hom := isOpenImmersion_toAway c R X.a

/-- Bottom markings are preserved by any restriction of pieces. -/
theorem carriesBottom (h : Over f X Y) : Carries c h.map X.frame Y.frame ⊥ ⊥ :=
  FramedDiagram.carries c _ _ _ h.images

/-- The simplicial map between the two ambient pro-étale diagrams. -/
@[expose] def nerveChange (h : Over f X Y) : N Y ⟶ N X ⋙ pc f :=
  proPostMateSimplicial (j X) (j Y) (m f) (m h.map) (hA R) (hA S) (h.analytic_square c)
    (NatTrans.leftOp (analyticDiagram c h.map X.frame Y.frame ⊥ ⊥ (h.carriesBottom c)))

theorem nerveChange_app (h : Over f X Y) (n : SimplexCategoryᵒᵖ) :
    (h.nerveChange c).app n =
      proPostMate (j X) (j Y) (m f) (m h.map) (hA R) (hA S) (h.analytic_square c)
        (analyticPower c h.map X.frame Y.frame ⊥ ⊥ (h.carriesBottom c) n.unop.len) :=
  proPostMateSimplicial_apply _ _ _ _ _ _ _ _ _

section

variable {B D : AdicSpace.{0}} (a : B ⟶ B) (b : D ⟶ B)

private theorem at_inv (hB : B.IsLocallyNoetherianAnalytic) (ha : a = 𝟙 B)
    (U : AnalyticProEtale B hB)
    (q : U ⟶ (proChange a hB hB).obj U)
    (h : q ≫ (proChangeIdOf a hB ha).hom.app U = 𝟙 U) :
    q = (proIdentityAt a hB ha U).inv := by
  rw [proIdentityAt_def]
  exact (Iso.comp_hom_eq_id _).mp h

private theorem left_unit (hB : B.IsLocallyNoetherianAnalytic)
    (hD : D.IsLocallyNoetherianAnalytic) (ha : a = 𝟙 B) (e : b ≫ a = b)
    (U : AnalyticProEtale B hB) :
    (proComposition a b b hB hB hD e).hom.app U =
      (proChange b hB hD).map (proIdentityAt a hB ha U).hom := by
  rw [proComposition_left b a hB hD ha e, proIdentityAt_def]
  exact Category.comp_id _

private theorem right_unit (hB : B.IsLocallyNoetherianAnalytic)
    (hD : D.IsLocallyNoetherianAnalytic) (d : D ⟶ D) (hd : d = 𝟙 D) (e : d ≫ b = b)
    (U : AnalyticProEtale B hB) :
    (proComposition b d b hB hD hD e).hom.app U =
      (proIdentityAt d hD hd ((proChange b hB hD).obj U)).hom := by
  rw [proComposition_right b d hB hD hd e, proIdentityAt_def]
  exact Category.comp_id _

end

/-- Ordinary restriction over an unchanged base. -/
@[expose] def nerveRestrict {U : Piece R} (h : Over (𝟙 R) X U) : N U ⟶ N X :=
  proPostMatePlainSimplicial (j X) (j U) (m (𝟙 R)) (m h.map) (hA R)
    (affineGenericMap_id c R) (h.analytic_square c)
    (NatTrans.leftOp (analyticDiagram c h.map X.frame U.frame ⊥ ⊥ (h.carriesBottom c)))

theorem nerveRestrict_app {U : Piece R} (h : Over (𝟙 R) X U) (n : SimplexCategoryᵒᵖ) :
    (h.nerveRestrict c).app n =
      (h.nerveChange c).app n ≫
        (proIdentityAt (m (𝟙 R)) (hA R) (affineGenericMap_id c R) ((N X).obj n)).hom := by
  rw [nerveChange_app]
  unfold nerveRestrict
  erw [proPostMatePlainSimplicial_apply]
  exact proPostMatePlain_def _ _ _ _ _ _ _ _

section Local

private theorem power_comp (h : Over f X Y) (k : Over g Y Z)
    (l : X.ring ⟶ Z.ring) (e : h.map ≫ k.map = l)
    (hl : Carries c l X.frame Z.frame ⊥ ⊥) (n : ℕ) :
    analyticPower c k.map Y.frame Z.frame ⊥ ⊥ (k.carriesBottom c) n ≫
      (pc k.map).map (analyticPower c h.map X.frame Y.frame ⊥ ⊥ (h.carriesBottom c) n) ≫
      (proComposition (m h.map) (m k.map) (m l) (hA X.ring) (hA Y.ring) (hA Z.ring)
        (by rw [← e, affineGenericMap_comp])).hom.app
          (periodFibrePowers c X.frame ⊥ n).Z =
      analyticPower c l X.frame Z.frame ⊥ ⊥ hl n := by
  subst l
  exact analyticPower_comp_proComposition c h.map k.map X.frame Y.frame Z.frame ⊥ ⊥ ⊥
    (h.carriesBottom c) (k.carriesBottom c) n

private theorem power_refl {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) (n : ℕ) :
    analyticPower c (𝟙 E) F F s s (Carries.refl c F s) n =
      (proIdentityAt (m (𝟙 E)) (hA E) (affineGenericMap_id c E)
        (periodFibrePowers c F s n).Z).inv :=
  at_inv _ _ (affineGenericMap_id c E) (periodFibrePowers c F s n).Z
    (analyticPower c (𝟙 E) F F s s (Carries.refl c F s) n)
    (analyticPower_id_proChangeIdOf c F s n)

private theorem power_id {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c))) (l : E ⟶ E) (e : l = 𝟙 E)
    (hl : Carries c l F F s s) (n : ℕ) :
    analyticPower c l F F s s hl n =
      (proIdentityAt (m l) (hA E) (by rw [e, affineGenericMap_id])
        (periodFibrePowers c F s n).Z).inv := by
  subst l
  exact power_refl c F s n

end Local

/-- Composition includes the specified comparison of successive site changes. -/
theorem nerveChange_comp (h : Over f X Y) (k : Over g Y Z) {t : R ⟶ T}
    (e : f ≫ g = t) (u : Over t X Z) (n : SimplexCategoryᵒᵖ) :
    (k.nerveChange c).app n ≫ (pc g).map ((h.nerveChange c).app n) ≫
      (proComposition (m f) (m g) (m t) (hA R) (hA S) (hA T)
        (by rw [← e, affineGenericMap_comp])).hom.app ((N X).obj n) =
        (u.nerveChange c).app n := by
  subst t
  rw [nerveChange_app, nerveChange_app, nerveChange_app]
  exact proPostMate_comp_of_eq (j X) (j Y) (m f) (m h.map) (j Z) (m g) (m k.map)
    (m (f ≫ g)) (m u.map) (hA R) (hA S) (hA T) (h.analytic_square c) (k.analytic_square c)
    (affineGenericMap_comp c f g).symm (h.analytic_comp c k).symm (u.analytic_square c)
    _ _ _ (power_comp c h k u.map (h.map_comp k).symm (u.carriesBottom c) n.unop.len)

theorem nerveRestrict_id (X : Piece R) :
    X.ident.nerveRestrict c = 𝟙 (N X) := by
  apply NatTrans.ext
  funext n
  erw [nerveRestrict_app, nerveChange_app, power_id c X.frame ⊥ X.ident.map X.map_ident,
    proPostMate_id (j X) (m (𝟙 R)) (hA R) (m X.ident.map) (affineGenericMap_id c R),
    Iso.inv_hom_id]
  rfl

/-- Restrict in the source before changing the base. -/
theorem nerveChange_before {U : Piece R} (h : Over (𝟙 R) U X) (k : Over f X Y)
    (n : SimplexCategoryᵒᵖ) :
    (k.nerveChange c).app n ≫ (pc f).map ((h.nerveRestrict c).app n) =
      ((h.before k).nerveChange c).app n := by
  have e := nerveChange_comp c h k (Category.id_comp f) (h.before k) n
  erw [left_unit _ _ _ _ (affineGenericMap_id c R)] at e
  rw [nerveRestrict_app, (pc f).map_comp]
  exact e

/-- Restrict in the target after changing the base. -/
theorem nerveChange_after {U : Piece S} (h : Over f X Y) (k : Over (𝟙 S) Y U)
    (n : SimplexCategoryᵒᵖ) :
    (k.nerveRestrict c).app n ≫ (h.nerveChange c).app n =
      ((h.after k).nerveChange c).app n := by
  have e := nerveChange_comp c h k (Category.comp_id f) (h.after k) n
  erw [right_unit _ _ _ _ (affineGenericMap_id c S)] at e
  erw [nerveRestrict_app, Category.assoc, ← proIdentityAt_natural]
  exact e

theorem nerveRestrict_comp {U W : Piece R} (h : Over (𝟙 R) X U) (k : Over (𝟙 R) U W) :
    k.nerveRestrict c ≫ h.nerveRestrict c = (h.after k).nerveRestrict c := by
  apply NatTrans.ext
  funext n
  rw [NatTrans.comp_app, nerveRestrict_app c h, ← Category.assoc, nerveChange_after,
    nerveRestrict_app]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Piece.Over
