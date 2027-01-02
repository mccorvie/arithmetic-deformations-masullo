module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumn

/-!
# Morphisms of the ambient simplicial diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the maps of the simplicial objects
associated to a commutative square of open immersions and verify their composition.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple DirectComparison.Refinement Masullo.Foundations.ChartSite
attribute [local instance] analyticPowerLimits analyticPowerPreserves

namespace Column
variable {c} {R S T : Space c}
  {X : Column c R} {Y : Column c S} {Z : Column c T}
  {f : S.space ⟶ R.space} {g : T.space ⟶ S.space}

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "m" v:max => affineGenericMap c v
local notation "j" U:max => Column.incl U
local notation "N" U:max => Column.chartNerve U
local notation "pc" v:max => proChange (m v) (hA _) (hA _)
local notation "F" U:max => Factor.frames (Column.factor U)
local notation "A" U:max => Factor.rings.obj (Column.factor U)

/-- A tuple selection whose two maps to the ambient space agree. -/
@[ext] structure Link (f : S.space ⟶ R.space) (X : Column c R) (Y : Column c S) where
  arrow : X.factor ⟶ Y.factor
  square : affineGenericMap c (Factor.rings.map arrow) ≫ X.incl = Y.incl ≫ f

namespace Link

/-- The map on the local rings. -/
@[expose] def map (h : Link f X Y) : A X ⟶ A Y := Factor.rings.map h.arrow

theorem carries (h : Link f X Y) : Carries c h.map (F X) (F Y) ⊥ ⊥ :=
  (Factor.selected h.arrow).carriesBottom c

/-- Geometric base change and change of marking on every power. -/
@[expose] def change (h : Link f X Y) :
    N Y ⟶ N X ⋙ proChange f R.analytic S.analytic :=
  proPostMateSimplicial (j X) (j Y) f (m h.map) R.analytic S.analytic h.square
    (NatTrans.leftOp (analyticDiagram c h.map (F X) (F Y) ⊥ ⊥ h.carries))

theorem change_app (h : Link f X Y) (n : SimplexCategoryᵒᵖ) :
    h.change.app n = proPostMate (j X) (j Y) f (m h.map) R.analytic S.analytic h.square
      (analyticPower c h.map (F X) (F Y) ⊥ ⊥ h.carries n.unop.len) :=
  proPostMateSimplicial_apply _ _ _ _ _ _ _ _ _

/-- Restriction when the ambient space does not change. -/
@[expose] def restrict {U : Column c R} (h : Link (𝟙 R.space) X U) : N U ⟶ N X :=
  proPostMatePlainSimplicial (j X) (j U) (𝟙 R.space) (m h.map) R.analytic
    rfl h.square (NatTrans.leftOp (analyticDiagram c h.map (F X) (F U) ⊥ ⊥ h.carries))

theorem restrict_app {U : Column c R} (h : Link (𝟙 R.space) X U) (n : SimplexCategoryᵒᵖ) :
    h.restrict.app n =
      h.change.app n ≫ (proIdentityAt (𝟙 R.space) R.analytic rfl ((N X).obj n)).hom := by
  rw [change_app]
  unfold restrict
  erw [proPostMatePlainSimplicial_apply]
  exact proPostMatePlain_def _ _ _ _ _ _ _ _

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

section Local

private theorem power_comp (h : Link f X Y) (k : Link g Y Z)
    (l : A X ⟶ A Z) (e : h.map ≫ k.map = l)
    (hl : Carries c l (F X) (F Z) ⊥ ⊥) (n : ℕ) :
    analyticPower c k.map (F Y) (F Z) ⊥ ⊥ (k.carries) n ≫
      (pc k.map).map (analyticPower c h.map (F X) (F Y) ⊥ ⊥ (h.carries) n) ≫
      (proComposition (m h.map) (m k.map) (m l) (hA (A X)) (hA (A Y)) (hA (A Z))
        (by rw [← e, affineGenericMap_comp])).hom.app
          (periodFibrePowers c (F X) ⊥ n).Z =
      analyticPower c l (F X) (F Z) ⊥ ⊥ hl n := by
  subst l
  exact analyticPower_comp_proComposition c h.map k.map (F X) (F Y) (F Z) ⊥ ⊥ ⊥
    (h.carries) (k.carries) n

private theorem power_refl {E : smoothZ.FullSubcategory} (Fr : VerySmallFrame E.obj)
    (s : Set.Ici (Fr.completedUnits (.period c))) (n : ℕ) :
    analyticPower c (𝟙 E) Fr Fr s s (Carries.refl c Fr s) n =
      (proIdentityAt (m (𝟙 E)) (hA E) (affineGenericMap_id c E)
        (periodFibrePowers c Fr s n).Z).inv :=
  at_inv _ _ (affineGenericMap_id c E) (periodFibrePowers c Fr s n).Z
    (analyticPower c (𝟙 E) Fr Fr s s (Carries.refl c Fr s) n)
    (analyticPower_id_proChangeIdOf c Fr s n)

private theorem power_id {E : smoothZ.FullSubcategory} (Fr : VerySmallFrame E.obj)
    (s : Set.Ici (Fr.completedUnits (.period c))) (l : E ⟶ E) (e : l = 𝟙 E)
    (hl : Carries c l Fr Fr s s) (n : ℕ) :
    analyticPower c l Fr Fr s s hl n =
      (proIdentityAt (m l) (hA E) (by rw [e, affineGenericMap_id])
        (periodFibrePowers c Fr s n).Z).inv := by
  subst l
  exact power_refl Fr s n

end Local

theorem change_comp (h : Link f X Y) (k : Link g Y Z) {t : T.space ⟶ R.space}
    (e : g ≫ f = t) (u : Link t X Z) (d : h.arrow ≫ k.arrow = u.arrow) (n : SimplexCategoryᵒᵖ) :
    k.change.app n ≫ (proChange g S.analytic T.analytic).map (h.change.app n) ≫
      (proComposition f g t R.analytic S.analytic T.analytic e).hom.app ((N X).obj n) =
        u.change.app n := by
  have a : h.map ≫ k.map = u.map :=
    (Factor.rings.map_comp _ _).symm.trans (congrArg Factor.rings.map d)
  rw [change_app, change_app, change_app]
  exact proPostMate_comp_of_eq (j X) (j Y) f (m h.map) (j Z) g (m k.map)
    t (m u.map) R.analytic S.analytic T.analytic h.square k.square
    e (by rw [← a, affineGenericMap_comp]) u.square
    _ _ _ (power_comp h k u.map a u.carries n.unop.len)

theorem restrict_id (h : Link (𝟙 R.space) X X) (e : h.arrow = 𝟙 X.factor) :
    h.restrict = 𝟙 (N X) := by
  have he : h.map = 𝟙 (A X) := (congrArg Factor.rings.map e).trans (Factor.rings.map_id _)
  apply NatTrans.ext
  funext n
  erw [restrict_app, change_app, power_id (F X) ⊥ h.map he,
    proPostMate_id (j X) (𝟙 R.space) R.analytic (m h.map) rfl, Iso.inv_hom_id]
  rfl

theorem change_before {U : Column c R} (h : Link (𝟙 R.space) U X) (k : Link f X Y)
    (u : Link f U Y) (d : h.arrow ≫ k.arrow = u.arrow) (n : SimplexCategoryᵒᵖ) :
    k.change.app n ≫ (proChange f R.analytic S.analytic).map (h.restrict.app n) =
      u.change.app n := by
  have e := change_comp h k (Category.comp_id f) u d n
  erw [left_unit _ _ _ _ rfl] at e
  rw [restrict_app, (proChange f R.analytic S.analytic).map_comp]
  exact e

theorem change_after {U : Column c S} (h : Link f X Y) (k : Link (𝟙 S.space) Y U)
    (u : Link f X U) (d : h.arrow ≫ k.arrow = u.arrow) (n : SimplexCategoryᵒᵖ) :
    k.restrict.app n ≫ h.change.app n = u.change.app n := by
  have e := change_comp h k (Category.id_comp f) u d n
  erw [right_unit _ _ _ _ rfl] at e
  erw [restrict_app, Category.assoc, ← proIdentityAt_natural]
  exact e

theorem restrict_comp {U W : Column c R} (h : Link (𝟙 R.space) X U)
    (k : Link (𝟙 R.space) U W) (u : Link (𝟙 R.space) X W)
    (d : h.arrow ≫ k.arrow = u.arrow) : k.restrict ≫ h.restrict = u.restrict := by
  apply NatTrans.ext
  funext n
  rw [NatTrans.comp_app, restrict_app h, ← Category.assoc, change_after h k u d, restrict_app]

end Link
end Column

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
