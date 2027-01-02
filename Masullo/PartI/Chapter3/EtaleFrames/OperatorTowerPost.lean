module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorProComposition
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTowerComposition

/-!
# Base change on Kummer powers and principal pieces

Paper: Complete I.3.5.3.1, pp. 102–103. For functoriality of the period comparison,
identify the maps on towers with the site comparisons before passing to sections.
The identity is determined by the projections to the ordinary stages. On principal
pieces, uniqueness of arrows into a pulled-back open suffices for both laws.
-/

public section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite AnalyticEtale FormalLeg.PushComposition DirectComparison.Refinement
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Comparisons

variable {X Y Z : AdicSpace.{0}}

private theorem chartComposition_eq_towerBaseComp (m : Y ⟶ X) (n : Z ⟶ Y) (r : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (e : n ≫ m = r) :
    chartComposition m n r hY hZ e = towerBaseComp m n r hY hZ e := by
  subst r
  exact Iso.ext (Category.comp_id _)

private theorem towerBaseId_eq_chartIdentity (hX : X.IsLocallyNoetherianAnalytic) :
    towerBaseId (𝟙 X) hX rfl = (chartIdentity hX).hom := by
  apply NatTrans.ext
  funext W
  apply (toAdic X).map_injective
  rfl

private theorem literalId_rep (hX : X.IsLocallyNoetherianAnalytic)
    (V : AnalyticProEtale X hX) (A : Stages V.obj ℕᵒᵖ) :
    (mappedStages (baseChange (𝟙 X) hX) A).Represents A ((proChangeId hX).hom.app V).hom
      (Functor.whiskerLeft A.F (chartIdentity hX).hom) := by
  intro i
  let a : V ⟶ (ν_X X hX).obj (A.F.obj i) := ObjectProperty.homMk (A.π.app i)
  exact congrArg InducedCategory.Hom.hom (proChangeId_stage hX a)

private theorem identity_rep (hX : X.IsLocallyNoetherianAnalytic)
    (V : AnalyticProEtale X hX) (A : Stages V.obj ℕᵒᵖ) :
    (mappedStages (baseChange (𝟙 X) hX) A).Represents A
      ((proChangeIdOf (𝟙 X) hX rfl).hom.app V).hom
      (Functor.whiskerLeft A.F (towerBaseId (𝟙 X) hX rfl)) := by
  rw [proChangeIdOf_refl, towerBaseId_eq_chartIdentity]
  exact literalId_rep hX V A

private theorem transportFrom {α : Sort*} (b : α) (P : ∀ a, a = b → Prop)
    (h : P b rfl) (a : α) (e : a = b) : P a e := by
  subst a
  exact h

private theorem proChangeIdOf_rep (m : X ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (e : m = 𝟙 X) (V : AnalyticProEtale X hX) (A : Stages V.obj ℕᵒᵖ) :
    (mappedStages (baseChange m hX) A).Represents A ((proChangeIdOf m hX e).hom.app V).hom
      (Functor.whiskerLeft A.F (towerBaseId m hX e)) :=
  transportFrom (𝟙 X) (fun u hu =>
    (mappedStages (baseChange u hX) A).Represents A ((proChangeIdOf u hX hu).hom.app V).hom
      (Functor.whiskerLeft A.F (towerBaseId u hX hu))) (identity_rep hX V A) m e

end Comparisons

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E₁ E₂ : smoothZ.FullSubcategory}

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "m" f:max => affineGenericMap c f
local notation "unitIso" B:max => proChangeIdOf (m (𝟙 B)) (hA B) (affineGenericMap_id c B)

section Powers

attribute [local instance] analyticPowerLimits analyticPowerPreserves

variable (f : E ⟶ E₁) (g : E₁ ⟶ E₂)
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E₁.obj) (H : VerySmallFrame E₂.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "pc₂" => proChange (m g) (hA E₁) (hA E₂)
local notation "P" d:max => periodFibrePowers c F s d
local notation "κ" => proComposition (m f) (m g) (m (f ≫ g)) (hA E) (hA E₁) (hA E₂)
  (Eq.symm (affineGenericMap_comp c f g))
local notation "κπ" => proChangeOf (m f) (m g) (m (f ≫ g)) (hA E) (hA E₁) (hA E₂)
  (Eq.symm (affineGenericMap_comp c f g))

/-- Extending the ordinary comparison gives the forward map of the site isomorphism. -/
theorem towerProComp_eq_proComposition : towerProComp c f g = (κ).hom := by
  apply NatTrans.ext
  funext V
  apply InducedCategory.hom_ext
  rw [proComposition_apply, chartComposition_eq_towerBaseComp]
  rfl

/-- The projection on a power is the component of the site identity comparison. -/
theorem powerIdProjection_eq_proChangeIdOf (d : ℕ) :
    powerIdProjection c F s d = (unitIso E).hom.app (P d).Z := by
  apply InducedCategory.hom_ext
  have h := proChangeIdOf_rep (m (𝟙 E)) (hA E) (affineGenericMap_id c E) (P d).Z (P d).W
  have k := realizeStages_rep (Y := (P d).Z)
    (Y' := (proChange (m (𝟙 E)) (hA E) (hA E)).obj (P d).Z)
    (V := (P d).W) (V' := mappedStages (baseChange (m (𝟙 E)) (hA E)) (P d).W)
    (Functor.whiskerLeft (P d).W.F (towerBaseId (m (𝟙 E)) (hA E) (affineGenericMap_id c E)))
  exact (P d).W.lim.hom_ext fun i => (k i).trans (h i).symm

/-- The diagram projection is the opposite identity comparison at each Čech degree. -/
theorem diagramIdProjection_eq_proChangeIdOf :
    diagramIdProjection c F s =
      Functor.whiskerLeft (TiltedCech.periodDiagram c F s) (NatTrans.op (unitIso E).hom) := by
  apply NatTrans.ext
  funext i
  apply Quiver.Hom.unop_inj
  exact powerIdProjection_eq_proChangeIdOf c F s i.len

/-- The identity change of a power is cancelled by the site identity comparison. -/
theorem analyticPower_id_proChangeIdOf (d : ℕ) :
    analyticPower c (𝟙 E) F F s s (Carries.refl c F s) d ≫ (unitIso E).hom.app (P d).Z =
      𝟙 (P d).Z := by
  rw [← powerIdProjection_eq_proChangeIdOf, analyticPower_id]

/-- The site identity comparison cancels the identity change of the opposite Čech nerve. -/
theorem analyticDiagram_id_proChangeIdOf :
    Functor.whiskerLeft (TiltedCech.periodDiagram c F s) (NatTrans.op (unitIso E).hom) ≫
        analyticDiagram c (𝟙 E) F F s s (Carries.refl c F s) =
      𝟙 (TiltedCech.periodDiagram c F s) := by
  rw [← diagramIdProjection_eq_proChangeIdOf, analyticDiagram_id]

/-- Changes of powers compose via the site isomorphism extended from ordinary charts. -/
theorem analyticPower_comp_proComposition (h : Carries c f F G s t) (k : Carries c g G H t v)
    (d : ℕ) :
    analyticPower c g G H t v k d ≫ (pc₂).map (analyticPower c f F G s t h d) ≫
        (κ).hom.app (P d).Z =
      analyticPower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d := by
  rw [← towerProComp_eq_proComposition, analyticPower_comp_stages]

/-- Composition on the opposite Čech nerve via the same site isomorphism. -/
theorem analyticDiagram_comp_proComposition (h : Carries c f F G s t) (k : Carries c g G H t v) :
    (Functor.whiskerLeft (TiltedCech.periodDiagram c F s) (NatTrans.op (κ).hom) ≫
        Functor.whiskerRight (analyticDiagram c f F G s t h) (pc₂).op) ≫
      analyticDiagram c g G H t v k =
        analyticDiagram c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  rw [← towerProComp_eq_proComposition, analyticDiagram_comp_stages]

/-- The Witt comparison gives the same law on powers when it agrees with the chart extension. -/
theorem analyticPower_comp_proChangeOf (h : Carries c f F G s t) (k : Carries c g G H t v)
    (d : ℕ) (proChangeOf_eq : κπ = κ) :
    analyticPower c g G H t v k d ≫ (pc₂).map (analyticPower c f F G s t h d) ≫
        (κπ).hom.app (P d).Z =
      analyticPower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d := by
  rw [proChangeOf_eq, analyticPower_comp_proComposition]

/-- Transfer composition on the opposite Čech nerve along the specified comparison equality. -/
theorem analyticDiagram_comp_proChangeOf (h : Carries c f F G s t) (k : Carries c g G H t v)
    (proChangeOf_eq : κπ = κ) :
    (Functor.whiskerLeft (TiltedCech.periodDiagram c F s) (NatTrans.op (κπ).hom) ≫
        Functor.whiskerRight (analyticDiagram c f F G s t h) (pc₂).op) ≫
      analyticDiagram c g G H t v k =
        analyticDiagram c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  rw [proChangeOf_eq, analyticDiagram_comp_proComposition]

end Powers

namespace Principal.Piece.Over

variable {X : Piece E} {Y : Piece E₁} {Z : Piece E₂} {f : E ⟶ E₁} {g : E₁ ⟶ E₂}

section

private theorem constantHom_unique {A : AdicSpace.{0}} (hA₀ : A.IsLocallyNoetherianAnalytic)
    {U V : AnalyticEtale A} (uniq : ∀ a b : U ⟶ V, a = b)
    (a b : (ν_X A hA₀).obj U ⟶ (ν_X A hA₀).obj V) : a = b := by
  apply InducedCategory.hom_ext
  let φ := constProFullyFaithful (AnalyticEtale A)
  exact (φ.map_preimage a.hom).symm.trans
    ((congrArg (constPro _).map (uniq _ _)).trans (φ.map_preimage b.hom))

private theorem proRestriction_unique
    (a b : Y.analyticProObject c ⟶ (proChange (m f) (hA E) (hA E₁)).obj
      (X.analyticProObject c)) : a = b := by
  apply (cancel_mono (proConstant (m f) (hA E) (hA E₁) (X.analyticObject c)).hom).mp
  exact constantHom_unique (hA E₁) (U := Y.analyticObject c)
    (analyticRestriction_unique c (X := X) (f := f)) _ _

end

/-- Restrictions of principal pieces compose via the comparison extended from charts. -/
theorem analyticProRestriction_comp_proComposition (h : Over f X Y) (k : Over g Y Z) :
    k.analyticProRestriction c ≫
      (proChange (m g) (hA E₁) (hA E₂)).map (h.analyticProRestriction c) ≫
      (proComposition (m f) (m g) (m (f ≫ g)) (hA E) (hA E₁) (hA E₂)
        (affineGenericMap_comp c f g).symm).hom.app (X.analyticProObject c) =
        (h.comp k).analyticProRestriction c :=
  proRestriction_unique c (X := X) (Y := Z) (f := f ≫ g) _ _

/-- Restriction along the identity followed by the site projection fixes the piece. -/
theorem analyticProRestriction_id (X : Piece E) :
    X.ident.analyticProRestriction c ≫ (unitIso E).hom.app (X.analyticProObject c) =
      𝟙 (X.analyticProObject c) := by
  apply (Iso.comp_hom_eq_id ((unitIso E).app (X.analyticProObject c))).mpr
  exact proRestriction_unique c (X := X) (Y := X) (f := 𝟙 E) _ _

end Principal.Piece.Over

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
