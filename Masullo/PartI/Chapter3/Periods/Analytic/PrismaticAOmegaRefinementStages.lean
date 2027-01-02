module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Selection

/-!
# Change of tower on simultaneous powers

Paper: Complete I.3.5.3.1, p. 102. A map at every finite stage induces a morphism
on each power, with all its projections and changes of vertices.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
    {X : C} {Y Y' : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
    {f' : Y' ⟶ (ν S).obj X}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F}
    {V' : Stages Y'.obj ℕᵒᵖ} {a' : V'.F ⟶ (baseStages X).F}
    {k l : ℕ}

variable (τ : V'.F ⟶ V.F)

/-- The induced restriction on pro-objects, presented on the original index category. -/
def realizeStages : Y' ⟶ Y :=
  ObjectProperty.homMk (V.lim.lift
    (Cone.mk _ (V'.π ≫ Functor.whiskerRight τ (constPro C))))

theorem realizeStages_rep : V'.Represents V (realizeStages τ).hom τ :=
  fun i => V.lim.fac (Cone.mk _ (V'.π ≫ Functor.whiskerRight τ (constPro C))) i

variable (P : PowerPresentation S f V a k) (P' : PowerPresentation S f' V' a' k)

/-- The map between two simultaneous powers induced by the given map of finite stages. -/
def restrictFinite (i : ℕᵒᵖ) : P'.W.F.obj i ⟶ P.W.F.obj i :=
  (P.finitePower i _ (fun t => (P'.leg t).app i ≫ τ.app i)).choose

theorem restrictFinite_leg (i : ℕᵒᵖ) (t : Fin (k+1)) :
    restrictFinite τ P P' i ≫ (P.leg t).app i = (P'.leg t).app i ≫ τ.app i :=
  (P.finitePower i _ (fun u => (P'.leg u).app i ≫ τ.app i)).choose_spec.1 t

/-- Compatibility with every transition of the two towers. -/
@[expose] def restrictStages : P'.W.F ⟶ P.W.F where
  app := restrictFinite τ P P'
  naturality i j g := by
    apply (P.finitePower j).ext
    intro t
    rw [Category.assoc, restrictFinite_leg, ← Category.assoc, (P'.leg t).naturality,
      Category.assoc, τ.naturality, Category.assoc (restrictFinite τ P P' i), (P.leg t).naturality,
      ← Category.assoc (restrictFinite τ P P' i), restrictFinite_leg, Category.assoc]

theorem restrictStages_leg (i : ℕᵒᵖ) (t : Fin (k+1)) :
    (restrictStages τ P P').app i ≫ (P.leg t).app i = (P'.leg t).app i ≫ τ.app i :=
  restrictFinite_leg τ P P' i t

/-- The induced map on powers in the pro-étale site. -/
@[expose] def onPowers : P'.Z ⟶ P.Z :=
  realizeStages (V := P.W) (V' := P'.W) (restrictStages τ P P')

theorem onPowers_rep :
    P'.W.Represents P.W (onPowers τ P P').hom (restrictStages τ P P') :=
  realizeStages_rep _

theorem onPowers_proj (t : Fin (k+1)) :
    onPowers τ P P' ≫ P.proj t = P'.proj t ≫ realizeStages τ := by
  apply (objects S).ι.map_injective
  apply V.lim.hom_ext
  intro i
  change ((onPowers τ P P').hom ≫ (P.proj t).hom) ≫ V.π.app i =
    ((P'.proj t).hom ≫ (realizeStages τ).hom) ≫ V.π.app i
  rw [Category.assoc, P.represents, ← Category.assoc, onPowers_rep, Category.assoc,
    ← Functor.map_comp, Category.assoc (P'.proj t).hom, realizeStages_rep,
    ← Category.assoc, P'.represents, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun r => P'.W.π.app i ≫ (constPro C).map r) (restrictFinite_leg τ P P' i t)

theorem onPowers_select (Q : PowerPresentation S f V a l) (Q' : PowerPresentation S f' V' a' l)
    (σ : Fin (k+1) → Fin (l+1)) :
    P'.select Q' σ ≫ onPowers τ P P' = onPowers τ Q Q' ≫ P.select Q σ := by
  apply P.power.ext
  intro t
  rw [Category.assoc, onPowers_proj, ← Category.assoc, PowerPresentation.select_proj,
    Category.assoc, PowerPresentation.select_proj, onPowers_proj]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
