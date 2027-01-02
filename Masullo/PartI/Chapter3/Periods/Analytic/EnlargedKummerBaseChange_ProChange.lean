module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ChangePowers

/-!
# A map of pro-objects on every geometric power

Paper: Complete I.3.5.3.1–2, pp. 102–104. The finite maps induce
maps of the actual pro-objects. Every vertex selection commutes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.BasePowers

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    [HasFiniteLimits C] [HasFiniteLimits B] {S : Data C} {S' : Data B}
    {X : C} {X' : B} {Y : (objects S).FullSubcategory} {Y' : (objects S').FullSubcategory}
    {f : Y ⟶ (ν S).obj X} {f' : Y' ⟶ (ν S').obj X'}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F}
    {V' : Stages Y'.obj ℕᵒᵖ} {a' : V'.F ⟶ (baseStages X').F}
    {k l : ℕ}
    (F : C ⥤ B) [PreservesFiniteLimits F] (τ : V'.F ⟶ V.F ⋙ F)


variable (P : PowerPresentation S f V a k) (P' : PowerPresentation S' f' V' a' k)

/-- The map into the geometric power after change of base. -/
def geometric : P'.Z.obj ⟶ (Pro.map F).obj P.Z.obj :=
  (mappedStages F P.W).lim.lift
    (Cone.mk _ (P'.W.π ≫ Functor.whiskerRight (stages F τ P P') (constPro B)))

theorem geometric_rep :
    P'.W.Represents (mappedStages F P.W) (geometric F τ P P') (stages F τ P P') :=
  fun i => (mappedStages F P.W).lim.fac
    (Cone.mk _ (P'.W.π ≫ Functor.whiskerRight (stages F τ P P') (constPro B))) i

theorem geometric_select (Q : PowerPresentation S f V a l) (Q' : PowerPresentation S' f' V' a' l)
    (σ : Fin (k+1) → Fin (l+1)) :
    (P'.select Q' σ).hom ≫ geometric F τ P P' =
      geometric F τ Q Q' ≫ (Pro.map F).map (P.select Q σ).hom := by
  apply (mappedStages F P.W).lim.hom_ext
  intro i
  have he := mappedRepresents F (P.represents_select Q σ)
  rw [Category.assoc, geometric_rep, ← Category.assoc, PowerPresentation.represents_select,
    Category.assoc, ← Functor.map_comp, Category.assoc (geometric F τ Q Q'),
    he i, ← Category.assoc, geometric_rep, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun v => Q'.W.π.app i ≫ (constPro B).map v)
    (NatTrans.congr_app (stages_select F τ P P' Q Q' σ) i)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.BasePowers
