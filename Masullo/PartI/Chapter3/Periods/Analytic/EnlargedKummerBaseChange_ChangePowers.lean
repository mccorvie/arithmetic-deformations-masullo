module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementStages
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms

/-!
# Refining Čech powers after a left exact change of base

Paper: Complete I.3.5.3.1–2, pp. 102–104. Pullback of the first
tower is followed by a refinement on a common index category.
All finite powers and all changes of the vertex set are included.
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

theorem mappedPower {T Z : C} {p : Fin (k+1) → (T ⟶ Z)} (h : IsPower p) :
    IsPower (fun i => F.map (p i)) := by
  let c : Fan (fun _ : Fin (k+1) => Z) := Fan.mk T p
  have hc : IsLimit c :=
    Fan.IsLimit.mk c (fun s => (h s.pt s.proj).choose)
      (fun s => (h s.pt s.proj).choose_spec.1)
      (fun s => (h s.pt s.proj).choose_spec.2)
  let hc' := isLimitFanMkObjOfIsLimit F (fun _ : Fin (k+1) => Z) p hc
  intro W u
  let s : Fan (fun _ : Fin (k+1) => F.obj Z) := Fan.mk W u
  exact ⟨hc'.lift s, fun i => hc'.fac s ⟨i⟩,
    fun v hv => Fan.IsLimit.hom_ext hc' _ _ fun i => (hv i).trans (hc'.fac s ⟨i⟩).symm⟩

variable (P : PowerPresentation S f V a k) (P' : PowerPresentation S' f' V' a' k)

/-- The map on one finite power over the changed base. -/
def finite (i : ℕᵒᵖ) : P'.W.F.obj i ⟶ F.obj (P.W.F.obj i) :=
  (mappedPower F (P.finitePower i) _ (fun t => (P'.leg t).app i ≫ τ.app i)).choose

theorem finite_leg (i : ℕᵒᵖ) (t : Fin (k+1)) :
    finite F τ P P' i ≫ F.map ((P.leg t).app i) = (P'.leg t).app i ≫ τ.app i :=
  (mappedPower F (P.finitePower i) _ (fun u => (P'.leg u).app i ≫ τ.app i)).choose_spec.1 t

/-- The whole system of finite powers. -/
@[expose] def stages : P'.W.F ⟶ P.W.F ⋙ F where
  app := finite F τ P P'
  naturality i j g := by
    apply (mappedPower F (P.finitePower j)).ext
    intro t
    dsimp only [Functor.comp_map]
    rw [Category.assoc, finite_leg, ← Category.assoc, (P'.leg t).naturality, Category.assoc,
      τ.naturality, Category.assoc (finite F τ P P' i), ← F.map_comp, (P.leg t).naturality,
      F.map_comp, ← Category.assoc (finite F τ P P' i), finite_leg]
    exact (Category.assoc ((P'.leg t).app i) (τ.app i) (F.map (V.F.map g))).symm

theorem stages_leg (i : ℕᵒᵖ) (t : Fin (k+1)) :
    (stages F τ P P').app i ≫ F.map ((P.leg t).app i) = (P'.leg t).app i ≫ τ.app i :=
  finite_leg F τ P P' i t

theorem stages_select (Q : PowerPresentation S f V a l) (Q' : PowerPresentation S' f' V' a' l)
    (σ : Fin (k+1) → Fin (l+1)) :
    P'.selectStages Q' σ ≫ stages F τ P P' =
      stages F τ Q Q' ≫ Functor.whiskerRight (P.selectStages Q σ) F := by
  apply NatTrans.ext
  funext i
  apply (mappedPower F (P.finitePower i)).ext
  intro t
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, PowerPresentation.selectStages]
  rw [Category.assoc, stages_leg, ← Category.assoc, PowerPresentation.pick_leg,
    Category.assoc, ← F.map_comp, PowerPresentation.pick_leg, stages_leg]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.BasePowers
