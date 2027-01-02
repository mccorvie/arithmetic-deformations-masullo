module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Lifting

/-!
# Surjectivity of the transfinite tower projection

Paper: Complete I.3.5.3.1, pp. 102–103. Only the ordinary fibre-product lifting theorem is used for successor steps. At limit stages the presheaf argument handles arbitrary small ordinals, with no countability hypothesis.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale MorphismProperty

variable {C : Type 1} [Category.{0} C] (S : Data C)
local notation "Sites" => ObjectProperty.FullSubcategory (objects S)

local notation "Ξ" => unopUnop C ⋙ points S
local notation "pts" => Pro.space S.space ⋙ forget TopCat
local notation "D₀" X:max => Pro.diagram S.space X ⋙ forget TopCat
local notation "L₀" X:max => Pro.stages X


theorem const_transition_surjective {A B : C} {d : A ⟶ B} (h : S.transition d) :
    Function.Surjective ((proPoints S).map ((ν S).map d)) := by
  let e := νPoints S
  intro y
  obtain ⟨x, hx⟩ := (S.covering_iff _).mp h.2 (e.hom.app B y)
  refine ⟨e.inv.app A x, ?_⟩
  have h₁ := e.inv.naturality_apply d x
  have h₂ := ConcreteCategory.congr_hom (e.hom_inv_id_app B) y
  exact h₁.symm.trans ((congrArg (e.inv.app B) hx).trans h₂)

variable [HasFiniteLimits C]

theorem step_surjective (G : FibreProducts S) {X Y : Pro C} {f : X ⟶ Y}
    (h : Relative S.transition f) (hY : objects S Y) :
    Function.Surjective ((pts).map f) := by
  obtain ⟨A, B, d, a, b, hd, sq⟩ := (relative_iff S.transition f).mp h
  intro y
  let V : Sites := ⟨Y, hY⟩
  let r : V ⟶ (ν S).obj B := ObjectProperty.homMk b
  let t := (ν S).map d
  obtain ⟨x, hx⟩ := const_transition_surjective S hd ((proPoints S).map r y)
  obtain ⟨z, -, hz⟩ := G.lift t r (const_isProEtale S (S.finite_le d hd.1)) x y hx
  let m := sq.lift (pullback.fst t.hom r.hom) (pullback.snd t.hom r.hom)
    (pullback.condition (f := t.hom) (g := r.hom))
  refine ⟨(pts).map m z, ?_⟩
  have he : m ≫ f = pullback.snd t.hom r.hom := sq.lift_snd _ _ _
  rw [← Functor.map_comp_apply, he]
  exact hz

theorem block_surjective (G : FibreProducts S) {X Y : Ind Cᵒᵖ} {f : X ⟶ Y}
    (h : transfiniteCompositions.{0} (Tower.step S.transition.op) f)
    (hX : objects S (op X)) :
    Function.Surjective ((pts).map f.op) := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (transfiniteCompositions_iff _ _).mp h
  apply liftPoints_transfinite S t.toTransfiniteCompositionOfShape
  intro j hj
  apply step_surjective S G (t.map_mem j hj)
  have h₀ : objects S (op (t.F.obj ⊥)) :=
    G.closure.step S t.isoBot.inv.op (Tower.step_iso _ t.isoBot.inv) hX
  exact G.closure.mem S _ (finite_pro S (Tower.block (t.iic j))) h₀


private theorem blocks_surjective (G : FibreProducts S) {X Y : Ind Cᵒᵖ} {f : X ⟶ Y}
    (h : Tower.blocks (Tower.step S.transition.op) f) (hX : objects S (op X)) :
    Function.Surjective ((pts).map f.op) := by
  change (transfiniteCompositions.{0} (Tower.step S.transition.op)).multiplicativeClosure f at h
  induction h with
  | of f hf => exact block_surjective S G hf hX
  | id =>
    erw [op_id, CategoryTheory.Functor.map_id]
    exact Function.surjective_id
  | comp_of f g hf hg ih =>
    have hm := G.closure.mem S f.op (finite_pro S hf) hX
    erw [op_comp, CategoryTheory.Functor.map_comp]
    exact (ih hX).comp (block_surjective S G hg hm)

/-- Every finite étale tower in the site covers its base on points. -/
theorem tower_surjective (G : FibreProducts S) {U V : Sites} {t : V ⟶ U}
    (h : FiniteEtaleTower S t.hom) : Function.Surjective ((proPoints S).map t) :=
  blocks_surjective S G (f := t.hom.unop) h U.property

theorem tower_covers (G : FibreProducts S) {U V : Sites} {t : V ⟶ U}
    (h : FiniteEtaleTower S t.hom) (R : Sieve U) (ht : R t) :
    R ∈ ProEtaleSite S U :=
  (refinement S G R).mpr fun x =>
    ⟨V, t, ht, finite_pro S h, tower_surjective S G h x⟩


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
