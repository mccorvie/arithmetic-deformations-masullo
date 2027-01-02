module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Towers

/-!
# Geometric points as morphisms of presheaves

Paper: Complete I.3.5.3.1, pp. 102–103. The actual functor of points of a pro-object is represented on the category of presheaves by the original functor of points. This turns lifting points through a tower into an extension problem.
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


/-- The family of components of a point, expressed on Yoneda arrows. -/
def stagesToPoint (X : Pro C) (x : (D₀ X).sections) :
    L₀ X ⟶ Ξ where
  app A := ↾fun v => x.val (op (CostructuredArrow.mk (yonedaEquiv.symm v)))
  naturality {A B} f := by
    ext v
    let a := CostructuredArrow.mk (yonedaEquiv.symm v)
    let b := CostructuredArrow.mk (yonedaEquiv.symm ((L₀ X).map f v))
    have he : yoneda.map f.unop ≫ a.hom = b.hom := by
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality']
      exact (congrArg ((L₀ X).map f) (yonedaEquiv.apply_symm_apply v)).trans
        (yonedaEquiv.apply_symm_apply _).symm
    let t : b ⟶ a := CostructuredArrow.homMk f.unop he
    exact (x.property t.op).symm

def pointToStages (X : Pro C) (v : L₀ X ⟶ Ξ) : (D₀ X).sections := by
  refine ⟨fun a => v.app _ (yonedaEquiv a.unop.hom), ?_⟩
  intro a b f
  have h : (L₀ X).map f.unop.left.op (yonedaEquiv a.unop.hom) =
      yonedaEquiv b.unop.hom := by
    rw [yonedaEquiv_naturality, CostructuredArrow.w]
  exact (v.naturality_apply f.unop.left.op (yonedaEquiv a.unop.hom)).symm.trans
    (congrArg (v.app _) h)


/-- A point is exactly a presheaf morphism from the associated ind-object. -/
def pointRepresentation (X : Pro C) : (pts).obj X ≃ (L₀ X ⟶ Ξ) :=
  let t := isLimitOfPreserves (forget TopCat) (limit.isLimit (Pro.diagram S.space X))
  (Types.isLimitEquivSections t).trans
    { toFun := stagesToPoint S X
      invFun := pointToStages S X
      left_inv := by
        intro x
        apply Subtype.ext
        funext a
        change x.val (op (CostructuredArrow.mk
          (yonedaEquiv.symm (yonedaEquiv a.unop.hom)))) = x.val a
        rw [Equiv.symm_apply_apply]
        rfl
      right_inv := by
        intro v
        ext A x
        change v.app A (yonedaEquiv (yonedaEquiv.symm x)) = v.app A x
        rw [Equiv.apply_symm_apply] }

theorem pointRepresentation_eval (X : Pro C) (x : (pts).obj X) {A : Cᵒᵖ}
    (a : yoneda.obj A ⟶ L₀ X) :
    (pointRepresentation S X x).app (op A) (yonedaEquiv a) =
      limit.π (Pro.diagram S.space X) (op (CostructuredArrow.mk a)) x := by
  change limit.π (Pro.diagram S.space X)
    (op (CostructuredArrow.mk (yonedaEquiv.symm (yonedaEquiv a)))) x = _
  rw [Equiv.symm_apply_apply]

theorem pointRepresentation_map {X Y : Pro C} (f : X ⟶ Y) (x : (pts).obj X) :
    pointRepresentation S Y ((pts).map f x) =
      (Ind.inclusion _).map f.unop ≫ pointRepresentation S X x := by
  ext A a
  obtain ⟨a, rfl⟩ := (yonedaEquiv (X := A.unop) (F := L₀ Y)).surjective a
  refine (pointRepresentation_eval S Y ((pts).map f x) a).trans ?_
  refine Eq.trans ?_ (pointRepresentation_eval S X x
    (a ≫ (Ind.inclusion _).map f.unop)).symm
  exact ConcreteCategory.congr_hom
    (Pro.extend_map_π S.space f (op (CostructuredArrow.mk a))) x


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
