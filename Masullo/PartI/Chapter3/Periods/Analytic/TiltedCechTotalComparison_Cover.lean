module

public import StacksFrontier.CategoryTheory.Sites.CechNerveHomology
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Descent for a nerve specified by its projections

The lifted representable presheaves of the powers give the ordinary
Čech nerve of the lifted Yoneda map. Its free abelian sheaf augmentation
is a quasi-isomorphism by Stacks Tag 01GC.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

variable {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)
  (U : SimplexCategory ⥤ Dᵒᵖ) {V T : D} (f : V ⟶ T)

/-- A Čech nerve for a single covering of the terminal object, with
specified projections and arbitrary choices of the fibre powers. -/
structure Cover where
  top : IsTerminal T
  covers : Sieve.generate (Presieve.singleton f) ∈ J T
  proj (i : SimplexCategory) : Fin (i.len+1) → ((U.obj i).unop ⟶ V)
  natural {i j : SimplexCategory} (g : i ⟶ j) (a : Fin (i.len+1)) :
    (U.map g).unop ≫ proj i a = proj j (g.toOrderHom a)
  power (i : SimplexCategory) (W : D) (p : Fin (i.len+1) → (W ⟶ V)) :
    ∃! v : W ⟶ (U.obj i).unop, ∀ a, v ≫ proj i a = p a

namespace Cover

variable {J U f} (P : Cover J U f)

local notation "y" => (uliftYoneda : D ⥤ Dᵒᵖ ⥤ Type 1)

include P in
private theorem local_surj : Presheaf.IsLocallySurjective J ((y).map f) := by
  refine ⟨fun {W} x => J.superset_covering ?_ (J.pullback_stable x.down P.covers)⟩
  intro Z i hi
  obtain ⟨B,a,b,hb,he⟩ := hi
  cases hb
  exact ⟨ULift.up a, congrArg ULift.up he⟩

/-- The lifted representable augmented simplicial presheaf. -/
@[expose] def lifted : SimplicialObject.Augmented (Dᵒᵖ ⥤ Type 1) where
  left := U.leftOp ⋙ y
  right := (y).obj T
  hom :=
    { app := fun i => (y).map (P.top.from _)
      naturality := by
        intro i j g
        change (y).map (U.map g.unop).unop ≫ (y).map _ = (y).map _ ≫ 𝟙 _
        rw [Category.comp_id, ← (y).map_comp]
        exact congrArg (y).map (P.top.hom_ext _ _) }

private def cone (i : SimplexCategory) :
    WidePullbackCone (fun _ : Fin (i.len+1) => f) :=
  WidePullbackCone.mk (P.top.from _) (P.proj i) (fun _ => P.top.hom_ext _ _)

private def isLimit (i : SimplexCategory) : IsLimit (P.cone i) :=
  WidePullbackCone.IsLimit.mk _ (fun t => (P.power i t.pt t.π).choose)
    (fun _ => P.top.hom_ext _ _) (fun t => (P.power i t.pt t.π).choose_spec.1)
    (fun t m _ hm => (P.power i t.pt t.π).choose_spec.2 m hm)

private def liftedCone (i : SimplexCategory) :
    WidePullbackCone (fun _ : Fin (i.len+1) => (y).map f) :=
  WidePullbackCone.mk ((y).map (P.top.from _)) (fun a => (y).map (P.proj i a))
    (fun _ => by rw [← (y).map_comp]; exact congrArg (y).map (P.top.hom_ext _ _))

private def liftedLimit (i : SimplexCategory) : IsLimit (P.liftedCone i) := by
  let h := isLimitOfPreserves y (P.isLimit i)
  exact WidePullbackCone.IsLimit.mk _
    (fun t => h.lift (WidePullbackShape.mkCone t.base t.π (fun j => t.condition j)))
    (fun _ => h.fac _ none) (fun _ a => h.fac _ (some a))
    (fun t m hb hπ => h.uniq (WidePullbackShape.mkCone t.base t.π (fun j => t.condition j)) m
      (by rintro (_ | j); exacts [hb, hπ j]))

private def comparison (i : SimplexCategoryᵒᵖ) :
    P.lifted.left.obj i ≅ (Arrow.mk ((y).map f)).cechNerve.obj i :=
  (P.liftedLimit i.unop).conePointUniqueUpToIso (limit.isLimit _)

private theorem comparison_proj (i : SimplexCategoryᵒᵖ) (a : Fin (i.unop.len+1)) :
    (P.comparison i).hom ≫ WidePullback.π (fun _ => (y).map f) a =
      (y).map (P.proj i.unop a) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (P.liftedLimit i.unop) (limit.isLimit _) (some a)

private theorem comparison_base (i : SimplexCategoryᵒᵖ) :
    (P.comparison i).hom ≫ WidePullback.base (fun _ : Fin (i.unop.len+1) => (y).map f) =
      (y).map (P.top.from _) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (P.liftedLimit i.unop) (limit.isLimit _) none

private def nerveIso : P.lifted.left ≅ (Arrow.mk ((y).map f)).cechNerve :=
  NatIso.ofComponents P.comparison (fun {i j} g => by
    apply WidePullback.hom_ext
    · intro a
      simp only [Category.assoc, Arrow.mk_hom, Arrow.mk_left, Arrow.mk_right,
        Arrow.cechNerve_map, comparison_proj, WidePullback.lift_π]
      exact ((y).map_comp _ _).symm.trans (congrArg (y).map (P.natural g.unop a))
    · simp only [Category.assoc, Arrow.mk_hom, Arrow.mk_left, Arrow.mk_right,
        Arrow.cechNerve_map, comparison_base, WidePullback.lift_base]
      change (y).map _ ≫ (y).map _ = (y).map _
      rw [← (y).map_comp]
      exact congrArg (y).map (P.top.hom_ext _ _))

private def augmentedIso : P.lifted ≅ (Arrow.mk ((y).map f)).augmentedCechNerve :=
  Comma.isoMk P.nerveIso (Iso.refl _) (by
    ext i : 1
    exact (P.comparison_base i).trans (Category.comp_id _).symm)

variable [HasSheafify J AddCommGrpCat.{1}]

/-- The free abelian sheaf resolution attached to the given powers. -/
@[expose] def free : SimplicialObject.Augmented (Sheaf J AddCommGrpCat.{1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (Presheaf.freeAbelianSheaf J)).obj P.lifted

/-- Paper: BMS §9. The augmented free sheaf complex on the actual nerve
is a resolution of the free sheaf on the terminal object. -/
theorem augmentation_quasiIso :
    QuasiIso (AlternatingFaceMapComplex.ε.app P.free) := by
  let e := ((SimplicialObject.Augmented.whiskering _ _).obj
    (Presheaf.freeAbelianSheaf J)).mapIso P.augmentedIso
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (AlternatingFaceMapComplex.arrowMkεIsoOfIso e)).mpr
      (Presheaf.quasiIso_cechNerveSheafAugmentation J ((y).map f) P.local_surj)

end Cover

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
