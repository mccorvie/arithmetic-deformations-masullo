module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Values

/-!
# Transported projections from compatible families
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Family

open CategoryTheory Category Limits Opposite

universe u

variable {B C D : Type (u+1)} [SmallCategory B] [SmallCategory C] [SmallCategory D]
  {T : Type (u+1)} [CommRing T] {a : C ⥤ B} {b : D ⥤ B}

theorem family_eval (M : B ⥤ ModuleCat.{u+1} T) (k : C ⥤ D) (hk : k ⋙ b = a)
    {i : D} {l : C} (t : i ⟶ k.obj l) :
    familyMap M k hk ≫ limit.π (a ⋙ M) l =
      limit.π (b ⋙ M) i ≫ M.map (b.map t ≫ (eqToHom hk).app l) := by
  subst a
  simp only [familyMap, eqToHom_refl, NatTrans.id_app, comp_id]
  exact (limit.pre_π (b ⋙ M) k l).trans ((limit.w (b ⋙ M) t).symm.trans
    (congrArg (limit.π (b ⋙ M) i ≫ ·) (congrArg M.map (comp_id (b.map t)).symm)))

theorem initial_projection {i : C} (hi : IsInitial i) (G : Cᵒᵖᵒᵖ ⥤ ModuleCat.{u+1} T) :
    IsIso (limit.π G (op (op i))) :=
  isIso_π_of_isInitial (IsInitial.ofUniqueHom (fun j => (hi.to j.unop.unop).op.op)
    (fun _ g => congrArg (fun a => a.op.op) (hi.hom_ext g.unop.unop _))) _

theorem along (M : B ⥤ ModuleCat.{u+1} T) (k : C ⥤ D) (hk : k ⋙ b = a)
    {i : D} {l : C} (t : i ⟶ k.obj l) (β : b.obj i ≅ a.obj l)
    (h : b.map t ≫ (eqToHom hk).app l = β.hom) :
    familyMap M k hk ≫ limit.π (a ⋙ M) l ≫ M.map β.inv = limit.π (b ⋙ M) i := by
  rw [← assoc, family_eval M k hk t, h, assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact comp_id _

theorem square (M : B ⥤ ModuleCat.{u+1} T) (k : C ⥤ D) (hk : k ⋙ b = a)
    {i : D} {l : C} (t : i ⟶ k.obj l) {x y : B} (α : x ≅ b.obj i) (β : y ≅ a.obj l) (f : x ⟶ y)
    (h : α.hom ≫ b.map t ≫ (eqToHom hk).app l = f ≫ β.hom) :
    familyMap M k hk ≫ limit.π (a ⋙ M) l ≫ M.map β.inv =
      (limit.π (b ⋙ M) i ≫ M.map α.inv) ≫ M.map f := by
  have w : (b.map t ≫ (eqToHom hk).app l) ≫ β.inv = α.inv ≫ f := by
    rw [← cancel_epi α.hom, ← assoc, h, assoc, Iso.hom_inv_id, comp_id, Iso.hom_inv_id_assoc]
  rw [← assoc, family_eval M k hk t, assoc, assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, w]

theorem hom {l : C} {M N : B ⥤ ModuleCat.{u+1} T} (v : M ⟶ N) {x : B} (β : x ≅ a.obj l) :
    lim.map (Functor.whiskerLeft a v) ≫ limit.π (a ⋙ N) l ≫ N.map β.inv =
      (limit.π (a ⋙ M) l ≫ M.map β.inv) ≫ v.app x := by
  rw [lim_map, limMap_π_assoc, assoc]
  exact congrArg (_ ≫ ·) (v.naturality _).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Family
