module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermTest

/-!
# Extension from germs of charts to the specified model
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

variable {i K} {V : B} {Φ : Point.{w} (⊥ : GrothendieckTopology B)}
    {M Z : AddCommGrpCat.{w}}


section Components

variable (u : i.op ⋙ (evaluationLeftAdjoint AddCommGrpCat (op V)).obj Z ⟶ i.op ⋙ Φ.skyscraperPresheaf M)

private def value {U : C} (f : i.obj U ⟶ V) (x : Φ.fiber.obj (i.obj U)) : Z ⟶ M :=
  Sigma.ι (fun _ => Z) f.op ≫ u.app (op U) ≫ Pi.π _ x

private theorem value_map {Y U : C} (f : i.obj U ⟶ V) (a : Y ⟶ U)
    (x : Φ.fiber.obj (i.obj Y)) :
    value u (i.map a ≫ f) x = value u f (Φ.fiber.map (i.map a) x) := by
  have e := u.naturality a.op
  change ((evaluationLeftAdjoint AddCommGrpCat (op V)).obj Z).map (i.map a).op ≫ u.app (op Y) =
    u.app (op U) ≫ (Φ.skyscraperPresheaf M).map (i.map a).op at e
  have h := congrArg (fun t => Sigma.ι (fun _ => Z) f.op ≫ t ≫ Pi.π _ x) e
  erw [assoc, assoc, evaluationLeftAdjoint_obj_map, Sigma.ι_comp_desc_assoc] at h
  dsimp only [Point.skyscraperPresheaf, Point.skyscraperPresheafFunctor_obj_map] at h
  erw [Pi.lift_comp_π] at h
  exact h

private theorem value_eq (h : Good i K V Φ)
    {U Y : C} (f : i.obj U ⟶ V) (g : i.obj Y ⟶ V) (x : Φ.fiber.obj (i.obj U))
    (y : Φ.fiber.obj (i.obj Y)) (e : Φ.fiber.map f x = Φ.fiber.map g y) :
    value u f x = value u g y := by
  have := h.1
  obtain ⟨D, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs
    ((i ⋙ Φ.fiber).elementsMk U x) ((i ⋙ Φ.fiber).elementsMk Y y)
  have ha : Φ.fiber.map (i.map a.hom) D.val = x := a.map_val
  have hb : Φ.fiber.map (i.map b.hom) D.val = y := b.map_val
  obtain ⟨E, c, z, hz, w⟩ := h.2.2.2 D.obj (i.map a.hom ≫ f) (i.map b.hom ≫ g) D.val
    (by simp only [CategoryTheory.Functor.map_comp, types_comp_apply, ha, hb, e])
  rw [← ha, ← hb, ← value_map, ← value_map, ← hz, ← value_map, ← value_map, w]

private theorem extend (h : Good i K V Φ) :
    ∃ t : (evaluationLeftAdjoint AddCommGrpCat (op V)).obj Z ⟶ Φ.skyscraperPresheaf M, Functor.whiskerLeft i.op t = u := by
  choose U a x hx using h.2.2.1
  let q : Z ⟶ (Φ.skyscraperPresheaf M).obj (op V) := Pi.lift (fun v => value u (a v) (x v))
  refine ⟨((evaluationAdjunctionRight _ _).homEquiv _ _).symm q, ?_⟩
  apply NatTrans.ext
  funext T
  induction T with | op T =>
    apply Sigma.hom_ext
    intro f
    apply Pi.hom_ext
    intro y
    rw [evaluationAdjunctionRight, Adjunction.mkOfHomEquiv_homEquiv]
    change (Sigma.ι _ f ≫ Sigma.desc (fun k => q ≫ (Φ.skyscraperPresheaf M).map k)) ≫ Pi.π _ y = _
    erw [Sigma.ι_comp_desc, assoc]
    change q ≫ (Φ.skyscraperPresheaf M).map f ≫ Pi.π _ y = value u f.unop y
    dsimp only [q, Point.skyscraperPresheaf, Point.skyscraperPresheafFunctor_obj_map]
    erw [Pi.lift_comp_π, Pi.lift_comp_π]
    exact value_eq u h _ _ _ _ (hx _)

end Components

theorem Good.chart_bijective (h : Good i K V Φ) (Z M : AddCommGrpCat.{w}) :
    Function.Bijective (fun t : (evaluationLeftAdjoint AddCommGrpCat (op V)).obj Z ⟶
      Φ.skyscraperPresheaf M => Functor.whiskerLeft i.op t) := by
  refine ⟨?_, fun u => extend u h⟩
  intro f g e
  apply ((evaluationAdjunctionRight _ (op V)).homEquiv Z (Φ.skyscraperPresheaf M)).injective
  apply Pi.hom_ext
  intro v
  obtain ⟨U, a, x, rfl⟩ := h.2.2.1 v
  have w (t : (evaluationLeftAdjoint AddCommGrpCat (op V)).obj Z ⟶ Φ.skyscraperPresheaf M) :
      (evaluationAdjunctionRight _ (op V)).homEquiv Z _ t ≫ Pi.π _ (Φ.fiber.map a x) =
        value (Functor.whiskerLeft i.op t) a x := by
    have k := congrArg (fun r => Sigma.ι (fun _ => Z) (𝟙 (op V)) ≫ r ≫ Pi.π _ x)
      (t.naturality a.op)
    erw [assoc, assoc, evaluationLeftAdjoint_obj_map, Sigma.ι_comp_desc_assoc,
      id_comp] at k
    dsimp only [Point.skyscraperPresheaf, Point.skyscraperPresheafFunctor_obj_map] at k
    erw [Pi.lift_comp_π] at k
    rw [evaluationAdjunctionRight, Adjunction.mkOfHomEquiv_homEquiv]
    change (Sigma.ι (fun _ => Z) (𝟙 (op V)) ≫ t.app (op V)) ≫ _ = _
    erw [assoc]
    exact k.symm
  exact (w f).trans ((congrArg (fun r => value r a x) e).trans (w g).symm)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
