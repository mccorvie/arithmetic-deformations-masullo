module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGerms
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-!
# Detecting monomorphisms and local equivalences on pro-objects
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

variable {i K} {J : GrothendieckTopology B} {V : B}

section Detection

variable {F G : Bᵒᵖ ⥤ AddCommGrpCat.{w}} (f : F ⟶ G)

theorem Detects.injective (d : Detects i K J V)
    (hf : ∀ (Φ : Point.{w} (⊥ : GrothendieckTopology B)), Good i K V Φ →
      Mono (Φ.presheafFiber.map f)) : Presheaf.IsLocallyInjective J f := by
  constructor
  rintro ⟨X⟩ x y h
  apply d
  intro Φ hΦ z
  have := hf Φ hΦ
  have he : Φ.toPresheafFiber X z F x = Φ.toPresheafFiber X z F y := by
    apply (AddCommGrpCat.mono_iff_injective (Φ.presheafFiber.map f)).mp this
    rw [Φ.toPresheafFiber_naturality_apply, Φ.toPresheafFiber_naturality_apply, h]
  obtain ⟨Y, g, w, hw, eq⟩ := (Φ.toPresheafFiber_eq_iff' X z x y).mp he
  exact ⟨Y, g, eq, w, hw⟩

theorem Detects.inverts (d : Detects i K J V)
    (hf : ∀ (Φ : Point.{w} (⊥ : GrothendieckTopology B)), Good i K V Φ →
      IsIso (Φ.presheafFiber.map f)) : J.W f := by
  apply (J.W_iff_isLocallyBijective _).mpr
  refine ⟨d.injective f (fun Φ hΦ => by have := hf Φ hΦ; infer_instance), ⟨?_⟩⟩
  intro X x
  apply d
  intro Φ hΦ z
  have := hf Φ hΦ
  let e := Φ.fiber.elementsMk X z
  obtain ⟨Y, y, t, ht⟩ := Φ.toPresheafFiber_jointly_surjective (P := F)
    (inv (Φ.presheafFiber.map f) (Φ.toPresheafFiber X z G x))
  obtain ⟨Z, g, k, -⟩ := IsCofilteredOrEmpty.cone_objs e (Φ.fiber.elementsMk Y y)
  have he : Φ.toPresheafFiber Z.obj Z.val G (f.app (op Z.obj) (F.map k.hom.op t)) =
      Φ.toPresheafFiber Z.obj Z.val G (G.map g.hom.op x) := by
    rw [← Φ.toPresheafFiber_naturality_apply, Φ.toPresheafFiber_w_apply,
      Φ.toPresheafFiber_w_apply, g.map_val, k.map_val]
    change (Φ.presheafFiber.map f) (Φ.toPresheafFiber Y y F t) = _
    rw [ht, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  obtain ⟨U, l, u, hu, eq⟩ := (Φ.toPresheafFiber_eq_iff' _ _ _ _).mp he
  refine ⟨U, l ≫ g.hom, ⟨F.map l.op (F.map k.hom.op t), ?_⟩, u, ?_⟩
  · rw [NatTrans.naturality_apply, eq, op_comp, CategoryTheory.Functor.map_comp]
    rfl
  · rw [CategoryTheory.Functor.map_comp]
    exact (congrArg (Φ.fiber.map g.hom) hu).trans g.map_val

end Detection

variable {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : P ⟶ Q)

theorem Detects.lan_mono (d : Detects i K J V) [Mono f] :
    Mono ((presheafToSheaf J AddCommGrpCat.{w}).map (i.op.lan.map f)) := by
  suffices Sheaf.IsLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map
      (i.op.lan.map f)) from Sheaf.mono_of_isLocallyInjective _
  apply (Presheaf.isLocallyInjective_presheafToSheaf_map_iff _ _).mpr
  apply d.injective
  intro Φ hΦ
  have he := hΦ.lanIso
  change Mono ((i.op.lan ⋙ Φ.presheafFiber).map f)
  suffices Mono ((i.op.lan ⋙ Φ.presheafFiber).map f ≫ he.hom.app Q) from
    mono_of_mono _ (he.hom.app Q)
  rw [he.hom.naturality]
  infer_instance

theorem Detects.lan_inverts (d : Detects i K J V) (hf : K.W f) :
    J.W (i.op.lan.map f) := by
  apply d.inverts
  intro Φ hΦ
  exact (NatIso.isIso_map_iff hΦ.lanIso f).mpr (hΦ.point.W_isInvertedBy_presheafFiber' f hf)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
