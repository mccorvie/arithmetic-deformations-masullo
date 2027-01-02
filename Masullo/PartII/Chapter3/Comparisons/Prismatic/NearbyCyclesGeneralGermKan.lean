module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermSection
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Restriction of injective sheaves and the right Kan unit
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

section Adjoints

variable {D E : Type*} [Category* D] [Category* E] {L : D ⥤ E} {R : E ⥤ D}
    (a : L ⊣ R)

include a in
theorem precomp_iff {U T : D} (f : U ⟶ T) (Z : E) :
    Function.Bijective (fun t : L.obj T ⟶ Z => L.map f ≫ t) ↔
    Function.Bijective (fun t : T ⟶ R.obj Z => f ≫ t) := by
  rw [← (a.homEquiv U Z).bijective.of_comp_iff',
    ← Function.Bijective.of_comp_iff (fun t : T ⟶ R.obj Z => f ≫ t)
      (a.homEquiv T Z).bijective]
  simp only [Function.comp_def, a.homEquiv_naturality_left]

theorem counit_iff (U Z : E) :
    Function.Bijective (fun t : U ⟶ Z => a.counit.app U ≫ t) ↔
    Function.Bijective (fun t : U ⟶ Z => R.map t) := by
  rw [← (a.homEquiv _ Z).bijective.of_comp_iff']
  simp only [Function.comp_def, a.homEquiv_apply, CategoryTheory.Functor.map_comp,
    ← assoc, a.right_triangle_components, id_comp]

theorem unit_iff (U Z : D) :
    Function.Bijective (fun t : U ⟶ Z => t ≫ a.unit.app Z) ↔
    Function.Bijective (fun t : U ⟶ Z => L.map t) := by
  rw [← (a.homEquiv U _).symm.bijective.of_comp_iff']
  simp only [Function.comp_def, a.homEquiv_symm_apply, CategoryTheory.Functor.map_comp,
    assoc, a.left_triangle_components, comp_id]

include a in
theorem map_iso_of_postcomp {U T : E} (f : U ⟶ T)
    (h : ∀ Z, Function.Bijective (fun t : L.obj Z ⟶ U => t ≫ f)) :
    IsIso (R.map f) := by
  refine isIso_of_yoneda_map_bijective _ fun Z => ?_
  rw [← Function.Bijective.of_comp_iff _ (a.homEquiv Z U).bijective]
  simp only [Function.comp_def, ← a.homEquiv_naturality_right]
  exact (a.homEquiv Z T).bijective.comp (h Z)

end Adjoints

variable {i K} {J : GrothendieckTopology B} {V : B}

theorem Detects.counit (d : Detects i K J V) (Z : AddCommGrpCat.{w}) :
    J.W ((i.op.lanAdjunction AddCommGrpCat.{w}).counit.app
      ((evaluationLeftAdjoint _ (op V)).obj Z)) := by
  apply d.inverts
  intro Φ hΦ
  refine isIso_of_coyoneda_map_bijective _ fun M => ?_
  apply (precomp_iff Φ.skyscraperPresheafAdjunction _ M).mpr
  apply (counit_iff _ _ _).mpr
  exact hΦ.chart_bijective Z M

variable (I : Sheaf J AddCommGrpCat.{w})

theorem Detects.ran (d : Detects i K J V) :
    IsIso (((i.op.ranAdjunction AddCommGrpCat.{w}).unit.app I.obj).app (op V)) := by
  apply map_iso_of_postcomp (evaluationAdjunctionRight AddCommGrpCat (op V))
  intro Z
  apply (unit_iff _ _ _).mpr
  exact (counit_iff (i.op.lanAdjunction _) _ _).mp (d.counit Z I.obj I.property)

theorem Detects.sheaf (d : Detects i K J V) :
    IsIso (CategoryTheory.toSheafify K (i.op ⋙ I.obj)) := by
  let T := i.op ⋙ I.obj
  let f := CategoryTheory.toSheafify K T
  have hf : K.W f := K.W_toSheafify T
  have h := (precomp_iff (i.op.lanAdjunction _) f I.obj).mp
    (d.lan_inverts f hf I.obj I.property)
  obtain ⟨g, hg⟩ := h.2 (𝟙 T)
  refine ⟨g, hg, ?_⟩
  apply (hf _ ((presheafToSheaf K _).obj T).property).1
  exact (assoc f g f).symm.trans ((congrArg (· ≫ f) hg).trans
    ((id_comp f).trans (comp_id f).symm))

theorem Detects.injective_chart (d : Detects i K J V) [Injective I] :
    Injective ((presheafToSheaf K _).obj (i.op ⋙ I.obj)) := by
  have : (i.op.lan ⋙ presheafToSheaf J AddCommGrpCat.{w}).PreservesMonomorphisms :=
    ⟨fun f hf => d.lan_mono f⟩
  have ht : Injective (i.op ⋙ I.obj) :=
    ((i.op.lanAdjunction _).comp (sheafificationAdjunction J _)).map_injective I inferInstance
  have := d.sheaf I
  exact (sheafificationAdjunction K _).injective_of_map_injective _
    (Injective.of_iso (asIso (CategoryTheory.toSheafify K (i.op ⋙ I.obj))) ht)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
