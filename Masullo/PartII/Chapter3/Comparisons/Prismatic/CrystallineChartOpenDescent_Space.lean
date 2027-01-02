module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Points
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Injective abelian sheaves on a diagram of opens

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `r` be a diagram of opens of a space, such that for every point the opens which contain it form
a filtered diagram. For an injective abelian sheaf `F` the sections over the opens of the diagram
form an injective diagram of abelian groups, and their limit is the group of global sections. The
coefficients lie in the universe `u+1`, which is the one of sheaves on a small crystalline site.

The case of sheaves of modules is in `CrystallineFiniteComparison.Points`. We apply it to modules
over the integers.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

section Integers

private def toAb : ModuleCat.{u+1} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u+1} := forget₂ _ _

private theorem additive_smul {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (hR : ∀ a : R, ∃ n : ℤ, (n : R) = a) (g : M →+ N) (a : R) (x : M) :
    g (a • x) = a • g x := by
  obtain ⟨n, rfl⟩ := hR a
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem toAb_isEquivalence : toAb.{u}.IsEquivalence where
  faithful := inferInstanceAs (forget₂ (ModuleCat.{u+1} (ULift.{u} ℤ)) AddCommGrpCat.{u+1}).Faithful
  full := ⟨fun {M N} g => ⟨ModuleCat.ofHom
    { toFun := g.hom
      map_add' := map_add g.hom
      map_smul' := @additive_smul _ M N _ _ _ M.isModule N.isModule
        (fun a => ⟨a.down, ULift.down_injective rfl⟩) g.hom }, rfl⟩⟩
  essSurj := ⟨fun M =>
    letI : Module (ULift.{u} ℤ) M := Module.compHom M (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom
    ⟨ModuleCat.of (ULift.{u} ℤ) M, ⟨Iso.refl _⟩⟩⟩

private def toMod : AddCommGrpCat.{u+1} ⥤ ModuleCat.{u+1} (ULift.{u} ℤ) :=
  letI := toAb_isEquivalence.{u}
  toAb.inv

private theorem toMod_isEquivalence : toMod.{u}.IsEquivalence :=
  letI := toAb_isEquivalence.{u}
  inferInstanceAs toAb.{u}.inv.IsEquivalence

private def toModToAb : toMod.{u} ⋙ toAb.{u} ≅ 𝟭 _ :=
  letI := toAb_isEquivalence.{u}
  toAb.{u}.asEquivalence.counitIso

private def toAbToMod : toAb.{u} ⋙ toMod.{u} ≅ 𝟭 _ :=
  letI := toAb_isEquivalence.{u}
  toAb.{u}.asEquivalence.unitIso.symm

end Integers

section Coefficients

attribute [local instance] toAb_isEquivalence toMod_isEquivalence Finite.openLimits

variable {𝒞 : Type u} [SmallCategory 𝒞] (J : GrothendieckTopology 𝒞)

-- Sheaves of abelian groups and sheaves of modules over the integers are equivalent.
private theorem sheafToMod_isEquivalence : (sheafCompose J toMod.{u}).IsEquivalence where
  essSurj := ⟨fun H => ⟨(sheafCompose J toAb.{u}).obj H,
    ⟨(fullyFaithfulSheafToPresheaf J _).preimageIso
      (Functor.isoWhiskerLeft H.obj toAbToMod ≪≫ H.obj.rightUnitor)⟩⟩⟩

private theorem sheafToMod_injective (F : Sheaf J AddCommGrpCat.{u+1}) [Injective F] :
    Injective ((sheafCompose J toMod.{u}).obj F) :=
  letI := sheafToMod_isEquivalence.{u} J
  inferInstance

end Coefficients

section Opens

attribute [local instance] toAb_isEquivalence toMod_isEquivalence Finite.openLimits

variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (Opens Y)ᵒᵖ)
local notation "J" => Opens.grothendieckTopology Y

/-- The sections of an abelian sheaf over the opens of a diagram. -/
@[expose] def onOpens : Sheaf J AddCommGrpCat.{u+1} ⥤ C ⥤ AddCommGrpCat.{u+1} :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj r

/-- If the diagram is filtered at every point, then the sections of an injective abelian sheaf form
an injective diagram of abelian groups. -/
theorem onOpens_injective (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (F : Sheaf J AddCommGrpCat.{u+1}) [Injective F] : Injective ((onOpens r).obj F) := by
  have := sheafToMod_injective.{u} J F
  have h : Injective ((Finite.onCharts r (ULift.{u} ℤ)).obj ((sheafCompose J toMod.{u}).obj F)) :=
    Finite.onCharts_injective r _ hf
  have h' : Injective (((Functor.whiskeringRight C _ _).obj toAb.{u}).obj
      ((Finite.onCharts r (ULift.{u} ℤ)).obj ((sheafCompose J toMod.{u}).obj F))) := inferInstance
  exact Injective.of_iso (Functor.isoWhiskerLeft (r ⋙ F.obj) toModToAb ≪≫
    (r ⋙ F.obj).rightUnitor) h'

/-- The restriction maps from the global sections to the sections over the opens. -/
@[expose] def openCone (F : Sheaf J AddCommGrpCat.{u+1}) : Cone ((onOpens r).obj F) where
  pt := F.obj.obj (op ⊤)
  π :=
    { app := fun c => F.obj.map (homOfLE (le_top : (r.obj c).unop ≤ ⊤)).op
      naturality := fun c _ k => (Category.id_comp _).trans
        (F.obj.map_comp (homOfLE (le_top : (r.obj c).unop ≤ ⊤)).op (r.map k)) }

/-- If the diagram is filtered at every point, then the global sections of an injective abelian
sheaf are the limit of the sections over the opens of the diagram. -/
theorem openCone_isLimit (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (F : Sheaf J AddCommGrpCat.{u+1}) [Injective F] : Nonempty (IsLimit (openCone r F)) := by
  have := sheafToMod_injective.{u} J F
  let H := (sheafCompose J toMod.{u}).obj F
  have h : IsIso ((Finite.toChartLimit r (ULift.{u} ℤ)).app H) := Finite.toChartLimit_isIso r H hf
  have h' : IsIso ((limit.isLimit _).lift (Finite.chartCone r H)) := h
  have hl : IsLimit (Finite.chartCone r H) := IsLimit.ofPointIso (limit.isLimit _)
  exact ⟨isLimitOfReflects toMod.{u} hl⟩

end Opens

end Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent
