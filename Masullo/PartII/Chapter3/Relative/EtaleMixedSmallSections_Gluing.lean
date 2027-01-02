module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Gluing over the nonempty intersections

The ordinary limit computes global sections. For an injective sheaf
every matching family on the strict successors of a face extends, by
first gluing on their union and then using surjectivity of restriction.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite TopologicalSpace ChartCech
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {D : Type u} [CommRing D] (ρ : D →+* R.obj.obj (op ⊤))
  {J : Type u} [PartialOrder J] (U : J ⥤ (Opens X)ᵒᵖ)


section

private theorem pair (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} D) (h : Intersections U)
    (V : Set J) (x : ∀ j, F.obj (U.obj j)) (hx : Compatible (U ⋙ F) V x)
    (i j : J) (hi : i ∈ V) (hj : j ∈ V) :
    F.map (homOfLE (inf_le_left : (U.obj i).unop ⊓ (U.obj j).unop ≤ (U.obj i).unop)).op (x i) =
      F.map (homOfLE (inf_le_right : (U.obj i).unop ⊓ (U.obj j).unop ≤ (U.obj j).unop)).op (x j) := by
  obtain ⟨k, h₁, h₂, e⟩ := h i j
  let u := (homOfLE e).op
  have aux (l : J) (hl : l ∈ V) (a : l ≤ k)
      (t : U.obj l ⟶ op ((U.obj i).unop ⊓ (U.obj j).unop)) :
      F.map t (x l) = F.map u (x k) := by
    have eq : F.map (U.map (homOfLE a)) (x l) = x k := hx l hl k _
    rw [Subsingleton.elim t (U.map (homOfLE a) ≫ u), F.map_comp, ModuleCat.comp_apply, eq]
  exact (aux i hi h₁ _).trans (aux j hj h₂ _).symm

private def underlying (M : SheafOfModules.{u} R) : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) :=
  (SheafOfModules.toSheaf R).obj M

end

variable (M : SheafOfModules.{u} R)

/-- The gluing of compatible sections on the cover is unique. -/
theorem glue (h : Intersections U) (hc : (⨆ i, (U.obj i).unop) = ⊤)
    (x : ∀ i, ((diagram ρ U).obj M).obj i) (hx : Compatible ((diagram ρ U).obj M) Set.univ x) :
    ∃! y : ↥((onOpen ρ ⊤).obj M), ∀ i, (cone ρ U M).π.app i y = x i := by
  obtain ⟨y, hy, hu⟩ := (underlying M).existsUnique_gluing' (fun i ↦ (U.obj i).unop) ⊤
    (fun i ↦ homOfLE le_top) hc.ge (fun i ↦ x i)
    (fun i j ↦ pair U ((presheaf ρ).obj M) h Set.univ x hx i j trivial trivial)
  exact ⟨y, hy, hu⟩

/-- Sections on a diagram of opens closed under binary intersection
and covering the whole space compute global sections. -/
theorem augmentation_isIso (h : Intersections U) (hc : (⨆ i, (U.obj i).unop) = ⊤) :
    IsIso ((augmentation ρ U).app M) := by
  let E := (diagram ρ U).obj M
  let t := (augmentation ρ U).app M
  have e (y : (onOpen ρ ⊤).obj M) (i : J) :
      limit.π E i (t y) = (cone ρ U M).π.app i y :=
    ConcreteCategory.congr_hom (limit.lift_π (cone ρ U M) i) y
  refine (ConcreteCategory.isIso_iff_bijective t).mpr ⟨?_, ?_⟩
  · intro x y hxy
    have a := glue ρ U M h hc _ (compatible_limit E (t x))
    exact a.unique (fun i ↦ (e x i).symm) (fun i ↦ (e y i).symm.trans
      (congrArg (limit.π E i) hxy.symm))
  · intro z
    obtain ⟨x, hx, _⟩ := glue ρ U M h hc _ (compatible_limit E z)
    exact ⟨x, Concrete.limit_ext E _ _ (fun i ↦ (e x i).trans (hx i))⟩

/-- Sections of an injective sheaf over these opens form a flasque diagram. -/
theorem diagram_flasque [Injective M] (h : Intersections U) : Flasque ((diagram ρ U).obj M) := by
  intro i x hx
  let W : Set.Ioi i → Opens X := fun j ↦ (U.obj j.val).unop
  let V := ⨆ j, W j
  have hV : V ≤ (U.obj i).unop :=
    iSup_le fun j ↦ leOfHom (U.map (homOfLE j.property.le)).unop
  obtain ⟨t, ht, _⟩ := (underlying M).existsUnique_gluing W (fun j ↦ x j.val)
    (fun j k ↦ pair U ((presheaf ρ).obj M) h (Set.Ioi i) x hx
      j.val k.val j.property k.property)
  obtain ⟨y, hy⟩ := Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective R M hV t
  refine ⟨y, fun j hj ↦ ?_⟩
  let a := (homOfLE (le_iSup W (⟨j, hj⟩ : Set.Ioi i))).op
  have g : U.map (homOfLE hj.le) = (homOfLE hV).op ≫ a := Subsingleton.elim _ _
  change M.val.presheaf.map (U.map (homOfLE hj.le)) y = _
  rw [g, M.val.presheaf.map_comp, ConcreteCategory.comp_apply, hy]
  exact ht ⟨j, hj⟩

/-- Derived sections on the face poset of the injective sheaf have no
higher terms. -/
theorem diagram_acyclic [Finite J] [Injective M] (h : Intersections U) :
    (lim : (J ⥤ ModuleCat.{u} D) ⥤ ModuleCat.{u} D).rightAcyclic ((diagram ρ U).obj M) :=
  flasque_acyclic _ (diagram_flasque ρ U M h)

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
