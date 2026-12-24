module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Inverse
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Point_Imports

/-!
# The comparison over Spec ℂ

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Evaluation at the terminal
object identifies both sheaf categories over the base with abelian groups.
The direct image then becomes the identity by the global sections formula.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open Masullo.ADI.Scholze Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "T₀" => complexPointSpace (𝟙 pt)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "Γₑ" => Functor.obj (sheafSections (Scheme.smallEtaleTopology pt) Ab₁)
  (op (Scheme.Etale.mk (𝟙 pt)))
local notation "Γₐ" => Functor.obj (sheafSections J(T₀) Ab₁) (op ⊤)

section Classical

variable (T : TopCat.{0}) [Unique T]

private instance pointDense :
    (Functor.fromPUnit.{0} (⊤ : Opens T)).IsDenseSubsite ⊥ J(T) := by
  let G := Functor.fromPUnit.{0} (⊤ : Opens T)
  have : G.Full :=
    ⟨fun {X Y} f ↦ ⟨eqToHom (Subsingleton.elim X Y), Subsingleton.elim _ _⟩⟩
  have : G.Faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have : G.IsCoverDense J(T) := by
    constructor
    intro V x hx
    have hv : V = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx
    subst V
    exact ⟨⊤, 𝟙 _, Presieve.in_coverByImage G (Y := ⟨⟨⟩⟩) (𝟙 _), hx⟩
  refine { functorPushforward_mem_iff := fun {X S} ↦ ?_ }
  rw [GrothendieckTopology.bot_covering]
  constructor
  · intro h
    obtain ⟨V, j, ⟨Y, u, i, hu, _⟩, _⟩ := h (default : T) (show default ∈ (⊤ : Opens T) from trivial)
    obtain rfl : Y = X := Subsingleton.elim _ _
    obtain rfl : u = 𝟙 _ := Subsingleton.elim _ _
    exact Sieve.id_mem_iff_eq_top.mp hu
  · rintro rfl
    rw [Sieve.functorPushforward_top]
    exact GrothendieckTopology.top_mem _ _

private theorem pointSections :
    ((sheafSections J(T) Ab₁).obj (op ⊤)).IsEquivalence := by
  let G := Functor.fromPUnit.{0} (⊤ : Opens T)
  let E : ((Discrete PUnit.{1})ᵒᵖ ⥤ Ab₁) ≌ Ab₁ :=
    (Discrete.opposite PUnit.{1}).congrLeft.trans Functor.equiv
  let e : G.sheafPushforwardContinuous Ab₁ ⊥ J(T) ⋙
      (sheafBotEquivalence Ab₁).functor ⋙ E.functor ≅
      (sheafSections J(T) Ab₁).obj (op ⊤) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  exact Functor.isEquivalence_of_iso e

end Classical

/-- Global sections on the étale site of the algebraically closed base. -/
public instance etalePointEvaluation : (Γₑ).IsEquivalence :=
  isEquivalence_sheafSections_final_of_isSepClosed ℂ Ab₁

/-- Global sections on the classical site of the one-point complex space. -/
public instance classicalPointEvaluation : (Γₐ).IsEquivalence := by
  let : Unique T₀ := baseHomeomorph.{0}.toEquiv.unique
  exact pointSections _

/-- The terminal object viewed in the finite-type subsite. -/
@[expose] public def finitePoint : (finiteType pt).FullSubcategory :=
  ⟨Scheme.Etale.mk (𝟙 pt), inferInstanceAs (QuasiCompact (𝟙 pt))⟩

public def finitePointTerminal : IsTerminal finitePoint :=
  IsTerminal.ofUniqueHom (fun U ↦ ObjectProperty.homMk ((etaleTerminal pt).from U.obj))
    (fun _ _ ↦ (finiteType pt).ι.map_injective ((etaleTerminal pt).hom_ext _ _))

/-- The same evaluation equivalence for finite-type objects. -/
public instance finitePointEvaluation :
    ((sheafSections (finiteTopology pt) Ab₁).obj (op finitePoint)).IsEquivalence := by
  let R := (finiteType pt).ι.sheafPushforwardContinuous Ab₁ (finiteTopology pt)
    (Scheme.smallEtaleTopology pt)
  have : (R ⋙ (sheafSections (finiteTopology pt) Ab₁).obj (op finitePoint)).IsEquivalence :=
    etalePointEvaluation
  exact Functor.isEquivalence_of_comp_left R _

/-- At the base point the direct image is an equivalence. -/
public instance directPointEquivalence : (directImage (𝟙 pt)).IsEquivalence := by
  have : (directImage (𝟙 pt) ⋙ Γₑ).IsEquivalence :=
    Functor.isEquivalence_of_iso (sectionsIso (𝟙 pt)).symm
  exact Functor.isEquivalence_of_comp_right _ Γₑ

/-- Under evaluation, the direct image is the identity on abelian groups. -/
public def directPointIso :
    (Γₐ).asEquivalence.inverse ⋙ directImage (𝟙 pt) ⋙ Γₑ ≅ 𝟭 Ab₁ :=
  Functor.isoWhiskerLeft _ (sectionsIso (𝟙 pt)) ≪≫ (Γₐ).asEquivalence.counitIso

/-- The left adjoint over the point is also an equivalence. -/
public instance inversePointEquivalence : (inverseImage (𝟙 pt)).IsEquivalence :=
  (adjunction (𝟙 pt)).isEquivalence_left_of_isEquivalence_right

/-- Evaluating the inverse image at the classical point amounts to evaluating
the original étale sheaf at the terminal object. -/
public def inversePointSections : inverseImage (𝟙 pt) ⋙ Γₐ ≅ Γₑ :=
  Functor.isoWhiskerLeft _ (sectionsIso (𝟙 pt)).symm ≪≫
    Functor.isoWhiskerRight (asIso (adjunction (𝟙 pt)).unit).symm Γₑ ≪≫
    Functor.leftUnitor _

/-- The comparison inverse image over Spec ℂ is the identity under evaluation. -/
public def inversePointIso :
    (Γₑ).asEquivalence.inverse ⋙ inverseImage (𝟙 pt) ⋙ Γₐ ≅ 𝟭 Ab₁ :=
  Functor.isoWhiskerLeft _ inversePointSections ≪≫ (Γₑ).asEquivalence.counitIso

end Masullo.Complete.EtaleToClassicalSite
