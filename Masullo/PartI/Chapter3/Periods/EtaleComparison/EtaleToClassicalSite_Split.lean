module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Point
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Split_Imports

/-!
# Splitting the finite-type étale objects of Spec ℂ

Every scheme point lifts to a section, which is open because the morphism
is étale. The singletons thus exhibit the object as a disjoint union, and
quasi-compactness makes this union finite.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Site" => ObjectProperty.FullSubcategory (finiteType pt)
variable (U : Site)

private theorem existsSection (x : U.obj.left) :
    ∃ i : pt ⟶ U.obj.left, i ≫ U.obj.hom = 𝟙 pt ∧ i default = x :=
  Scheme.exists_fac_of_etale_of_isSepClosed U.obj.hom (𝟙 pt) x
    (Subsingleton.elim (α := pt) _ _)

/-- The summand of a point in an étale scheme over ℂ. -/
public def summand (x : U.obj.left) : pt ⟶ U.obj.left := (existsSection U x).choose

public theorem summand_comp (x : U.obj.left) : summand U x ≫ U.obj.hom = 𝟙 pt :=
  (existsSection U x).choose_spec.1

public theorem summand_apply (x : U.obj.left) (z : pt) : summand U x z = x := by
  rw [Subsingleton.elim z default]
  exact (existsSection U x).choose_spec.2

public instance summandOpen (x : U.obj.left) : IsOpenImmersion (summand U x) :=
  isOpenImmersion_of_section_of_etale U.obj.hom _ (summand_comp U x)

private theorem mem_summand (x y : U.obj.left) :
    y ∈ (summand U x).opensRange ↔ y = x := by
  constructor
  · rintro ⟨z, rfl⟩
    exact summand_apply U x z
  · rintro rfl
    exact ⟨default, summand_apply U _ _⟩

/-- Finiteness of the actual set of summands, including the empty scheme. -/
public theorem finite_summands : Finite U.obj.left := by
  have : QuasiCompact U.obj.hom := U.property
  have : CompactSpace U.obj.left :=
    QuasiCompact.compactSpace_of_compactSpace (show U.obj.left ⟶ pt from U.obj.hom)
  have : DiscreteTopology U.obj.left := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have h : ({x} : Set U.obj.left) = (summand U x).opensRange :=
      Set.ext fun y ↦ (mem_summand U x y).symm
    rw [h]
    exact (summand U x).opensRange.isOpen
  exact finite_of_compact_of_discrete

/-- The summands exhibit the underlying scheme as a coproduct of copies of Spec ℂ. -/
public def splitColimit :
    IsColimit (Cofan.mk U.obj.left (summand U)) := by
  apply Nonempty.some
  apply nonempty_isColimit_cofanMk_of
  · apply top_unique
    intro x _
    exact (le_iSup (fun y ↦ (summand U y).opensRange) x :
      (summand U x).opensRange ≤ _) ((mem_summand U x x).mpr rfl)
  · intro x y h
    apply disjoint_iff.mpr
    apply le_bot_iff.mp
    intro z hz
    exact h (((mem_summand U x z).mp hz.1).symm.trans ((mem_summand U y z).mp hz.2))

/-- The splitting is over the given base point. -/
public def splitIso : (∐ fun _ : U.obj.left ↦ pt) ≅ U.obj.left :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (splitColimit U)

public theorem splitIso_comp :
    (splitIso U).hom ≫ U.obj.hom = Sigma.desc (fun _ : U.obj.left ↦ 𝟙 pt) := by
  apply Sigma.hom_ext
  intro x
  rw [← Category.assoc, Sigma.ι_comp_desc]
  have h : Sigma.ι (fun _ : U.obj.left ↦ pt) x ≫ (splitIso U).hom = summand U x :=
    (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom (splitColimit U) ⟨x⟩
  rw [h, summand_comp]

/-- The full subcategory on literal finite disjoint unions of the point. -/
@[expose] public def finiteUnions : ObjectProperty Site := fun V ↦
  ∃ (I : Type) (_ : Finite I) (_h : Etale (Sigma.desc (fun _ : I ↦ 𝟙 pt))),
    V.obj = Scheme.Etale.mk (Sigma.desc (fun _ : I ↦ 𝟙 pt))

public instance finiteUnionsEssSurj : finiteUnions.ι.EssSurj where
  mem_essImage V := by
    let f := Sigma.desc (fun _ : V.obj.left ↦ 𝟙 pt)
    have hf : Etale f := by
      rw [show f = _ from (splitIso_comp V).symm]
      infer_instance
    have hq : QuasiCompact f := by
      have : QuasiCompact V.obj.hom := V.property
      rw [show f = _ from (splitIso_comp V).symm]
      infer_instance
    let W : Site := ⟨Scheme.Etale.mk f, hq⟩
    let A : finiteUnions.FullSubcategory :=
      ⟨W, V.obj.left, finite_summands V, hf, rfl⟩
    refine ⟨A, ⟨ObjectProperty.isoMk (finiteType pt) ?_⟩⟩
    exact MorphismProperty.Over.isoMk (splitIso V) (splitIso_comp V)

public instance finiteUnionsEquivalence : finiteUnions.ι.IsEquivalence where

/-- The category equivalence with finite disjoint unions of Spec ℂ. The
topology on the latter is transported by the inclusion. -/
public def splitEquivalence : finiteUnions.FullSubcategory ≌ Site :=
  finiteUnions.ι.asEquivalence

/-- The transported topology is the one given by jointly surjective families. -/
public theorem finiteUnions_cover_iff {V : finiteUnions.FullSubcategory} (S : Sieve V) :
    S ∈ finiteUnions.ι.restrictedTopology (finiteTopology pt) V ↔
      ∀ x : V.obj.obj.left, ∃ (W : finiteUnions.FullSubcategory) (f : W ⟶ V),
        S f ∧ x ∈ Set.range f.hom.hom.left := by
  rw [← Functor.functorPushforward_mem_iff _ (finiteTopology pt) finiteUnions.ι,
    finite_cover_iff]
  constructor
  · intro h x
    obtain ⟨W, g, ⟨A, i, j, hi, rfl⟩, w, hw⟩ := h x
    exact ⟨A, i, hi, j.hom.left w, hw⟩
  · intro h x
    obtain ⟨W, f, hf, hx⟩ := h x
    exact ⟨_, finiteUnions.ι.map f, Presieve.image_mem_functorPushforward _ _ hf, hx⟩

end Masullo.Complete.EtaleToClassicalSite
