module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCovers
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPoint
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# A basis criterion and the zero-dimensional case

Check the two geometric conditions only on selected charts around
closed points. The restriction used twice is the restriction along
the composite arrow in the original site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

open Stacks.Cohomology.FreeYonedaUnivLE

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "J" => Scheme.smallEtaleTopology X
local notation "K" => localTopology C(s)

section

/-- The selected charts contain a neighbourhood of each closed point
of every étale object. -/
@[expose] def CoversClosed (P : X.Etale → Prop) : Prop :=
  ∀ (U : X.Etale) (x : U.left), IsClosed ({x} : Set U.left) →
    ∃ (V : X.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧ P V

/-- Positive classical cohomology classes on selected charts can be
killed locally at closed points by arrows of the small étale site. -/
@[expose] def KillsOn (P : X.Etale → Prop) (A : Ab₁) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → ∀ (V : X.Etale), P V →
    ∀ (a : Ext.{2} ((freeYoneda.{1} K).obj ((realize s).obj V))
      ((constantSheaf K Ab₁).obj A) (i+1)) (x : V.left), IsClosed ({x} : Set V.left) →
      ∃ (W : X.Etale) (f : W ⟶ V), killingSieve (realize s) a f ∧ x ∈ Set.range f.left

/-- The neighbourhoods in the basis can be refined a second time.
The successive restrictions of a class are the restriction along
the composite étale morphism. -/
theorem vanishing_of_basis (P : X.Etale → Prop) [LocallyOfFiniteType s] (A : Ab₁) (n : ℕ)
    (h : CoversClosed P) (k : KillsOn s P A n) : LocalVanishing s A n := by
  intro q hq U a
  apply cover_of_closed s
  intro x hx
  obtain ⟨V, i, ⟨y, hy⟩, hv⟩ := h U x hx
  let b := (Ext.mk₀ ((freeYoneda.{1} K).map ((realize s).map i))).comp a (zero_add (q+1))
  have hb : killingSieve (realize s) b ∈ (J) V :=
    cover_of_closed s _ (k q hq V hv b)
  obtain ⟨W, f, hf, z, hz⟩ := (mem_smallEtaleTopology_iff _).mp hb y
  refine ⟨W, f ≫ i, ?_, z, (congrArg i.left hz).trans hy⟩
  change (Ext.mk₀ ((freeYoneda.{1} K).map ((realize s).map (f ≫ i)))).comp a _ = 0
  rw [Functor.map_comp, Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc]
  exact hf

/-- A basis with preconnected classical total spaces suffices. -/
theorem imageClass_of_basis (P : X.Etale → Prop) [LocallyOfFiniteType s] (A : Ab₁) (n : ℕ)
    (h : CoversClosed P)
    (c : ∀ V : X.Etale, P V → PreconnectedSpace (complexPointSpace (V.hom ≫ s)))
    (k : KillsOn s P A n) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) n) := by
  refine imageClass_of_local s A n (constants_local s A ?_) (vanishing_of_basis s P A n h k)
  intro U x hx
  obtain ⟨V, f, hv, hp⟩ := h U x hx
  exact ⟨V, f, hv, c V hp⟩

end

section
/-- A chart isomorphic to the base point has exactly one complex point. -/
theorem point_space {Y : Scheme.{0}} (t : Y ⟶ pt) [IsIso t] :
    Nonempty (complexPointSpace t) ∧ Subsingleton (complexPointSpace t) :=
  ⟨⟨⟨inv t, IsIso.inv_hom_id _⟩⟩, ⟨fun a b =>
    Subtype.ext ((cancel_mono t).mp (a.property.trans b.property.symm))⟩⟩

/-- The local vanishing test on a point does not require any restriction
of the coefficient or further refinement. -/
theorem kill_on_point (A : Ab₁) (q : ℕ) (V : X.Etale) (h : IsIso (V.hom ≫ s))
    (a : Ext.{2} ((freeYoneda.{1} K).obj ((realize s).obj V))
      ((constantSheaf K Ab₁).obj A) (q+1)) (x : V.left) :
    ∃ (W : X.Etale) (f : W ⟶ V), killingSieve (realize s) a f ∧ x ∈ Set.range f.left := by
  have : Nonempty ((realize s).obj V).left := (point_space (V.hom ≫ s)).1
  have : Subsingleton ((realize s).obj V).left := (point_space (V.hom ≫ s)).2
  rw [point_vanishing _ _ _ a]
  exact ⟨V, 𝟙 _, Ext.comp_zero _ _ _ _ _, x, rfl⟩

/-- Every point of an object étale over the complex point is covered by
a section from the complex point. -/
theorem point_cover [Etale s] : CoversClosed (X := X) (fun V => IsIso (V.hom ≫ s)) := by
  intro U x _
  obtain ⟨j, hj, hjx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    (U.hom ≫ s) (𝟙 pt) x (Subsingleton.elim (α := pt) _ _)
  have : Etale j := by
    have : Etale (j ≫ U.hom ≫ s) := by rw [hj]; infer_instance
    exact Etale.of_comp j (U.hom ≫ s)
  let V := Scheme.Etale.mk (j ≫ U.hom)
  refine ⟨V, MorphismProperty.Over.homMk j rfl trivial, ⟨(default : pt), hjx⟩, ?_⟩
  change IsIso ((j ≫ U.hom) ≫ s)
  rw [Category.assoc, hj]
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The Artin map in every
degree for schemes étale over the complex point, with arbitrary constant
abelian coefficients, including the empty scheme. -/
theorem imageClass_etale [Etale s] (A : Ab₁) (n : ℕ) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) n) := by
  refine imageClass_of_basis s _ A n (point_cover s) ?_ ?_
  · intro V hv
    have := (point_space (V.hom ≫ s)).2
    infer_instance
  · intro q _ V hv a x _
    exact kill_on_point s A q V hv a x

end
end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
