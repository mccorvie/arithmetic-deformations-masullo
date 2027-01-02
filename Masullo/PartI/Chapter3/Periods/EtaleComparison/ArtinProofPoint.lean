module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofValues
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLocal
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Cohomology of a one-point chart

A covering sieve on such a chart contains a split epimorphism. Thus
evaluation there preserves epimorphisms of abelian sheaves.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} (U : localHomeo.Over ⊤ T) [Subsingleton U.left] [Nonempty U.left]
local notation "K" => localTopology T

private theorem covers_identity (S : Sieve U) (h : S ∈ (K) U) : S (𝟙 U) := by
  obtain ⟨x⟩ := ‹Nonempty U.left›
  obtain ⟨V, f, hf, y, hy⟩ := h x
  let g : U.left ⟶ V.left := TopCat.ofHom ⟨fun _ => y, continuous_const⟩
  have hg : g ≫ f.left = 𝟙 U.left := TopCat.ext fun z => Subsingleton.elim _ _
  let j : U ⟶ V := MorphismProperty.Over.homMk g
    (by rw [← MorphismProperty.Over.w f, ← Category.assoc, hg, Category.id_comp]) trivial
  have hj : j ≫ f = 𝟙 U := MorphismProperty.Over.Hom.ext hg
  rw [← hj]
  exact S.downward_closed hf j

/-- The free abelian sheaf of a one-point object is projective. -/
theorem point_projective : Projective ((freeYoneda.{1} K).obj U) where
  factors {E F} f e he := by
    have : Sheaf.IsLocallySurjective e := (Sheaf.isLocallySurjective_iff_epi' Ab₁ e).mpr he
    obtain ⟨a, ha⟩ := covers_identity U _
      (Presheaf.imageSieve_mem K e.hom (sectionsEquiv.{1} U F f))
    refine ⟨(sectionsEquiv.{1} U E).symm a, (sectionsEquiv.{1} U F).injective ?_⟩
    rw [sectionsEquiv_naturality, Equiv.apply_symm_apply, ha, op_id, F.obj.map_id]
    rfl

/-- Positive cohomology vanishes on every one-point object, for all
abelian sheaves on the classical site. -/
theorem point_vanishing (B : Sheaf K Ab₁) (n : ℕ)
    (x : Ext.{2} ((freeYoneda.{1} K).obj U) B (n+1)) : x = 0 := by
  have := point_projective U
  exact Ext.eq_zero_of_projective x

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
