module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Presheaf
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Tests
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# The finite locally free crystals of higher direct images
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open CoefficientIdentification EffectivityUncompleted
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

open Masullo.PartII.Chapter2 (EtaleChart)
open ADIV.CompletionBridge Opposite

local notation "O" => crystalCoefficientRings g N k

open ADIV

theorem site_split (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (i : (EtaleChart g N k × ℕ+)ᵒᵖ) : Cohomology.Split (siteValue f N k i) :=
  Cohomology.Split.baseChange (completed_split f N k hG hp hs _ _) _
    (unit_isBaseChange (siteProjection N k i.unop.1 i.unop.2) _)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. All restrictions of the
cohomology presheaf are cartesian, including changes of precision. -/
theorem system_cartesian (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (d : ℤ) : FiniteCartesian (O) (system f N k d) := by
  refine ⟨fun i ↦ Cohomology.Split.projective d (site_split f N k hG hp hs i), fun {i j} t ↦ ?_⟩
  rw [chartPullback_eq]
  exact Cohomology.Split.cartesian _ d (site_split f N k hG hp hs i) _ (siteArrow_base f N k hG t)

/-- Étale descent in a single adic precision, by descent of the coefficient
ring and finite projectivity with cartesian restriction. -/
theorem system_sheaf (M : PresheafOfModules.{u} ((O) ⋙ forget₂ _ RingCat))
    (hM : FiniteCartesian (O) M) (m : ℕ+) :
    Presheaf.IsSheaf (EtaleChart.topology g N k)
      ((Prod.sectL (EtaleChart g N k) m).op ⋙ M.presheaf) := by
  let V := Prod.sectL (EtaleChart g N k) m
  let L := (PresheafOfModules.pushforward₀OfCommRingCat V (O)).obj M
  have hL : FiniteCartesian (V.op ⋙ (O)) L := by
    refine ⟨fun i ↦ hM.1 (V.op.obj i), fun {i j} t ↦ ?_⟩
    rw [chartPullback_pushforward₀]
    exact hM.2 _
  have : PreservesLimitsOfSize.{u,u+1} (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.adj.rightAdjoint_preservesLimits
  have h := Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u})
    (coefficientUnit_isSheaf g N k m)
  rw [isSheaf_iff_isSheaf_of_type] at h
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun X S hS ↦ projective_sheafFor (R := V.op ⋙ (O)) L hL S (h S hS)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The finite locally free
crystal of the indicated higher direct image with completed coefficients. -/
@[expose] def higherDirectImage (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (d : ℤ) : CompletedCoefficientCrystal g N k where
  system := system f N k d
  cartesian := system_cartesian f N k hG hp hs d
  sheafAt := system_sheaf N k _ (system_cartesian f N k hG hp hs d)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The even-degree variant. -/
@[expose] def higherDirectImageEven (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hz : EvenReduction (g := g) f N k)
    (d : ℤ) : CompletedCoefficientCrystal g N k :=
  higherDirectImage f N k hG hp (even_surjective f N k hG hp hz) d

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
