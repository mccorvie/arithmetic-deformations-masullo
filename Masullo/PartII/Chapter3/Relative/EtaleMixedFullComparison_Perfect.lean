module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Sections
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Finite

/-!
# Perfectness of the finite relative crystalline rows

Complete II.3.5.2.2, pp. 189–190. The finite affine calculation identifies
the row with the smooth proper affine de Rham model in the original
module universe. We also identify the augmentation after extension of
scalars along the canonical isomorphism at order one.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open DividedPowers Crystalline
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham ChartCech DiagramRoof
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] SmallSections.abelianSheaf SmallSections.enoughSheaf
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance] ambientScheme_proper ambientScheme_smooth

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

/-- Read the same comparison over the bundled tower level. -/
@[expose] def coverModelIso (a : SimplexCategory) (s : ChartSection C a.len n)
    {ι : Type u} [Finite ι] (U : ι → (pullback f C.U.hom).Opens)
    (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C))
    (hc : (⨆ i, U i) = ⊤) (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    (sections ((DiagramRoof.pre Z (levelRing C a n)).mapCochainComplexPlus.obj
      (plus (ordinary f C a n s)))).obj ≅ model f a s :=
  @SmallSections.diagramIso (CommRingCat.of (levelRing C a n)) (ambientScheme f s)
    (ambientToBase f s) _ _ (opens a s U) _ _ Z (ordinary f C a n s) inferInstance
    (inferInstanceAs (QuasiCompact (ambientToBase f s)))
    (inferInstanceAs (QuasiSeparated (ambientToBase f s)))
    (SmallSections.affine_diagonal (ambientToBase f s))
    (SmallSections.faces_intersections (fun i ↦ ambientToSource f s ⁻¹ᵁ U i)) (opens_cover a s U hc)
    (opens_affine Z a s U h hr) (finiteDiagramIso Z a s U h hr)

/-- Paper: Complete II.3.5.2.2, p. 189. Comparison for every order and every
section, by finite affine descent from the GB calculation. -/
theorem exists_modelIso (a : SimplexCategory) (s : ChartSection C a.len n) :
    Nonempty ((rowComplex f C a n).obj ≅ model f a s) := by
  obtain ⟨ι, hi, U, Z, _, hc, h, e⟩ := exists_presentation f C
  exact ⟨Plus.ι.mapIso (@asIso _ _ _ _ _ (e a n s)) ≪≫
    coverModelIso f a s U Z hc (fun j ↦ (h j).1) (fun j ↦ (h j).2)⟩

/-- Paper: Complete II.3.5.2.2, p. 189. An isomorphism for a chosen smooth lift. -/
@[expose] def rowModelIso (a : SimplexCategory) (s : ChartSection C a.len n) :
    (rowComplex f C a n).obj ≅ model f a s :=
  Classical.choice (exists_modelIso f a s)

/-- Paper: Complete II.3.5.2.2, p. 190. Perfectness of the actual crystalline
row over the specified coefficient ring at every positive order. -/
theorem row_perfect (C : Chart g) (a : SimplexCategory) (n : ℕ+) :
    IsPerfect (rowComplex f C a n).obj := by
  obtain ⟨s⟩ := nonempty_chartSection C a.len n
  exact isPerfect_of_iso (rowModelIso f a s) (model_isPerfect f a s)

/-- Perfectness of ordinary derived sections in every simplicial degree. -/
theorem forms_perfect (a : SimplexCategory) (s : ChartSection C a.len n) :
    IsPerfect (forms f a s).obj :=
  (row_perfect_iff f a s).mp (row_perfect f C a n)

/-- Paper: Complete (II.3.5.2.6), pp. 188–190. The order-one row over
the chart ring computes ordinary relative de Rham cohomology. -/
@[expose] def rowOneIso (C : Chart g) (a : SimplexCategory) :
    (totalDerivedExtensionScalars.{u, u, 0} (chartTruncationOne a.len C).toRingHom).functor.obj
      (rowComplex f C a 1).obj ≅ Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom) :=
  let s := Classical.choice (nonempty_chartSection C a.len 1)
  (totalDerivedExtensionScalars.{u, u, 0} (chartTruncationOne a.len C).toRingHom).functor.mapIso
    (rowModelIso f a s) ≪≫ modelOneIso f a s

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
