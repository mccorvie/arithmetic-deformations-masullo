module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Comparison
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBound
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentPurity
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentReducedForms

/-!
# The canonical completed base change map is an isomorphism

Complete, Theorem II.3.8.4.1 and Equation (II.3.8.4.2), pp. 210–211
(`2:thm:p-etale`, lines 17454–17524).

For every Laurent chart over a perfect target the map `completedBaseChange`, which is determined by
the structure maps of the chart through `unit_completedBaseChange`, is an isomorphism. On the closed
fibre the Čech–Alexander cochains are compared with a bounded complex of flat modules. Purity over
the Noetherian closed fibre bounds the cohomology of all prime quotients, and this bound suffices
for the Koszul test on the map before completion.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The canonical map from derived extension of scalars
to the affine complex of the pushouts passes the Koszul test for `e` and `p`, for every marked
Čech–Alexander diagram and every perfect target. -/
theorem chartBaseChange_koszul (hD : D.IsCechAlexander) :
    KoszulAcyclic T.e (p.val : B') L.chartBaseChange := by
  obtain ⟨K, f, hf, hge, hle, hflat⟩ := cechAlexander_reduced_boundedFlat D hD
  have hn := closedFibre_isNoetherianRing p N
  exact L.chartBaseChange_koszul_of_closed hD (.inr (.inr ⟨_,
    primeQuotientBound_of_flatZigzag
      (fun M a ha hM hac P => acyclic_tensor_of_isStrictlyGE M hM hac a ha _)
      (closedFibreCochains_isStrictlyGE D) (closedFibreCochains_flat D hD)
      (.single ⟨⟨_, hge⟩, hflat, .inl ⟨f, hf⟩⟩) hle⟩))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211 and Equation (II.3.8.4.2), p. 210. The canonical map
`completedBaseChange` of every Laurent chart is an isomorphism. It is the map determined by the
chart inclusions through `unit_completedBaseChange`. -/
theorem completedBaseChange_isIso (hD : D.IsCechAlexander) : IsIso L.completedBaseChange :=
  L.isIso_completedBaseChange (L.chartBaseChange_koszul hD)

/-- Paper: Complete Equation (II.3.8.4.2), p. 210. The canonical map `completedBaseChange` as an
isomorphism from the completed derived extension of scalars to the complex of the pushouts. -/
@[expose] def completedBaseChangeIso (hD : D.IsCechAlexander) :
    (completionFunctor (Ideal.span {(p.val : B'), T.e})
      (Submodule.fg_span ((Set.finite_singleton T.e).insert (p.val : B')))).obj
        ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras)) ≅
      affineComplex L.charts :=
  have := L.completedBaseChange_isIso hD
  asIso L.completedBaseChange

/-- The underlying map of the isomorphism is `completedBaseChange`. -/
theorem completedBaseChangeIso_hom (hD : D.IsCechAlexander) :
    (L.completedBaseChangeIso hD).hom = L.completedBaseChange := rfl

end Masullo.ADIV.PrimeComparison.LaurentChart
