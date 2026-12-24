module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Projection
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification

/-!
# The pro-étale projection on both sides of formal analytification

Paper: Complete, I.3.5.3.2, pp. 103–104. On the formal side we use
the unit ball and on the algebraic side all radii. Neither local
Noetherianity argument requires the properness comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory TauCeti Huber ValuationSpectrum TopologicalSpace
open PreAdicSpace Analytification
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

section

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T0Space R]
    [IsStronglyNoetherian R] (S : Pair R)

private theorem strongTest : isStronglyNoetherianAffinoid (Test.ofStrong S).space.obj := by
  let h := (Test.ofStrong S).sheaf
  obtain ⟨P, hP, _⟩ := h.exists_compatible_isSheaf
  exact (isStronglyNoetherianAffinoid_iff _).mpr
    ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, S, P, hP,
      ⟨isAdic.ι.mapIso (AdicSpace.ofPairIsoOfPresentation S h P hP)⟩⟩

private theorem strongQuotient (J : Ideal R) (h : IsClosed (J : Set R)) :
    isStronglyNoetherianAffinoid (Test.quotient S J h).space.obj := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (R ⧸ J)
  have _ : IsUniformAddGroup (R ⧸ J) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (R ⧸ J) := QuotientAddGroup.completeSpace_right _ J.toAddSubgroup
  have _ : T1Space (R ⧸ J) := (Ideal.Quotient.t1Space_iff J).mpr h
  have _ := IsStronglyNoetherian.quotient J h
  exact strongTest (S.quotient J)

private theorem neighborhood {X Y : PreAdicSpace.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (h : isStronglyNoetherianAffinoid Y) (y : Y) :
    ∃ U ∈ X.stronglyNoetherianAffinoidOpens, f.base y ∈ U := by
  let O : Opens X := ⟨Set.range f.base, f.isOpenEmbedding.isOpenMap.isOpen_range⟩
  refine ⟨O, (mem_propOpens_iff _).mpr ?_, y, rfl⟩
  exact isStronglyNoetherianAffinoid.prop_of_iso
    (IsOpenImmersion.isoRestrictOfRangeEq f (O := O) rfl) h

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])} (D : ModelCover p)

/-- Strongly noetherian affinoids at every radius of a polynomial presentation. -/
theorem strongChart {A : Type} [CommRing A] [Algebra K A] (P : Presentation K A) (n : ℕ) :
    isStronglyNoetherianAffinoid (P.chart n).space.obj :=
  strongQuotient P.disc (P.relations n) (P.closed_relations n)

/-- Paper: Complete, I.3.5.3.2, p. 103. The formal generic fibre admits the
analytic pro-étale projection. -/
theorem rigid_analytic : D.rigid.IsLocallyNoetherianAnalytic := by
  rw [AdicSpace.isLocallyNoetherianAnalytic_def]
  intro x
  obtain ⟨i, y, rfl⟩ := (D.atlas .formal).cover x
  exact neighborhood ((D.atlas .formal).incl i)
    (isStronglyNoetherianAffinoid.prop_of_iso (isAdic.ι.mapIso (D.U i).chartIso)
      (strongChart (D.U i).P 0)) y

/-- Paper: Complete, I.3.5.3.2, p. 103. The algebraic analytification admits
the analytic pro-étale projection. -/
theorem analytification_analytic : D.analytification.IsLocallyNoetherianAnalytic := by
  rw [AdicSpace.isLocallyNoetherianAnalytic_def]
  intro x
  obtain ⟨i, y, rfl⟩ := (D.atlas .algebraic).cover x
  obtain ⟨n, z, rfl⟩ := (D.U i).P.cover y
  let f : ((D.U i).P.chart n).space.obj ⟶ ((D.atlas .algebraic).U i).X := ((D.U i).P.incl n).hom
  have : IsOpenImmersion f := (D.U i).P.incl_open n
  exact neighborhood (f ≫ (D.atlas .algebraic).incl i)
    (strongChart (D.U i).P n) z

end Masullo.Foundations.PrismaticSite.ProEtale
