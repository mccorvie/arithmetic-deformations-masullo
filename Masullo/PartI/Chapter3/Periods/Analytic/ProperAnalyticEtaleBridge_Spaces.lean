module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Scheme
public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Analytifying the objects and arrows of the algebraic étale site

Paper: Complete Theorem I.3.5.3.2, p. 103. Work over an arbitrary complete
nonarchimedean field. The construction uses the given cover on the base and
an affine presentation of each étale scheme, without any inhabitedness
or quasi-compactness requirement on the scheme or the étale objects.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)}

section Charts

private theorem quotient_affinoid {R : Type} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
    [T0Space R] [IsStronglyNoetherian R] (P : Pair R) (J : Ideal R) (hJ : IsClosed (J : Set R)) :
    PreAdicSpace.isStronglyNoetherianAffinoid (Test.quotient P J hJ).space.obj := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (R ⧸ J)
  have _ : IsUniformAddGroup (R ⧸ J) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (R ⧸ J) := QuotientAddGroup.completeSpace_right _ J.toAddSubgroup
  have _ : T1Space (R ⧸ J) := (Ideal.Quotient.t1Space_iff J).mpr hJ
  have _ := IsStronglyNoetherian.quotient J hJ
  let S := P.quotient J
  let a := (Test.quotient P J hJ).sheaf.exists_compatible_isSheaf
  let e := AdicSpace.ofPairIsoOfPresentation S (Test.quotient P J hJ).sheaf a.choose a.choose_spec.1
  exact PreAdicSpace.isStronglyNoetherianAffinoid.prop_of_iso
    ((PreAdicSpace.isAdic.ι).mapIso e.symm)
    (PreAdicSpace.isStronglyNoetherianAffinoid_presentationLimitPreAdicSpace S
      a.choose a.choose_spec.1)

private theorem affinoid_neighbourhood {V W : PreAdicSpace.{0}} (j : V ⟶ W)
    [PreAdicSpace.IsOpenImmersion j] (hV : PreAdicSpace.isStronglyNoetherianAffinoid V)
    (x : V) : ∃ U ∈ W.stronglyNoetherianAffinoidOpens, j.base x ∈ U := by
  let U : TopologicalSpace.Opens W := ⟨Set.range j.base, j.isOpenEmbedding.isOpen_range⟩
  have e : V ≅ W.restrict U.isOpenEmbedding :=
    PreAdicSpace.IsOpenImmersion.isoRestrictOfRangeEq j rfl
  exact ⟨U, (PreAdicSpace.mem_propOpens_iff _).mpr
    (PreAdicSpace.isStronglyNoetherianAffinoid.prop_of_iso e hV), ⟨x, rfl⟩⟩

/-- Every point of the glued analytification has a strongly noetherian
affinoid neighbourhood coming from one of the bounded coordinate charts. -/
theorem locallyNoetherian (D : SchemeCover s) : D.space.IsLocallyNoetherianAnalytic := by
  apply AdicSpace.isLocallyNoetherianAnalytic_def.mpr
  intro x
  obtain ⟨i, y, rfl⟩ := D.atlas.cover x
  let P := (D.U i).P
  obtain ⟨n, z, rfl⟩ := P.cover y
  have hcomp : PreAdicSpace.IsOpenImmersion ((P.incl n).hom ≫ D.atlas.incl i) :=
    @PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _ (P.incl_open n) (D.atlas.incl_open i)
  exact affinoid_neighbourhood ((P.incl n).hom ≫ D.atlas.incl i)
    (quotient_affinoid P.disc (P.relations n) (P.closed_relations n)) z

end Charts

section Covers

/-- The finite polynomial presentations in the given cover imply local finite type. -/
theorem locallyOfFiniteType (D : SchemeCover s) : LocallyOfFiniteType s := by
  let V : X.AffineOpenCover := {
    I₀ := D.I
    X := fun i => CommRingCat.of (D.U i).A
    f := fun i => (D.U i).j
    idx := fun x => (D.cover x).choose
    covers := fun x => (D.cover x).choose_spec
    map_prop := fun i => (D.U i).opened }
  have : ∀ i, IsAffine (V.openCover.X i) := fun i => inferInstanceAs (IsAffine (Spec (V.X i)))
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType.{0})
    (f := s) V.openCover ?_
  intro i
  apply HasRingHomProperty.appTop (@LocallyOfFiniteType.{0})
  change LocallyOfFiniteType ((D.U i).j ≫ s)
  rw [(D.U i).base_eq]
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{0})).mpr
    (RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr
        ⟨(D.U i).P.d, (D.U i).P.q, (D.U i).P.onto⟩))

private def affineChart (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    (R : CommRingCat.{0}) (j : Spec R ⟶ X) [IsOpenImmersion j] : AlgebraicOpen s :=
  letI : Algebra K R := (Spec.preimage (j ≫ s)).hom.toAlgebra
  have h : j ≫ s = sp (algebraMap K R) := (Spec.map_preimage (j ≫ s)).symm
  have hft : LocallyOfFiniteType (sp (algebraMap K R)) := h ▸ inferInstanceAs
    (LocallyOfFiniteType (j ≫ s))
  haveI : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{0})).mp hft)
  let a := IsTateRing.exists_isPseudoUniformizer (A := K)
  { A := R
    j := j
    base_eq := h
    P := (Presentation.exists_of_finiteType K R a.choose_spec).choose }

/-- Canonical choice of a cover for each locally finite type scheme. -/
def schemeCover (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] : SchemeCover s where
  I := X.affineOpenCover.I₀
  U i := affineChart s _ (X.affineOpenCover.f i)
  cover x := ⟨X.affineOpenCover.idx x, X.affineOpenCover.covers x⟩

variable (D : SchemeCover s)

/-- The cover used to analytify an object of the small étale site. -/
def etaleCover (U : X.Etale) : SchemeCover (U.hom ≫ s) :=
  letI := locallyOfFiniteType D
  schemeCover _

end Covers

section Arrows

variable (D : SchemeCover s) {U V W : X.Etale}

/-- The structure map of the analytification of an étale scheme. -/
@[expose] def anProjection (U : X.Etale) : (etaleCover D U).space ⟶ D.space :=
  (etaleCover D U).map D U.hom rfl

/-- The arrow of analytifications underlying an arrow in the étale site. -/
@[expose] def anMap (f : U ⟶ V) : (etaleCover D U).space ⟶ (etaleCover D V).space :=
  (etaleCover D U).map (etaleCover D V) f.left
    (by rw [← Category.assoc, MorphismProperty.Over.w f])

theorem anMap_projection (f : U ⟶ V) :
    anMap D f ≫ anProjection D V = anProjection D U := by
  unfold anMap anProjection
  rw [SchemeCover.map_comp]
  congr 1
  exact MorphismProperty.Over.w f

theorem anMap_id (U : X.Etale) : anMap D (𝟙 U) = 𝟙 _ :=
  (etaleCover D U).map_id

theorem anMap_comp (f : U ⟶ V) (g : V ⟶ W) : anMap D (f ≫ g) = anMap D f ≫ anMap D g :=
  ((etaleCover D U).map_comp (etaleCover D V) (etaleCover D W) f.left g.left
    (by rw [← Category.assoc, MorphismProperty.Over.w f])
    (by rw [← Category.assoc, MorphismProperty.Over.w g])).symm

/-- Analytification into the slice of adic spaces. -/
@[expose] def anOver : X.Etale ⥤ Over D.space where
  obj U := Over.mk (anProjection D U)
  map f := Over.homMk (anMap D f) (anMap_projection D f)
  map_id U := Over.OverMorphism.ext (anMap_id D U)
  map_comp f g := Over.OverMorphism.ext (anMap_comp D f g)

end Arrows

end Masullo.Complete.BettiLattices.ProperBeta
