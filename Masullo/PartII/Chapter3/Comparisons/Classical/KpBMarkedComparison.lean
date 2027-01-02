module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBMarkedComparison_Tests
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure
import Mathlib.RingTheory.RingHom.Smooth

/-!
# `K_p` of a smooth affine and the marked Čech–Alexander complex

Complete, Theorem II.3.8.4.1, p. 211; Theorem II.3.7.1.2, pp. 202–204.

Let `U = Spec R` be a smooth affine over `A/I`, for example an affine open of a smooth scheme. The
`B`-linear complex `KpB` of `U` is computed on all charts of all affine étale schemes over `U`,
with the completed Adams envelopes. The affine complex of a Čech–Alexander diagram `D` of marked
prisms for a single chart of `R` is the complex from which the Laurent charts are built.

We construct a `B`-linear isomorphism between the two, after the universe lift of the site. Both
complexes are compared with the cochains on all prismatic tests over `U`: for `KpB` by evaluation
at the Adams envelopes, and for `D` by evaluation on strings of tests under its initial marked
prism. All these maps come from `B`-linear maps of cosimplicial modules. Then we prove that it carries the named Frobenius
`KpBFrobenius` to the Frobenius of the δ-structures of `D`. Neither Frobenius is defined by
transport. The fractions, the joint completion, the chart and the diagram are arbitrary.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite ChaoticNerve FibreEval NerveRoos
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) {N : AllOrders.Normalized G}
  (k : AllOrders.Choice) {p : Nat.Primes} (J : JointCompletion N)

local notation "𝐁" => CompletedBase J.prism p
local notation "φB" => completedFrobenius p J.normalization
local notation "A₁" => AdicCompletion G.I A ⧸ J.prism.I
local notation "ℛ" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "φT" => testFrobenius (JointCompletion.structureMap J f) J.normalization p

section Evaluation

variable (p) in
/-- Evaluation of the cochains on all tests at the marked Adams envelopes, as an isomorphism. -/
@[expose] def evaluationIso [Smooth f] :
    (total 𝐁).obj (replacement ℛ) ≅ KpB f N k p J :=
  @asIso _ _ _ _ ((total 𝐁).map (alphaAlgebra f N k p J)) (alphaAlgebra_isIso f N k p J)

/-- The comparison `alphaB` is this evaluation, after the computation of prismatic cohomology by
cochains on tests. -/
theorem alphaB_eq [Smooth f] :
    alphaB f N k p J = (testTotal_exists f N p J).choose.hom ≫ (evaluationIso f k p J).hom := by rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluation at the marked Adams envelopes carries
the Frobenius of the tests to the Frobenius of `K_p`. -/
theorem evaluationIso_frobenius [Smooth f] :
    (evaluationIso f k p J).hom ≫ KpBFrobenius f N k p J =
      totalSemilinear (replacement ℛ) φB (stringTwist φT) ≫
        (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map
          (evaluationIso f k p J).hom := by
  have h₁ := totalSemilinear_eq (KpAlgebra f N k p J) φB
    (frobeniusCochains (markedCharts f N k p J).test)
  have h₂ := totalSemilinear_eq (replacement ℛ) φB (stringTwist φT)
  refine (congrArg ((evaluationIso f k p J).hom ≫ ·) h₁).trans
    (Eq.trans ?_ (congrArg (· ≫ (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map
      (evaluationIso f k p J).hom) h₂).symm)
  exact derivedTwist_natural (ModuleCat.restrictScalars.{u+1} φB)
    (g := Functor.whiskerRight (alphaAlgebra f N k p J) _)
    (h := Functor.whiskerRight (alphaAlgebra f N k p J) _)
    (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

end Evaluation

section Affine

variable {U : X.AffineEtale} [IsIso U.hom]
  [Algebra (AdicCompletion G.I A ⧸ J.prism.I) U.left.unop]
  {V : PrimeComparison.Chart J.prism U.left.unop}

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Let `X` be affine with coordinate ring `R`. The
`B`-linear complex `K_p(X)` is the affine complex of every Čech–Alexander diagram of every chart
of `R`. The target is lifted to the universe of the site. -/
@[expose] def kpIso [Smooth f]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap A₁ U.left.unop)) = U.hom ≫ J.structureMap f)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    KpB f N k p J ≅ (raise 𝐁).obj (affineComplex D.algebras) :=
  (evaluationIso f k p J).symm ≪≫ testsIso hU D hD

/-- The isomorphism is determined by evaluation: a cochain on tests and its value in `K_p` and in
the Čech–Alexander complex agree on strings of tests with a map from the initial marked prism. -/
theorem kpIso_eval [Smooth f]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap A₁ U.left.unop)) = U.hom ≫ J.structureMap f)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    (total 𝐁).map (alphaAlgebra f N k p J) ≫ (kpIso f k J hU D hD).hom ≫
        (liftCochains (underlying D.algebras)).inv ≫ DerivedCategory.Q.map ((cochains _).map
          (nerveStrings ℛ (markedTests_isNerve hU D hD))) =
      (total 𝐁).map (rootStrings ℛ ((markedTests hU D).obj ⦋0⦌)) := by
  have h := stringsIso_hom ℛ (markedTests_isNerve hU D hD)
  refine Eq.trans ?_ h
  refine (congrArg ((evaluationIso f k p J).hom ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact Iso.hom_inv_id_assoc (evaluationIso f k p J) _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Composed with the comparison `alphaB` the
isomorphism is the evaluation of prismatic cohomology on the Čech–Alexander diagram. -/
theorem alphaB_kpIso [Smooth f]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap A₁ U.left.unop)) = U.hom ≫ J.structureMap f)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    alphaB f N k p J ≫ (kpIso f k J hU D hD).hom =
      (testTotal_exists f N p J).choose.hom ≫ (testsIso hU D hD).hom := by
  refine (Category.assoc _ _ _).trans (congrArg ((testTotal_exists f N p J).choose.hom ≫ ·) ?_)
  exact Iso.hom_inv_id_assoc (evaluationIso f k p J) _

/-- Paper: Complete Theorem II.3.8.4.1, p. 211, and Equation (II.3.8.4.2), pp. 210–211. The
isomorphism carries the named Frobenius of `K_p` to the Frobenius given by the δ-structures of the
Čech–Alexander diagram. The last arrow interchanges the universe lift and the restriction of
scalars along the Frobenius of `B`; it is the identity on elements. -/
theorem kpIso_frobenius [Smooth f]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap A₁ U.left.unop)) = U.hom ≫ J.structureMap f)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    KpBFrobenius f N k p J ≫ (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map
        (kpIso f k J hU D hD).hom =
      (kpIso f k J hU D hD).hom ≫ (raise 𝐁).map (markedFrobenius D) ≫
        (restrictRaise φB).hom.app _ := by
  have h₁ := evaluationIso_frobenius f k (p := p) J
  have h₂ := testsIso_frobenius hU D hD
  rw [← cancel_epi (evaluationIso f k p J).hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·)
    ((ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map_comp _ _).symm).trans ?_
  have h₃ : (evaluationIso f k p J).hom ≫ (kpIso f k J hU D hD).hom = (testsIso hU D hD).hom :=
    Iso.hom_inv_id_assoc (evaluationIso f k p J) _
  refine (congrArg (fun t => _ ≫
    (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map t) h₃).trans (h₂.trans ?_)
  exact (congrArg (· ≫ _) h₃.symm).trans (Category.assoc _ _ _)

end Affine

section Spec

variable {R : Type u} [CommRing R] (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The scalars of the coordinate ring over the special fibre of the joint completion, for an
affine scheme over `A/I`. -/
@[expose] def affineScalars : A₁ →+* R := (Spec.preimage (J.structureMap g)).hom

theorem affineScalars_spec :
    Spec.map (CommRingCat.ofHom (affineScalars J g)) = J.structureMap g :=
  Spec.map_preimage _

/-- On `A/I` the scalars are the given ones. -/
theorem affineScalars_residue (x : A ⧸ G.I) :
    affineScalars J g (J.residueMap x) = (Spec.preimage g).hom x := by
  let e := RingEquiv.ofBijective _ J.residueMap_bijective
  have h : CommRingCat.ofHom (affineScalars J g) =
      CommRingCat.ofHom e.symm.toRingHom ≫ Spec.preimage g := by
    apply Spec.map_injective
    rw [affineScalars_spec, Spec.map_comp, Spec.map_preimage]
    rfl
  have h' := congrArg (fun t => t.hom (J.residueMap x)) h
  exact h'.trans (congrArg (Spec.preimage g).hom (e.symm_apply_apply x))

theorem affineScalars_smooth [Smooth g] : (affineScalars J g).Smooth := by
  have h : Smooth (J.structureMap g) := (J.smooth_structureMap_iff g).mpr inferInstance
  rw [← affineScalars_spec J g] at h
  exact (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mp h

variable (p) in
/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. Every finite set of generators of the
coordinate ring of a smooth affine is the generating set of a chart with a Čech–Alexander diagram
over the joint completion. -/
theorem exists_cechAlexander [Smooth g] (S : Finset R)
    (hS : letI := (affineScalars J g).toAlgebra; Algebra.adjoin A₁ (S : Set R) = ⊤) :
    letI := (affineScalars J g).toAlgebra
    ∃ V : PrimeComparison.Chart J.prism R, V.generators = S ∧
      ∃ D : MarkedDiagram J.normalization V p, D.IsCechAlexander := by
  let := (affineScalars J g).toAlgebra
  obtain ⟨V, hV⟩ := chart_exists J.normalization (affineScalars_smooth J g) S hS
  obtain ⟨D, _, hD, _⟩ := resolutions_exist J.normalization V p
  exact ⟨V, hV, D, hD⟩

/-- A smooth affine has a finite set of generators over the joint completion. -/
theorem exists_generators [Smooth g] :
    letI := (affineScalars J g).toAlgebra
    ∃ S : Finset R, Algebra.adjoin A₁ (S : Set R) = ⊤ := by
  let := (affineScalars J g).toAlgebra
  have : Algebra.Smooth A₁ R := affineScalars_smooth J g
  have : Algebra.FiniteType A₁ R := inferInstance
  exact this.out

variable [Algebra (AdicCompletion G.I A ⧸ J.prism.I) R] {V : PrimeComparison.Chart J.prism R}

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On a smooth affine `Spec R` over `A/I` the
`B`-linear complex `K_p` is the affine complex of every Čech–Alexander diagram of `R`, the diagram
from which the Laurent charts of Theorem II.3.8.4.1 are built. -/
@[expose] def kpIsoSpec [Smooth g]
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    KpB g N k p J ≅ (raise 𝐁).obj (affineComplex D.algebras) :=
  letI : Algebra A₁ (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))).left.unop :=
    inferInstanceAs (Algebra A₁ R)
  haveI : IsIso (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))).hom :=
    inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R))))
  kpIso (U := Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))) g k J
    (hR.trans (Category.id_comp _).symm) D hD

/-- Paper: Complete Theorem II.3.8.4.1, p. 211, and Equation (II.3.8.4.2), pp. 210–211. On a
smooth affine the isomorphism carries `KpBFrobenius` to the Frobenius of the δ-structures of the
Čech–Alexander diagram. -/
theorem kpIsoSpec_frobenius [Smooth g]
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    KpBFrobenius g N k p J ≫ (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map
        (kpIsoSpec k J g hR D hD).hom =
      (kpIsoSpec k J g hR D hD).hom ≫ (raise 𝐁).map (markedFrobenius D) ≫
        (restrictRaise φB).hom.app _ :=
  letI : Algebra A₁ (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))).left.unop :=
    inferInstanceAs (Algebra A₁ R)
  haveI : IsIso (Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))).hom :=
    inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R))))
  kpIso_frobenius (U := Scheme.AffineEtale.mk (𝟙 (Spec (CommRingCat.of R)))) g k J
    (hR.trans (Category.id_comp _).symm) D hD

end Spec

section Open

variable {R : Type u} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X)

variable (p) in
/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Let `X` be smooth over `A/I` and let
`j : Spec R ⟶ X` be an affine open. There are a chart of `R` and a Čech–Alexander diagram `D` over
the joint completion, and a `B`-linear isomorphism from `K_p(Spec R)` to the affine complex of `D`
which carries `KpBFrobenius` to the Frobenius of the δ-structures of `D`. -/
theorem exists_kpIso_open [Smooth f] [IsOpenImmersion j] :
    letI := (affineScalars J (j ≫ f)).toAlgebra
    ∃ (V : PrimeComparison.Chart J.prism R) (D : MarkedDiagram J.normalization V p)
      (_ : D.IsCechAlexander) (e : KpB (j ≫ f) N k p J ≅ (raise 𝐁).obj (affineComplex D.algebras)),
      KpBFrobenius (j ≫ f) N k p J ≫
          (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map e.hom =
        e.hom ≫ (raise 𝐁).map (markedFrobenius D) ≫ (restrictRaise φB).hom.app _ := by
  let := (affineScalars J (j ≫ f)).toAlgebra
  obtain ⟨S, hS⟩ := exists_generators J (j ≫ f)
  obtain ⟨V, _, D, hD⟩ := exists_cechAlexander p J (j ≫ f) S hS
  exact ⟨V, D, hD, kpIsoSpec k J (j ≫ f) (affineScalars_spec J (j ≫ f)) D hD,
    kpIsoSpec_frobenius k J (j ≫ f) (affineScalars_spec J (j ≫ f)) D hD⟩

end Open

end Masullo.ADIV.PrimeComparison.KpBMarked
