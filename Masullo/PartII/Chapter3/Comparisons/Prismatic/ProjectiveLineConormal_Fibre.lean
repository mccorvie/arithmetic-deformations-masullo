module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Completion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Scalars
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_LineChange
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts

/-!
# The reduction of the completed cohomology of the projective line

Complete, Theorem II.3.8.3.1 and Proposition II.3.8.3.2, pp. 209–210. Let `C = B/J` be the residue ring
of the completed prism at `p`. We identify `C ⊗ᴸ_Â C_A(ℙ¹)` with the derived global sections of the
Hodge–Tate complex on the Adams pullback of the projective line over `Â/Î` (`reducedSections`). The
identification is the completion map `C_A(ℙ¹) → K_p(ℙ¹)`, followed by the primewise comparison
`adamsAlphaB` and the evaluation of the Hodge–Tate complex. The projective lines over `A/I` and `Â/Î` are
identified through `A/I ≅ Â/Î`.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.OpenDescent Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.UncompletedSiteCompletion
open Masullo.ADIV.PrimeComparison.Prismatic
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X X' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {f' : X' ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- The Adams pullbacks of isomorphic schemes are isomorphic. -/
def adamsTargetIso (j : X' ≅ X) (h : j.hom ≫ f = f') : adamsOver p N f' ≅ adamsOver p N f :=
  (schemeCompletion (completedBP p N)).mapIso
    (X := Over.mk (pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
    (Y := Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
    (Over.isoMk (asIso (pullback.map f' _ f _ j.hom (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans h.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)))
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- The prismatic cohomology of the Adams pullbacks of isomorphic schemes. -/
def adamsDeltaIso (j : X' ≅ X) (h : j.hom ≫ f = f') :
    RGammaDelta (completedBP p N) (adamsOver p N f') ≅ RGammaDelta (completedBP p N) (adamsOver p N f) :=
  (deltaFunctor (completedBP p N)).mapIso (adamsTargetIso p N j h).symm.op

/-- The isomorphism `adamsDeltaIso` is induced by the map of fibre products. -/
theorem adamsDeltaIso_def (j : X' ≅ X) (h : j.hom ≫ f = f') : ∃ (h₁ : _) (h₂ : _) (_ : IsIso (pullback.map f'
      (Spec.map (CommRingCat.ofHom (completedResidue G p))) f
      (Spec.map (CommRingCat.ofHom (completedResidue G p))) j.hom (𝟙 _) (𝟙 _) h₁ h₂)) (h₃ : _),
    adamsDeltaIso p N j h = (deltaFunctor (completedBP p N)).mapIso
      ((schemeCompletion (completedBP p N)).mapIso
        (X := Over.mk (pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
        (Y := Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
        (Over.isoMk (asIso (pullback.map f' _ f _ j.hom (𝟙 _) (𝟙 _) h₁ h₂)) h₃)).symm.op :=
  ⟨(Category.comp_id _).trans h.symm, (Category.comp_id _).trans (Category.id_comp _).symm,
    inferInstance, (pullback.lift_snd _ _ _).trans (Category.comp_id _), rfl⟩

end Adams

section Line

attribute [local instance] projectiveLine_smooth

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)

/-- The projective line over `A/I`, read over `Â/Î`, is the projective line over `Â/Î`. -/
private def lineChange : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (A ⧸ G.I)) ≅
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (Â ⧸ J.prism.I)) :=
  lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm

private theorem lineChange_structure :
    (lineChange N J).hom ≫ projectiveLineMap (Â ⧸ J.prism.I) = J.structureMap ℙ :=
  lineIso_structure (RingEquiv.ofBijective _ J.residueMap_bijective).symm

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The object `C ⊗ᴸ_B K_p(ℙ¹)` is the object of
derived global sections of the Hodge–Tate complex on the Adams pullback of the projective line over the
residue ring of the completed prism. -/
def fibreSections : (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.obj
    (KpB ℙ N k p J) ≅ adamsLineSections p J.normalization :=
  (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.mapIso
      ((adamsAlphaB ℙ N k p J).symm ≪≫
        adamsDeltaIso p J.normalization (lineChange N J) (lineChange_structure N J)) ≪≫
    adamsHodgeTateEval p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)) (FormalEt.whole _)

private theorem transition_absorb {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Y' Z : C} {W : D} {a : X ≅ Y} {a' : X ≅ Y'} {t : Y ≅ Y'} (h : a ≪≫ t = a') (b : X ≅ Z)
    (c : F.obj Z ≅ W) :
    F.map t.hom ≫ (F.mapIso (a'.symm ≪≫ b) ≪≫ c).hom = (F.mapIso (a.symm ≪≫ b) ≪≫ c).hom := by
  subst h
  simp

/-- Paper: Complete, Theorem II.3.7.1.2, p. 202, and Proposition II.3.8.3.2, p. 210. The identifications
`fibreSections` for the two choices of fractions correspond under the isomorphism of `K_p(ℙ¹)` which
fixes the marked envelopes. -/
theorem fibreSections_choice (k₁ k₂ : AllOrders.Choice) :
    (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.map
        (chartTransition (markedCharts ℙ N k₁ p J) (markedCharts ℙ N k₂ p J)).hom ≫
      (fibreSections N k₂ p J).hom = (fibreSections N k₁ p J).hom :=
  transition_absorb _ (((congrArg (· ≪≫ _) (alphaCharts_markedCharts ℙ N k₁ p J).symm).trans
    (alphaCharts_transition (markedCharts ℙ N k₁ p J) (markedCharts ℙ N k₂ p J))).trans
      (alphaCharts_markedCharts ℙ N k₂ p J)) _ _

/-- Paper: Complete, Theorem II.3.8.3.1 and Proposition II.3.8.3.2, pp. 209–210. The identification of
`C ⊗ᴸ_Â C_A(ℙ¹)` with the derived global sections of the Hodge–Tate complex on the Adams pullback of the
projective line. -/
def reducedSections (hc : G.IsICrystalline) :
    (extendRaise (residueMap N p J)).obj (DerivedCategory.Plus.ι.obj (completedSiteCohomology ℙ N k)) ≅
      adamsLineSections p J.normalization :=
  @asIso _ _ _ _ (reductionHom ℙ N k p J) (line_reductionHom_isIso N k p J hc) ≪≫ fibreSections N k p J

/-- The identification is the map given by the completion at `p`, followed by `fibreSections`. -/
theorem reducedSections_hom (hc : G.IsICrystalline) :
    (reducedSections N k p J hc).hom = reductionHom ℙ N k p J ≫ (fibreSections N k p J).hom := by rfl

/-- The isomorphism `fibreSections` is the primewise comparison, followed by the identification of the two
projective lines and the evaluation of the Hodge–Tate complex. -/
theorem fibreSections_def : ∃ h : (lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm).hom ≫
      projectiveLineMap (Â ⧸ J.prism.I) = J.structureMap (projectiveLineMap (A ⧸ G.I)),
    have := projectiveLine_smooth (A ⧸ G.I)
    have := projectiveLine_smooth (Â ⧸ J.prism.I)
    fibreSections N k p J =
      (totalDerivedExtensionScalars.{u, u, u + 1} (residueQuotient N p J)).functor.mapIso
        ((adamsAlphaB (projectiveLineMap (A ⧸ G.I)) N k p J).symm ≪≫ adamsDeltaIso p J.normalization
          (lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm) h) ≪≫
      adamsHodgeTateEval p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)) (FormalEt.whole _) :=
  ⟨lineChange_structure N J, rfl⟩

end Line

end Masullo.ADIV.LineConormal
