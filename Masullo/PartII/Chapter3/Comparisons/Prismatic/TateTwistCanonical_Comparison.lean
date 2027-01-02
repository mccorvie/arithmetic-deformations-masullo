module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Composition
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Edge
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_LineChange
import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_LineChange
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Equality of the Tate specialization with the canonical specialization

Paper: Complete ed. 2026-12-13, Theorem II.3.8.1.2 (c4), pp. 206–207, TeX 17151–17188.
Proves `tateSpecialization k p J hc n = canonicalSpecialization k p J hc n` in every weight `n : ℤ`.
-/

public section
noncomputable section

section
namespace Masullo.ADIV.TateTwist
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.CompletedSupplements (JointCompletion raise restrictBase)
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.PrimeComparison.LineCohomology
open Masullo.ADIV.PrimeComparison.HodgeTateChart
open Masullo.ADIV.UncompletedSiteCompletion
open Masullo.ADIV.ProjectiveLineTate (inverseTate unitCofiber toUnitCofiber unitCofiber_distinguished)
open Masullo.ADIV.LineConormal (extendRaise reducedHomology cohomologyAt tateCofibre cofiberConormal reducedConormal reducedSections adamsLineEdge adamsLineConormal conormalDual twistedLogClass twistedLogClass_apply)
open CochainComplex.DerivedExtensionScalars
open TauCeti
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
local notation "Â" => AdicCompletion G.I A
local notation "𝐏" => completedBP p (JointCompletion.normalization J)
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))

/-- The reduction of a class of `A{-1}` is the base change `1 ⊗ t`, followed by `reductionHom`. -/
private theorem reduction_eq (x : inverseTateLine N k)
    (t : (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k))
    (ht : ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)).hom t =
        cofiberClass N k x) :
    inverseTateReduction N k p J x =
     have := projectiveLine_smooth (A ⧸ G.I)
     ((cohomologyAt Ā 2).map (LineConormal.reductionHom (projectiveLineMap (A ⧸ G.I)) N k p J)).hom
      (baseChangeClass (LineConormal.residueMap N p J) (lineCohomology N k) 2 t) := by
  have := projectiveLine_smooth (A ⧸ G.I)
  have h : ringClassEquiv (lineCohomology N k) 2 (inverseTateClass N k x) = t :=
    (existsUnique_lineClass N k x).unique ((inverseTateClass_spec N k x).trans (cofiberClass_apply N k x).symm) ht
  obtain ⟨z, hz, hy⟩ := reductionClass_spec (projectiveLineMap (A ⧸ G.I)) N k p J 2 (inverseTateClass N k x)
  rw [← h, inverseTateReduction_apply]
  exact (reductionHom_class (projectiveLineMap (A ⧸ G.I)) N k p J 2 (inverseTateClass N k x) z _ hz hy).symm
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
  {K : DerivedCategory C}
open DerivedCategory

/-- The two constructions of the edge isomorphism agree. -/
private theorem edgeIso_eq (hF : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    (hK : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor D 2).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor D 3).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K))))) :
    edgeIso F hF hK h₀₂ h₂₀ h₃₀ = LineConormal.edgeIso F hF hK h₀₂ h₂₀ h₃₀ := by
  obtain ⟨e, he, i₁, i₂, i₃, i₄, h⟩ := edgeIso_def F hF hK h₀₂ h₂₀ h₃₀
  obtain ⟨e', he', j₁, j₂, j₃, j₄, h'⟩ := LineConormal.edgeIso_def F hF hK h₀₂ h₂₀ h₃₀
  obtain rfl : e = e' := (existsUnique_singleAt (middle K) 1 (middle_ge K) (middle_le K)).unique he he'
  exact h.trans h'.symm
end
section
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (Y : PadicFormalTarget P)
local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- The two constructions of the edge map of forms agree. -/
private theorem formsEdge_eq (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology Y j 0 i)) :
    formsEdge Y K hK w hv = LineConormal.formsEdge Y K hK w hv := by
  obtain ⟨h₁, h₂, h₃, h⟩ := formsEdge_def Y K hK w hv
  obtain ⟨_, _, _, h'⟩ := LineConormal.formsEdge_def Y K hK w hv
  rw [h, h', edgeIso_eq]
end

/-- The edge map of the projective line is `adamsLineEdge` after `lineFibreSections`. -/
private theorem lineEdge_eq (hv) : lineEdge N k p J hv =
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).mapIso (lineFibreSections N k p J) ≪≫
     adamsLineEdge p J.normalization :=
  (lineEdge_def N k p J hv).trans (congrArg (_ ≪≫ ·) ((formsEdge_eq _ _ _ _ hv).trans
    (LineConormal.adamsLineEdge_def p J.normalization).symm))

section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The two constructions of the isomorphism of projective lines agree. -/
private theorem lineIso_eq {T T' : Type u} [CommRing T] [CommRing T'] (e : T ≃+* T') :
    lineIso e = LineConormal.lineIso e := by
  obtain ⟨φ, hφ, h, he⟩ := lineIso_hom e
  obtain ⟨φ', hφ', h', he'⟩ := LineConormal.lineIso_hom e
  obtain rfl : φ = φ' := DFunLike.ext _ _ fun x => (hφ x).trans (hφ' x).symm
  exact Iso.ext (he.trans he'.symm)

/-- The two constructions of the isomorphism of prismatic cohomology agree. -/
private theorem adamsDeltaIso_eq {G : GlobalPrism A} (N : Normalization G) {X X' : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f' : X' ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    (j : X' ≅ X) (h : j.hom ≫ f = f') :
    adamsDeltaIso p N j h = LineConormal.adamsDeltaIso p N j h := by
  obtain ⟨h₁, h₂, h₃, h₄, e⟩ := adamsDeltaIso_def p N j h
  obtain ⟨_, _, _, _, e'⟩ := LineConormal.adamsDeltaIso_def p N j h
  exact e.trans e'.symm

/-- The two identifications of `C ⊗ᴸ_B K_p(ℙ¹)` with derived sections agree. -/
private theorem lineFibreSections_eq :
    lineFibreSections N k p J = LineConormal.fibreSections N k p J := by
  obtain ⟨h, e⟩ := lineFibreSections_def N k p J
  obtain ⟨h', e'⟩ := LineConormal.fibreSections_def N k p J
  refine e.trans (Eq.trans ?_ e'.symm)
  have := projectiveLine_smooth (A ⧸ G.I)
  have := projectiveLine_smooth (Â ⧸ J.prism.I)
  refine congrArg (fun t => (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.mapIso
        ((adamsAlphaB (projectiveLineMap (A ⧸ G.I)) N k p J).symm ≪≫ t) ≪≫
      adamsHodgeTateEval p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)) (FormalEt.whole _)) ?_
  have hj := lineIso_eq (RingEquiv.ofBijective _ J.residueMap_bijective).symm
  generalize lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm = j at h hj
  subst hj
  exact adamsDeltaIso_eq p J.normalization _ h
end

/-- The two isomorphisms `l ↦ [dT/T] ⊗ l` agree. -/
private theorem lineFormsClass_eq : lineFormsClass N p J = twistedLogClass p J.normalization := by
  let _ := adamsAlgebra p J.normalization
  refine LinearEquiv.ext fun l => ?_
  have h₁ := adamsLineTwistedDifferentials_apply p J.normalization 0 l
  have h₂ := twistedLogClass_apply p J.normalization l
  rw [lineFormsClass_def]
  exact (globalCohomologyTwist (formalLine N p J) (omegaHat (formalLine N p J) 1)
    (linePower L (0 - (1 : ℕ))) 1).toLinearEquiv.injective (h₁.trans h₂.symm)

/-- The specialization in weight `-1`, read through the class of `dT/T`. -/
private theorem spec_symm (hc : G.IsICrystalline) (x : inverseTateLine N k) :
    letI := residueAlgebra N p J
    (linePowerCast L (zero_sub 1)).symm (inverseTateSpecialization k p J hc ((1 : Ā) ⊗ₜ[Â] x)) =
      (twistedLogClass p J.normalization).symm
        ((lineEdge N k p J (lineForms_zero N p J)).hom (inverseTateReduction N k p J x)) := by
  let _ := residueAlgebra N p J
  refine (LinearEquiv.symm_apply_eq _).mpr ((inverseTateSpecialization_tmul hc 1 x).trans ?_)
  rw [lineFormsClass_eq]
  exact congrArg (fun z => linePowerCast L (zero_sub 1) ((twistedLogClass p J.normalization).symm
        ((lineEdge N k p J (lineForms_zero N p J)).hom z))) (one_smul Ā _)

/-- The edge map of a reduced class is `adamsLineEdge` of its base change. -/
private theorem edge_red (hc : G.IsICrystalline) (x : inverseTateLine N k)
    (t : (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k))
    (ht : ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)).hom t =
        cofiberClass N k x) : (lineEdge N k p J (lineForms_zero N p J)).hom (inverseTateReduction N k p J x) =
      (adamsLineEdge p J.normalization).hom
      (((cohomologyAt Ā 2).map (reducedSections N k p J hc).hom).hom
      (baseChangeClass (LineConormal.residueMap N p J) (lineCohomology N k) 2 t)) := by
  rw [lineEdge_eq, lineFibreSections_eq, reduction_eq N k p J x t ht]
  refine congrArg (adamsLineEdge p J.normalization).hom ?_
  have := projectiveLine_smooth (A ⧸ G.I)
  have h := (cohomologyAt Ā 2).map_comp (LineConormal.reductionHom (projectiveLineMap (A ⧸ G.I)) N k p J)
    (LineConormal.fibreSections N k p J).hom
  have h' := congrArg (fun g => ((cohomologyAt Ā 2).map g).hom
    (baseChangeClass (LineConormal.residueMap N p J) (lineCohomology N k) 2 t))
    (LineConormal.reducedSections_hom N k p J hc)
  exact (h'.trans (congrArg (fun g => g.hom
    (baseChangeClass (LineConormal.residueMap N p J) (lineCohomology N k) 2 t)) h)).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, equation (II.3.8.1.3), second isomorphism. The
specialization in weight `-1` has the normalization by the class of `dT/T`. -/
theorem inverseTateSpecialization_logNormalized (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    LogNormalized (p := p) (J := J) hc fun x => inverseTateSpecialization k p J hc ((1 : Ā) ⊗ₜ[Â] x) := by
  let _ := adamsAlgebra p J.normalization
  let _ := residueAlgebra N p J
  intro x t ht
  have h₁ := (LinearEquiv.symm_apply_eq _).mp (spec_symm N k p J hc x).symm
  have h₂ := h₁.symm.trans (edge_red N k p J hc x t ht)
  have h₃ := twistedLogClass_apply p J.normalization
    ((linePowerCast L (zero_sub 1)).symm (inverseTateSpecialization k p J hc ((1 : Ā) ⊗ₜ[Â] x)))
  rw [h₂] at h₃
  exact (logSymbol_def N k p J hc t).trans h₃

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, equation (II.3.8.1.3), second isomorphism. The
specialization is the canonical specialization in every weight. -/
theorem tateSpecialization_eq_canonical (hc : G.IsICrystalline) (n : ℤ) :
    tateSpecialization k p J hc n = canonicalSpecialization k p J hc n :=
  (tateSpecialization_eq_canonical_iff_logNormalized hc).mpr (inverseTateSpecialization_logNormalized N k p J hc) n
end Masullo.ADIV.TateTwist
end
