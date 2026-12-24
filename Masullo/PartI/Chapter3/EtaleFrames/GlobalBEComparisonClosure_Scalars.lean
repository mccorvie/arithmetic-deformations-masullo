module

public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Products
public import Masullo.PartI.Chapter3.Relative.HabiroRelativeComplex
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison

/-!
# Frobenius and relative coefficients

The source and target of Frobenius are realized separately, using the
parameter change on the cosimplicial diagram. The relative realizations
use the common polynomial base and the completed constant lift.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher Higher.IAlgebra
  Masullo.Complete.CrystallineSite CrystallineSite.QOmegaAlgebra
open DerivedCategory (Q)
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "RS" => CommRingCat.of Sh
local notation "forgetBE(" R ")" => BEAlgebra.forget R

/-- The natural chain comparison over any of the coefficient rings. -/
@[expose] def realizationInclusion (R : CommRingCat.{0}) :
    ChainAlgebra.evaluation R ⟶ realizationBEFunctor R ⋙ forgetBE(R) where
  app A := singletonToRealization A
  naturality A _ f := (singletonToRealization_natural A f).symm

/-- Realization preserves the specified singleton complex in the derived category. -/
def realizationEvaluation (R : CommRingCat.{0}) :
    realizationBEFunctor R ⋙ forgetBE(R) ⋙ Q ≅ ChainAlgebra.evaluation R ⋙ Q := by
  have : IsIso (Functor.whiskerRight (realizationInclusion R) Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (singletonToRealization_quasiIso A)
  exact (asIso (Functor.whiskerRight (realizationInclusion R) Q)).symm

section Frobenius

local notation "Sm" => smoothRings.FullSubcategory
local notation "Cos" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "E" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)
local notation "Qh" => E ⋙ Q
local notation "Norm" => Affine.normalization ⋙ E
local notation "Rw(" G ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) G
local notation "Tw(" σ ")" => Rw(restrictAlg σ)
local notation "Rs(" σ ")" => ModuleCat.restrictScalars σ
local notation "Real" => completedBEFunctor ⋙ forgetBE(RS) ⋙ Q

private def completedEvaluation : (Real) ≅ underlying ⋙ Q :=
  Functor.isoWhiskerLeft presentation.functor (realizationEvaluation RS)

/-- Paper: Complete I.3.5.2.2, p. 101, c2. The strict Ŝ-algebra maps
to the completed and twisted diagrams induce the prescribed prime completion
and semilinear Frobenius after the normalization comparison. -/
theorem completedBE_frobenius {M : DiscreteModel} (T : Totalization M) (p : Nat.Primes) :
    let σ := qPow (p : ℕ)
    let D := Affine.commonFunctor ⋙ Rw(primeCompletionFunctor p)
    let Dσ := D ⋙ Tw(σ)
    let K := D ⋙ T.total
    let L := Dσ ⋙ T.total
    ∃ (F : Frobenius p) (η : algebraFunctor T ⋙ completedBEFunctor ⟶ K ⋙ completedBEFunctor)
      (φ : K ⋙ completedBEFunctor ⟶ L ⋙ completedBEFunctor)
      (u : Tw(σ) ⋙ Affine.normalization ≅ Affine.normalization ⋙
        Functor.mapHomologicalComplex (Rs(σ)) (ComplexShape.up ℕ))
      (τ : T.total ⋙ Real ≅ (Norm) ⋙ Q),
      (∀ (C : Cos) (n : ℕ) (x : (normalize (C ⋙ restrictAlg σ)).X n),
        ((u.hom.app C).f n x).val = (x.val : C.obj ⦋n⦌)) ∧
      ∀ A : Sm,
        η.app A = completedBEFunctor.map (T.total.map (toCompletedCommon p A)) ∧
        φ.app A = completedBEFunctor.map (F.onTotalization T A) ∧
        Q.map (η.app A).map ≫ τ.hom.app (D.obj A) =
          τ.hom.app (Affine.common A) ≫ qOmegaShIsoCochains.inv.app A ≫ qOmegaShToPrimeCompletion p A ∧
        Q.map (φ.app A).map ≫ τ.hom.app (Dσ.obj A) ≫ (Qh).map (u.hom.app (D.obj A)) ≫
          Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
            (Rs(σ)) (normalize (D.obj A)) ComplexShape.embeddingUpNat).hom ≫
          (Rs(σ)).mapDerivedCategoryFactors.inv.app
            ((normalize (D.obj A)).extend ComplexShape.embeddingUpNat) =
          τ.hom.app (D.obj A) ≫ qOmegaShFrobenius F A := by
  intro σ D Dσ K L
  obtain ⟨_, _, F, η, φ, u, τ, hu, h⟩ := frobenius_on_completion T p
  refine ⟨F, Functor.whiskerRight η completedBEFunctor, Functor.whiskerRight φ completedBEFunctor,
    u, Functor.isoWhiskerLeft T.total completedEvaluation ≪≫ τ, hu, fun A => ?_⟩
  obtain ⟨e, f, _, he, hf⟩ := h A
  refine ⟨congrArg completedBEFunctor.map e, congrArg completedBEFunctor.map f, ?_, ?_⟩
  · dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    erw [← Category.assoc, completedEvaluation.hom.naturality (η.app A), Category.assoc, he,
      Category.assoc]
    rfl
  · dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    erw [Category.assoc (completedEvaluation.hom.app _), ← Category.assoc (Q.map _),
      completedEvaluation.hom.naturality (φ.app A), Category.assoc, hf, Category.assoc]
    rfl

end Frobenius

section Relative
open RelativeNerve RelativeTotal HabiroRelativeComplex
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "RB" => CommRingCat.of B
local notation "U" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (habiroBase d))
  (ComplexShape.up ℤ)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "RA" => CommRingCat.of (A)
local notation "ext" => ComplexShape.embeddingUpNat

/-- Paper: Complete I.3.5.4.1, p. 106, c1–c3. Realize the functorial
algebra and its base action. Its restriction to ℋ identifies with the
relative crystalline functor and has the given special fibre comparisons. -/
theorem relativeBE_action :
    ∃ M : AlgebraCompletion F,
      IsHomotopyLimitCone (diagramEquivalences (RelativeAlgebra.weakEquivalences B) Sm) M.cone ∧
      ∃ i : M.algebra ⋙ realizationBEFunctor RB ⋙ forgetBE(RB) ⋙ U ⋙ Q ≅ crystalline F,
      ∀ E : Sm,
        (realizationBEFunctor RB).map ((action F M).app E) =
          (M.algebra ⋙ realizationBEFunctor RB).map (fromBase E) ∧
        (U ⋙ Q).map ((realizationBEFunctor RB).map ((action F M).app E)).map ≫ i.hom.app E =
          i.hom.app (baseObject R) ≫ (crystalline F).map (fromBase E) ∧
        QuasiIso ((toCompletedFibre F).app E) ∧ QuasiIso ((toExpandedFibre F).app E) ∧
          QuasiIso ((toForms F).app E) := by
  obtain ⟨M, hm, h⟩ := HabiroRelativeComplex.c2 F
  let f := Functor.whiskerRight (realizationInclusion RB) (U ⋙ Q)
  have : IsIso f := (NatTrans.isIso_iff_isIso_app _).mpr fun X =>
    have := singletonToRealization_quasiIso X
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (HomologicalComplex.quasiIso_map_of_preservesHomology (singletonToRealization X)
        (ModuleCat.restrictScalars (habiroBase d)))
  let i := Functor.isoWhiskerLeft M.algebra (asIso f).symm ≪≫ M.identifies
  refine ⟨M, hm, i, fun E => ⟨congrArg (realizationBEFunctor RB).map (h E).1, ?_,
    HabiroRelativeComplex.c3 F E⟩⟩
  rw [(h E).1]
  exact i.hom.naturality (fromBase E)

/-- Paper: Complete I.3.5.5.1, pp. 107–108, c1 and c4. The realized relative
algebra admits natural comparisons with the normalized complex and with
relative de Rham after reduction, and computes the framed Jackson complex. -/
theorem relativeBE_complex :
    let K := chainModel F ⋙ realizationBEFunctor RA
    let V := K ⋙ forgetBE(RA) ⋙ Q
    Nonempty (V ≅ relativeComplex F ⋙ (ext).extendFunctor (ModuleCat.{0} (A)) ⋙ Q) ∧
    Nonempty (V ⋙ (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
        (constAug R)).functor ≅ relDeRham R ⋙ (ext).extendFunctor (ModuleCat.{0} R) ⋙ Q) ∧
    (∀ (E : Sm) {e : ℕ} (L : RelFrame d e R E.obj), L.base = F →
      Nonempty (V.obj E ≅ Q.obj (L.relComplex.extend (ext)))) ∧
    ProperProjective (relativeComplex F) := by
  intro K V
  obtain ⟨⟨⟨⟨a⟩, b, _⟩, _⟩, hp⟩ := chainModel_and_properProjective F
  let i := Functor.isoWhiskerLeft (chainModel F) (realizationEvaluation RA)
  obtain ⟨κ, hκ⟩ := chainModel_comparison F
  have : IsIso (Functor.whiskerRight κ Q) := (NatTrans.isIso_iff_isIso_app _).mpr fun E =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hκ E)
  exact ⟨⟨i ≪≫ asIso (Functor.whiskerRight κ Q)⟩, ⟨Functor.isoWhiskerRight i _ ≪≫ a⟩,
    fun E _ L h => ⟨i.app E ≪≫ (b E L h).some⟩, hp⟩

end Relative

end Masullo.Complete.EInfinity
