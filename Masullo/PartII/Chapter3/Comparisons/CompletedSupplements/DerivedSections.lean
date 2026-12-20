module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionComparison.Diagrams
public import Masullo.PartII.Chapter3.Comparisons.Classical

/-!
# Derived sections of complexes of diagrams

Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Complexes of diagrams of modules read in the
derived category, their injective resolutions, derived right Kan extensions and the classes of
degree zero cocycles.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section DerivedSections

universe r w v₁ u₁
variable {R : Type r} [CommRing R] {E : Type u₁} [Category.{v₁} E]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A complex of diagrams of R-modules over E,
extended by zero to negative degrees and read as a diagram in the derived category. -/
@[expose] def toDerived (K : CochainComplex (E ⥤ ModuleCat.{w} R) ℕ) :
    E ⥤ DerivedCategory (ModuleCat.{w} R) :=
  K.asFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{w} R) ⋙ DerivedCategory.Q

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A map of complexes of diagrams induces a
natural map of the associated diagrams in the derived category. -/
@[expose] def toDerivedMap {K L : CochainComplex (E ⥤ ModuleCat.{w} R) ℕ} (φ : K ⟶ L) :
    toDerived K ⟶ toDerived L :=
  Functor.whiskerRight
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map φ) _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). An element of degree zero killed by the
differential, parametrized by a module M, gives a map from M placed in degree zero. The units of the
cohomologies below are of this form. -/
@[expose] def degreeZeroClass {K : CochainComplex (ModuleCat.{w} R) ℕ} {M : ModuleCat.{w} R}
    (m : M ⟶ K.X 0) (hm : m ≫ K.d 0 1 = 0) :
    (DerivedCategory.singleFunctor (ModuleCat.{w} R) 0).obj M ⟶
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) :=
  DerivedCategory.Q.map
    ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
      HomologicalComplex.extendMap ((CochainComplex.fromSingle₀Equiv K M).symm ⟨m, hm⟩) _)

variable {J : Type w} [SmallCategory J]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Every nonnegative complex of small diagrams
of modules admits a quasi-isomorphism into a complex of injective diagrams. -/
theorem diagramResolution_exists [Small.{w} R] (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    ∃ (I : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) (i : K ⟶ I),
      QuasiIso i ∧ ∀ n, Injective (I.X n) := by
  let : AB5OfSize.{w, w} (ModuleCat.{w} R) := ⟨fun S _ _ => by
    let : PreservesColimits (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) :=
      ModuleCat.forget₂PreservesColimitsOfSize.{w, r, w, w} R
    exact HasExactColimitsOfShape.domain_of_functor S
      (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})⟩
  let : AB5OfSize.{w, w} (J ⥤ ModuleCat.{w} R) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (J ⥤ ModuleCat.{w} R) := HasSeparator.of_equivalence
    ((opOpEquivalence J).congrLeft (E := ModuleCat.{w} R))
  let : IsGrothendieckAbelian.{w} (J ⥤ ModuleCat.{w} R) := {}
  let : EnoughInjectives (J ⥤ ModuleCat.{w} R) :=
    IsGrothendieckAbelian.enoughInjectives.{w}
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let : L.IsStrictlyGE 0 := hLge
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let F := e.extendFunctor (J ⥤ ModuleCat.{w} R)
  let i : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, i, (HomologicalComplex.quasiIso_extendMap_iff i e).mp ?_,
    fun n => hL (n : ℤ)⟩
  have hi : HomologicalComplex.extendMap i e = s := F.map_preimage s
  rw [hi]
  dsimp only [s]
  infer_instance

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A chosen injective resolution of a complex
of diagrams. -/
@[expose] def diagramResolution [Small.{w} R] (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    CochainComplex (J ⥤ ModuleCat.{w} R) ℕ :=
  (diagramResolution_exists K).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The quasi-isomorphism from a complex of
diagrams to its chosen injective resolution. -/
@[expose] def diagramResolutionMap [Small.{w} R] (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    K ⟶ diagramResolution K :=
  (diagramResolution_exists K).choose_spec.choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Evaluation at an index is exact, so the
resolution map is an isomorphism of diagrams in the derived category. -/
theorem isIso_diagramResolutionMap [Small.{w} R] (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    IsIso (toDerivedMap (diagramResolutionMap K)) := by
  have hi : QuasiIso (diagramResolutionMap K) :=
    (diagramResolution_exists K).choose_spec.choose_spec.1
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro j
  let φ := (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
    (diagramResolutionMap K)).app j
  have hφ : QuasiIso φ :=
    (HomologicalComplex.quasiIso_iff_evaluation (diagramResolutionMap K)).mp hi j
  have he := (HomologicalComplex.quasiIso_extendMap_iff φ ComplexShape.embeddingUpNat).mpr hφ
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr he

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The right Kan extension along π of the
injective resolution. Its value at Y is the ordinary limit of the resolution over the arrows from Y
to the values of π. -/
@[expose] def kanComplex [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    CochainComplex (E ⥤ ModuleCat.{w} R) ℕ :=
  letI : (π.ran (H := ModuleCat.{w} R)).PreservesZeroMorphisms := by infer_instance
  ((π.ran (H := ModuleCat.{w} R)).mapHomologicalComplex _).obj (diagramResolution K)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The derived right Kan extension of K along
π. Its value at Y is the derived limit of K over the comma category of Y, and the functoriality in Y
is restriction. -/
@[expose] def derivedRan [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    E ⥤ DerivedCategory (ModuleCat.{w} R) :=
  toDerived (kanComplex π K)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The projection of the limit at π(j) to the
term of the resolution at j. -/
@[expose] def kanCounit [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    π ⋙ (kanComplex π K).asFunctor ⟶ (diagramResolution K).asFunctor where
  app j :=
    { f := fun n => ((π.ranCounit (H := ModuleCat.{w} R)).app ((diagramResolution K).X n)).app j
      comm' := fun n m _ =>
        (NatTrans.congr_app ((π.ranCounit (H := ModuleCat.{w} R)).naturality
          ((diagramResolution K).d n m)) j).symm }
  naturality i j g := by
    ext n : 1
    exact ((π.ranCounit (H := ModuleCat.{w} R)).app ((diagramResolution K).X n)).naturality g

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The natural map from the derived limit at
π(j) to the value K(j). -/
@[expose] def derivedRanProjection [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) :
    π ⋙ derivedRan π K ⟶ toDerived K :=
  Functor.whiskerRight (kanCounit π K)
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{w} R) ⋙ DerivedCategory.Q) ≫
      (@asIso _ _ _ _ _ (isIso_diagramResolutionMap K)).inv

end DerivedSections

section DegreeZero

universe r w v₁ u₁
variable {R : Type r} [CommRing R] {E : Type u₁} [Category.{v₁} E]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A linear map from the degree zero term of a
nonnegative complex gives a map from the complex to that module placed in degree zero, since nothing
maps into degree zero. -/
@[expose] def degreeZeroProjection {K : CochainComplex (ModuleCat.{w} R) ℕ} {M : ModuleCat.{w} R}
    (m : K.X 0 ⟶ M) : DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{w} R) 0).obj M :=
  DerivedCategory.Q.map
    (HomologicalComplex.extendMap ((CochainComplex.toSingle₀Equiv K M).symm
      m) _ ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).hom)

variable {J : Type w} [SmallCategory J]
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A compatible family of elements of degree
zero, parametrized by M, gives a family of elements of the right Kan extension. -/
@[expose] def kanUnit [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) {M : ModuleCat.{w} R}
    (m : (Functor.const J).obj M ⟶ K.X 0) : (Functor.const E).obj M ⟶ (kanComplex π K).X 0 :=
  ((π.ranAdjunction (ModuleCat.{w} R)).homEquiv ((Functor.const E).obj M)
    ((diagramResolution K).X 0)) (m ≫ (diagramResolutionMap K).f 0)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). If the family consists of cocycles then so
does its image in the Kan extension. -/
theorem kanUnit_d [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) {M : ModuleCat.{w} R}
    (m : (Functor.const J).obj M ⟶ K.X 0) (hm : m ≫ K.d 0 1 = 0) :
    kanUnit π K m ≫ (kanComplex π K).d 0 1 = 0 := by
  have hz : (m ≫ (diagramResolutionMap K).f 0) ≫ (diagramResolution K).d 0 1 = 0 := by
    rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, hm, zero_comp]
  refine ((π.ranAdjunction (ModuleCat.{w} R)).homEquiv_naturality_right _ _).symm.trans ?_
  rw [hz]
  exact (π.ranAdjunction (ModuleCat.{w} R)).homAddEquiv_zero _ _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A compatible family of degree zero cocycles,
parametrized by M, defines a class in the derived limit over every Y. -/
@[expose] def derivedRanUnit [Small.{w} R] (π : J ⥤ E)
    [∀ F : J ⥤ ModuleCat.{w} R, π.HasRightKanExtension F]
    (K : CochainComplex (J ⥤ ModuleCat.{w} R) ℕ) {M : ModuleCat.{w} R}
    (m : (Functor.const J).obj M ⟶ K.X 0) (hm : m ≫ K.d 0 1 = 0) (Y : E) :
    (DerivedCategory.singleFunctor (ModuleCat.{w} R) 0).obj M ⟶ (derivedRan π K).obj Y :=
  degreeZeroClass (K := (kanComplex π K).asFunctor.obj Y) ((kanUnit π K m).app Y)
    (NatTrans.congr_app (kanUnit_d π K m hm) Y)

end DegreeZero

end Masullo.ADIV.CompletedSupplements
