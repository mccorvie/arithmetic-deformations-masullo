module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Derived
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Strict

/-! Complete, Part I, Chapter 3.

ADII v1, (10.1.2) and Proposition 10.1.1, pp. 32–33.
Complete, Theorem I.1.6.4.3, p. 46 and Proposition I.3.2.1.3, p. 84.

The strict Milnor model and the derived completion functor agree via a
unique natural isomorphism compatible with the completion units.
The application to smooth ℤ-algebras uses the substitutions of `commonFunctor`
and the alternating complex of §10.1. All functors here take values in the
ordinary derived category or in cochain complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory _root_.Masullo.ADII.Affine

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### Comparison with the cochain model -/

section Model

/-- The strict Milnor model localizes to the derived completion functor by a
unique natural isomorphism intertwining their units. -/
theorem cyclotomicCompletionComplex_comparison :
    ∃! e : DerivedCategory.Q ⋙ cyclotomicCompletionFunctor ≅
        cyclotomicCompletionComplex ⋙ DerivedCategory.Q,
      Functor.whiskerLeft DerivedCategory.Q cyclotomicCompletionUnit ≫ e.hom =
        Functor.whiskerRight cyclotomicCompletionComplexUnit DerivedCategory.Q :=
  existsUnique_cyclotomicCompletionIso (F := DerivedCategory.Q)
    (Functor.whiskerRight cyclotomicCompletionComplexUnit DerivedCategory.Q)
    cyclotomicCompletionComplex_complete cyclotomicCompletionComplexUnit_reduction

/-- Every value of the strict model computes the specified derived limit
of derived tensor products, with no flatness condition on the input. -/
theorem cyclotomicCompletionComplex_isCyclotomicCompletion
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsCyclotomicCompletion (DerivedCategory.Q.obj K)
      (DerivedCategory.Q.obj (cyclotomicCompletionComplex.obj K)) := by
  obtain ⟨e, _⟩ := cyclotomicCompletionComplex_comparison.exists
  exact (isCyclotomicCompletion_obj _).of_iso (e.symm.app K)

/-- The cochain model preserves quasi-isomorphisms. -/
theorem cyclotomicCompletionComplex_quasiIso
    {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (cyclotomicCompletionComplex.map f) := by
  obtain ⟨e, _⟩ := cyclotomicCompletionComplex_comparison.exists
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((cyclotomicCompletionComplex ⋙ DerivedCategory.Q).map f)
  rw [← isIso_comp_left_iff (e.hom.app K), ← e.hom.naturality]
  have : IsIso ((DerivedCategory.Q ⋙ cyclotomicCompletionFunctor).map f) :=
    cyclotomicCompletionFunctor.map_isIso _
  infer_instance

end Model

/-! ### The smooth affine functor -/

/-- Paper: Complete (I.1.6.1.2), p. 42. The actual complex of alternating cofaces
of the common nerve with its strictly functorial substitutions. -/
@[expose] def totalComplexFunctor (F : EnvelopeData) :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  commonFunctor F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
    (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
      forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)

/-- Paper: Complete (I.1.6.1.2), p. 42. The uncompleted functor E on smooth
ℤ-algebras, extended by zero to negative degrees and localized. -/
@[expose] def derivedTotalFunctor (F : EnvelopeData) : SmoothZ ⥤ D :=
  totalComplexFunctor F ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro) ⋙
    DerivedCategory.Q

/-- The uncompleted functor has exactly the objects used in §10.1. -/
theorem derivedTotalFunctor_obj (F : EnvelopeData) (A : SmoothZ) :
    (derivedTotalFunctor F).obj A = derivedTotal F A := rfl

/-- On an algebra homomorphism the uncompleted map is induced by exactly
the substitution on the common cosimplicial algebra. -/
theorem derivedTotalFunctor_map (F : EnvelopeData) {A B : SmoothZ} (f : A ⟶ B) :
    (derivedTotalFunctor F).map f =
      DerivedCategory.Q.map (HomologicalComplex.extendMap
        ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).map
          (Functor.whiskerRight (commonMap F f)
            (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
             forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)))) ComplexShape.embeddingUpNat) :=
  rfl

/-- Paper: Complete (I.1.6.1.2), p. 42. The completed affine functor C_ℋ
on smooth ℤ-algebras, with the actual factorial envelopes over Habiro. -/
@[expose] def habiroCohomology : SmoothZ ⥤ D :=
  derivedTotalFunctor habiroData ⋙ cyclotomicCompletionFunctor

/-- Paper: Complete, Theorem I.1.6.4.3 (proof), p. 46. The natural map from
the underlying alternating cochain model to its derived cyclotomic completion. -/
def habiroCohomologyUnit : derivedTotalFunctor habiroData ⟶ habiroCohomology :=
  Functor.whiskerLeft (derivedTotalFunctor habiroData) cyclotomicCompletionUnit

/-- The completed affine functor realizes the derived limit of (10.1.2). -/
theorem habiroCohomology_isCyclotomicCompletion (A : SmoothZ) :
    IsCyclotomicCompletion (derivedTotal habiroData A) (habiroCohomology.obj A) :=
  isCyclotomicCompletion_obj _

/-- Paper: Complete, (I.1.6.2.1), p. 42. The displayed map of reduced
complexes is an isomorphism of diagrams on smooth ℤ-algebras. -/
theorem isIso_habiroCohomologyUnit_reduction {t : S} (ht : IsTaylorOrCyclotomic t)
    {s : ℕ} (hs : 1 ≤ s) :
    IsIso (Functor.whiskerRight habiroCohomologyUnit (derivedReduction (ι (t ^ s)))) := by
  have := isIso_cyclotomicCompletionUnit_reduction ht hs
  exact (Functor.whiskeringLeft _ _ _).obj (derivedTotalFunctor habiroData) |>.map_isIso
    (Functor.whiskerRight cyclotomicCompletionUnit (derivedReduction (ι (t ^ s))))

/-- Taylor completion of the natural map E → C_ℋ is a natural isomorphism. -/
theorem isIso_habiroCohomologyUnit_taylor :
    IsIso (Functor.whiskerRight habiroCohomologyUnit taylorCompletionFunctor) := by
  have := isIso_taylorCompletion_cyclotomicUnit
  exact (Functor.whiskeringLeft _ _ _).obj (derivedTotalFunctor habiroData) |>.map_isIso
    (Functor.whiskerRight cyclotomicCompletionUnit taylorCompletionFunctor)

/-- Paper: Complete (I.1.6.1.2), p. 42. A complex-valued affine model of
C_ℋ, functorial in all maps of smooth ℤ-algebras before localization. -/
@[expose] def habiroCohomologyComplex :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    cyclotomicCompletionComplex

/-- The map from the extended alternating nerve to its strict completion. -/
def habiroCohomologyComplexUnit :
    totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⟶
      habiroCohomologyComplex :=
  Functor.whiskerLeft (totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor _)
    cyclotomicCompletionComplexUnit

/-- The natural identification of the two affine models is compatible with
the maps from the actual common nerve. -/
theorem habiroCohomologyComplex_comparison :
    ∃! e : habiroCohomology ≅ habiroCohomologyComplex ⋙ DerivedCategory.Q,
      habiroCohomologyUnit ≫ e.hom =
        Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q :=
  existsUnique_cyclotomicCompletionIso (F := derivedTotalFunctor habiroData)
    (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q)
    (fun A => cyclotomicCompletionComplex_complete
      ((totalComplex habiroData A).extend ComplexShape.embeddingUpNat))
    (fun A => cyclotomicCompletionComplexUnit_reduction
      ((totalComplex habiroData A).extend ComplexShape.embeddingUpNat))

/-- The strict affine model realizes the specified derived cyclotomic limit. -/
theorem habiroCohomologyComplex_isCyclotomicCompletion (A : SmoothZ) :
    IsCyclotomicCompletion (derivedTotal habiroData A)
      (DerivedCategory.Q.obj (habiroCohomologyComplex.obj A)) :=
  cyclotomicCompletionComplex_isCyclotomicCompletion _

private theorem strict_unit_inverted (G : D ⥤ D)
    (hu : IsIso (Functor.whiskerRight habiroCohomologyUnit G)) :
    IsIso (Functor.whiskerRight
      (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q) G) := by
  obtain ⟨e, he⟩ := habiroCohomologyComplex_comparison.exists
  have hi : IsIso (Functor.whiskerRight (habiroCohomologyUnit ≫ e.hom) G) := by
    rw [Functor.whiskerRight_comp]
    infer_instance
  rw [he] at hi
  exact hi

/-- Paper: Complete, (I.1.6.2.1), p. 42. Simultaneous quotient equivalences
for the actual natural transformation of cochain complexes. -/
theorem isIso_habiroCohomologyComplexUnit_reduction {t : S} (ht : IsTaylorOrCyclotomic t)
    {s : ℕ} (hs : 1 ≤ s) :
    IsIso (Functor.whiskerRight
      (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q)
      (derivedReduction (ι (t ^ s)))) :=
  strict_unit_inverted _ (isIso_habiroCohomologyUnit_reduction ht hs)

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. Applying derived Taylor
completion to the strict affine augmentation yields an isomorphism of diagrams. -/
theorem isIso_habiroCohomologyComplexUnit_taylor :
    IsIso (Functor.whiskerRight
      (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q)
      taylorCompletionFunctor) :=
  strict_unit_inverted _ isIso_habiroCohomologyUnit_taylor

section Shifted

local notation "C" => CochainComplex (ModuleCat Habiro) ℤ
local notation "emb" => ComplexShape.embeddingUpNat

/-- The strict model shifted by −1 and indexed by ℕ, as required for input
to the nonnegative étale sections construction in §7.3. -/
def habiroCohomologyShifted : SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  habiroCohomologyComplex ⋙ shiftFunctor C (-1 : ℤ) ⋙ (emb).restrictionFunctor _

private def nonnegativeIso (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hK : K.IsStrictlyGE 0) : (K.restriction (emb)).extend (emb) ≅ K :=
  have := (K.isIso_ιStupidTrunc_iff (emb)).mpr
    (K.isStrictlySupported_embeddingUpNat_iff_isStrictlyGE_zero.mpr hK)
  asIso (K.ιStupidTrunc (emb))

/-- Extending by zero recovers the full shift by a natural isomorphism
of complexes before localization. -/
def habiroCohomologyShiftedIso :
    habiroCohomologyShifted ⋙ (emb).extendFunctor _ ≅
      habiroCohomologyComplex ⋙ shiftFunctor C (-1 : ℤ) := by
  have h (A : SmoothZ) : ((habiroCohomologyComplex.obj A)⟦(-1 : ℤ)⟧).IsStrictlyGE 0 := by
    let K := (totalComplex habiroData A).extend (emb)
    have := cyclotomicCompletionComplex_isStrictlyGE K 0
    exact (cyclotomicCompletionComplex.obj K).isStrictlyGE_shift (0 - 1) (-1) 0 rfl
  exact NatIso.ofComponents (fun A => nonnegativeIso _ (h A))
    (fun f => HomologicalComplex.ιStupidTrunc_naturality
      ((habiroCohomologyComplex.map f)⟦(-1 : ℤ)⟧') (emb))

/-- The inverse shift recovers the strict completed affine diagram. -/
def habiroCohomologyShiftedRecovery :
    (habiroCohomologyShifted ⋙ (emb).extendFunctor _) ⋙ shiftFunctor C (1 : ℤ) ≅
      habiroCohomologyComplex :=
  Functor.isoWhiskerRight habiroCohomologyShiftedIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by decide)) ≪≫
    Functor.rightUnitor _

end Shifted

/-- The affine transformation evaluates to the cyclotomic completion unit. -/
theorem habiroCohomologyUnit_app (A : SmoothZ) :
    habiroCohomologyUnit.app A =
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A) := by rfl

end Masullo.ADII.Hab
