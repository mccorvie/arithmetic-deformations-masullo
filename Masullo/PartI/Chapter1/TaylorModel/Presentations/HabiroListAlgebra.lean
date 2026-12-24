module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.IndependenceExact
public import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor
public import Masullo.PartI.Chapter3.QDeRham.HabiroNormalizedTieExact

/-! Complete, Theorem I.1.6.3.1, p. 43 (`1:thm:hab-independence`, TeX 3032–3039).

The multiplicative comparison uses the map from the list to its set of values,
as in the last paragraph of the proof on p. 45. Both totalizations map naturally
to alternating cochains. This identifies the underlying algebra map before
applying the unit of derived cyclotomic completion.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "EvD" => Ev ⋙ DerivedCategory.Q
local notation "ModH" => ModuleCat Habiro
local notation "Qℕ" => ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q
local notation "M" => RelativeAlgebra.modules Habiro
local notation "N" => M ⋙ RelNormalization.functor Habiro ⋙ Qℕ
local notation "toAlt" => Functor.whiskerRight (RelativeAlgebra.toAlternating Habiro) DerivedCategory.Q

section Alternating

private theorem isIso_normalizedInclusion (X : CosimplicialObject (ModuleCat.{0} Habiro)) :
    IsIso ((Qℕ).map (RelNormalization.inclusion X)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
      (RelNormalization.inclusion_quasiIso X))

private theorem isIso_toAlt (X : SimplexCategory ⥤ CommAlgCat.{0} Habiro) :
    IsIso ((toAlt).app X) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (RelativeAlgebra.quasiIso_toAlternating_app Habiro X)

private theorem normalization_naturality {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro}
    (f : X ⟶ Y) :
    (N).map f ≫ (Qℕ).map (RelNormalization.inclusion ((M).obj Y)) =
    (Qℕ).map (RelNormalization.inclusion ((M).obj X)) ≫
      (Qℕ).map ((AlgebraicTopology.alternatingCofaceMapComplex ModH).map ((M).map f)) :=
  ((Qℕ).map_comp _ _).symm.trans
    ((congrArg (Qℕ).map (RelNormalization.map_inclusion ((M).map f))).trans
      ((Qℕ).map_comp _ _))

end Alternating

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Apply multiplicative totalization to the
substitution from positions to values followed by the filtered colimit injection. -/
@[expose] def listAlgMap (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (RelativeAlgebra.functor Habiro).obj (cech habiroData (listPresentation A V hV)) ⟶
      habiroAlgebraFunctor.obj A :=
  (RelativeAlgebra.functor Habiro).map
    (listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV))

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Identify the underlying complex of
the list algebra with the normalized totalization via the alternating cochains. -/
def listRealization (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (EvD).obj ((RelativeAlgebra.functor Habiro).obj
      (cech habiroData (listPresentation A V hV))) ≅ listTotal A V hV :=
  let X := cech habiroData (listPresentation A V hV)
  (@asIso _ _ _ _ _ (isIso_toAlt X)) ≪≫
    (@asIso _ _ _ _ _ (isIso_normalizedInclusion ((M).obj X))).symm

/-- The canonical normalized inclusion recovers the comparison to alternating cochains. -/
theorem listRealization_hom_inclusion (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    let X := cech habiroData (listPresentation A V hV)
    (listRealization A V hV).hom ≫ (Qℕ).map (RelNormalization.inclusion ((M).obj X)) =
      (toAlt).app X := by
  let X := cech habiroData (listPresentation A V hV)
  have := isIso_normalizedInclusion ((M).obj X)
  exact (IsIso.eq_comp_inv ((Qℕ).map (RelNormalization.inclusion ((M).obj X)))).mp rfl

/-- The underlying map to the common alternating complex, before derived completion. -/
theorem listAlg_underlying_total (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (EvD).map (listAlgMap A V hV) ≫ habiroAlgebraToTotal.hom.app A =
    (listRealization A V hV).hom ≫
      (N).map (listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)) ≫
        normalizedCommonInclusion A := by
  let f := listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)
  erw [normalization_naturality f, ← Category.assoc (listRealization A V hV).hom,
    listRealization_hom_inclusion]
  exact (toAlt).naturality f

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The underlying map, followed by
the comparison to alternating cochains and the derived completion unit, agrees
with the specified map from the normalized list complex to Habiro cohomology. -/
theorem listAlg_underlying (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (EvD).map (listAlgMap A V hV) ≫ habiroAlgebraToTotal.hom.app A ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A) =
    (listRealization A V hV).hom ≫ listToHabiro A V hV := by
  erw [← Category.assoc, listAlg_underlying_total, Category.assoc (listRealization A V hV).hom,
    Category.assoc _ (normalizedCommonInclusion A), normalizedCommonInclusion_unit]
  rfl

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The underlying comparison written
with the named affine Habiro algebra cohomology isomorphism. -/
theorem listAlg_underlying_iso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (EvD).map (listAlgMap A V hV) ≫
        (habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit).hom.app A =
      (listRealization A V hV).hom ≫ listToHabiro A V hV := by
  erw [habiroAlgebraCohomologyIso_hom, NatTrans.comp_app, habiroCohomologyUnit_app]
  exact listAlg_underlying A V hV

/-- Paper: Complete Theorem I.1.6.3.1, p. 43, clause c3. The map of commutative
ℐ-chain algebras from any generating list to the common algebra is a weak equivalence. -/
theorem listAlg_weak (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    RelativeAlgebra.weakEquivalences Habiro (listAlgMap A V hV) := by
  -- The affine algebra comparison gives completeness of the alternating total.
  -- Hence the explicit completion unit in the square can be cancelled.
  let e := (habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit).app A
  have hc := ((habiroCohomology_isCyclotomicCompletion A).of_iso
    ((habiroAlgebraToTotal.app A).symm ≪≫ e)).complete
  have hu : IsIso (habiroAlgebraToTotal.hom.app A ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) :=
    IsIso.comp_isIso' (habiroAlgebraToTotal.app A).isIso_hom (isIso_cyclotomicCompletionUnit_app hc)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((Ev).map (listAlgMap A V hV))).mp
  apply (@isIso_comp_right_iff _ _ _ _ _ ((EvD).map (listAlgMap A V hV)) _ hu).mp
  rw [listAlg_underlying]
  exact IsIso.comp_isIso' (listRealization A V hV).isIso_hom (isIso_listToHabiro A V hV)

end Masullo.ADII.Hab
