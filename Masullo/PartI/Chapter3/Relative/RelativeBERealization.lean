module

public import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Habiro
public import Masullo.PartI.Chapter3.Relative.RelativeBERealization_Products
public import Masullo.PartI.Chapter3.Relative.RelativeBridge

/-! # Relative Barratt–Eccles realization

Complete I.3.5.4.1 and I.3.5.5.1, pp. 106–107. The Habiro cone and
its derived universal property are in `RelativeBERealization_Habiro`.
Here the Taylor comparison uses the specified normalization, both before
and after reduction. All comparisons start with the same singleton
inclusion as the graded product computation. -/

public section
noncomputable section
namespace Masullo.Complete.Relative.BERealization

open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open Masullo.ADII Hab Higher Scholze RelativeTotal RelativeNerve SpecialComparison
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction
open Masullo.Complete.EInfinity
open DerivedCategory (Q)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "k" => CommRingCat.of (A)
local notation "l" => CommRingCat.of R
local notation "K" => chainModel F
local notation "D" => totalDerivedExtensionScalars (constAug R)
local notation "G" => TotalDerivedExtensionScalars.functor (D)
local notation "L" => ModuleCat.extendScalars (constAug R)
local notation "U" => ModuleCat.restrictScalars (constAug R)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "N(" E ")" => HomologicalComplex.extend (Functor.obj (relativeComplex F) E) emb
local notation "src" => Functor.isoWhiskerLeft (chainModel F) (singletonIso (k))
local notation "tgt" => Functor.isoWhiskerLeft (reduced F) (singletonIso (l))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The specified cochain map
to normalized cochains induces the identification with (I.3.5.5.1). -/
@[expose] def modelIso : (K) ⋙ ChainAlgebra.evaluation (k) ⋙ Q ≅ RelativeBridge.qOmegaRel F := by
  let u := Functor.whiskerRight (normalizeModel F) Q
  have hu (E : Sm) : IsIso (u.app E) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (normalizeModel_quasiIso F E)
  letI := NatIso.isIso_of_isIso_app u
  let e := asIso u
  exact e

theorem modelIso_hom (E : Sm) :
    (modelIso F).hom.app E = Q.map ((normalizeModel F).app E) := rfl

/-- The underlying derived complex of the dg algebra, naturally in E. -/
@[expose] def qOmegaIso : qOmega F ⋙ BEAlgebra.forget (k) ⋙ Q ≅ RelativeBridge.qOmegaRel F :=
  (src).symm ≪≫ modelIso F

/-- The comparison restricted to singleton cochains is the chosen normalization. -/
theorem qOmegaIso_hom (E : Sm) :
    Q.map (RealizationBE.singleton ((K).obj E)) ≫ (qOmegaIso F).hom.app E =
      Q.map ((normalizeModel F).app E) :=
  (src).hom_inv_id_app_assoc E ((modelIso F).hom.app E)

/-- Identification of the realized strict special fibre with relative forms. -/
@[expose] def fibreIso : fibre F ⋙ BEAlgebra.forget (l) ⋙ Q ≅ relDeRham R ⋙ (ι) ⋙ Q :=
  (tgt).symm ≪≫ deRhamIso F

/-- Normalization and the signed comparison have the prescribed composite. -/
theorem fibreIso_hom (E : Sm) :
    Q.map (RealizationBE.singleton ((reduced F).obj E)) ≫ (fibreIso F).hom.app E =
      Q.map ((toDeRham F).app E) :=
  (tgt).hom_inv_id_app_assoc E ((deRhamIso F).hom.app E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The comparison on the
realized special fibre sends the dg unit and product to 1 and wedge. -/
theorem fibreIso_products (E : Sm) :
    WedgeComparison E ((fibre F).obj E) ((fibreIso F).hom.app E) :=
  wedge_of_singleton ((reduced F).obj E) E ((deRhamIso F).app E) _
    (fibreIso_hom F E) (deRhamIso_products F E)

/-- The derived comparison to the strict quotient on singleton complexes. -/
@[expose] def quotientIso :
    (K) ⋙ ChainAlgebra.evaluation (k) ⋙ Q ⋙ (G) ≅
      reduced F ⋙ ChainAlgebra.evaluation (l) ⋙ Q := by
  let u := Functor.whiskerLeft ((K) ⋙ ChainAlgebra.evaluation (k)) (D).comparison
  have hu (E : Sm) : IsIso (u.app E) := levels_compute F E oneI ⟨0⟩
  letI := NatIso.isIso_of_isIso_app u
  let e := asIso u
  exact e

/-- The derived base change of the realized algebra is represented by its
strict special fibre realized over R. -/
@[expose] def derivedSpecialization :
    qOmega F ⋙ BEAlgebra.forget (k) ⋙ Q ⋙ (G) ≅ fibre F ⋙ BEAlgebra.forget (l) ⋙ Q :=
  (Functor.isoWhiskerRight (src) (G)).symm ≪≫ quotientIso F ≪≫ (tgt)

/-- On the singleton, this is precisely the derived comparison with ordinary
extension of scalars, followed by the product-compatible inclusion. -/
theorem derivedSpecialization_hom (E : Sm) :
    (G).map (Q.map (RealizationBE.singleton ((K).obj E))) ≫
      (derivedSpecialization F).hom.app E =
    (D).comparison.app (((K).obj E).level oneI) ≫
      Q.map (RealizationBE.singleton ((reduced F).obj E)) :=
  (Functor.isoWhiskerRight (src) (G)).hom_inv_id_app_assoc E
    (((quotientIso F) ≪≫ (tgt)).hom.app E)

/-- The adjoint of the strict scalar map, using the displayed comparison
between restriction before and after realization. -/
theorem specialization_adjoint (E : Sm) :
    (D).adjunction.homEquiv _ _ ((derivedSpecialization F).hom.app E) =
      Q.map ((specialize F).app E).map ≫ (fibreRestriction F).hom.app E ≫
        (U).mapDerivedCategoryFactors.inv.app ((fibre F).obj E).X := by
  let j := RealizationBE.singleton ((K).obj E)
  let i := RealizationBE.singleton ((reduced F).obj E)
  let u := ((ModuleCat.extendRestrictScalarsAdj (constAug R)).mapHomologicalComplex
    (ComplexShape.up ℤ)).unit.app (((K).obj E).level oneI)
  let v := (U).mapDerivedCategoryFactors
  have hj := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (RealizationBE.singleton_quasiIso ((K).obj E))
  apply (cancel_epi (Q.map j)).mp
  erw [← Adjunction.homEquiv_naturality_left, derivedSpecialization_hom,
    Adjunction.homEquiv_naturality_right, ← adjoint_unit, Equiv.apply_symm_apply,
    ← Category.assoc (Q.map j), ← Q.map_comp, specialize_square]
  let P := ((reduced F) ⋙ restrict («k» := k) («l» := l) (constAug R)).obj E
  have hv : Q.map (RealizationBE.singleton P) ≫ (fibreRestriction F).hom.app E =
      Q.map (((U).mapHomologicalComplex (.up ℤ)).map i) :=
    (singletonIso (k)).hom_inv_id_app_assoc P ((restrictedIso (l) (constAug R)).hom.app
      ((reduced F).obj E))
  erw [Q.map_comp u (RealizationBE.singleton P), Category.assoc, Category.assoc,
    ← Category.assoc (Q.map (RealizationBE.singleton P)), hv,
    v.inv.naturality i]
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The reduction on the
normalized complex, with the comparison map visible. We give its
components explicitly since `RelativeTotal.relativeDerivedReduction`
does not export a component formula. -/
def normalizedReduction : RelativeBridge.qOmegaRel F ⋙ (G) ≅
    (specialModules F ⋙ RelativeTotal.normalization R) ⋙ (ι) ⋙ Q := by
  let X := relativeComplex F
  let α := Functor.whiskerLeft (X ⋙ (emb).extendFunctor _) (D).comparison
  let : ∀ E, IsIso (α.app E) := relativeComplex_constAug_comparison F
  let : IsIso α := NatIso.isIso_of_isIso_app α
  let i := asIso α
  let e : (emb).extendFunctor _ ⋙ (L).mapHomologicalComplex (.up ℤ) ≅
      (L).mapHomologicalComplex (.up ℕ) ⋙ (ι) :=
    NatIso.ofComponents (fun Y => (mapHomologicalComplexExtendIso (L) Y (emb)).symm)
      (fun g => mapHomologicalComplexExtendIso_inv_naturality (L) _ g (emb))
  exact (i ≪≫ Functor.isoWhiskerLeft X (Functor.isoWhiskerRight e Q)) ≪≫
    Functor.isoWhiskerRight (relativeReduction F) ((ι) ⋙ Q)

/-- The canonical derived-to-ordinary comparison followed by the actual
strict quotient on normalized cochains. -/
theorem normalizedReduction_hom (E : Sm) :
    (normalizedReduction F).hom.app E =
      ((D).comparison.app N(E) ≫
        Q.map (mapHomologicalComplexExtendIso (L) ((relativeComplex F).obj E) emb).inv) ≫
        Q.map (extendMap ((relativeReduction F).hom.app E) emb) := by rfl

/-- Ordered forms on the strict normalized fibre. -/
@[expose] def formsIso :
    (specialModules F ⋙ RelativeTotal.normalization R) ⋙ (ι) ⋙ Q ≅
      relDeRham R ⋙ (ι) ⋙ Q := by
  let u := Functor.whiskerRight (specialToForms F) ((ι) ⋙ Q)
  have hu (E : Sm) : IsIso (u.app E) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_extendMap_iff _ emb).mpr (specialToForms_quasiIso F E))
  letI := NatIso.isIso_of_isIso_app u
  exact asIso u

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The canonical special fibre
of (I.3.5.5.1) is strict reduction followed by the ordered form map. -/
@[expose] def specialFibre : RelativeBridge.qOmegaRel F ⋙ (G) ≅ relDeRham R ⋙ (ι) ⋙ Q :=
  normalizedReduction F ≪≫ formsIso F

theorem specialFibre_hom (E : Sm) :
    (specialFibre F).hom.app E =
      (D).comparison.app N(E) ≫ Q.map ((normalizedLeg F).app E) := by
  let Z := (ι) ⋙ Q
  let g := (relativeReduction F).hom.app E
  let f := (specialToForms F).app E
  let e := (mapHomologicalComplexExtendIso (L) ((relativeComplex F).obj E) emb).inv
  change (normalizedReduction F).hom.app E ≫ Z.map f =
    (D).comparison.app N(E) ≫ Q.map (e ≫ (ι).map (g ≫ f))
  rw [normalizedReduction_hom]
  erw [Category.assoc, ← Z.map_comp g f, Category.assoc, ← Q.map_comp]
  rfl

/-- The derived square on the strict algebra. Naturality of the derived
comparison for `normalizeModel` gives exactly `relativeSpecialFibre_hom`. -/
theorem model_square (E : Sm) :
    (G).map ((modelIso F).hom.app E) ≫ (specialFibre F).hom.app E =
      (relativeSpecialFibre F).hom.app E := by
  let u := (normalizeModel F).app E
  let v := (normalizedLeg F).app E
  let T := (L).mapHomologicalComplex (.up ℤ)
  rw [modelIso_hom, specialFibre_hom, relativeSpecialFibre_hom]
  change (G).map (Q.map u) ≫ (D).comparison.app N(E) ≫ Q.map v =
    (D).comparison.app _ ≫ Q.map (T.map u ≫ v)
  erw [← Category.assoc, (D).comparison.naturality u, Category.assoc, Q.map_comp (T.map u) v]
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Specializing the realized
algebra and comparing to forms gives the same map as identifying the
underlying complex first and then specializing via normalization. -/
theorem specialFibre_square (E : Sm) :
    (derivedSpecialization F).hom.app E ≫ (fibreIso F).hom.app E =
      (G).map ((qOmegaIso F).hom.app E) ≫ (normalizedReduction F).hom.app E ≫
        ((ι) ⋙ Q).map ((specialToForms F).app E) := by
  let i := (Functor.isoWhiskerRight (src) (G)).app E
  apply (cancel_epi i.hom).mp
  change (G).map (Q.map (RealizationBE.singleton ((K).obj E))) ≫ _ =
    i.hom ≫ (G).map ((src).inv.app E ≫ (modelIso F).hom.app E) ≫ (specialFibre F).hom.app E
  erw [← Category.assoc, derivedSpecialization_hom, Category.assoc, fibreIso_hom,
    (G).map_comp ((src).inv.app E), Category.assoc ((G).map ((src).inv.app E)),
    i.hom_inv_id_assoc, model_square, relativeSpecialFibre_hom]
  rfl

/-- The normalized derived comparison respects the actual unit and product
in the coordinates of the realized strict reduction. -/
theorem specialFibre_products (E : Sm) :
    WedgeComparison E ((fibre F).obj E)
      ((derivedSpecialization F).inv.app E ≫ (G).map ((qOmegaIso F).hom.app E) ≫
        (specialFibre F).hom.app E) := by
  have h : (derivedSpecialization F).hom.app E ≫ (fibreIso F).hom.app E =
      (G).map ((qOmegaIso F).hom.app E) ≫ (specialFibre F).hom.app E :=
    specialFibre_square F E
  erw [← h, Iso.inv_hom_id_app_assoc]
  exact fibreIso_products F E

/-- The precise interface needed to use the non-exposed
`RelativeTotal.relativeDerivedReduction` in the preceding square.
Both sides are equivalent because the comparison with forms is invertible. -/
theorem relativeDerivedReduction_square_iff (E : Sm) :
    ((derivedSpecialization F).hom.app E ≫ (fibreIso F).hom.app E =
      (G).map ((qOmegaIso F).hom.app E) ≫ (relativeDerivedReduction F).hom.app E ≫
        ((ι) ⋙ Q).map ((specialToForms F).app E)) ↔
    (relativeDerivedReduction F).hom.app E =
      ((D).comparison.app N(E) ≫
        Q.map (mapHomologicalComplexExtendIso (L) ((relativeComplex F).obj E) emb).inv) ≫
        Q.map (extendMap ((relativeReduction F).hom.app E) emb) := by
  rw [specialFibre_square, ← normalizedReduction_hom]
  have h : IsIso (((ι) ⋙ Q).map ((specialToForms F).app E)) :=
    inferInstanceAs (IsIso ((formsIso F).hom.app E))
  erw [cancel_epi, cancel_mono]
  exact eq_comm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The realized
specialization is the normalized derived reduction followed by forms. -/
theorem relativeDerivedReduction_square (E : Sm) :
    (derivedSpecialization F).hom.app E ≫ (fibreIso F).hom.app E =
      (G).map ((qOmegaIso F).hom.app E) ≫ (relativeDerivedReduction F).hom.app E ≫
        ((ι) ⋙ Q).map ((specialToForms F).app E) := by
  rw [specialFibre_square, normalizedReduction_hom, RelativeTotal.relativeDerivedReduction_hom]

end Masullo.Complete.Relative.BERealization
