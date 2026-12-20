module

public import Masullo.PartI.Chapter2.Globalisation.Topologies
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Coefficients
public import Masullo.PartI.Chapter3.QDeRham.FramedSpecialFibre
public import Masullo.PartI.Chapter3.Periods.PeriodRing.TaylorBaseChange
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Layers

/-! # Specialization at `q = 1` on the affine charts (Complete §I.3.1.1, pp. 73–74)

The homomorphism `ℋ → ℤ` of Theorem I.3.1.1.1 is evaluation at `q = 1`
(`Hab.TaylorNerve.aug`); by `Hab.TaylorNerve.aug_quotient` it is surjective with kernel `(h)`.

* `fibreAtOne` is the derived extension of scalars `K ↦ K ⊗ᴸ_ℋ ℤ`, from `D(ℋ)` to `D(ℤ)`.
* `chartComparison` is the first map of equation (I.3.1.1.2),
  `C_ℋ(A) ⊗ᴸ_ℋ ℤ ≃ Ω^•_{A/ℤ}`, as an isomorphism of functors of the smooth `ℤ`-algebra `A`. It is
  built from the maps of Propositions I.1.6.2.1 and I.1.7.2.1.
-/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation
open CochainComplex.DerivedExtensionScalars
open Masullo.ADII.Hab.TaylorNerve (aug aug_quotient aug_polynomial)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "ι" => algebraMap S Habiro
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "Dℤ" => (DerivedCategory (ModuleCat ℤ) : Type 1)

/-! ### Derived extension of scalars along `q ↦ 1` -/

/-- Paper: Complete §I.3.1.1, p. 73, the functor of Theorem I.3.1.1.1. Derived extension of scalars
`K ↦ K ⊗ᴸ_ℋ ℤ` along evaluation at `q = 1`, with values in complexes of `ℤ`-modules. -/
@[expose] def fibreAtOne : D ⥤ Dℤ := (totalDerivedExtensionScalars.{0, 0, 0} aug).functor

/-- Characterizing lemma for `fibreAtOne`. -/
theorem fibreAtOne_def : fibreAtOne = (totalDerivedExtensionScalars.{0, 0, 0} aug).functor := by rfl

/-- Evaluation at `q = 1` kills `h = q − 1`. -/
theorem aug_h : aug (ι h) = 0 := by
  rw [aug_polynomial, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

/-- The element `h` is regular on `ℋ`. -/
theorem h_regular : IsLeftRegular (ι h) :=
  (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left

/-- Paper: Complete Theorem I.3.1.1.1 (proof), p. 73. A map of `D(ℋ)` which is an isomorphism on
derived reduction modulo `h` is an isomorphism after `⊗ᴸ_ℋ ℤ`. -/
theorem isIso_fibreAtOne_map {K L : D} (u : K ⟶ L) (hu : IsIso ((derivedReduction (ι h)).map u)) :
    IsIso (fibreAtOne.map u) :=
  TaylorBaseChange.isIso_extend_of_reduction aug (ι h) h_regular aug_h u hu

section

open CochainComplex Pretriangulated
open scoped Pointwise

local notation "H" => ι h
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars aug) (ComplexShape.up ℤ)
local notation "Rc" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars aug) (ComplexShape.up ℤ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj aug)

private theorem w355_19_unitExact (M : ModuleCat.{0} Habiro) :
    Function.Exact (fun x : M => H • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  obtain ⟨e, he⟩ := Masullo.ADII.Scholze.Projectivity.scalar_quotient aug aug_quotient.1 M
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, aug_quotient.2,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def w355_19_quotientSequence (K : Cx) : ShortComplex Cx :=
  let q : K ⟶ (Rc).obj ((Ec).obj K) :=
    { f i := (η).app (K.X i)
      comm' _ _ _ := ((η).naturality _).symm }
  ShortComplex.mk (H • 𝟙 K) q (by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((w355_19_unitExact (K.X i)).1 _).mpr ⟨x, rfl⟩)

private theorem w355_19_quotientSequence_shortExact (P : Cx)
    (hP : ∀ i, Module.Flat Habiro (P.X i)) :
    (w355_19_quotientSequence P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨hex, hsur⟩ := w355_19_unitExact (P.X i)
  have := hP i
  have hr : IsSMulRegular (P.X i) H :=
    Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all H)).mpr h_regular)
  exact ModuleCat.shortComplex_shortExact _ hex hr hsur

private def w355_19_coneToQuotient : scalarConeFunctor H ⟶ Ec ⋙ Rc where
  app K := mappingCone.descShortComplex (w355_19_quotientSequence K)
  naturality K L f := by
    let g : w355_19_quotientSequence K ⟶ w355_19_quotientSequence L :=
      { τ₁ := f
        τ₂ := f
        τ₃ := (Rc).map ((Ec).map f)
        comm₁₂ := by
          show f ≫ (H • 𝟙 L) = (H • 𝟙 K) ≫ f
          rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
        comm₂₃ := by
          ext i : 1
          exact ((η).naturality (f.f i)).symm }
    exact mappingCone.descShortComplex_naturality g

private theorem w355_19_coneInverts :
    (HomologicalComplex.quasiIso (ModuleCat.{0} Habiro) (ComplexShape.up ℤ)).IsInvertedBy
      (scalarConeFunctor H ⋙ DerivedCategory.Q) := by
  intro K L f hf
  have : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff _).mp hf
  have hq : IsIso (DerivedCategory.Q.map f) := inferInstance
  have comm : (H • 𝟙 K) ≫ f = f ≫ (H • 𝟙 L) := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  exact isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap _ _ f f comm))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _) hq hq

end

/-- Paper: Complete Theorem I.3.1.1.1 (proof), p. 73. Since `h` is regular on `ℋ` and `ℋ/h = ℤ`,
derived extension of scalars to `ℤ` is the cone of multiplication by `h`, naturally in the complex.
The two sides are compared over `ℋ`. -/
theorem fibreAtOne_cone :
    Nonempty (DerivedCategory.Q ⋙ fibreAtOne ⋙
        (ModuleCat.restrictScalars.{0} aug).mapDerivedCategory ≅
      scalarConeFunctor (ι h) ⋙ DerivedCategory.Q) := by
  rw [fibreAtOne_def]
  let Q : Cx ⥤ D := DerivedCategory.Q
  let T := totalDerivedExtensionScalars.{0, 0, 0} aug
  let R := ModuleCat.restrictScalars.{0, 0, 0} aug
  let Rd := R.mapDerivedCategory
  let A : T.functor ⊣ Rd := T.adjunction
  let F := scalarConeFunctor (ι h) ⋙ Q
  let G := Localization.lift F w355_19_coneInverts Q
  let e : Q ⋙ G ≅ F := Localization.fac F w355_19_coneInverts Q
  let β : Q ⋙ G ⟶ extensionOfScalarsComplexGeneral aug ⋙ Rd :=
    e.hom ≫ Functor.whiskerRight w355_19_coneToQuotient Q ≫
      Functor.whiskerLeft ((ModuleCat.extendScalars aug).mapHomologicalComplex (ComplexShape.up ℤ))
        R.mapDerivedCategoryFactors.inv
  -- Transpose the cone augmentation, then lift it through the derived comparison.
  let β' : Q ⋙ (G ⋙ T.functor) ⟶ extensionOfScalarsComplexGeneral aug :=
    Functor.whiskerRight β T.functor ≫
      Functor.whiskerLeft (extensionOfScalarsComplexGeneral aug) A.counit
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension T.functor T.comparison
    (HomologicalComplex.quasiIso (ModuleCat.{0} Habiro) (ComplexShape.up ℤ))
  let ψ := T.functor.liftOfIsRightKanExtension T.comparison (G ⋙ T.functor) β'
  let φ : G ⟶ T.functor ⋙ Rd :=
    Functor.whiskerLeft G A.unit ≫ Functor.whiskerRight ψ Rd
  have fac (K : Cx) : φ.app (Q.obj K) ≫ Rd.map (T.comparison.app K) = β.app K := by
    have hψ := T.functor.liftOfIsRightKanExtension_fac_app T.comparison
      (G ⋙ T.functor) β' K
    dsimp only [φ, β', NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hψ ⊢
    rw [Category.assoc, ← Rd.map_comp, hψ]
    have hβ := (A.homEquiv (G.obj (Q.obj K))
      ((extensionOfScalarsComplexGeneral aug).obj K)).apply_symm_apply (β.app K)
    simp only [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at hβ
    exact hβ
  -- On a termwise flat K-flat resolution both maps to the termwise quotient are invertible.
  have isIsoApp (K : Cx) : IsIso (φ.app (Q.obj K)) := by
    obtain ⟨P, p, hp, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
    have : IsIso (T.comparison.app P) := T.comparison_isIso_of_kFlat P hp
    have hcone : QuasiIso (w355_19_coneToQuotient.app P) :=
      CochainComplex.mappingCone.quasiIso_descShortComplex
        (w355_19_quotientSequence_shortExact P hflat)
    have : IsIso (Q.map (w355_19_coneToQuotient.app P)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hcone
    have : IsIso (β.app P) := by
      show IsIso (e.hom.app P ≫ Q.map (w355_19_coneToQuotient.app P) ≫
        R.mapDerivedCategoryFactors.inv.app _)
      infer_instance
    have : IsIso (φ.app (Q.obj P) ≫ Rd.map (T.comparison.app P)) := by
      rw [fac]
      infer_instance
    have : IsIso (φ.app (Q.obj P)) := IsIso.of_isIso_comp_right _ (Rd.map (T.comparison.app P))
    have : IsIso (Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
    have : IsIso (G.map (Q.map p) ≫ φ.app (Q.obj K)) := by
      rw [show G.map (Q.map p) ≫ φ.app (Q.obj K) =
        φ.app (Q.obj P) ≫ (T.functor ⋙ Rd).map (Q.map p) from φ.naturality (Q.map p)]
      infer_instance
    exact IsIso.of_isIso_comp_left (G.map (Q.map p)) _
  have : ∀ K, IsIso ((Functor.whiskerLeft Q φ).app K) := isIsoApp
  have : IsIso (Functor.whiskerLeft Q φ) := NatIso.isIso_of_isIso_app _
  exact ⟨(asIso (Functor.whiskerLeft Q φ)).symm ≪≫ e⟩

/-! ### The affine comparison with de Rham cohomology -/

/-- The integral de Rham complex `A ↦ Ω^•_{A/ℤ}` on smooth `ℤ`-algebras, extended by zero to
negative degrees. -/
@[expose] def forms : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  deRham ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)

theorem forms_def :
    forms = deRham ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) := by rfl

/-- The strict affine model of `C_ℋ` and the derived completion functor agree by the isomorphism of
`Hab.habiroCohomologyComplex_comparison`, which is the unique one compatible with the maps from the
common nerve. -/
@[expose] def strictIso : habiroCohomology ≅ habiroCohomologyComplex ⋙ DerivedCategory.Q :=
  habiroCohomologyComplex_comparison.exists.choose

/-- The isomorphism `strictIso` is compatible with the maps from the common nerve. -/
theorem strictIso_fac : habiroCohomologyUnit ≫ strictIso.hom =
    Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q :=
  habiroCohomologyComplex_comparison.exists.choose_spec

/-- The parameter `h` of `Ŝ` is sent to a nilpotent element by `q ↦ 1`. -/
theorem completedBaseAug_h_nilpotent : IsNilpotent (completedBaseAug (algebraMap S Sh h)) := by
  refine ⟨1, ?_⟩
  rw [pow_one, ← taylor_algebraMap]
  exact aug_h

/-- The map from the derived to the termwise reduction modulo `h` of the common Taylor complex is an
isomorphism of functors: `h` is regular on the terms. -/
theorem isIso_cochainFibre : IsIso (Functor.whiskerLeft cochains derivedFibre) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  exact isIso_derivedFibre_cochains

/-- Reduction modulo `h` of the common Taylor complex, as an isomorphism of functors. -/
@[expose] def cochainFibre : TaylorBaseChange.taylorCochains ⋙ derivedAtOne ≅
    reduced ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q :=
  @asIso _ _ _ _ (Functor.whiskerLeft cochains derivedFibre) isIso_cochainFibre

/-- The comparison of Proposition I.1.7.2.1 as an isomorphism of functors in the smooth algebra:
`reduced ⟶ Tot W ⟵ Ω^•`. -/
@[expose] def classicalIso :
    reduced ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q ≅
      forms ⋙ DerivedCategory.Q :=
  NatIso.ofComponents classicalComparison (fun {A B} f => by
    let Qz := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q
    have hB := isIso_integral_map _ (quasiIso_classicalFromForms B)
    have h₁ := classicalComparison_fac A
    have h₂ := classicalComparison_fac B
    have n₁ := congrArg Qz.map (classicalFromCech.naturality f)
    have n₂ := congrArg Qz.map (classicalFromForms.naturality f)
    rw [Qz.map_comp, Qz.map_comp] at n₁ n₂
    refine (cancel_mono (Qz.map (classicalFromForms.app B))).mp ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (n₁.trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) n₂.symm)
    exact (congrArg (· ≫ _) h₁).symm.trans (Category.assoc _ _ _))

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, and equation (I.3.1.1.2), p. 74. The comparison
`C_ℋ(A) ⊗ᴸ_ℋ ℤ ≃ Ω^•_{A/ℤ}` of equation (I.1.6.2.2) in `D(ℤ)`, natural in all maps of smooth
`ℤ`-algebras `A` (Proposition I.1.7.2.1). It is the composite of the extension along `Ŝ → ℤ` of the
Taylor comparison, the reduction modulo `h` of the common Taylor complex, and the classical
comparison `reduced A ⟶ Tot W(A) ⟵ Ω^•_{A/ℤ}`. -/
@[expose] def chartComparison :
    habiroCohomologyComplex ⋙ DerivedCategory.Q ⋙ fibreAtOne ≅ forms ⋙ DerivedCategory.Q :=
  (Functor.isoWhiskerRight strictIso fibreAtOne).symm ≪≫
    TaylorBaseChange.baseChangeIso completedBaseAug completedBaseAug_h_nilpotent ≪≫
      cochainFibre ≪≫ classicalIso

end Masullo.Complete.UncompletedCrystalline
