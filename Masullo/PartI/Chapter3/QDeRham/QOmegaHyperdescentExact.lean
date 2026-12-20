module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonGlobal
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
import Masullo.PartI.Chapter3.QDeRham.QOmegaHyperdescentExact_Imports

/-!
# Étale hyperdescent for the intrinsic q-de Rham complex

Complete, Theorem I.3.2.1.4, pp. 84–85, first assertion. We prove descent
on the level of complexes of ℋ-modules. The two Milnor constructions give
a uniform lower bound of −2. This lets us apply the first-quadrant
totalization to an even shift, including both possible negative degrees.

The special fibre is computed termwise because the cones and products
in the strict models preserve h-regularity. The natural quasi-isomorphisms
of Proposition I.1.7.2.1 transport the augmentation to ordinary de Rham
forms. We use their acyclicity on each affine chart, then apply derived
Nakayama to the augmentation via `satisfies_of_parameter`. That criterion
uses completeness of the total for arbitrary small products of charts.
-/

public section
noncomputable section

namespace Masullo.Complete.CrystallineSite.TaylorGlobal

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Descent Masullo.ADII.Scholze.Projectivity
  Masullo.ADII.Descent.EtaleNerve
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] cochainProducts

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

/-- Paper: Complete Definition I.3.2.1.2, p. 84. The strict intrinsic q-de Rham
complex is the Taylor completion of the strict Habiro cohomology complex. -/
@[expose] def qOmegaComplex : SmoothZ ⥤ Cx :=
  habiroCohomologyComplex ⋙ taylorCompletionComplex

local notation "cut" => CategoryTheory.shiftFunctor Cx (-2 : ℤ) ⋙
  ComplexShape.embeddingUpNat.restrictionFunctor ModH
local notation "back" => ComplexShape.embeddingUpNat.extendFunctor ModH ⋙
  CategoryTheory.shiftFunctor Cx (2 : ℤ)
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars TaylorNerve.aug) upZ
local notation "res" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars TaylorNerve.aug) upZ
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor ModZ
local notation "Cn" => CochainComplex ModH ℕ
local notation "Cz" => CochainComplex ModZ ℤ

section Bounds

open HomologicalComplex

private theorem habiro_bound (A : SmoothZ) :
    (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) :=
  cyclotomicCompletionComplex_isStrictlyGE
    (((totalComplexFunctor habiroData).obj A).extend emb) 0

/-- The two successive Milnor fibres can each introduce one negative degree. -/
theorem qOmegaComplex_bound (A : SmoothZ) :
    (qOmegaComplex.obj A).IsStrictlyGE (-2) := by
  have := habiro_bound A
  exact taylorCompletionComplex_isStrictlyGE (habiroCohomologyComplex.obj A) (-1)

/-- For coefficients starting in degree −2, indexing the shift by natural numbers
then extending by zero recovers the entire shifted complex. -/
@[expose] def qOmegaReindexIso (K : Cx) (hk : K.IsStrictlyGE (-2)) :
    ((cut).obj K).extend emb ≅ K⟦(-2 : ℤ)⟧ :=
  have hb := K.isStrictlyGE_shift (-2) (-2) 0 rfl
  have := ((K⟦(-2 : ℤ)⟧).isIso_ιStupidTrunc_iff emb).mpr
    ((K⟦(-2 : ℤ)⟧).isStrictlySupported_embeddingUpNat_iff_isStrictlyGE_zero.mpr hb)
  asIso ((K⟦(-2 : ℤ)⟧).ιStupidTrunc emb)

private theorem cut_quasiIso {K L : Cx} (f : K ⟶ L)
    (hk : K.IsStrictlyGE (-2)) (hl : L.IsStrictlyGE (-2)) (hf : QuasiIso f) :
    QuasiIso ((cut).map f) := by
  have e : extendMap ((cut).map f) emb ≫ (qOmegaReindexIso L hl).hom =
      (qOmegaReindexIso K hk).hom ≫ f⟦(-2 : ℤ)⟧' :=
    ιStupidTrunc_naturality (f⟦(-2 : ℤ)⟧') emb
  rw [← quasiIso_extendMap_iff _ emb, ← quasiIso_iff_comp_right _ (qOmegaReindexIso L hl).hom,
    e, quasiIso_iff_comp_left, CochainComplex.quasiIso_shift_iff]
  exact hf

private theorem qOmega_cut_complete (A : SmoothZ) :
    IsDerivedComplete (Ideal.span {H})
      (DerivedCategory.Q.obj (((cut).obj (qOmegaComplex.obj A)).extend emb)) := by
  have hc : IsDerivedComplete (Ideal.span {H}) (DerivedCategory.Q.obj (qOmegaComplex.obj A)) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [mul_comm]
    exact isDerivedCompleteAt_smul c (taylorCompletionComplex_complete _)
  exact DerivedCompleteRecurrence.isDerivedComplete_of_iso
    (DerivedCategory.Q.mapIso (qOmegaReindexIso _ (qOmegaComplex_bound A)) ≪≫
      (DerivedCategory.Q.commShiftIso (-2 : ℤ)).app _).symm
    (isDerivedComplete_shift _ hc _)

end Bounds

section Reduction

open CochainComplex CountableMilnorTower HomologicalComplex Pretriangulated

private theorem regular_sum {M N P : ModH} (e : P ≅ M ⊞ N)
    (hm : IsSMulRegular M H) (hn : IsSMulRegular N H) : IsSMulRegular P H := by
  let f := (e ≪≫ ModuleCat.biprodIsoProd M N).toLinearEquiv
  refine IsSMulRegular.of_injective f f.injective ?_
  intro x y hxy
  exact Prod.ext (hm (congrArg Prod.fst hxy)) (hn (congrArg Prod.snd hxy))

private theorem regular_cone {K L : Cx} (f : K ⟶ L)
    (hk : ∀ n, IsSMulRegular (K.X n) H) (hl : ∀ n, IsSMulRegular (L.X n) H) (n : ℤ) :
    IsSMulRegular ((mappingCone f).X n) H :=
  regular_sum (homotopyCofiber.XIsoBiprod f n (n + 1) rfl) (hk _) (hl _)

private theorem regular_taylor (K : Cx) (hk : ∀ n, IsSMulRegular (K.X n) H) (n : ℤ) :
    IsSMulRegular ((taylorCompletionComplex.obj K).X n) H := by
  let F := taylorConeTower.obj K
  have hp (i : ℤ) : IsSMulRegular ((towerProductObj F).X i) H := by
    let e := PreservesProduct.iso (HomologicalComplex.eval _ _ i) (fun m : ℕ => F.obj ⟨m⟩) ≪≫
      ModuleCat.piIsoPi _
    refine IsSMulRegular.of_injective e.toLinearEquiv e.toLinearEquiv.injective
      (IsSMulRegular.pi fun m => ?_)
    exact regular_cone (algebraMap (Polynomial ℤ) Habiro (h ^ m) • 𝟙 K) hk hk i
  rw [taylorCompletionComplex_def]
  exact regular_sum (milnorDegreeIso F n) (hp n) (hp _)

private theorem qOmega_regular (A : SmoothZ) (n : ℤ) :
    IsSMulRegular ((qOmegaComplex.obj A).X n) H :=
  regular_taylor _ (habiroCohomologyComplex_h_regular A) n

-- On the cone of the Taylor unit multiplication by h is invertible.
-- Termwise regularity therefore makes its ordinary special fibre acyclic.
private theorem reduced_unit (A : SmoothZ) :
    QuasiIso (((red) ⋙ (res)).map (taylorCompletionComplexUnit.app
      (habiroCohomologyComplex.obj A))) := by
  let f := taylorCompletionComplexUnit.app (habiroCohomologyComplex.obj A)
  let G := ModuleCat.extendScalars TaylorNerve.aug ⋙ ModuleCat.restrictScalars TaylorNerve.aug
  have hi : IsIso (DerivedCategory.Q.map (H • 𝟙 (mappingCone f))) := by
    rw [Functor.map_smul, DerivedCategory.Q.map_id]
    exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished f)
      (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp
      (taylorCompletionComplexUnit_reduction _)
  obtain ⟨_, hs⟩ := scalarProjection_exact H TaylorNerve.aug TaylorNerve.aug_quotient.1
    TaylorNerve.aug_quotient.2 (mappingCone f)
    (regular_cone f (habiroCohomologyComplex_h_regular A) (qOmega_regular A))
  have hz : IsZero (DerivedCategory.Q.obj ((G.mapHomologicalComplex upZ).obj (mappingCone f))) :=
    Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hs) hi
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  exact (Triangle.isZero₃_iff_isIso₁ _
    (DerivedCategory.mappingCone_triangle_distinguished ((G.mapHomologicalComplex upZ).map f))).mp
    (hz.of_iso (DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso f G)).symm)

end Reduction

section Charts

open HomologicalComplex

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "sp" X:arg => Scheme.AffineEtale.Spec X
local notation "forgetH" => ModuleCat.restrictScalars (algebraMap ℤ Habiro)
local notation "singleZ" => CochainComplex.single₀ ModZ

private theorem chart_descent_iff {Y : SmSch} (X : Y.obj.AffineEtale)
    (U : AffineHypercover (Scheme.Spec.obj X.left)) (F : SmoothZ ⥤ Cn) :
    (chartTest X U).Satisfies (chartComplex Y F) ↔
      QuasiIso (totalAugmentation (augmentFamilies F ((chartRings Y).obj (op X)) U)) := by
  rw [SiteTest.satisfies_iff, ← (chartTest X U).eq_augmentation (chartComplex Y F)
    (augmentFamilies F ((chartRings Y).obj (op X)) U) (chartTest_augmentation_π X U F)]
  exact Iff.rfl

private def resolutionMap {Y : Scheme.{0}} {P : Sheaf Y.smallEtaleTopology ModZ}
    (I : InjectiveResolution P) :
    (sp Y).op ⋙ P.obj ⋙ singleZ ⟶ (sp Y).op ⋙ (sectionSheaf I.cocomplex).obj where
  app W := moduleResolutionSectionsMap I ((sp Y).obj W.unop)
  naturality _ _ g := moduleResolutionSectionsMap_naturality I ((sp Y).map g.unop)

-- In the two leading rows of the reindexed de Rham complex all terms vanish.
private theorem zero_row {A : SmoothZ} (U : AffineHypercover (Spec A.obj))
    (F : SmoothZ ⥤ Cn) (n : ℕ) (hz : ∀ B, IsZero ((F.obj B).X n)) :
    QuasiIso (rowAugmentation (augmentFamilies F A U) n) := by
  rw [Descent.quasiIso_rowAugmentation_iff]
  let G := F ⋙ eval ModH upN n
  have ht (p : ℕ) : IsZero (((AlgebraicTopology.alternatingCofaceMapComplex _).obj
      (U.U.rightOp ⋙ onFamilies G)).X p) := by
    rw [IsZero.iff_id_eq_zero]
    exact alternatingProjection_ext G U.U p fun i => (hz _).eq_of_tgt _ _
  have hi : IsIso (alternatingRowAugmentation (augmentFamilies G A U)) := by
    apply +allowSynthFailures Hom.isIso_of_components
    intro p
    exact (((CochainComplex.single₀ ModH) ⋙ eval _ _ p).map_isZero (hz A)).isIso (ht p) _
  exact inferInstanceAs (QuasiIso (alternatingRowAugmentation (augmentFamilies G A U)))

local notation "forms" => deRham ⋙ extZ ⋙ res ⋙ cut

private theorem forms_row (A : SmoothZ) (U : AffineHypercover (Spec A.obj)) (n q : ℕ)
    (hn : (n : ℤ) + (-2) = q) :
    QuasiIso (rowAugmentation (augmentFamilies forms A U) n) := by
  let Y : SmSch := ⟨Spec A.obj, U.smooth_base⟩
  let X : Y.obj.AffineEtale := Scheme.AffineEtale.mk (𝟙 (Spec A.obj))
  let K := chartComplex Y forms
  let I := injectiveResolution (etaleFormsSheaf Y q)
  let e : (chartCompose X).op ⋙ K.X n ⋙ forgetH ≅ (sp Y.obj).op ⋙ (etaleFormsSheaf Y q).obj :=
    let W := (Functor.whiskeringRight Y.obj.AffineEtaleᵒᵖ _ _).obj
      (forget₂ ModZ (AddCommGrpCat : Type 1))
    let u := ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModZ
      (i := q) (i' := (n : ℤ) + (-2)) hn.symm
    let v := Functor.isoWhiskerLeft (chartRings Y ⋙ deRham) u
    let w := W.mapIso v
    (W.preimageIso w) ≪≫ (etaleFormsSheafIso Y q).symm
  let v := (Functor.isoWhiskerRight e singleZ).hom
  have hrow : QuasiIso (rowAugmentation ((chartTest X U).augmentation K) n) := by
    refine quasiIso_chartRow_of_resolution X U K n I.cocomplex (v ≫ resolutionMap I)
      (fun W => ?_) I.injective
    exact quasiIso_comp (v.app W) ((resolutionMap I).app W)
      (hφ' := quasiIso_moduleResolutionSectionsMap I ((sp Y.obj).obj W.unop)
        (FormsSlice.isZero_forms_H' Y W.unop q))
  rw [← (chartTest X U).eq_augmentation K (augmentFamilies forms A U)
    (chartTest_augmentation_π X U forms)] at hrow
  exact hrow

private theorem forms_descent (A : SmoothZ) (U : AffineHypercover (Spec A.obj)) :
    QuasiIso (totalAugmentation (augmentFamilies forms A U)) := by
  apply totalAugmentation_quasiIso
  intro n
  by_cases hn : 2 ≤ n
  · exact forms_row A U n (n - 2) (by omega)
  · apply zero_row
    intro B
    exact (ModuleCat.restrictScalars TaylorNerve.aug).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE ((deRham.obj B).extend emb) 0 ((n : ℤ) + (-2)) (by omega))

end Charts

section Zigzag

local notation "coefs" => res ⋙ cut
local notation "N" => CochainComplex ModZ ℕ

variable (A : SmoothZ) (U : AffineHypercover (Spec A.obj))

private theorem res_bound {K : Cz} (hk : K.IsStrictlyGE (-2)) :
    CochainComplex.IsStrictlyGE ((res).obj K) (-2) :=
  (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ _ _).mpr hk

private theorem extended_bound (K : N) : CochainComplex.IsStrictlyGE ((extZ).obj K) (-2) :=
  CochainComplex.isStrictlyGE_of_ge (K.extend emb) (-2) 0 (by decide)

private theorem zigzag_step {F G : SmoothZ ⥤ Cz} (u : F ⟶ G)
    (hf : ∀ B, (F.obj B).IsStrictlyGE (-2)) (hg : ∀ B, (G.obj B).IsStrictlyGE (-2))
    (hu : ∀ B, QuasiIso (u.app B)) :
    QuasiIso (totalAugmentation (augmentFamilies (F ⋙ coefs) A U)) ↔
    QuasiIso (totalAugmentation (augmentFamilies (G ⋙ coefs) A U)) := by
  refine totalAugmentation_quasiIso_iff_of_map (Functor.whiskerRight u coefs) (fun B => ?_) A U
  have := hu B
  exact cut_quasiIso ((res).map (u.app B)) (res_bound (hf B)) (res_bound (hg B))
    (HomologicalComplex.quasiIso_map_of_preservesHomology _ _)

private theorem extended_step {F G : SmoothZ ⥤ N} (u : F ⟶ G)
    (hu : ∀ B, QuasiIso ((Functor.whiskerRight u extZ).app B)) :
    QuasiIso (totalAugmentation (augmentFamilies (F ⋙ extZ ⋙ coefs) A U)) ↔
    QuasiIso (totalAugmentation (augmentFamilies (G ⋙ extZ ⋙ coefs) A U)) :=
  zigzag_step A U (Functor.whiskerRight u extZ) (fun _ => extended_bound _)
    (fun _ => extended_bound _) hu

private theorem special_bound {K : Cx} (hk : K.IsStrictlyGE (-2)) :
    CochainComplex.IsStrictlyGE ((red).obj K) (-2) :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (ModuleCat.extendScalars TaylorNerve.aug).map_isZero (K.isZero_of_isStrictlyGE (-2) n hn)

private theorem habiro_special_bound (B : SmoothZ) :
    (habiroCompletedReduced.obj B).IsStrictlyGE (-2) := by
  have := habiro_bound B
  exact special_bound (CochainComplex.isStrictlyGE_of_ge (habiroCohomologyComplex.obj B)
    (-2) (-1) (by decide))

private theorem habiro_special_descent :
    QuasiIso (totalAugmentation (augmentFamilies (habiroCompletedReduced ⋙ coefs) A U)) := by
  apply (zigzag_step A U habiroReducedToCompleted (fun _ => extended_bound _)
    habiro_special_bound (fun B => (habiroCompletedZigzag_quasiIso B).1)).mp
  apply (extended_step A U habiroToRestricted
    (fun B => (habiroCompletedZigzag_quasiIso B).2.1)).mpr
  apply (extended_step A U normalizedToRestricted
    (fun B => (habiroCompletedZigzag_quasiIso B).2.2.1)).mp
  apply (extended_step A U normalizedToReduced
    (fun B => (habiroCompletedZigzag_quasiIso B).2.2.2.1)).mpr
  apply (extended_step A U classicalFromCech
    (fun B => (habiroCompletedZigzag_quasiIso B).2.2.2.2.1)).mpr
  apply (extended_step A U classicalFromForms
    (fun B => (habiroCompletedZigzag_quasiIso B).2.2.2.2.2)).mp
  exact forms_descent A U

private theorem special_descent :
    QuasiIso (totalAugmentation (augmentFamilies (qOmegaComplex ⋙ red ⋙ coefs) A U)) := by
  let u := Functor.whiskerLeft habiroCohomologyComplex taylorCompletionComplexUnit
  exact (totalAugmentation_quasiIso_iff_of_map (Functor.whiskerRight u (red ⋙ coefs))
    (fun B => cut_quasiIso _ (res_bound (habiro_special_bound B))
      (res_bound (special_bound (qOmegaComplex_bound B))) (reduced_unit B)) A U).mp
    (habiro_special_descent A U)

end Zigzag

section Lift

open HomologicalComplex

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Ωh" => qOmegaComplex ⋙ cut
local notation "Ω₀" => qOmegaComplex ⋙ red ⋙ res ⋙ cut

-- Project to q = 1 before reindexing, so that the augmentation and its
-- scalar multiplication square still consist of strict cochain maps.
private def fibreProjection : Ωh ⟶ Ω₀ where
  app B := (cut).map (scalarProjection TaylorNerve.aug (qOmegaComplex.obj B))
  naturality _ _ f := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (ModuleCat.extendRestrictScalarsAdj TaylorNerve.aug).unit.naturality
      ((qOmegaComplex.map f).f ((n : ℤ) + (-2)))

private def chartProjectionMap (Y : SmSch) :
    chartComplex Y Ωh ⟶ chartComplex Y Ω₀ where
  f n := Functor.whiskerLeft (chartRings Y) (Functor.whiskerRight fibreProjection (eval _ _ n))
  comm' i j _ := NatTrans.ext (funext fun W =>
    (fibreProjection.app ((chartRings Y).obj W)).comm i j)

private theorem chart_exact (Y : SmSch) :
    ∃ w : (H • 𝟙 (chartComplex Y Ωh)) ≫ chartProjectionMap Y = 0,
      ∀ W : Y.obj.AffineEtale, ((ShortComplex.mk _ _ w).map
        (((evaluation _ ModH).obj (op W)).mapHomologicalComplex upN)).ShortExact := by
  have hs (B : SmoothZ) := scalarProjection_exact H TaylorNerve.aug
    TaylorNerve.aug_quotient.1 TaylorNerve.aug_quotient.2 (qOmegaComplex.obj B) (qOmega_regular B)
  have w : (H • 𝟙 (chartComplex Y Ωh)) ≫ chartProjectionMap Y = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext W
    exact HomologicalComplex.congr_hom (hs ((chartRings Y).obj W)).choose ((n : ℤ) + (-2))
  refine ⟨w, fun W => shortExact_of_degreewise_shortExact _ fun n => ?_⟩
  exact (shortExact_iff_degreewise_shortExact _).mp (hs ((chartRings Y).obj (op W))).choose_spec
    ((n : ℤ) + (-2))

private theorem indexed_descent (A : SmoothZ) (U : AffineHypercover (Spec A.obj)) :
    QuasiIso (totalAugmentation (augmentFamilies Ωh A U)) := by
  let Y : SmSch := ⟨Spec A.obj, U.smooth_base⟩
  let X : Y.obj.AffineEtale := Scheme.AffineEtale.mk (𝟙 (Spec A.obj))
  obtain ⟨w, hs⟩ := chart_exact Y
  apply (chart_descent_iff X U Ωh).mp
  refine satisfies_of_parameter (chartTest X U) H (ShortComplex.mk _ _ w) hs
    (𝟙 (chartComplex Y Ωh)) (fun W => ?_) (fun W => ?_)
    (fun W => qOmega_cut_complete ((chartRings Y).obj (op W))) ?_
  · exact inferInstanceAs (QuasiIso (𝟙 (evalAt (chartComplex Y Ωh) W)))
  · exact Category.id_comp _
  · exact (chart_descent_iff X U Ω₀).mpr (special_descent A U)

end Lift

section Augmentation

/-- Products of strict complexes use the small products in each degree. -/
theorem qOmegaProducts : HasProducts.{0} Cx := ⟨fun _ => inferInstance⟩

attribute [local instance] qOmegaProducts

/-- Taylor completion commutes with the product over any small family of
charts. The same lower bound therefore works at every hypercover level. -/
theorem qOmega_product_bound {I : Type} (B : I → SmoothZ) :
    CochainComplex.IsStrictlyGE (∏ᶜ fun i => qOmegaComplex.obj (B i)) (-2) := by
  let F := fun i => habiroCohomologyComplex.obj (B i)
  have hb : CochainComplex.IsStrictlyGE (∏ᶜ F) (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    have hz (i : I) : Subsingleton ((F i).X n) := by
      have : (F i).IsStrictlyGE (-1) := habiro_bound (B i)
      exact ModuleCat.isZero_iff_subsingleton.mp ((F i).isZero_of_isStrictlyGE (-1) n hn)
    let e := PreservesProduct.iso (HomologicalComplex.eval _ _ n) F ≪≫ ModuleCat.piIsoPi _
    exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (∀ i : I, (F i).X n)))) e
  have := completion_post (Discrete.functor F)
  have : PreservesLimit (Discrete.functor F) taylorCompletionComplex :=
    preservesLimit_of_isIso_post _ _
  have : (taylorCompletionComplex.obj (∏ᶜ F)).IsStrictlyGE (-2) :=
    taylorCompletionComplex_isStrictlyGE _ (-1)
  exact CochainComplex.isStrictlyGE_of_iso (PreservesProduct.iso taylorCompletionComplex F) (-2)

variable (A : SmoothZ) (U : AffineHypercover (Spec A.obj))

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c1. Totalize the
cosimplicial products of the intrinsic complexes on all components of the
hypercover. By `qOmega_product_bound` we can reindex from degree −2 and
restore the grading after taking alternating cofaces. The shift is
even, so the vertical sign in column
`p` is still `(-1)^p`. Each total degree has only finitely many summands. -/
@[expose] def qOmegaHypercoverTotal {X : Scheme.{0}} (V : AffineHypercover X) : Cx :=
  (back).obj ((additiveTotal Habiro).obj ((V.U.rightOp ⋙ onFamilies qOmegaComplex) ⋙ cut))

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c1. The canonical
edge map to the product total. Its cone legs are the maps of the strict
functor on the structure maps of the affine charts. -/
@[expose] def qOmegaAugmentation : qOmegaComplex.obj A ⟶ qOmegaHypercoverTotal U :=
  let e := (CategoryTheory.shiftFunctor Cx (2 : ℤ)).mapIso
    (qOmegaReindexIso _ (qOmegaComplex_bound A)) ≪≫
    (shiftFunctorCompIsoId Cx (-2 : ℤ) 2 rfl).app (qOmegaComplex.obj A)
  e.inv ≫ (back).map (totalAugmentation
    ((Functor.constComp SimplexCategory (qOmegaComplex.obj A) cut).inv ≫
      Functor.whiskerRight (augmentFamilies qOmegaComplex A U) cut))

private theorem reindex_products : IsIso (onFamiliesComparison qOmegaComplex cut) := by
  have h (I : Type) : PreservesLimitsOfShape (Discrete I) (cut) := by
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    exact inferInstanceAs (PreservesLimitsOfShape (Discrete I)
      (HomologicalComplex.eval ModH upZ ((n : ℤ) + (-2))))
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro W
  have := h W.unop.I
  exact inferInstanceAs (IsIso (piComparison (cut)
    (fun i => qOmegaComplex.obj (W.unop.obj i).unop)))

private theorem reindexed_edge :
    QuasiIso (totalAugmentation
      ((Functor.constComp SimplexCategory (qOmegaComplex.obj A) cut).inv ≫
        Functor.whiskerRight (augmentFamilies qOmegaComplex A U) cut)) := by
  let g := Functor.whiskerLeft U.U.rightOp (onFamiliesComparison qOmegaComplex cut)
  have := reindex_products
  have hg : IsIso g := inferInstanceAs
    (IsIso (Functor.whiskerLeft U.U.rightOp (onFamiliesComparison qOmegaComplex cut)))
  refine (totalAugmentation_quasiIso_iff_of_square _ (augmentFamilies (qOmegaComplex ⋙ cut) A U)
    (𝟙 _) g ?_ (by infer_instance) (fun _ => by infer_instance)).mpr (indexed_descent A U)
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  refine NatTrans.ext (funext fun i => ?_)
  erw [NatTrans.comp_app, NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
  exact augmentFamilies_comparison qOmegaComplex (cut) A U i

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84-85, clause c1. The intrinsic
q-de Rham complex satisfies étale hyperdescent. For every smooth ℤ-algebra
`A` and every affine étale hypercover of its spectrum, the augmentation
from `qΩ(A)` to the totalization of `a ↦ ∏ᵢ qΩ(U_{a,i})` is a quasi-isomorphism. -/
theorem qOmega_hyperdescent : QuasiIso (qOmegaAugmentation A U) := by
  dsimp only [qOmegaAugmentation]
  erw [quasiIso_iff_comp_left]
  exact (CochainComplex.quasiIso_shift_iff _ (2 : ℤ)).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ emb).mpr (reindexed_edge A U))

end Augmentation

section Witness

open Masullo.Complete.Globalisation
open scoped Simplicial

/-- Paper: Complete Definition I.3.2.1.2, p. 84. After localization the
strict functor recovers the intrinsic complex, naturally on smooth rings. -/
@[expose] def qOmegaComplexIso : qOmega ≅ qOmegaComplex ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight Masullo.Complete.UncompletedCrystalline.strictIso
    taylorCompletionFunctor ≪≫
    NatIso.ofComponents (fun A => taylorCompletionComplexIso (habiroCohomologyComplex.obj A))
      (fun g => taylorCompletionComplexIso_natural (habiroCohomologyComplex.map g))

private theorem integral_forms_nonzero :
    ¬ IsZero (DerivedCategory.Q.obj ((deRham.obj ⟨CommRingCat.of ℤ, smooth_int⟩).extend emb)) := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, smooth_int⟩
  let K := deRham.obj A
  intro hz
  have hex : (K.extend emb).ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((DerivedCategory.homologyFunctor ModZ 0).map_isZero hz).of_iso
      ((DerivedCategory.homologyFunctorFactors ModZ 0).app _).symm
  have he := (HomologicalComplex.extend_exactAt_iff K emb (j := 0) (j' := 0) rfl).mp hex
  have h0 := (HomologicalComplex.exactAt_iff' K 0 0 1 (by simp) (by simp)).mp he
  rw [ShortComplex.moduleCat_exact_iff] at h0
  have hs : Function.Surjective (algebraMap ℤ A.obj) :=
    fun n => ⟨n, eq_intCast (algebraMap ℤ A.obj) n⟩
  have : Subsingleton (KaehlerDifferential ℤ A.obj) :=
    KaehlerDifferential.subsingleton_of_surjective ℤ A.obj hs
  have h1 : Subsingleton (K.X 1) :=
    (exteriorPower.oneEquiv A.obj (KaehlerDifferential ℤ A.obj)).toEquiv.subsingleton
  let e := exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)
  obtain ⟨y, hy⟩ := h0 (e.symm 1) (h1.elim _ _)
  have hxy : e.symm 1 = 0 := by
    refine hy.symm.trans ?_
    change (K.d 0 0) y = 0
    rw [K.shape 0 0 (by simp)]
    rfl
  exact one_ne_zero (α := ℤ) ((LinearEquiv.map_eq_zero_iff _).mp hxy)

private theorem integral_qOmega_nonzero :
    ¬ IsZero (DerivedCategory.Q.obj (qOmegaComplex.obj ⟨CommRingCat.of ℤ, smooth_int⟩)) := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, smooth_int⟩
  let f := DerivedCategory.Q.map (taylorCompletionComplexUnit.app (habiroCohomologyComplex.obj A))
  have ha : TaylorNerve.aug H = 0 := RingHom.mem_ker.mp
    (TaylorNerve.aug_quotient.2.symm ▸ Ideal.subset_span (Set.mem_singleton H))
  have : IsIso (habiroAtOne.map f) :=
    TaylorBaseChange.isIso_extend_of_reduction TaylorNerve.aug H
      (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left ha f
      (taylorCompletionComplexUnit_reduction _)
  let e := (habiroDeRhamNatIso.app A).symm ≪≫
    habiroAtOne.mapIso (Masullo.Complete.UncompletedCrystalline.strictIso.app A) ≪≫
    asIso (habiroAtOne.map f)
  have : habiroAtOne.Additive :=
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      TaylorNerve.aug).additive
  intro hz
  exact integral_forms_nonzero ((habiroAtOne.map_isZero hz).of_iso e)

/-- Non-vacuity on the integral point. The affine complex is nonzero in
the derived category, and a hypercover with two charts in degree zero
realizes the asserted equivalence. -/
theorem qOmega_hyperdescent_witness :
    ∃ (A : SmoothZ) (U : AffineHypercover (Spec A.obj)),
      A.obj = CommRingCat.of ℤ ∧ Nonempty ((U.U.obj (op ⦋0⦌)).I ≃ Fin 2) ∧
      ¬ IsZero (DerivedCategory.Q.obj (qOmegaComplex.obj A)) ∧
      QuasiIso (qOmegaAugmentation A U) := by
  obtain ⟨U, hU, _⟩ := point_hypercover_witness
  exact ⟨⟨CommRingCat.of ℤ, smooth_int⟩, U, rfl, hU, integral_qOmega_nonzero,
    qOmega_hyperdescent ⟨CommRingCat.of ℤ, smooth_int⟩ U⟩

end Witness

end Masullo.Complete.CrystallineSite.TaylorGlobal
