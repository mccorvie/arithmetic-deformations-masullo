module

public import Masullo.PartI.Chapter3.Relative.RelativeSheafBridge
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Masullo.PartI.Chapter3.Relative.ProperCohomology.IdentityComparison
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.Algebra.Homology.Factorizations.CM5a
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower

/-! Complete (I.3.5.5.1), pp. 107–109.

The affine comparison supplies a bounded injective sheaf resolution of the completed
diagram. For each finite cone the augmentation induces an equivalence by derived
reduction and nilpotence. This gives a resolution of every finite stage by restrictions
of K-injectives. Their product computes the derived product both before and after
sheafification, so the chart Milnor triangle gives the sheaf Milnor triangle with the
same projections. No general commutation of sheafification with products is used.

At precision one the actual projection fits into the multiplication triangle.
Under the properness and projectivity hypotheses the long exact sequence identifies
its target on cohomology with the cokernel of multiplication by h. We compare that
cokernel with specialization of the normalized complex before mapping to forms.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeSheafLimit

open CategoryTheory Limits Pretriangulated CochainComplex HomologicalComplex AlgebraicGeometry
open CountableMilnorTower Hab RelativeTotal RelativeSheafBridge RelativeBridge GlobalFibre
open SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)
local notation "CH" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "Q" => DerivedCategory.Q
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat Habiro : Type 1)
local notation "Hq" => printedRelModule F f j
local notation "HdR" => relDeRhamCoh f j

/-- Restriction to the affine étale basis followed by termwise exact sheafification. -/
@[expose] def onSite :
    ((smoothAlgebras R).FullSubcategory ⥤ CH) ⥤ CochainComplex Sh ℤ :=
  (Functor.whiskeringLeft _ _ _).obj (relChartRings f) ⋙ presheafComplex upZ ⋙
    (GlobalFibre.sheafify X Habiro).mapHomologicalComplex upZ

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The relative crystalline complex
on the small étale site before the second completion. -/
@[expose] def crystallineSheaf : CochainComplex Sh ℤ :=
  (onSite f).obj (crystallineComplex F)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. Sheafify the finite cone of multiplication
by the image of `h^m` on the crystalline complex. -/
@[expose] def crystallineSheafModH (m : ℕ) : CochainComplex Sh ℤ :=
  (onSite f).obj (crystallineComplex F ⋙ taylorConeStage m)

/-- The transition is multiplication by `h` on the source and identity on the target. -/
@[expose] def crystallineSheafStep (m : ℕ) :
    crystallineSheafModH F f (m+1) ⟶ crystallineSheafModH F f m :=
  (onSite f).map (Functor.whiskerLeft (crystallineComplex F) (taylorConeStep m))

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The inverse system in étale sheaves. -/
@[expose] def crystallineSheafTower : ℕᵒᵖ ⥤ DerivedCategory Sh :=
  Functor.ofOpSequence (X := crystallineSheafModH F f) (crystallineSheafStep F f) ⋙ Q

section Unit

/-- The canonical identification with the strict product fibre. -/
@[expose] def milnorIso : taylorCompletionComplex.{0} ≅
    taylorConeTower ⋙ countableMilnorFunctor :=
  eqToIso taylorCompletionComplex_def

/-- Inclusion of the target in the finite cone. -/
@[expose] def coneUnit (m : ℕ) : 𝟭 CH ⟶ taylorConeTower ⋙ towerEvaluation m where
  app K := mappingCone.inr (algebraMap S Habiro (h ^ m) • 𝟙 K)
  naturality K L u := (mappingCone.triangleMap
    (algebraMap S Habiro (h ^ m) • 𝟙 K) (algebraMap S Habiro (h ^ m) • 𝟙 L) u u
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])).comm₂.symm

/-- Compatibility of the inclusions with the transition squares. -/
theorem coneUnit_step (K : CH) (n : ℕ) :
    (coneUnit (n+1)).app K ≫ (taylorConeTower.obj K).map (homOfLE (Nat.le_succ n)).op =
      (coneUnit n).app K := by
  rw [taylorConeTower_step]
  exact (mappingCone.triangleMap _ _ _ _ (taylorConeStep_square K n)).comm₂.trans (Category.id_comp _)

/-- The Taylor augmentation determined by the compatible target inclusions. -/
@[expose] def towerUnit : 𝟭 CH ⟶ taylorCompletionComplex :=
  augmentationNatTrans _ _ coneUnit coneUnit_step ≫ milnorIso.inv

/-- The strict projection from the Milnor fibre. -/
@[expose] def towerProj (m : ℕ) : taylorCompletionComplex.{0} ⟶ taylorConeTower ⋙ towerEvaluation m :=
  milnorIso.hom ≫ Functor.whiskerLeft taylorConeTower (projection m)

/-- The augmentation projects to each prescribed inclusion. -/
theorem towerUnit_proj (m : ℕ) : towerUnit ≫ towerProj m = coneUnit m := by
  unfold towerUnit towerProj
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext K
  exact augmentationNatTrans_projection _ _ coneUnit coneUnit_step K m

end Unit

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The unit into the sheafified chart limit. -/
@[expose] def crystallineSheafUnit : crystallineSheaf F f ⟶ qOmegaSheaf F f :=
  (onSite f).map (Functor.whiskerLeft (crystallineComplex F) towerUnit)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The projections obtained by sheafifying
the actual chart projections and then localizing. -/
@[expose] def qOmegaX_proj (m : ℕ) :
    (Q).obj (qOmegaSheaf F f) ⟶ (Q).obj (crystallineSheafModH F f m) :=
  (Q).map ((onSite f).map (Functor.whiskerLeft (crystallineComplex F) (towerProj m)))

/-- The sheaf augmentation recovers every finite quotient map, including specialization. -/
theorem crystallineSheafUnit_proj (m : ℕ) :
    (Q).map (crystallineSheafUnit F f) ≫ qOmegaX_proj F f m =
      (Q).map ((onSite f).map (Functor.whiskerLeft (crystallineComplex F) (coneUnit m))) := by
  unfold crystallineSheafUnit qOmegaX_proj
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.whiskerLeft_comp, towerUnit_proj]
  rfl

section Descent

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives D] {a : C ⥤ D} [a.Additive] [PreservesFiniteLimits a]
  [PreservesFiniteColimits a] {U : D ⥤ C} [U.Additive] [U.Full] [U.Faithful]

private theorem rsl316_test (adj : a ⊣ U) (L : CochainComplex.Plus C)
    (I : CochainComplex.Plus D) (hI : ∀ n, Injective (I.obj.X n))
    (v : L.obj ⟶ (U.mapHomologicalComplex upZ).obj I.obj)
    (hv : QuasiIso ((a.mapHomologicalComplex upZ).map v)) (n : ℤ) :
    IsIso (homologyMap v n) ↔ IsIso
      (homologyMap ((adj.mapHomologicalComplex upZ).unit.app L.obj) n ≫
        (termwiseUnit U n).app (a.mapCochainComplexPlus.obj L)) := by
  let A := adj.mapHomologicalComplex upZ
  let g : a.mapCochainComplexPlus.obj L ⟶ I := ObjectProperty.homMk
    ((A.homEquiv _ _).symm v)
  have hg : QuasiIso g.hom := by
    change QuasiIso ((A.homEquiv _ _).symm v)
    rw [Adjunction.homEquiv_counit]
    have hc : IsIso (A.counit.app I.obj) := by
      apply HomologicalComplex.Hom.isIso_of_components
    exact quasiIso_comp _ _
  have he : v = A.unit.app L.obj ≫ (U.mapHomologicalComplex upZ).map g.hom :=
    ((A.homEquiv _ _).apply_symm_apply v).symm
  have := termwiseUnit_isIso U n I hI
  have := plusHyper_map_isIso U n g hg
  rw [he, homologyMap_comp]
  change IsIso (homologyMap (A.unit.app L.obj) n ≫ (termwiseCohomology U n).map g) ↔ _
  erw [← isIso_comp_right_iff _ ((termwiseUnit U n).app I), Category.assoc,
    NatTrans.naturality, ← Category.assoc, isIso_comp_right_iff]

private theorem rsl316_transfer (adj : a ⊣ U)
    (L : CochainComplex.Plus C) (I J : CochainComplex.Plus D)
    (hI : ∀ n, Injective (I.obj.X n)) (hJ : ∀ n, Injective (J.obj.X n))
    (v : L.obj ⟶ (U.mapHomologicalComplex upZ).obj I.obj) (hv : QuasiIso v)
    (w : L.obj ⟶ (U.mapHomologicalComplex upZ).obj J.obj)
    (hw : QuasiIso ((a.mapHomologicalComplex upZ).map w)) : QuasiIso w := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, rsl316_test adj L J hJ w hw n,
    ← rsl316_test adj L I hI v (by infer_instance) n]
  infer_instance

end Descent

section Charts

variable (Y : Scheme.{0}) (B : Type) [CommRing B]
local notation "Mod₀" T:arg => (ModuleCat T : Type 1)
local notation "U(" T ")" => relRestrictCharts Y T
local notation "a(" T ")" => GlobalFibre.sheafify Y T

private theorem rsl316_add : (U(B)).Additive := ⟨by intros; rfl⟩
private theorem rsl316_full : (U(B)).Full :=
  inferInstanceAs ((Scheme.AffineEtale.sheafEquiv Y (Mod₀ B)).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology Y) (Mod₀ B)).Full
private theorem rsl316_faithful : (U(B)).Faithful :=
  inferInstanceAs ((Scheme.AffineEtale.sheafEquiv Y (Mod₀ B)).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology Y) (Mod₀ B)).Faithful

attribute [local instance] rsl316_add rsl316_full rsl316_faithful

private theorem rsl316_forget {A : Type} [CommRing A] (u : ℤ →+* A)
    {L K : CochainComplex (Y.AffineEtaleᵒᵖ ⥤ Mod₀ A) ℤ} (v : L ⟶ K)
    (hv : QuasiIso (((a(A)).mapHomologicalComplex upZ).map v)) :
    QuasiIso (((a(ℤ)).mapHomologicalComplex upZ).map
      (((forgetChartScalars Y u).mapHomologicalComplex upZ).map v)) := by
  let V := sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{0,0,0} u)
  have : V.IsLeftAdjoint := restrictSheaf_isLeftAdjoint Y u
  have : V.Additive := Functor.additive_of_preserves_binary_products _
  let e := NatIso.mapHomologicalComplex (forgetSheafIso Y u) upZ
  have h : QuasiIso ((V.mapHomologicalComplex upZ).map
      (((a(A)).mapHomologicalComplex upZ).map v)) := by infer_instance
  have he := e.hom.naturality v
  erw [← quasiIso_iff_comp_right _ (e.hom.app K)]
  rw [show ((a(ℤ)).mapHomologicalComplex upZ).map
      (((forgetChartScalars Y u).mapHomologicalComplex upZ).map v) =
      ((forgetChartScalars Y u ⋙ a(ℤ)).mapHomologicalComplex upZ).map v from rfl, he]
  exact quasiIso_comp (e.hom.app L) ((V.mapHomologicalComplex upZ).map
    (((a(A)).mapHomologicalComplex upZ).map v))

private theorem rsl316_reflect {A : Type} [CommRing A] (u : ℤ →+* A)
    {L K : CochainComplex (Y.AffineEtaleᵒᵖ ⥤ Mod₀ A) ℤ} (v : L ⟶ K) :
    QuasiIso (((forgetChartScalars Y u).mapHomologicalComplex upZ).map v) ↔ QuasiIso v := by
  rw [quasiIso_iff_evaluation, quasiIso_iff_evaluation v]
  exact forall_congr' fun T => quasiIso_map_iff_of_preservesHomology
    ((((evaluation _ _).obj T).mapHomologicalComplex upZ).map v) (ModuleCat.restrictScalars u)

private theorem rsl316_resolve
    (P : CochainComplex.Plus (Y.AffineEtaleᵒᵖ ⥤ Mod₀ B)) :
    ∃ (I : CochainComplex.Plus (Sheaf Y.smallEtaleTopology (Mod₀ B)))
      (v : P.obj ⟶ ((U(B)).mapHomologicalComplex upZ).obj I.obj),
      (∀ n, Injective (I.obj.X n)) ∧ QuasiIso (((a(B)).mapHomologicalComplex upZ).map v) := by
  let adj := (chartAdj Y B).mapHomologicalComplex upZ
  obtain ⟨n, hn⟩ := ((a(B)).mapCochainComplexPlus.obj P).property
  obtain ⟨I, i, hi, hI, hI'⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((a(B)).mapCochainComplexPlus.obj P).obj n
  let v := (adj.homEquiv P.obj I) i
  refine ⟨⟨I, n, hI'⟩, v, hI, ?_⟩
  have he := (adj.homEquiv P.obj I).symm_apply_apply i
  rw [Adjunction.homEquiv_counit] at he
  have : IsIso (adj.counit.app I) := by apply HomologicalComplex.Hom.isIso_of_components
  erw [← quasiIso_iff_comp_right _ (adj.counit.app I), he]
  exact hi

private theorem rsl316_change {A : Type} [CommRing A] (u : B →+* A)
    (ha : (algebraMap ℤ A).Flat) (hb : (algebraMap ℤ B).Flat)
    (L : CochainComplex.Plus (Y.AffineEtaleᵒᵖ ⥤ Mod₀ A))
    (I : CochainComplex.Plus (Sheaf Y.smallEtaleTopology (Mod₀ A)))
    (J : CochainComplex.Plus (Sheaf Y.smallEtaleTopology (Mod₀ B)))
    (hI : ∀ n, Injective (I.obj.X n)) (hJ : ∀ n, Injective (J.obj.X n))
    (v : L.obj ⟶ ((U(A)).mapHomologicalComplex upZ).obj I.obj) (hv : QuasiIso v)
    (w : ((forgetChartScalars Y u).mapHomologicalComplex upZ).obj L.obj ⟶
      ((U(B)).mapHomologicalComplex upZ).obj J.obj)
    (hw : QuasiIso (((a(B)).mapHomologicalComplex upZ).map w)) : QuasiIso w := by
  let i := algebraMap ℤ B
  have h : (u.comp i).Flat := by rw [show u.comp i = algebraMap ℤ A from Subsingleton.elim _ _]; exact ha
  let V := sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{0,0,0} (u.comp i))
  let W := sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{0,0,0} i)
  let T := (forgetChartScalars Y (u.comp i)).mapCochainComplexPlus
  have hV : ∀ n, Injective ((V.mapCochainComplexPlus.obj I).obj.X n) :=
    fun n => restrict_injective Y _ h (I.obj.X n)
  have hW : ∀ n, Injective ((W.mapCochainComplexPlus.obj J).obj.X n) :=
    fun n => restrict_injective Y _ hb (J.obj.X n)
  let e := (forgetComp Y u i).app L
  let w' := ((forgetChartScalars Y i).mapHomologicalComplex upZ).map w
  have hw' := rsl316_forget Y i w hw
  rw [← rsl316_reflect Y i w]
  change QuasiIso w'
  rw [← quasiIso_iff_comp_left e.hom.hom w']
  refine rsl316_transfer (chartAdj Y ℤ) (T.obj L) (V.mapCochainComplexPlus.obj I)
    (W.mapCochainComplexPlus.obj J) hV hW _
    ((rsl316_reflect Y (u.comp i) v).mpr hv) _ ?_
  erw [Functor.map_comp, quasiIso_iff_comp_left]
  exact hw'

end Charts

section Affine

attribute [local instance] rsl316_add rsl316_full rsl316_faithful

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The entire chart diagram of completed
complexes admits a quasi-isomorphism into the restrictions of a single bounded below
complex of injective étale sheaves. -/
theorem qOmega_affine_descent :
    ∃ (J : CochainComplex.Plus Sh)
      (v : ((chartsPlus f Habiro).obj (qOmegaBounded F)).obj ⟶
        ((relRestrictCharts X Habiro).mapHomologicalComplex upZ).obj J.obj),
      (∀ n, Injective (J.obj.X n)) ∧ QuasiIso v := by
  let G := relativeComplex F
  let L := (bounded _).obj (relChartComplex f G)
  let M := (chartsPlus f Habiro).obj (middleBounded F)
  obtain ⟨J, w, hJ, hw⟩ := rsl316_resolve X Habiro M
  let l := ((chartsPlus f Habiro).map (X := qOmegaBounded F) (Y := middleBounded F)
    (ObjectProperty.homMk (zigzagLeft F))).hom
  let r := ((chartsPlus f Habiro).map (X := restrictInt G (ground R)) (Y := middleBounded F)
    (ObjectProperty.homMk (zigzagRight F))).hom
  have hl : QuasiIso l := (quasiIso_iff_evaluation _).mpr fun T =>
    zigzagLeft_quasiIso F ((relChartRings f).obj T)
  have hr : QuasiIso r := (quasiIso_iff_evaluation _).mpr fun T =>
    zigzagRight_quasiIso F ((relChartRings f).obj T)
  let e := (restrictCharts f G (ground R)).hom.hom
  have he : IsIso e := inferInstanceAs (IsIso ((CochainComplex.Plus.ι _).map
    (restrictCharts f G (ground R)).hom))
  let I := (exists_relResolution f G).choose
  have hI : ∀ n, Injective (I.X n) := (exists_relResolution f G).choose_spec.choose_spec.2
  obtain ⟨u, hu⟩ := relative_affine_etale F f
  let v := extendMap u emb ≫ (mapHomologicalComplexExtendIso (relRestrictCharts X Ah(R)) I emb).hom
  have hv : QuasiIso v := by unfold v; infer_instance
  have h : QuasiIso ((e ≫ r) ≫ w) := by
    refine rsl316_change X Habiro (ground R) (flat_taylorBase F) flat_habiro
      L ((bounded _).obj I) J (fun n => inferInstanceAs (Injective ((I.extend emb).X n)))
      hJ v hv _ ?_
    rw [Functor.map_comp]
    exact quasiIso_comp _ _
  have h' := quasiIso_of_comp_left (e ≫ r) w
  exact ⟨J, l ≫ w, hJ, quasiIso_comp _ _⟩

end Affine

section Finite
open CochainComplex.DerivedTensor
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "DH" => DerivedCategory (ModuleCat Habiro : Type 1)

private theorem rsl316_cone_complete (K : CH) (m : ℕ) :
    IsDerivedCompleteAt ((Q).obj ((taylorConeStage m).obj K)) H := by
  let r := algebraMap S Habiro (h ^ m)
  let T := (Q).mapTriangle.obj (mappingCone.triangle (r • 𝟙 K))
  have hd : Triangle.mk (r • 𝟙 ((Q).obj K)) T.mor₂ T.mor₃ ∈ distTriang DH := by
    rw [show r • 𝟙 ((Q).obj K) = (Q).map (r • 𝟙 K) by rw [Functor.map_smul, (Q).map_id]]
    exact DerivedCategory.mappingCone_triangle_distinguished _
  have hv : (r • 𝟙 ((Q).obj K)) ≫ T.mor₂ = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hw : T.mor₃ ≫ (r • 𝟙 ((Q).obj K))⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  erw [Linear.smul_comp, Category.id_comp] at hv
  erw [Functor.map_smul, (CategoryTheory.shiftFunctor DH (1 : ℤ)).map_id,
    Linear.comp_smul, Category.comp_id] at hw
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hd (r • 𝟙 T.obj₃) (by
    change (r • 𝟙 T.obj₃) ≫ T.mor₃ = 0
    rw [Linear.smul_comp, Category.id_comp, hw])
  change r • 𝟙 T.obj₃ = g ≫ T.mor₂ at hg
  change IsDerivedCompleteAt T.obj₃ H
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨m + m, CategoryTheory.End.ext ?_⟩
  rw [smul_id_pow, pow_add, ← map_pow, mul_smul, hg, ← Linear.comp_smul, hv, comp_zero]
  rfl

private theorem rsl316_stage_map (K : CH) (m : ℕ) (u : K ⟶ taylorCompletionComplex.obj K)
    (hu' : IsIso ((derivedReduction H).map ((Q).map u))) :
    QuasiIso ((taylorConeStage m).map u) := by
  let r := algebraMap S Habiro (h ^ m)
  let T := canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let G := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have hu : IsIso (G.map ((Q).map u)) := hu'
  have hc : (r • 𝟙 K) ≫ u = u ≫ (r • 𝟙 (taylorCompletionComplex.obj K)) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let t := (Q).mapTriangle.map (mappingCone.triangleMap _ _ _ _ hc)
  have hi : IsIso ((derivedReduction H).map ((Q).map ((taylorConeStage m).map u))) :=
    isIso₃_of_isIso₁₂ (G.mapTriangle.map t)
      (G.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
      (G.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)) hu hu
  let g := (Q).map ((taylorConeStage m).map u)
  have h₁ := bijective_precomp_of_taylor_reduction hi (rsl316_cone_complete K m)
  have h₂ := bijective_precomp_of_taylor_reduction hi
    (rsl316_cone_complete (taylorCompletionComplex.obj K) m)
  obtain ⟨b, hb⟩ := h₁.surjective (𝟙 _)
  change g ≫ b = 𝟙 _ at hb
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨b, hb, h₂.injective ?_⟩
  change g ≫ b ≫ g = g ≫ 𝟙 _
  rw [← Category.assoc, hb, Category.id_comp, Category.comp_id]

end Finite

section Flip
open HomComplex
variable {J : Type*} [Category* J] {V : Type*} [Category* V] [Abelian V]
  {P L : J ⥤ CochainComplex V ℤ} (u : P ⟶ L)
local notation "Fl" => presheafComplex (J := J) (V := V) upZ
local notation "ev(" x ")" => Functor.obj (evaluation J V) x

private def rsl316_cones : J ⥤ CochainComplex V ℤ where
  obj x := mappingCone (u.app x)
  map f := mappingCone.map _ _ (P.map f) (L.map f) (u.naturality f).symm
  map_id x := by simp only [CategoryTheory.Functor.map_id]; exact mappingCone.map_id _
  map_comp f g := by
    simp only [Functor.map_comp]
    exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

private def rsl316_evalIso (x : J) :
    (rsl316_cones u).obj x ≅
      ((ev(x)).mapHomologicalComplex upZ).obj (mappingCone ((Fl).map u)) :=
  (mappingCone.mapHomologicalComplexIso ((Fl).map u) (ev(x))).symm

private theorem rsl316_eval_natural {x y : J} (g : x ⟶ y) (i : ℤ) :
    ((rsl316_cones u).map g).f i ≫ (rsl316_evalIso u y).hom.f i =
    (rsl316_evalIso u x).hom.f i ≫ ((mappingCone ((Fl).map u)).X i).map g := by
  let p := (Fl).map u
  let a := (mappingCone.inl p).v (i+1) i (by omega)
  let b := (mappingCone.inr p).f i
  have he (z : J) : (rsl316_evalIso u z).hom.f i =
      (mappingCone.fst (u.app z)).val.v i (i+1) rfl ≫ a.app z +
        (mappingCone.snd (u.app z)).v i i (add_zero i) ≫ b.app z := by rfl
  rw [he, he]
  change (mappingCone.map _ _ (P.map g) (L.map g) (u.naturality g).symm).f i ≫ _ = _
  apply mappingCone.ext_from (u.app x) (i+1) i rfl
  · erw [mappingCone.map, mappingCone.inl_v_desc_f_assoc, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Category.assoc, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero,
      ← Category.assoc _ (_ + _) _, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
    exact a.naturality g
  · erw [mappingCone.map, mappingCone.inr_f_desc_f_assoc, comp_f, Category.assoc,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add, ← Category.assoc _ (_ + _) _,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add]
    exact b.naturality g

private def rsl316_flipCone :
    (Fl).obj (rsl316_cones u) ≅ mappingCone ((Fl).map u) :=
  Hom.isoOfComponents (fun i => NatIso.ofComponents
    (fun x => Hom.isoApp (rsl316_evalIso u x) i) (fun g => rsl316_eval_natural u g i))
    (fun i j _ => by
      apply NatTrans.ext
      funext x
      exact (rsl316_evalIso u x).hom.comm i j)

end Flip

section ConeDescent

attribute [local instance] rsl316_add rsl316_full rsl316_faithful

private theorem rsl316_cone_map {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} {a : K ⟶ K} {b : L ⟶ L} (u : K ⟶ L) (e : a ≫ u = u ≫ b)
    (hu : QuasiIso u) : QuasiIso (mappingCone.map a b u u e) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact isIso₃_of_isIso₁₂ ((Q).mapTriangle.map (mappingCone.triangleMap _ _ _ _ e))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (inferInstanceAs (IsIso ((Q).map u))) (inferInstanceAs (IsIso ((Q).map u)))

private theorem rsl316_kinj {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (a : K ⟶ K) (h : K.IsKInjective) :
    (mappingCone a).IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal] at h ⊢
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished a) h h

local notation "Pr" => X.AffineEtaleᵒᵖ ⥤ (ModuleCat Habiro : Type 1)
local notation "U" => relRestrictCharts X Habiro
local notation "Fl" => presheafComplex (J := X.AffineEtaleᵒᵖ) (V := (ModuleCat Habiro : Type 1)) upZ

private def rsl316_mul {J : Type*} [Category* J] (P : J ⥤ CH) (m : ℕ) : P ⟶ P where
  app x := algebraMap S Habiro (h ^ m) • 𝟙 (P.obj x)
  naturality x y g := by rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

private def rsl316_smul (I : CochainComplex Sh ℤ) (m : ℕ) : I ⟶ I where
  f i := (scalarOnSheaves X (algebraMap S Habiro (h ^ m))).app (I.X i)
  comm' i j _ := ((scalarOnSheaves X _).naturality (I.d i j)).symm

private theorem rsl316_local (m : ℕ) :
    ∃ (I : CochainComplex Sh ℤ)
      (u : (Fl).obj (relChartRings f ⋙ crystallineComplex F ⋙ taylorConeStage m) ⟶
        ((U).mapHomologicalComplex upZ).obj I), I.IsKInjective ∧ QuasiIso u := by
  obtain ⟨J, v, hJ, hv⟩ := qOmega_affine_descent F f
  let P := relChartRings f ⋙ crystallineComplex F
  let L := relChartRings f ⋙ qOmegaPresheaf F
  let t := Functor.whiskerRight (Functor.whiskerLeft P taylorCompletionComplexUnit)
    (taylorConeStage m)
  have ht : QuasiIso ((Fl).map t) := (quasiIso_iff_evaluation _).mpr fun x =>
    rsl316_stage_map (P.obj x) m _ (taylorCompletionComplexUnit_reduction _)
  let a := (Fl).map (rsl316_mul L m)
  let b := rsl316_smul J.obj m
  let B := (U).mapHomologicalComplex upZ
  have he : a ≫ v = v ≫ B.map b := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply NatTrans.ext
    funext x
    exact ((scalarNat (algebraMap S Habiro (h ^ m))).naturality ((v.f n).app x)).symm
  have hc := rsl316_cone_map v he hv
  let e := rsl316_flipCone (rsl316_mul L m)
  let d := mappingCone.mapHomologicalComplexIso b (U)
  obtain ⟨n, hn⟩ := J.property
  have hk := rsl316_kinj b (isKInjective_of_injective J.obj n)
  let z := mappingCone.map a (B.map b) v v he ≫ d.inv
  have hz : QuasiIso z := (quasiIso_iff_comp_right _ d.inv).mpr hc
  have ht' : QuasiIso ((Fl).map t ≫ e.hom) :=
    (quasiIso_iff_comp_right _ e.hom).mpr ht
  exact ⟨_, ((Fl).map t ≫ e.hom) ≫ z, hk, (quasiIso_iff_comp_left _ z).mpr hz⟩

end ConeDescent

section Products

private def rsl316_fan {C : Type*} [Category* C] {K L : ℕ → C} {P T : C}
    (p : ∀ n, P ⟶ K n) (q : ∀ n, T ⟶ L n) (i : P ⟶ T) (v : ∀ n, K n ⟶ L n)
    [IsIso i] [∀ n, IsIso (v n)] (h : ∀ n, i ≫ q n = p n ≫ v n)
    (hq : IsLimit (Fan.mk T q)) : IsLimit (Fan.mk P p) := by
  let b (s : Fan K) := Fan.IsLimit.lift hq (fun n => s.proj n ≫ v n)
  refine Fan.IsLimit.mk _ (fun s => b s ≫ inv i) (fun s n => ?_) (fun s g hg => ?_)
  · apply (cancel_mono (v n)).mp
    rw [Category.assoc]
    change (b s ≫ inv i) ≫ p n ≫ v n = _
    rw [← h, Category.assoc, IsIso.inv_hom_id_assoc]
    exact Fan.IsLimit.fac hq _ n
  · apply (cancel_mono i).mp
    change g ≫ i = (b s ≫ inv i) ≫ i
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply Fan.IsLimit.hom_ext hq
    intro n
    rw [Category.assoc]
    change g ≫ i ≫ q n = b s ≫ q n
    rw [h, ← Category.assoc, show g ≫ p n = s.proj n from hg n]
    exact (Fan.IsLimit.fac hq (fun k => s.proj k ≫ v k) n).symm

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] [HasExactLimitsOfShape (Discrete ℕ) C]
  {a : C ⥤ D} [a.Additive] [PreservesFiniteLimits a]
  [PreservesFiniteColimits a] {U : D ⥤ C} [U.Additive] [U.Full] [U.Faithful]

private theorem rsl316_pi {K L : ℕ → CochainComplex C ℤ} (v : ∀ n, K n ⟶ L n)
    (hv : ∀ n, QuasiIso (v n)) : QuasiIso (Limits.Pi.map v) := by
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape (A := C) (I := ℕ)
  let t : Discrete.functor K ⟶ Discrete.functor L := Discrete.natTrans fun n => v n.as
  exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ upZ) t
    fun n => (mem_quasiIso_iff _).mpr (hv n.as)

private theorem rsl316_product (adj : a ⊣ U)
    (K : ℕ → CochainComplex C ℤ) {P : CochainComplex C ℤ} (p : ∀ n, P ⟶ K n)
    (hp : IsLimit (Fan.mk P p))
    (hl : ∀ n, ∃ (I : CochainComplex D ℤ) (v : K n ⟶ (U.mapHomologicalComplex upZ).obj I),
      I.IsKInjective ∧ QuasiIso v) :
    let G := a.mapHomologicalComplex upZ ⋙ (Q)
    Nonempty (IsLimit (Fan.mk (G.obj P) (fun n => G.map (p n)))) := by
  intro G
  choose I v hi hv using hl
  let A := a.mapHomologicalComplex upZ
  let B := U.mapHomologicalComplex upZ
  let t := adj.mapHomologicalComplex upZ
  have : B.IsRightAdjoint := t.isRightAdjoint
  let s := hp.conePointUniqueUpToIso (productIsProduct K)
  let e := PreservesProduct.iso B I
  let z := s.hom ≫ Limits.Pi.map v ≫ e.inv
  have hz : QuasiIso z := by
    have := rsl316_pi v hv
    unfold z
    infer_instance
  have he (n : ℕ) : z ≫ B.map (Pi.π I n) = p n ≫ v n := by
    unfold z
    have ee : e.inv ≫ B.map (Pi.π I n) = Pi.π (fun j => B.obj (I j)) n := by
      rw [Iso.inv_comp_eq, PreservesProduct.iso_hom, piComparison_comp_π]
    rw [Category.assoc, Category.assoc, ee, Pi.map_π,
      ← Category.assoc]
    exact congrArg (· ≫ v n) (hp.conePointUniqueUpToIso_hom_comp (productIsProduct K) ⟨n⟩)
  have hc (M : CochainComplex D ℤ) : IsIso (t.counit.app M) := by
    apply HomologicalComplex.Hom.isIso_of_components
  let i := A.map z ≫ t.counit.app (∏ᶜ I)
  let w (n : ℕ) := A.map (v n) ≫ t.counit.app (I n)
  have h₁ : IsIso ((Q).map i) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact quasiIso_comp _ _
  have h₂ (n : ℕ) : IsIso ((Q).map (w n)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact quasiIso_comp _ _
  have := preservesProduct_Q_of_isKInjective I
  refine ⟨rsl316_fan _ (fun n => (Q).map (Pi.π I n)) ((Q).map i)
    (fun n => (Q).map (w n)) (fun n => ?_)
    (Fan.isLimitMapConeEquiv (Q) I _ (isLimitOfPreserves (Q) (productIsProduct I)))⟩
  change (Q).map i ≫ (Q).map _ = (Q).map (A.map (p n)) ≫ (Q).map (w n)
  rw [← (Q).map_comp, ← (Q).map_comp]
  apply congrArg (Q).map
  unfold i w
  have hn : A.map (B.map (Pi.π I n)) ≫ t.counit.app (I n) =
      t.counit.app (∏ᶜ I) ≫ Pi.π I n := t.counit.naturality _
  rw [Category.assoc, ← hn, ← Category.assoc, ← A.map_comp, he, A.map_comp, Category.assoc]

end Products

section Milnor
open HomComplex
variable {J : Type*} [Category* J] (T : J ⥤ ℕᵒᵖ ⥤ CH)
local notation "Fl" => presheafComplex (J := J) (V := (ModuleCat Habiro : Type 1)) upZ

private theorem rsl316_arrow {K L : ℕᵒᵖ ⥤ CH} (f : K ⟶ L) :
    mappingConeMap f = mappingCone.map (oneMinusShift K) (oneMinusShift L)
      (towerProductMap f) (towerProductMap f) (towerProduct_map_naturality f).symm := by
  ext i : 1
  apply mappingCone.ext_from (oneMinusShift K) (i+1) i rfl
  · erw [mappingCone.map, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    change homotopyCofiber.inlX (oneMinusShift K) (i+1) i rfl ≫ _ = _
    unfold mappingConeMap homotopyCofiber.mapArrowHom
    erw [homotopyCofiber.inlX_desc_f]
    simp only [Homotopy.trans, Homotopy.ofEq, Homotopy.compLeft,
      zero_add, add_zero, homotopyCofiber.inrCompHomotopy_hom (oneMinusShift L) _ (i+1) i rfl]
    rfl
  · erw [mappingCone.map, mappingCone.inr_f_desc_f]
    exact homotopyCofiber.inrX_desc_f _ _ _ _

private def rsl316_diff := Functor.whiskerLeft T oneMinusShiftNatTrans

private def rsl316_unshift :
    T ⋙ countableMilnorFunctor ≅
      rsl316_cones (rsl316_diff T) ⋙ CategoryTheory.shiftFunctor CH (-1 : ℤ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact congrArg (CategoryTheory.shiftFunctor CH (-1 : ℤ)).map (rsl316_arrow (T.map g)))

private def rsl316_flipShift (L : J ⥤ CH) :
    (Fl).obj (L ⋙ CategoryTheory.shiftFunctor CH (-1 : ℤ)) ≅ ((Fl).obj L)⟦(-1 : ℤ)⟧ :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (fun i j _ => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp])

private def rsl316_milnor :
    (Fl).obj (T ⋙ countableMilnorFunctor) ≅ mappingCocone ((Fl).map (rsl316_diff T)) :=
  (Fl).mapIso (rsl316_unshift T) ≪≫ rsl316_flipShift _ ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (rsl316_flipCone (rsl316_diff T))

private theorem rsl316_fst {V : Type*} [Category* V] [Abelian V]
    {K L : CochainComplex V ℤ} (φ : K ⟶ L) (p : ℤ) :
    (mappingCocone.fst φ).f p = (mappingCone.fst φ).val.v (p + -1) p (by omega) := by
  simp only [mappingCocone.fst, Int.reduceNeg, HomologicalComplex.neg_f_apply,
    shiftFunctor_obj_X', Cocycle.homOf_f, Cocycle.leftShift_coe,
    Cochain.leftShift_v (n := 1) _ _ _ _ _ p _ (p + -1) (by omega), shiftFunctor_obj_X, mul_zero,
    Int.reduceSub, mul_neg, neg_mul, one_mul, neg_neg, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, EuclideanDomain.div_self, zero_add, Int.negOnePow_one,
    shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
    Units.neg_smul, one_smul]
  rfl

private theorem rsl316_eval_fst {V W : Type*} [Category* V] [Category* W] [Abelian V] [Abelian W]
    {K L : CochainComplex V ℤ} (φ : K ⟶ L) (G : V ⥤ W) [G.Additive] (i : ℤ) :
    (mappingCone.mapHomologicalComplexIso φ G).inv.f (i + -1) ≫ G.map ((mappingCocone.fst φ).f i) =
      (mappingCocone.fst ((G.mapHomologicalComplex upZ).map φ)).f i := by
  erw [rsl316_fst, rsl316_fst]
  change (mappingCone.mapHomologicalComplexXIso φ G (i + -1)).inv ≫ _ = _
  rw [mappingCone.mapHomologicalComplexXIso_eq φ G _ i (by omega),
    mappingCone.mapHomologicalComplexXIso'_inv, Preadditive.add_comp, Category.assoc,
    Category.assoc, ← G.map_comp, ← G.map_comp, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
    G.map_id, G.map_zero]
  erw [Category.comp_id, comp_zero, add_zero]

private def rsl316_stageπ (m : ℕ) : T ⋙ towerProduct ⟶ T ⋙ towerEvaluation m where
  app x := Pi.π (fun n : ℕ => (T.obj x).obj ⟨n⟩) m
  naturality _ _ g := Pi.map_π (fun n : ℕ => (T.map g).app ⟨n⟩) m

private theorem rsl316_milnor_proj (m : ℕ) :
    (rsl316_milnor T).hom ≫ mappingCocone.fst ((Fl).map (rsl316_diff T)) ≫
      (Fl).map (rsl316_stageπ T m) =
      (Fl).map (Functor.whiskerLeft T (projection m)) := by
  ext i : 1
  apply NatTrans.ext
  funext x
  let G := (evaluation J (ModuleCat.{0} Habiro)).obj x
  let u := (Fl).map (rsl316_diff T)
  let g := (Pi.π (fun n : ℕ => (T.obj x).obj ⟨n⟩) m).f i
  change (𝟙 _ ≫ 𝟙 _ ≫ (mappingCone.mapHomologicalComplexIso u G).inv.f (i + -1)) ≫
    G.map ((mappingCocone.fst u).f i) ≫ g = (mappingCocone.fst (oneMinusShift (T.obj x))).f i ≫ g
  erw [Category.id_comp, Category.id_comp, ← Category.assoc, rsl316_eval_fst]
  rfl

private def rsl316_prodFan :
    IsLimit (Fan.mk ((Fl).obj (T ⋙ towerProduct)) (fun n => (Fl).map (rsl316_stageπ T n))) := by
  apply HomologicalComplex.isLimitOfEval
  intro i
  refine (isLimitMapConeFanMkEquiv _ _ _).symm ?_
  apply evaluationJointlyReflectsLimits
  intro x
  refine (isLimitMapConeFanMkEquiv _ _ _).symm ?_
  let V := HomologicalComplex.eval (ModuleCat.{0} Habiro) upZ i
  let K := fun n : ℕ => (T.obj x).obj ⟨n⟩
  exact isLimitMapConeFanMkEquiv V K (Pi.π K) (isLimitOfPreserves V (productIsProduct K))

end Milnor

section Limit

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem rsl316_dist (a : C ⥤ D) [a.Additive] [PreservesFiniteLimits a]
    [PreservesFiniteColimits a] {K L : CochainComplex C ℤ} (u : K ⟶ K)
    (e : L ≅ mappingCocone u) :
    let G := a.mapHomologicalComplex upZ ⋙ (Q)
    ∃ δ, Triangle.mk (G.map (e.hom ≫ mappingCocone.fst u)) (G.map u) δ ∈
      distTriang (DerivedCategory D) := by
  intro G
  let T := mappingCocone.triangle u
  have h : G.mapTriangle.obj T ∈ distTriang (DerivedCategory D) :=
    isomorphic_distinguished _
      (a.mapDerivedCategory.map_distinguished _ (DerivedCategory.mappingCocone_triangle_distinguished u)) _
      ((Functor.mapTriangleIso a.mapDerivedCategoryFactors).symm.app T ≪≫
        (Functor.mapTriangleCompIso (Q) a.mapDerivedCategory).app T)
  let i := G.mapIso e
  let d := (G.mapTriangle.obj T).mor₃
  refine ⟨d ≫ i.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ h _
    (Triangle.isoMk _ _ i (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · change G.map _ ≫ 𝟙 _ = G.map e.hom ≫ G.map (mappingCocone.fst u)
    rw [Category.comp_id, G.map_comp]
  · exact (Category.comp_id (G.map u)).trans (Category.id_comp _).symm
  · change (d ≫ i.inv⟦(1 : ℤ)⟧') ≫ i.hom⟦(1 : ℤ)⟧' = 𝟙 _ ≫ d
    erw [Category.assoc, ← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

end Limit

section Site
attribute [local instance] rsl316_add rsl316_full rsl316_faithful
local notation "Fl" => presheafComplex (J := X.AffineEtaleᵒᵖ) (V := (ModuleCat Habiro : Type 1)) upZ
local notation "A" => GlobalFibre.sheafify X Habiro
local notation "G" => Functor.mapHomologicalComplex (A) upZ ⋙ (Q)
local notation "T" => relChartRings f ⋙ crystallineComplex F ⋙ taylorConeTower
local notation "P" => Functor.obj (Fl) ((T) ⋙ towerProduct)
local notation "D" => DerivedCategory Sh

private def rsl316_transition (m : ℕ) : (T) ⋙ towerEvaluation (m+1) ⟶ (T) ⋙ towerEvaluation m :=
  Functor.whiskerLeft (relChartRings f ⋙ crystallineComplex F) (taylorConeStep m)

private theorem rsl316_diff_component (m : ℕ) :
    (Fl).map (rsl316_diff (T)) ≫ (Fl).map (rsl316_stageπ (T) m) =
      (Fl).map (rsl316_stageπ (T) m) - (Fl).map (rsl316_stageπ (T) (m+1)) ≫
        (Fl).map (rsl316_transition F f m) := by
  ext i : 1
  apply NatTrans.ext
  funext x
  have h := oneMinusShift_π
    (taylorConeTower.obj ((crystallineComplex F).obj ((relChartRings f).obj x))) m
  rw [taylorConeTower_step] at h
  exact congrArg (fun k => k.f i) h

private def rsl316_e :
    (Fl).obj (relChartRings f ⋙ qOmegaPresheaf F) ≅
      mappingCocone ((Fl).map (rsl316_diff (T))) :=
  (Fl).mapIso (Functor.isoWhiskerLeft (relChartRings f ⋙ crystallineComplex F) milnorIso) ≪≫
    rsl316_milnor (T)

private theorem rsl316_proj_eq (m : ℕ) :
    (rsl316_e F f).hom ≫ mappingCocone.fst ((Fl).map (rsl316_diff (T))) ≫
      (Fl).map (rsl316_stageπ (T) m) =
    (Fl).map (Functor.whiskerLeft (relChartRings f)
      (Functor.whiskerLeft (crystallineComplex F) (towerProj m))) := by
  unfold rsl316_e
  erw [Iso.trans_hom, Category.assoc, rsl316_milnor_proj, Functor.mapIso_hom, ← Functor.map_comp]
  rfl

private theorem rsl316_siteProduct :
    Nonempty (IsLimit (Fan.mk ((G).obj (P))
      (fun m => (G).map ((Fl).map (rsl316_stageπ (T) m))))) := by
  have : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{0} Habiro) :=
    moduleCat_hasExactLimitsOfShape_discrete Habiro ℕ
  exact rsl316_product (chartAdj X Habiro) _ _ (rsl316_prodFan (T)) (rsl316_local F f)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. A Milnor triangle in the derived
category of étale sheaves, with the prescribed maps to each finite quotient. The fan
condition tests the product against every derived sheaf complex. -/
@[expose] def sheafMilnor : Prop :=
  ∃ (Y : D) (π : ∀ m : ℕ, Y ⟶ (crystallineSheafTower F f).obj ⟨m⟩)
    (p : (Q).obj (qOmegaSheaf F f) ⟶ Y) (b : Y ⟶ Y) (δ : Y ⟶ ((Q).obj (qOmegaSheaf F f))⟦(1 : ℤ)⟧),
    Nonempty (IsLimit (Fan.mk Y π)) ∧
    (∀ m, p ≫ π m = qOmegaX_proj F f m) ∧
    (∀ m, b ≫ π m = π m - π (m+1) ≫ (crystallineSheafTower F f).map
      (homOfLE (Nat.le_succ m)).op) ∧ Triangle.mk p b δ ∈ distTriang D

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The sheafification of the affine
Taylor limits realizes the sheaf derived limit with its specified projections. -/
theorem qOmegaX_isSheafDerivedLimit : sheafMilnor F f := by
  let b := (Fl).map (rsl316_diff (T))
  let p := (rsl316_e F f).hom ≫ mappingCocone.fst b
  obtain ⟨δ, hd⟩ := rsl316_dist (A) b (rsl316_e F f)
  refine ⟨(G).obj (P), fun m => (G).map ((Fl).map (rsl316_stageπ (T) m)),
    (G).map p, (G).map b, δ, rsl316_siteProduct F f, fun m => ?_, fun m => ?_, hd⟩
  · erw [← Functor.map_comp, Category.assoc, rsl316_proj_eq]
    rfl
  · have h := congrArg (G).map (rsl316_diff_component F f m)
    rw [Functor.map_comp, Functor.map_sub, Functor.map_comp] at h
    have hs : (crystallineSheafTower F f).map (homOfLE (Nat.le_succ m)).op =
        (Q).map (crystallineSheafStep F f m) := by
      unfold crystallineSheafTower
      rw [Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
      rfl
    rw [hs]
    exact h

end Site

section Standard
variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

private theorem rsl316_standard (T : ℕᵒᵖ ⥤ D) (K Y : D)
    (π : ∀ m : ℕ, Y ⟶ T.obj ⟨m⟩) (p : K ⟶ Y) (b : Y ⟶ Y) (δ : Y ⟶ K⟦(1 : ℤ)⟧)
    (hπ : IsLimit (Fan.mk Y π))
    (hb : ∀ m, b ≫ π m = π m - π (m+1) ≫ T.map (homOfLE (Nat.le_succ m)).op)
    (hd : Triangle.mk p b δ ∈ distTriang D) :
    ∃ _ : HasProduct (fun n : ℕ => T.obj ⟨n⟩), IsDerivedLimit T K := by
  let V := fun n : ℕ => T.obj ⟨n⟩
  have hp : HasProduct V := ⟨⟨_, hπ⟩⟩
  let i := (productIsProduct V).conePointUniqueUpToIso hπ
  have h (n : ℕ) : i.hom ≫ π n = Pi.π V n :=
    (productIsProduct V).conePointUniqueUpToIso_hom_comp hπ ⟨n⟩
  refine ⟨hp, p ≫ i.inv, i.hom ≫ δ, isomorphic_distinguished _ hd _
    (Triangle.isoMk _ _ (Iso.refl _) i i ?_ ?_ ?_)⟩
  · change (p ≫ i.inv) ≫ i.hom = 𝟙 _ ≫ p
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · apply Fan.IsLimit.hom_ext hπ
    intro n
    change (_ ≫ i.hom) ≫ π n = (i.hom ≫ b) ≫ π n
    erw [Category.assoc, h, Pi.lift_comp_π, Category.assoc, hb,
      Preadditive.comp_sub, h, ← Category.assoc, h]
  · change (i.hom ≫ δ) ≫ (𝟙 K)⟦(1 : ℤ)⟧' = i.hom ≫ δ
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end Standard

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The library derived limit predicate,
including existence of the required product in the derived category. -/
theorem qOmegaX_derivedLimit :
    ∃ _ : HasProduct (fun n : ℕ => (crystallineSheafTower F f).obj ⟨n⟩),
      IsDerivedLimit (crystallineSheafTower F f) ((Q).obj (qOmegaSheaf F f)) := by
  obtain ⟨Y, π, p, b, δ, ⟨hπ⟩, _, hb, hd⟩ := qOmegaX_isSheafDerivedLimit F f
  exact rsl316_standard _ _ Y π p b δ hπ hb hd

section Augmentation

open CochainComplex.DerivedTensor
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "ι" => algebraMap S Habiro
local notation "C" => CochainComplex (ModuleCat Habiro : Type 1) ℤ
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)

-- Rebuild the short exact sequence for the explicit compatible cone inclusions.
-- The bridge's unit is opaque across the module boundary.
private def rsl316_augmentation (K : C) :
    (Functor.const ℕᵒᵖ).obj K ⟶ taylorConeTower.obj K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (ι (h ^ n) • 𝟙 K)) (fun n => by
    rw [taylorConeTower_step]
    exact (mappingCone.triangleMap _ _ _ _ (taylorConeStep_square K n)).comm₂.symm)

private def rsl316_scalarTower (K : C) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ => K) (fun _ => H • 𝟙 K)

private def rsl316_projection (K : C) :
    taylorConeTower.obj K ⟶ rsl316_scalarTower (K⟦(1 : ℤ)⟧) :=
  NatTrans.ofOpSequence (fun n => (mappingCone.triangle (ι (h ^ n) • 𝟙 K)).mor₃) (fun n => by
    rw [taylorConeTower_step]
    unfold rsl316_scalarTower
    erw [Functor.ofOpSequence_map_homOfLE_succ]
    have he := (mappingCone.triangleMap _ _ _ _ (taylorConeStep_square K n)).comm₃.symm
    change _ ≫ _ = _ ≫ (H • 𝟙 K)⟦(1 : ℤ)⟧' at he
    rw [Functor.map_smul, (CategoryTheory.shiftFunctor C (1 : ℤ)).map_id] at he
    exact he)

private def rsl316_sequence (K : C) : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk (rsl316_augmentation K) (rsl316_projection K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (ι (h ^ n.unop) • 𝟙 K)).zero)

private theorem rsl316_sequence_exact (K : C) : (rsl316_sequence K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (ι (h ^ n.unop) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

private def rsl316_constantUnit (K : C) :
    K ⟶ countableMilnorFunctor.obj ((Functor.const ℕᵒᵖ).obj K) :=
  (TowerAugmentation.ofCone (constCone ℕᵒᵖ K)).augmentationMap

private theorem rsl316_constantUnit_quasiIso (K : C) : QuasiIso (rsl316_constantUnit K) := by
  have : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  apply quasiIso_augmentationMap_ofCone
  refine ⟨fun s => s.π.app ⟨0⟩, fun s n => ?_, fun s m hm => ?_⟩
  · have he := s.w (homOfLE (Nat.zero_le n.unop)).op
    change _ ≫ 𝟙 K = _ at he ⊢
    rw [Category.comp_id] at he ⊢
    exact he.symm
  · exact (Category.comp_id m).symm.trans (hm ⟨0⟩)

private def rsl316_shift (X : D) : (∏ᶜ fun _ : ℕ => X) ⟶ ∏ᶜ fun _ : ℕ => X :=
  Pi.lift fun n => Pi.π (fun _ : ℕ => X) (n + 1)

private theorem rsl316_difference (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    (Pi.lift fun n : ℕ =>
      Pi.π (fun k : ℕ => (Q).obj ((rsl316_scalarTower K).obj ⟨k⟩)) n -
        Pi.π (fun k : ℕ => (Q).obj ((rsl316_scalarTower K).obj ⟨k⟩)) (n + 1) ≫
        (Q).map ((rsl316_scalarTower K).map (homOfLE (Nat.le_succ n)).op)) =
      𝟙 _ - (H • 𝟙 _) ≫ rsl316_shift ((Q).obj K) := by
  apply Pi.hom_ext
  intro n
  erw [Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp]
  unfold rsl316_scalarTower rsl316_shift
  erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.map_smul, (Q).map_id, Linear.comp_smul,
    Category.comp_id, Category.assoc, Pi.lift_comp_π, Linear.smul_comp, Category.id_comp]
  rfl

private theorem rsl316_difference_invertible (X : D) (G : D ⥤ D) [G.Additive]
    (hz : G.map (H • 𝟙 (∏ᶜ fun _ : ℕ => X)) = 0) :
    IsIso (G.map (𝟙 _ - (H • 𝟙 _) ≫ rsl316_shift X)) := by
  rw [G.map_sub, G.map_comp, hz, zero_comp, sub_zero, G.map_id]
  infer_instance

private theorem rsl316_scalar_zero (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (G : D ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ X, G.map (H • 𝟙 X) = 0) :
    IsZero (G.obj ((Q).obj (countableMilnorFunctor.obj (rsl316_scalarTower K)))) := by
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 (rsl316_scalarTower K)
  apply (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hd)).mpr
  change IsIso (G.map (Pi.lift fun n : ℕ =>
    Pi.π (fun k : ℕ => (Q).obj ((rsl316_scalarTower K).obj ⟨k⟩)) n -
      Pi.π (fun k : ℕ => (Q).obj ((rsl316_scalarTower K).obj ⟨k⟩)) (n + 1) ≫
      (Q).map ((rsl316_scalarTower K).map (homOfLE (Nat.le_succ n)).op)))
  rw [rsl316_difference]
  exact rsl316_difference_invertible _ G (hz _)

private theorem rsl316_explicit_reduction
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsIso ((derivedReduction H).map ((Q).map (towerUnit.app K))) := by
  let T := canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let G := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have hd := DerivedCategory.triangleOfSES_distinguished
    (countableMilnorFunctor_map_shortExact _ (rsl316_sequence_exact K))
  have hi : IsIso (G.map ((Q).map (countableMilnorFunctor.map (rsl316_augmentation K)))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hd)).mp
      (rsl316_scalar_zero (K⟦(1 : ℤ)⟧) G (derivedReduction_map_scalar _))
  have := rsl316_constantUnit_quasiIso K
  have he : (towerUnit.app K) ≫ milnorIso.hom.app K =
      rsl316_constantUnit K ≫ countableMilnorFunctor.map (rsl316_augmentation K) := by
    unfold towerUnit
    rw [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    have hn := TowerAugmentation.augmentationMap_naturality
      (TowerAugmentation.ofCone (constCone ℕᵒᵖ K))
      (F := (Functor.const ℕᵒᵖ).obj K) (G := taylorConeTower.obj K)
      { source := K, app n := (coneUnit n).app K, naturality := coneUnit_step K }
      (𝟙 K) (rsl316_augmentation K) (fun n => (Category.id_comp _).trans
        (Category.id_comp _).symm)
    erw [Category.id_comp] at hn
    exact hn
  change IsIso (G.map ((Q).map (towerUnit.app K)))
  rw [← isIso_comp_right_iff _ (G.map ((Q).map (milnorIso.hom.app K))),
    ← G.map_comp, ← (Q).map_comp, he, (Q).map_comp, G.map_comp]
  infer_instance

end Augmentation

section Specialization
open CochainComplex.DerivedTensor

private theorem rsl316_ext {C : Type*} [Category* C] [Abelian C] [Linear Habiro C]
    {K L : CochainComplex C ℤ} (u : K ⟶ L) (r : Habiro)
    (hu : QuasiIso (r • 𝟙 (mappingCone u)))
    (p : L ⟶ mappingCone (r • 𝟙 L)) (e : u ≫ p = u ≫ mappingCone.inr _) :
    (Q).map p = (Q).map (mappingCone.inr (r • 𝟙 L)) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, (Q).map_id] at hu
  let T := (Q).mapTriangle.obj (mappingCone.triangle (r • 𝟙 L))
  have hd : Triangle.mk (r • 𝟙 ((Q).obj L)) T.mor₂ T.mor₃ ∈ distTriang (DerivedCategory C) := by
    rw [show r • 𝟙 ((Q).obj L) = (Q).map (r • 𝟙 L) by rw [Functor.map_smul, (Q).map_id]]
    exact DerivedCategory.mappingCone_triangle_distinguished _
  have hv : (r • 𝟙 ((Q).obj L)) ≫ T.mor₂ = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hw : T.mor₃ ≫ (r • 𝟙 ((Q).obj L))⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  erw [Linear.smul_comp, Category.id_comp] at hv
  erw [Functor.map_smul, (CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id,
    Linear.comp_smul, Category.comp_id] at hw
  have hz (g : (Q).obj (mappingCone u) ⟶ T.obj₃) : g = 0 := by
    apply (cancel_epi (r • 𝟙 ((Q).obj (mappingCone u)))).mp
    obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₃ _ hd ((r • 𝟙 _) ≫ g) (by
      change ((r • 𝟙 _) ≫ g) ≫ T.mor₃ = 0
      rw [Linear.smul_comp, Category.id_comp, Linear.smul_comp, ← Linear.comp_smul, hw, comp_zero])
    change _ = b ≫ T.mor₂ at hb
    rw [hb, comp_zero]
    apply (cancel_epi (r • 𝟙 ((Q).obj (mappingCone u)))).mp
    rw [Linear.smul_comp, Category.id_comp, ← Linear.comp_smul, hv, comp_zero, comp_zero]
  apply sub_eq_zero.mp
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (DerivedCategory.mappingCone_triangle_distinguished u)
    ((Q).map p - (Q).map (mappingCone.inr (r • 𝟙 L))) (by
      change (Q).map u ≫ _ = 0
      rw [Preadditive.comp_sub, ← Functor.map_comp, ← Functor.map_comp, e, sub_self])
  rw [hg, hz g, comp_zero]

local notation "Pr" => X.AffineEtaleᵒᵖ ⥤ (ModuleCat Habiro : Type 1)
local notation "Fl" => presheafComplex (J := X.AffineEtaleᵒᵖ) (V := (ModuleCat Habiro : Type 1)) upZ
local notation "P" => relChartRings f ⋙ crystallineComplex F
local notation "L" => relChartRings f ⋙ qOmegaPresheaf F
local notation "r₁" => algebraMap S Habiro (h ^ 1)
local notation "A" => GlobalFibre.sheafify X Habiro

/-- The finite sheaf is the cone on the sheafified multiplication map. -/
theorem crystallineSheafModHIso (m : ℕ) :
    Nonempty (crystallineSheafModH F f m ≅ mappingCone
      (((A).mapHomologicalComplex upZ).map (algebraMap S Habiro (h ^ m) • 𝟙 ((Fl).obj (P))))) :=
  ⟨((A).mapHomologicalComplex upZ).mapIso (rsl316_flipCone (rsl316_mul (P) m)) ≪≫
    mappingCone.mapHomologicalComplexIso _ _⟩

private theorem rsl316_invertible (K : CH) :
    QuasiIso (r₁ • 𝟙 (mappingCone (towerUnit.app K))) := by
  rw [pow_one, ← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, (Q).map_id]
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _)
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp
    (rsl316_explicit_reduction K)

private theorem rsl316_cone_unit :
    let u := (Fl).map (Functor.whiskerLeft (P) towerUnit)
    QuasiIso (r₁ • 𝟙 (mappingCone u)) := by
  intro u
  apply (quasiIso_iff_evaluation _).mpr
  intro x
  let E := ((evaluation _ (ModuleCat.{0} Habiro)).obj x)
  let e := mappingCone.mapHomologicalComplexIso u E
  change QuasiIso (r₁ • 𝟙 ((E.mapHomologicalComplex upZ).obj (mappingCone u)))
  rw [← quasiIso_iff_comp_right _ e.hom, Linear.smul_comp, Category.id_comp]
  have hi : QuasiIso (r₁ • 𝟙 (mappingCone ((E.mapHomologicalComplex upZ).map u))) := rsl316_invertible ((P).obj x)
  have ht := (quasiIso_iff_comp_left e.hom _).mpr hi
  rw [Linear.comp_smul, Category.comp_id] at ht
  exact ht



local notation "p₁" => CategoryTheory.Functor.map (Fl) (Functor.whiskerLeft (P) (towerProj 1))
local notation "M" => mappingCone (r₁ • 𝟙 (Functor.obj (Fl) (L)))

private theorem rsl316_compare :
    ∃ v : (Fl).obj ((P) ⋙ taylorConeStage 1) ⟶ M, QuasiIso v ∧
      (Q).map (p₁) ≫ (Q).map v = (Q).map (mappingCone.inr (r₁ • 𝟙 ((Fl).obj (L)))) := by
  let t := Functor.whiskerRight (Functor.whiskerLeft (P) towerUnit) (taylorConeStage 1)
  let a := (Fl).map (rsl316_mul (L) 1)
  let e := rsl316_flipCone (rsl316_mul (L) 1)
  have ht : QuasiIso ((Fl).map t) := (quasiIso_iff_evaluation _).mpr fun x =>
    rsl316_stage_map ((P).obj x) 1 _ (rsl316_explicit_reduction _)
  refine ⟨(Fl).map t ≫ e.hom, (quasiIso_iff_comp_right _ e.hom).mpr ht, ?_⟩
  erw [← Functor.map_comp]
  refine rsl316_ext _ _ (rsl316_cone_unit F f) _ ?_
  ext i : 1
  apply NatTrans.ext
  funext x
  let K := (P).obj x
  let E := (evaluation _ (ModuleCat.{0} Habiro)).obj x
  let G := E.mapHomologicalComplex upZ
  have hx : towerUnit.app K ≫ (towerProj 1).app K ≫ (taylorConeStage 1).map (towerUnit.app K) ≫
      (mappingCone.mapHomologicalComplexIso a E).inv =
      towerUnit.app K ≫ G.map (mappingCone.inr a) := by
    have h₀ := NatTrans.congr_app (towerUnit_proj 1) K
    rw [NatTrans.comp_app] at h₀
    erw [← Category.assoc, h₀, ← Category.assoc, ← (coneUnit 1).naturality (towerUnit.app K),
      Iso.comp_inv_eq]
    erw [Category.assoc (towerUnit.app K) (G.map (mappingCone.inr a)), mappingCone.map_inr a E]
    rfl
  exact congrArg (fun k => k.f i) hx

/-- The finite cone has the uniform lower bound −2 on all charts. -/
theorem crystallineSheafModH_bound (m : ℕ) :
    boundedPresheaves R Habiro (crystallineComplex F ⋙ taylorConeStage m) := by
  refine ⟨-2, fun E => ?_⟩
  have : ((complex F).obj E).IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((cochains F).obj E).extend (emb)) 0
    infer_instance
  have : ((crystallineComplex F).obj E).IsStrictlyGE (-1) :=
    cyclotomicCompletionComplex_isStrictlyGE ((complex F).obj E) 0
  exact isStrictlyGE_mappingCone (algebraMap S Habiro (h ^ m) • 𝟙 ((crystallineComplex F).obj E))
    (-1) (-1) (-2)

private theorem rsl316_triangle {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (a : C ⥤ D) [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
    {K N : CochainComplex.Plus C} (b : K ⟶ K) (p : K ⟶ N)
    (hv : ∃ v : N.obj ⟶ mappingCone b.hom, QuasiIso v ∧
      (Q).map p.hom ≫ (Q).map v = (Q).map (mappingCone.inr b.hom)) :
    let G := a.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
    ∃ δ, Triangle.mk (G.map b) (G.map p) δ ∈ distTriang (DerivedCategory.Plus D) := by
  intro G
  obtain ⟨v, hv, he⟩ := hv
  let T := (Q).mapTriangle.obj (mappingCone.triangle b.hom)
  let i := asIso ((Q).map v)
  have h : Triangle.mk ((Q).map b.hom) ((Q).map p.hom)
      (i.hom ≫ T.mor₃) ∈ distTriang (DerivedCategory C) := by
    refine isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished b.hom) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) i ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact he.trans (Category.id_comp _).symm
    · erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
  let B := a.mapDerivedCategory
  let E := a.mapDerivedCategoryFactors
  let I := DerivedCategory.Plus.ι (C := D)
  let U := B.mapTriangle.obj (Triangle.mk ((Q).map b.hom) ((Q).map p.hom) (i.hom ≫ T.mor₃))
  let d : I.obj (G.obj N) ⟶ (I.obj (G.obj K))⟦(1 : ℤ)⟧ := (E.app N.obj).inv ≫ U.mor₃ ≫ (E.app K.obj).hom⟦(1 : ℤ)⟧'
  let δ := I.preimage (d ≫ (I.commShiftIso 1).inv.app (G.obj K))
  refine ⟨δ, ?_⟩
  change I.mapTriangle.obj (Triangle.mk (G.map b) (G.map p) δ) ∈ distTriang (DerivedCategory D)
  refine isomorphic_distinguished _ (B.map_distinguished _ h) _
    (Triangle.isoMk _ _ (E.app K.obj).symm (E.app K.obj).symm (E.app N.obj).symm ?_ ?_ ?_)
  · exact E.inv.naturality b.hom
  · exact E.inv.naturality p.hom
  · change (I.map δ ≫ (I.commShiftIso 1).hom.app (G.obj K)) ≫
      (E.app K.obj).inv⟦(1 : ℤ)⟧' = (E.app N.obj).inv ≫ U.mor₃
    erw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
    unfold d
    erw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- The bounded sheaf projection at precision one. -/
@[expose] def firstProjection : qOmegaX F f ⟶ (etaleComplex f Habiro).obj
    ⟨_, crystallineSheafModH_bound F 1⟩ :=
  (etaleComplex f Habiro).map (X := qOmegaBounded F)
    (ObjectProperty.homMk (Functor.whiskerLeft (crystallineComplex F) (towerProj 1)))

/-- The bounded representative maps to the specified first Milnor projection. -/
theorem firstProjection_eq : (Q).map (firstProjection F f).hom = qOmegaX_proj F f 1 := by rfl

local notation "B" => Functor.rightDerivedFunctorPlus (sectionsFunctor X Habiro) ⋙ DerivedCategory.Plus.ι
local notation "G" => Functor.mapCochainComplexPlus (A) ⋙ DerivedCategory.Plus.Q
local notation "K" => Functor.obj (chartsPlus f Habiro) (qOmegaBounded F)
local notation "a₁" => plusScalar X (K) r₁
local notation "pb" => CategoryTheory.Functor.map (chartsPlus f Habiro) (X := qOmegaBounded F)
  (Y := ObjectProperty.FullSubcategory.mk (crystallineComplex F ⋙ taylorConeStage 1) (crystallineSheafModH_bound F 1))
  (ObjectProperty.homMk (Functor.whiskerLeft (crystallineComplex F) (towerProj 1)))

/-- The sheaf limit has the canonical multiplication triangle with first projection. -/
theorem firstProjection_triangle :
    ∃ δ, Triangle.mk ((G).map (a₁)) ((G).map (pb)) δ ∈ distTriang (DerivedCategory.Plus Sh) :=
  rsl316_triangle (A) (a₁) (pb) (rsl316_compare F f)

/-- Hypercohomology of the first finite sheaf. -/
@[expose] def firstCoh : ModuleCat.{0} Habiro :=
  (plusHyper (sectionsFunctor X Habiro) j).obj ((etaleComplex f Habiro).obj
    ⟨_, crystallineSheafModH_bound F 1⟩)

/-- Hypercohomology of the actual first projection. -/
@[expose] def firstCohMap : printedRelCoh F f j ⟶ firstCoh F f j :=
  (plusHyper (sectionsFunctor X Habiro) j).map (firstProjection F f)

local notation "t₀" => algebraMap S Ah(R) h

private theorem rsl316_parameter (x : Hq) :
    (chartHyper X Habiro j).map (a₁) x = (t₀ • x : Hq) := by
  have he : (chartHyper X Habiro j).map (a₁) = r₁ • 𝟙 _ := plusHyper_scalar X _ _ _
  rw [he, pow_one]
  have h := printedRelCoh_ground_smul F f j H x
  rw [ground_of, ← IsScalarTower.algebraMap_apply] at h
  exact h.symm

variable [IsProper f]

private theorem rsl316_exact (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    Function.Surjective (firstCohMap F f j) ∧
    (∀ x : Hq, firstCohMap F f j x = 0 ↔ ∃ y : Hq, t₀ • y = x) := by
  obtain ⟨δ, hd⟩ := firstProjection_triangle F f
  have ht := (B).map_distinguished _ hd
  have hmono : Mono ((chartHyper X Habiro (j+1)).map (a₁)) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    change ↥(printedRelModule F f (j+1)) at x y
    have h' := (rsl316_parameter F f (j+1) x).symm.trans (h.trans (rsl316_parameter F f (j+1) y))
    have hi := (printedRelModuleIso F f (j+1)).symm.toLinearEquiv
    apply hi.injective
    apply proper_regular F f (j+1) hp
    exact (map_smul hi t₀ x).symm.trans ((congrArg hi h').trans (map_smul hi t₀ y))
  have hs : Epi (firstCohMap F f j) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ ht j (j+1) rfl).2
      ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ ht j (j+1) rfl).1 hmono)
  refine ⟨(ModuleCat.epi_iff_surjective _).mp hs, fun x => ?_⟩
  have hex := (ShortComplex.moduleCat_exact_iff _).mp
    (DerivedCategory.HomologySequence.exact₂ _ ht j)
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hex x hx
    exact ⟨y, (rsl316_parameter F f j y).symm.trans hy⟩
  · rintro ⟨y, rfl⟩
    rw [← rsl316_parameter]
    have hzero := comp_distTriang_mor_zero₁₂ _ ht
    have e := congrArg (DerivedCategory.homologyFunctor _ j).map hzero
    rw [Functor.map_comp, Functor.map_zero] at e
    exact ConcreteCategory.congr_hom e y

open Crystalline RelativeNerve
local notation "Hm" => relCoh f (relativeComplex F) j
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ R)) (ComplexShape.up ℕ)
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (RingHom.comp (constIncl R) (algebraMap ℤ R))) (ComplexShape.up ℕ)
local notation "N" => relChartComplex f (RelativeNerve.normalized F)
local notation "V" => relChartComplex f (specialModules F ⋙ normalization R)
/-- Normalized special cochains after applying chart hypercohomology. -/
@[expose] def normalizedCoh : ModuleCat.{0} ℤ := (chartH X j).obj ((U).obj (V))
local notation "H₀" => normalizedCoh F f j
local notation "red" => CategoryTheory.Functor.map (chartH X j) (chartReduction F f)

private theorem rsl316_equiv {A₂ B₂ C : Type*} [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C]
    (u : A₂ →+ B₂) (v : A₂ →+ C) (hu : Function.Surjective u) (hv : Function.Surjective v)
    (hk : ∀ x, u x = 0 ↔ v x = 0) : ∃ e : B₂ ≃+ C, ∀ x, e (u x) = v x := by
  let s := Function.surjInv hu
  have hs : ∀ x, u (s x) = x := Function.surjInv_eq hu
  have h (x y : A₂) : u x = u y ↔ v x = v y := by
    simpa only [map_sub, sub_eq_zero] using hk (x-y)
  have he (x : A₂) : v (s (u x)) = v x := (h _ _).mp (hs _)
  refine ⟨{ toFun := fun x => v (s x)
            invFun := fun y => u (Function.surjInv hv y)
            left_inv := fun x => ((h _ _).mpr (Function.surjInv_eq hv _)).trans (hs _)
            right_inv := fun y => (he _).trans (Function.surjInv_eq hv _)
            map_add' := fun x y => ?_ }, he⟩
  exact ((h _ (s x + s y)).mp ((hs (x+y)).trans (by rw [map_add, hs, hs]))).trans (map_add v _ _)

/-- The special-fibre comparison before passage to differential forms. It is
characterized by the actual reduction of normalized chart cochains. -/
theorem firstCoh_normalized (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    ∃ e : firstCoh F f j ≃+ (H₀), ∀ x : Hm,
      e (firstCohMap F f j ((printedRelModuleIso F f j).hom x)) =
        (red) ((taylor_identification F f j).val.hom x) := by
  let m := (printedRelModuleIso F f j).toLinearEquiv
  let a := (taylor_identification F f j).val.toLinearEquiv
  let u := (firstCohMap F f j).hom.toAddMonoidHom.comp m.toAddEquiv.toAddMonoidHom
  let v := (red).hom.toAddMonoidHom.comp a.toAddEquiv.toAddMonoidHom
  obtain ⟨hs, hk⟩ := rsl316_exact F f j hp
  refine rsl316_equiv u v (hs.comp m.surjective) ?_ ?_
  · intro z
    have := chart_forms_iso F f j
    let w := asIso ((chartH X j).map ((U).map (chartMap f (SpecialComparison.specialToForms F)))) ≪≫
      (deRham_identification F f j).val.symm
    obtain ⟨x, hx⟩ := deRhamReduction_surjective F f j hp (w.hom z)
    exact ⟨x, w.toLinearEquiv.injective hx⟩
  intro x
  have eq (y : Hm) : a (t₀ • y) = (chartH X j).map ((W).map (chartScalar X (N) t₀)) (a y) :=
    ConcreteCategory.congr_hom ((taylor_identification F f j).property t₀) y
  refine (hk (m x)).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := m.surjective y
    rw [← map_smul] at hy
    rw [← m.injective hy]
    change (red) (a (t₀ • z)) = 0
    rw [eq]
    exact ConcreteCategory.congr_hom
      (show (chartH X j).map ((W).map (chartScalar X (N) t₀)) ≫ (red) = 0 by
        rw [← Functor.map_comp, chart_zero, Functor.map_zero]) (a z)
  · intro hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (chart_exact F f j).1 (a x) hx
    obtain ⟨z, rfl⟩ := a.surjective y
    exact ⟨m z, (map_smul m t₀ z).symm.trans (congrArg m (a.injective ((eq z).trans hy)))⟩

/-- Specialization of normalized cochains uniquely determines the comparison
on hypercohomology, since the first projection is surjective in this situation. -/
theorem firstCoh_normalized_unique
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (e : firstCoh F f j ≃+ (H₀))
    (he : ∀ x : Hm, e (firstCohMap F f j ((printedRelModuleIso F f j).hom x)) =
        (red) ((taylor_identification F f j).val.hom x)) :
    e = (firstCoh_normalized F f j hp).choose := by
  apply AddEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := (rsl316_exact F f j hp).1 z
  obtain ⟨y, rfl⟩ := (printedRelModuleIso F f j).toLinearEquiv.surjective x
  exact (he y).trans ((firstCoh_normalized F f j hp).choose_spec y).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The comparison on hypercohomology
from the first finite cone to relative forms, via normalized cochains at h = 0. -/
@[expose] def firstCoh_deRham (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    firstCoh F f j ≃+ HdR :=
  have := chart_forms_iso F f j
  let w := asIso ((chartH X j).map ((U).map (chartMap f (SpecialComparison.specialToForms F)))) ≪≫
    (deRham_identification F f j).val.symm
  (firstCoh_normalized F f j hp).choose.trans w.toLinearEquiv.toAddEquiv

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. On hypercohomology the printed
reduction is the first sheaf projection followed by the de Rham comparison. -/
theorem printedReduction_eq_sheaf_sp (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (x : Hq) :
    (show HdR from printedReduction F f j x) =
      firstCoh_deRham F f j hp (firstCohMap F f j x) := by
  obtain ⟨y, rfl⟩ := (printedRelModuleIso F f j).toLinearEquiv.surjective x
  have := chart_forms_iso F f j
  let w := asIso ((chartH X j).map ((U).map (chartMap f (SpecialComparison.specialToForms F)))) ≪≫
    (deRham_identification F f j).val.symm
  exact (ConcreteCategory.congr_hom (printedReduction_iso F f j) y).trans
    (congrArg w.hom ((firstCoh_normalized F f j hp).choose_spec y).symm)

end Specialization

section Action

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Apply the scalar endomorphism of the expanded
normalized nerve on the site and return through the left quasi-isomorphism. -/
@[expose] def sheafScalar (s : Ah(R)) : printedRelCoh F f j ⟶ printedRelCoh F f j :=
  have := cohLeft_isIso F f j
  cohLeft F f j ≫ (etaleHyper f Habiro j).map (middleScalar F s) ≫ inv (cohLeft F f j)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Every completed scalar operates on
hypercohomology by the map induced through the middle complex. -/
theorem printedRelCoh_full_smul_compat (s : Ah(R)) (x : Hq) :
    sheafScalar F f j s x = (s • x : Hq) := by
  have := cohLeft_isIso F f j
  change inv (cohLeft F f j) ((etaleHyper f Habiro j).map (middleScalar F s)
    (cohLeft F f j x)) = _
  rw [← printedRelCoh_smul]
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (cohLeft F f j)) _

end Action

/-- Paper: Complete Theorem I.3.5.5.1, p. 107 and Corollary I.3.5.5.2, p. 109.
The actual sheaf Milnor limit, its completed scalar action, and the identification
of its first projection with reduction, carrying the commuting twisted derivatives
to the Katz–Oda Gauss–Manin operators. -/
theorem printedSheafLimit_spec [IsProper f]
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    let η := (ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app (Hq)
    sheafMilnor F f ∧
    (∀ m : ℕ, (Q).map (crystallineSheafUnit F f) ≫ qOmegaX_proj F f m =
      (Q).map ((onSite f).map (Functor.whiskerLeft (crystallineComplex F) (coneUnit m)))) ∧
    (∀ (s : Ah(R)) (x : Hq), sheafScalar F f j s x = (s • x : Hq)) ∧
    (∀ x : Hq, (show HdR from printedReduction F f j x) =
      firstCoh_deRham F f j hp (firstCohMap F f j x)) ∧
    Module.Finite Ah(R) (Hq) ∧ Module.Projective Ah(R) (Hq) ∧
    (∀ (i k : Fin d) (x : Hq), (printedQConnection F f j).D i ((printedQConnection F f j).D k x) =
      (printedQConnection F f j).D k ((printedQConnection F f j).D i x)) ∧
    (∀ (i : Fin d) (r : Ah(R)) (x : Hq), (printedQConnection F f j).D i (r • x) =
      F.lift.partialOp i r • x + F.lift.shift i r • (printedQConnection F f j).D i x) ∧
    ∃ e : (ModuleCat.extendScalars (constAug R)).obj (Hq) ≅ HdR,
      (∀ x : Hq, e.hom (η x) = printedReduction F f j x) ∧
      ∀ (i : Fin d) (x : Hq), e.hom (η ((printedQConnection F f j).D i x)) =
        katzOdaConnection F f j i (e.hom (η x)) := by
  intro η
  obtain ⟨hf, hm, _⟩ := printedRelCoh_finite_projective F f j hp
  exact ⟨qOmegaX_isSheafDerivedLimit F f, crystallineSheafUnit_proj F f,
    printedRelCoh_full_smul_compat F f j, printedReduction_eq_sheaf_sp F f j hp, hf, hm,
    printedRelCoh_gaussManin F f j hp⟩

section Witness

private theorem rsl316_choice {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (e : K = L)
    (a : ∃ (I : CochainComplex C ℕ) (i : K ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n))
    (b : ∃ (I : CochainComplex C ℕ) (i : L ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n)) :
    a.choose = b.choose := by
  subst L
  rfl

private theorem rsl316_nonzero (A : Type) [CommRing A] [Nontrivial A] :
    Nontrivial (relDeRhamCoh (𝟙 (Spec (CommRingCat.of A))) 0) := by
  let Y := Spec (CommRingCat.of A)
  have e : relDeRham A = specifiedRelDeRham A := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ g => ?_)
    change relDeRhamMap g = 𝟙 _ ≫ (exists_relDeRhamMap g).exists.choose ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, relDeRhamMap_choice]
  have he : relEtaleSections (𝟙 Y) (relDeRham A) = specifiedRelEtaleSections A := by
    rw [e, relEtaleSections_choice, rsl316_choice
      (relEtaleComplex_choice (𝟙 Y) (specifiedRelDeRham A))
      (exists_relResolution _ _) (exists_specifiedRelResolution A)]
    rfl
  unfold relDeRhamCoh relCoh
  rw [he]
  exact (specifiedRelDeRhamCoh_zero A).toLinearEquiv.toEquiv.nontrivial

private theorem rsl316_D_ne [IsProper f]
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    [Nontrivial (HdR)] (i : Fin d) : (printedQConnection F f j).D i ≠ 0 := by
  intro he
  apply katzOdaConnection_ne_zero F f j hp i
  refine AddMonoidHom.ext fun v => ?_
  obtain ⟨x, rfl⟩ := printedReduction_surjective F f j hp v
  refine (printedReduction_qConnection F f j i x).symm.trans ?_
  rw [he]
  exact (printedReduction F f j).hom.map_zero

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. On the identity scheme of the polynomial
plane both base derivatives are nonzero and their two composites agree. -/
theorem relativeSheafLimit_witness :
    let A := MvPolynomial (Fin 2) ℤ
    let B := ZFrame.polynomial 2
    let g := 𝟙 (Spec (CommRingCat.of A))
    let D := (printedQConnection B g 0).D
    IsProper g ∧
    (∀ n : ℤ, Module.Finite A (relDeRhamCoh g n) ∧ Module.Projective A (relDeRhamCoh g n)) ∧
    Nontrivial (relDeRhamCoh g 0) ∧ Function.Surjective (printedReduction B g 0) ∧
    D 0 ≠ 0 ∧ D 1 ≠ 0 ∧ (D 0).comp (D 1) = (D 1).comp (D 0) := by
  intro A B g D
  obtain ⟨hg, hp⟩ := relDeRhamCoh_witness A
  have hd := rsl316_nonzero A
  exact ⟨hg, hp, hd, printedReduction_surjective B g 0 hp,
    rsl316_D_ne B g 0 hp 0, rsl316_D_ne B g 0 hp 1,
    AddMonoidHom.ext ((printedQConnection B g 0).comm 0 1)⟩

end Witness

end Masullo.ADII.Scholze.RelativeSheafLimit
