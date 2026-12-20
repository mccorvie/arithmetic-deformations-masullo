module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation
import Masullo.PartI.Chapter2.Globalisation.Topologies_Imports

/-! # Zariski descent and the comparison at roots of prime-power order
(Complete §§I.2.3.2–I.2.3.3, pp. 64–67)

* Theorem I.2.3.2.1: on nonempty connected affine opens the affine rule computes its Zariski
  hypersheafification.
* Theorem I.2.3.3.1: the maps of (I.2.3.1.3) are isomorphisms after derived reduction by products of
  `h` and of the cyclotomic polynomials of prime-power order.
* Proposition I.2.3.3.2: the cohomology of the projective line is not bounded above. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap (Polynomial ℤ) Habiro

/-! ### Zariski descent on connected affine opens -/

section Resolutions

variable {C : Type*} [Category.{0} C]

/-- Read a presheaf of complexes as a complex of presheaves, degree by degree. -/
private def sw339_40_asComplex :
    (Cᵒᵖ ⥤ Cx) ⥤ CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  obj F := {
    X := termPresheaf F
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (F.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

private theorem sw339_40_presheaf_injective {J : GrothendieckTopology C} [HasSheafify J ModH]
    (F : Sheaf J ModH) (hF : Injective F) : Injective F.obj := by
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sheafificationAdjunction J ModH)
  exact (sheafToPresheaf J ModH).injective_obj_of_injective hF

private theorem sw339_40_diagram_isStrictlyGE (F : Cᵒᵖ ⥤ Cx) (b : ℤ)
    (hF : ∀ n < b, ∀ U, IsZero ((F.obj U).X n)) :
    (sw339_40_asComplex.obj F).IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext U
  exact (IsZero.iff_id_eq_zero _).mp (hF n hn U)

/-- Factoring a map into a bounded-below injective diagram gives a resolution with a strict
comparison map. The split epimorphism in each degree makes the middle term injective. -/
private theorem sw339_40_comparison [EssentiallySmall.{0} C] {F G : Cᵒᵖ ⥤ Cx}
    (f : F ⟶ G) (hF : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero ((F.obj U).X n))
    (hG : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero ((G.obj U).X n))
    (hI : ∀ n, Injective (termPresheaf G n)) :
    ∃ (R : HyperModel ⊥ F) (g : R.val ⟶ G), R.unit ≫ g = f := by
  obtain ⟨bF, hF⟩ := hF
  obtain ⟨bG, hG⟩ := hG
  let b := min (bF - 1) bG
  have h₁ := sw339_40_diagram_isStrictlyGE F (b + 1) fun n hn =>
    hF n (by dsimp only [b] at hn; omega)
  have h₂ := sw339_40_diagram_isStrictlyGE G b fun n hn =>
    hG n (lt_of_lt_of_le hn (min_le_right _ _))
  obtain ⟨P, hP, i, p, _, hi, hp, hfac⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.cm5a (sw339_40_asComplex.map f) b
  let E := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := Cᵒᵖ) (V := ModH) (c := upZ)
  have hInj (n : ℤ) : Injective (P.X n) := by
    have hX : Injective ((sw339_40_asComplex.obj G).X n) := hI n
    obtain ⟨I, hI', a, ha, ⟨σ⟩⟩ := (Abelian.epiWithInjectiveKernel_iff (p.f n)).mp (hp n)
    have hprod : Injective (I ⊞ (sw339_40_asComplex.obj G).X n) := inferInstance
    exact Injective.of_iso σ.isoBinaryBiproduct.symm hprod
  have hLocal (n : ℤ) : (⊥ : GrothendieckTopology C).W
      (Functor.whiskerRight (E.map i) (HomologicalComplex.homologyFunctor ModH upZ n)) := by
    let H := Functor.whiskerRight (E.map i) (HomologicalComplex.homologyFunctor ModH upZ n)
    have hIso (U : Cᵒᵖ) : IsIso (H.app U) := by
      have hU := (HomologicalComplex.quasiIso_iff_evaluation i).mp hi U
      exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (hU.quasiIsoAt n)
    have := NatIso.isIso_of_isIso_app H
    exact ObjectProperty.isLocal_of_isIso _ H
  refine ⟨{
    val := P.asFunctor
    isSheaf := fun n => Presheaf.isSheaf_bot (termPresheaf P.asFunctor n)
    injective := fun n => (sheafBotEquivalence (C := C) ModH).inverse.injective_obj_of_injective (hInj n)
    bounded := ⟨b, fun n hn U => ((evaluation Cᵒᵖ ModH).obj U).map_isZero
      (P.isZero_of_isStrictlyGE b n hn)⟩
    unit := E.map i
    isLocal := hLocal
    }, E.map p, ?_⟩
  apply NatTrans.ext
  funext U
  apply HomologicalComplex.Hom.ext
  funext n
  exact congrArg (fun k => (k.f n).app U) hfac

/-- The completion of the nonnegative nerve can start in degree `-1` as a strict complex. -/
private theorem sw339_40_chart_bound (Y : SmSch) (U : (Y.obj.AffineEtale)ᵒᵖ) :
    ((chartRule Y).obj U).IsStrictlyGE (-1) := by
  simp only [chartRule, Functor.comp_obj, habiroCohomologyComplex,
    ComplexShape.Embedding.extendFunctor_obj]
  simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE
    (((totalComplexFunctor habiroData).obj ((Descent.chartRings Y).obj U)).extend
      ComplexShape.embeddingUpNat) 0

end Resolutions

section ConnectedBasis

private instance sw339_40_conn_full (Y : SmSch) : (connIncl Y).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩

private instance sw339_40_conn_faithful (Y : SmSch) : (connIncl Y).Faithful where
  map_injective _ := Subsingleton.elim _ _

private theorem sw339_40_affine_cover {Y : SmSch} (U : AffOpens Y) (s : Sieve U) :
    s ∈ zariski Y U ↔ ∀ x ∈ U.1, ∃ (V : AffOpens Y) (f : V ⟶ U), s f ∧ x ∈ V.1 := by
  rfl

private theorem sw339_40_connected_cover {Y : SmSch} (U : ConnOpens Y) (s : Sieve U) :
    s ∈ connZariski Y U ↔ ∀ x ∈ U.1, ∃ (V : ConnOpens Y) (f : V ⟶ U), s f ∧ x ∈ V.1 := by
  rfl

private instance sw339_40_conn_dense (Y : SmSch) :
    (connIncl Y).IsDenseSubsite (connZariski Y) (zariski Y) where
  isCoverDense' := ⟨fun U => by
    rw [sw339_40_affine_cover]
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := connected_isOpenBasis Y x U.1 hx
    let W : ConnOpens Y := ⟨V, hV⟩
    let f : (connIncl Y).obj W ⟶ U := homOfLE hVU
    exact ⟨_, f, Presieve.in_coverByImage _ f, hxV⟩⟩
  functorPushforward_mem_iff := by
    intro U s
    rw [sw339_40_affine_cover, sw339_40_connected_cover]
    constructor
    · intro hs x hx
      obtain ⟨W, g, ⟨V, f, i, hf, _⟩, hxW⟩ := hs x hx
      exact ⟨V, f, hf, leOfHom i hxW⟩
    · intro hs x hx
      obtain ⟨V, f, hf, hxV⟩ := hs x hx
      exact ⟨_, (connIncl Y).map f, ⟨V, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hxV⟩

private theorem sw339_40_conn_injective {Y : SmSch} (Z : HyperModel (zariski Y) (openRule Y))
    (n : ℤ) : Injective (termPresheaf ((connIncl Y).op ⋙ Z.val) n) := by
  let G := (connIncl Y).sheafPushforwardContinuous ModH (connZariski Y) (zariski Y)
  exact sw339_40_presheaf_injective (G.obj ⟨_, Z.isSheaf n⟩)
    (G.injective_obj_of_injective (Z.injective n))

end ConnectedBasis

section ResolutionSections

variable {C : Type*} [Category.{0} C]

private theorem sw339_40_bot_quasiIso {F G : Cᵒᵖ ⥤ Cx} {f : F ⟶ G}
    (hf : IsLocalQuasiIso ⊥ f) (U : Cᵒᵖ) : QuasiIso (f.app U) := by
  apply (quasiIso_iff _).mpr
  intro n
  let H := Functor.whiskerRight f (HomologicalComplex.homologyFunctor ModH upZ n)
  have hi : IsIso H := (ObjectProperty.isLocal_iff_isIso _ H
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (hf n)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mpr (NatIso.isIso_app_of_isIso H U)

private theorem sw339_40_resolution_injective {F : Cᵒᵖ ⥤ Cx} (R : HyperModel ⊥ F) (n : ℤ) :
    Injective (termPresheaf R.val n) :=
  (sheafBotEquivalence (C := C) ModH).functor.injective_obj_of_injective (R.injective n)

private theorem sw339_40_resolution_KInjective {F : Cᵒᵖ ⥤ Cx} (R : HyperModel ⊥ F) :
    (sw339_40_asComplex.obj R.val).IsKInjective := by
  obtain ⟨b, hb⟩ := R.bounded
  have := sw339_40_diagram_isStrictlyGE R.val b hb
  have hI (n : ℤ) : Injective ((sw339_40_asComplex.obj R.val).X n) :=
    sw339_40_resolution_injective R n
  exact CochainComplex.isKInjective_of_injective _ b

private theorem sw339_40_resolution_sections_iso [EssentiallySmall.{0} C]
    {F : Cᵒᵖ ⥤ Cx} (R R' : HyperModel ⊥ F) : Nonempty (R.sections ≅ R'.sections) := by
  let A := sw339_40_asComplex.obj R.val
  let B := sw339_40_asComplex.obj R'.val
  let Q := DerivedCategory.Q (C := Cᵒᵖ ⥤ ModH)
  let q := HomotopyCategory.quotient (Cᵒᵖ ⥤ ModH) upZ
  let Qh := DerivedCategory.Qh (C := Cᵒᵖ ⥤ ModH)
  have := sw339_40_resolution_KInjective R
  have := sw339_40_resolution_KInjective R'
  have hi (M : HyperModel ⊥ F) : IsIso (Q.map (sw339_40_asComplex.map M.unit)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_iff_evaluation _).mpr (sw339_40_bot_quasiIso M.isLocal))
  let e : Q.obj A ≅ Q.obj B :=
    (@asIso _ _ _ _ _ (hi R)).symm ≪≫ @asIso _ _ _ _ _ (hi R')
  let η := DerivedCategory.quotientCompQhIso (Cᵒᵖ ⥤ ModH)
  let e' : Qh.obj (q.obj A) ≅ Qh.obj (q.obj B) := η.app A ≪≫ e ≪≫ (η.app B).symm
  have hAB := CochainComplex.IsKInjective.Qh_map_bijective (q.obj A) B
  have hBA := CochainComplex.IsKInjective.Qh_map_bijective (q.obj B) A
  obtain ⟨f, hf⟩ := hAB.surjective e'.hom
  obtain ⟨g, hg⟩ := hBA.surjective e'.inv
  let eH : q.obj A ≅ q.obj B := {
    hom := f
    inv := g
    hom_inv_id := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj A) A).injective
      (by rw [Qh.map_comp, hf, hg, e'.hom_inv_id, Qh.map_id])
    inv_hom_id := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj B) B).injective
      (by rw [Qh.map_comp, hg, hf, e'.inv_hom_id, Qh.map_id]) }
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  let : L.Additive := Masullo.Foundations.ChartSite.instLimAdditive Habiro
  let eLim (G : Cᵒᵖ ⥤ Cx) :
      limit G ≅ (L.mapHomologicalComplex upZ).obj (sw339_40_asComplex.obj G) :=
    (limit.isLimit G).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval G)
  let eSections (M : HyperModel ⊥ F) :
      M.sections ≅ DerivedCategory.Qh.obj ((L.mapHomotopyCategory upZ).obj
        (q.obj (sw339_40_asComplex.obj M.val))) :=
    DerivedCategory.Q.mapIso (eLim M.val) ≪≫
      ((DerivedCategory.quotientCompQhIso ModH).app _).symm ≪≫
      DerivedCategory.Qh.mapIso ((L.mapHomotopyCategoryFactors upZ).app _).symm
  exact ⟨eSections R ≪≫ DerivedCategory.Qh.mapIso ((L.mapHomotopyCategory upZ).mapIso eH) ≪≫
    (eSections R').symm⟩

/-- A chartwise quasi-isomorphism between K-injective diagrams induces an isomorphism on sections. -/
private theorem w353_8_sectionsMap_isIso [HasLimitsOfShape Cᵒᵖ ModH]
    [HasLimitsOfShape Cᵒᵖ Cx] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G)
    (hF : (sw339_40_asComplex.obj F).IsKInjective)
    (hG : (sw339_40_asComplex.obj G).IsKInjective)
    (hf : ∀ U, QuasiIso (f.app U)) : IsIso (sectionsMap f) := by
  have hq : QuasiIso (sw339_40_asComplex.map f) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr hf
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  let : L.Additive := Functor.additive_of_preserves_binary_products L
  let E := L.mapHomologicalComplex upZ
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff _).mp hq
  have hE : QuasiIso (E.map (sw339_40_asComplex.map f)) := by
    rw [← he]
    exact (L.mapHomotopyEquiv e).quasiIso_hom
  let a (P : Cᵒᵖ ⥤ Cx) :
      limit P ≅ E.obj (sw339_40_asComplex.obj P) :=
    (limit.isLimit P).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval P)
  have hn : limMap f ≫ (a G).hom = (a F).hom ≫ E.map (sw339_40_asComplex.map f) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality f
  have hlim : QuasiIso (limMap f) := by
    rw [← quasiIso_iff_comp_right _ (a G).hom, hn]
    infer_instance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hlim

end ResolutionSections

section DenseSections

private theorem w353_8_limitPre_isIso {Y : SmSch} (F : (AffOpens Y)ᵒᵖ ⥤ ModH)
    (hF : Presheaf.IsSheaf (zariski Y) F) : IsIso (limit.pre F (connIncl Y).op) := by
  let u := connIncl Y
  let : u.IsCoverDense (zariski Y) :=
    Functor.IsDenseSubsite.isCoverDense (connZariski Y) (zariski Y) u
  let : u.IsLocallyFull (zariski Y) :=
    Functor.IsDenseSubsite.isLocallyFull (connZariski Y) (zariski Y) u
  apply isIso_of_yoneda_map_bijective
  intro X
  let a := (limit.isLimit F).homEquiv (W := X)
  let b := (limit.isLimit (u.op ⋙ F)).homEquiv (W := X)
  have he : (fun f => b (f ≫ limit.pre F u.op)) =
      (fun f => Functor.whiskerLeft u.op (a f)) := by
    funext f
    apply NatTrans.ext
    funext U
    exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (limit.pre_π F u.op U))
  apply (Function.Bijective.of_comp_iff' b.bijective _).mp
  rw [Function.comp_def, he]
  exact (u.whiskerLeft_obj_map_bijective_of_isCoverDense (K := zariski Y) _ F hF).comp a.bijective

/-- Restriction to the connected basis preserves sections of a diagram of degreewise sheaves. -/
private theorem w353_8_sectionsRestrict_isIso {Y : SmSch}
    (F : (AffOpens Y)ᵒᵖ ⥤ Cx)
    (hF : ∀ n, Presheaf.IsSheaf (zariski Y) (termPresheaf F n)) :
    IsIso (sectionsRestrict (connIncl Y) F) := by
  let u := (connIncl Y).op
  have h : IsIso (limit.pre F u) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
    let E := HomologicalComplex.eval ModH upZ n
    let a := preservesLimitIso E F
    let b := preservesLimitIso E (u ⋙ F)
    have he : E.map (limit.pre F u) ≫ b.hom = a.hom ≫ limit.pre (F ⋙ E) u := by
      apply limit.hom_ext
      intro U
      change (E.map (limit.pre F u) ≫ b.hom) ≫ limit.π ((u ⋙ F) ⋙ E) U =
        (a.hom ≫ limit.pre (F ⋙ E) u) ≫ limit.π (u ⋙ (F ⋙ E)) U
      rw [Category.assoc, preservesLimitIso_hom_π, ← E.map_comp, limit.pre_π,
        Category.assoc, limit.pre_π, preservesLimitIso_hom_π]
    have : IsIso (limit.pre (F ⋙ E) u) := w353_8_limitPre_isIso _ (hF n)
    have : IsIso (E.map (limit.pre F u) ≫ b.hom) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_right (E.map (limit.pre F u)) b.hom
  exact DerivedCategory.Q.map_isIso _

private def w353_8_restrictModel {Y : SmSch} (Z : HyperModel (zariski Y) (openRule Y)) :
    HyperModel (connZariski Y) (connRule Y) where
  val := (connIncl Y).op ⋙ Z.val
  isSheaf n := ((connIncl Y).sheafPushforwardContinuous ModH (connZariski Y) (zariski Y)).obj
    ⟨_, Z.isSheaf n⟩ |>.property
  injective n := by
    let G := (connIncl Y).sheafPushforwardContinuous ModH (connZariski Y) (zariski Y)
    exact G.injective_obj_of_injective (Z.injective n)
  bounded := Z.bounded.imp fun _ hb n hn U => hb n hn ((connIncl Y).op.obj U)
  unit := Functor.whiskerLeft (connIncl Y).op Z.unit
  isLocal n := by
    let J := connZariski Y
    let K := zariski Y
    let u := connIncl Y
    let f := Functor.whiskerRight Z.unit (HomologicalComplex.homologyFunctor ModH upZ n)
    let : Presheaf.IsLocallyInjective K f := (Z.isLocal n).isLocallyInjective
    let : Presheaf.IsLocallySurjective K f := (Z.isLocal n).isLocallySurjective
    exact (J.W_iff_isLocallyBijective _).mpr
      ⟨Presheaf.isLocallyInjective_whisker J K u f, Presheaf.isLocallySurjective_whisker J K u f⟩

end DenseSections

/-! ### The two topologies after reduction at roots of prime-power order -/

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The finite products of powers of `h` and of the
cyclotomic polynomials `Φ_{p^a}(q)`, for primes `p` and `a ≥ 1`. -/
@[expose] def primePowerScalars : Submonoid S :=
  Submonoid.closure ({h} ∪ {x | ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ x = cycl (p ^ a)})

theorem h_mem_primePowerScalars : h ∈ primePowerScalars :=
  Submonoid.subset_closure (Or.inl rfl)

theorem cycl_mem_primePowerScalars {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    cycl (p ^ a) ∈ primePowerScalars :=
  Submonoid.subset_closure (Or.inr ⟨p, a, hp, ha, rfl⟩)

/-- Every product of powers of `h` and of the `Φ_{p^a}(q)` is regular on `ℋ`. -/
theorem primePowerScalars_regular {c : S} (hc : c ∈ primePowerScalars) :
    IsSMulRegular Habiro (ι c) := by
  induction hc using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨p, a, hp, ha, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact (isRegular_of_isTaylorOrCyclotomic (Or.inl rfl)).left.isSMulRegular
    · exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨p ^ a, Nat.one_lt_pow (by omega)
        hp.one_lt, rfl⟩)).left.isSMulRegular
  | one => rw [map_one]; exact IsSMulRegular.one Habiro
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

section ScalarConeModels

open CochainComplex Pretriangulated

/-- Mapping cones commute naturally with degreewise additive functors. -/
private theorem coneComparison_natural {C B : Type*} [Category C] [Category B]
    [Preadditive C] [Preadditive B] [HasBinaryBiproducts C] [HasBinaryBiproducts B]
    (H : C ⥤ B) [H.Additive] {F₁ G₁ F₂ G₂ : CochainComplex C ℤ}
    (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (hf : φ₁ ≫ g = f ≫ φ₂)
    (hf' : (H.mapHomologicalComplex upZ).map φ₁ ≫ (H.mapHomologicalComplex upZ).map g =
      (H.mapHomologicalComplex upZ).map f ≫ (H.mapHomologicalComplex upZ).map φ₂) :
    mappingCone.map _ _ ((H.mapHomologicalComplex upZ).map f)
        ((H.mapHomologicalComplex upZ).map g) hf' ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).inv =
      (mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        (H.mapHomologicalComplex upZ).map (mappingCone.map φ₁ φ₂ f g hf) := by
  ext n
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ₂ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq φ₁ H n (n + 1) rfl]
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  all_goals
    simp only [Functor.mapHomologicalComplex_obj_X, Int.reduceNeg, mappingCone.map,
      mappingCone.mapHomologicalComplexXIso'_inv, Preadditive.comp_add,
      mappingCone.inl_v_desc_f_assoc, mappingCone.inr_f_desc_f_assoc,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, Category.assoc, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, comp_zero, add_zero, zero_add, Preadditive.add_comp]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp only [Int.reduceNeg, mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f]

variable {C : Type*} [Category.{0} C]

/-- Compare the two ways of computing homology in a diagram. -/
private def diagramHomologyIso (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH upZ n) ≅
      (sw339_40_asComplex.obj F).homology n :=
  NatIso.ofComponents
    (fun U => ((sw339_40_asComplex.obj F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (sw339_40_asComplex.obj F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem localQuasiIso_iff_sheafify (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex upZ).map
        (sw339_40_asComplex.map f)) := by
  simp only [IsLocalQuasiIso]
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH upZ n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) upZ n
  let φ := sc.map (sw339_40_asComplex.map f)
  have hn : (Functor.whiskerRight f H) ≫ (diagramHomologyIso G n).hom =
      (diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  rw [← isIso_comp_right_iff _ (a.map (diagramHomologyIso G n).hom),
    ← a.map_comp, hn, a.map_comp, isIso_comp_left_iff,
    ← isIso_comp_right_iff (ShortComplex.homologyMap (a.mapShortComplex.map φ))
      (((sw339_40_asComplex.obj G).sc n).mapHomologyIso a).hom,
    ShortComplex.mapHomologyIso_hom_naturality, isIso_comp_left_iff]

section ConeEvaluation

open CochainComplex.HomComplex HomologicalComplex

variable (r : Habiro) (P : Cᵒᵖ ⥤ Cx)

private def evalScalarCone (x : Cᵒᵖ) :
    (P ⋙ scalarConeFunctor r).obj x ≅
      (((evaluation _ ModH).obj x).mapHomologicalComplex upZ).obj
        (mappingCone (sw339_40_asComplex.map (r • 𝟙 P))) :=
  (mappingCone.mapHomologicalComplexIso (sw339_40_asComplex.map (r • 𝟙 P))
    ((evaluation _ ModH).obj x)).symm

private theorem evalScalarCone_natural {x y : Cᵒᵖ} (g : x ⟶ y) (i : ℤ) :
    ((P ⋙ scalarConeFunctor r).map g).f i ≫ (evalScalarCone r P y).hom.f i =
    (evalScalarCone r P x).hom.f i ≫ ((mappingCone (sw339_40_asComplex.map (r • 𝟙 P))).X i).map g := by
  let p := sw339_40_asComplex.map (r • 𝟙 P)
  let a := (mappingCone.inl p).v (i + 1) i (by omega)
  let b := (mappingCone.inr p).f i
  have he (z : Cᵒᵖ) : (evalScalarCone r P z).hom.f i =
      (mappingCone.fst (r • 𝟙 (P.obj z))).val.v i (i + 1) rfl ≫ a.app z +
        (mappingCone.snd (r • 𝟙 (P.obj z))).v i i (add_zero i) ≫ b.app z := by rfl
  rw [he, he]
  change (mappingCone.map _ _ (P.map g) (P.map g) ((r • 𝟙 P).naturality g).symm).f i ≫ _ = _
  apply mappingCone.ext_from (r • 𝟙 (P.obj x)) (i + 1) i rfl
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

private def diagramScalarConeIso :
    sw339_40_asComplex.obj (P ⋙ scalarConeFunctor r) ≅ mappingCone (sw339_40_asComplex.map (r • 𝟙 P)) :=
  Hom.isoOfComponents (fun i => NatIso.ofComponents
    (fun x => Hom.isoApp (evalScalarCone r P x) i) (fun g => evalScalarCone_natural r P g i))
    (fun i j _ => by
      apply NatTrans.ext
      funext x
      exact (evalScalarCone r P x).hom.comm i j)

end ConeEvaluation

/-- The map of cones of a local quasi-isomorphism is again a local quasi-isomorphism.
After sheafification this follows from the morphism of distinguished triangles. -/
private theorem localQuasiIso_scalarCone {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) (hf : IsLocalQuasiIso J f) (r : Habiro) :
    IsLocalQuasiIso J (Functor.whiskerRight f (scalarConeFunctor r)) := by
  rw [localQuasiIso_iff_sheafify] at hf ⊢
  let A := sw339_40_asComplex (C := C)
  let H := presheafToSheaf J ModH
  let E := H.mapHomologicalComplex upZ
  let a := A.map (r • 𝟙 F)
  let b := A.map (r • 𝟙 G)
  let u := A.map f
  have e : a ≫ u = u ≫ b := by
    dsimp only [a, b, u]
    rw [← A.map_comp, ← A.map_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have e' : E.map a ≫ E.map u = E.map u ≫ E.map b := by
    rw [← E.map_comp, ← E.map_comp, e]
  have hi : IsIso (DerivedCategory.Q.map (E.map u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have h₁ : QuasiIso (mappingCone.map _ _ _ _ e') := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map
      (mappingCone.triangleMap _ _ _ _ e')) (DerivedCategory.mappingCone_triangle_distinguished _)
      (DerivedCategory.mappingCone_triangle_distinguished _) hi hi
  have h₂ : QuasiIso (E.map (mappingCone.map _ _ _ _ e)) := by
    rw [← quasiIso_iff_comp_left (mappingCone.mapHomologicalComplexIso a H).inv,
      ← coneComparison_natural H a b u u e e', quasiIso_iff_comp_right]
    exact h₁
  have he : A.map (Functor.whiskerRight f (scalarConeFunctor r)) ≫ (diagramScalarConeIso r G).hom =
      (diagramScalarConeIso r F).hom ≫ mappingCone.map _ _ _ _ e := by
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext x
    let V := (evaluation Cᵒᵖ ModH).obj x
    let W := V.mapHomologicalComplex upZ
    exact congrArg (fun k => k.f n) (coneComparison_natural V a b u u e
      (by rw [← W.map_comp, ← W.map_comp, e]))
  rw [← quasiIso_iff_comp_right _ (E.map (diagramScalarConeIso r G).hom),
    ← E.map_comp, he, E.map_comp, quasiIso_iff_comp_left]
  exact h₂

/-- The degree n term of the cone is a biproduct of two injective sheaves. -/
private theorem scalarCone_terms {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M : HyperModel J F) (r : Habiro) (n : ℤ) :
    ∃ h : Presheaf.IsSheaf J (termPresheaf (M.val ⋙ scalarConeFunctor r) n),
      Injective (⟨_, h⟩ : Sheaf J ModH) := by
  let X (i : ℤ) : Sheaf J ModH := ⟨_, M.isSheaf i⟩
  have hX (i : ℤ) : Injective (X i) := M.injective i
  let L := sheafToPresheaf J ModH
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  let a := sw339_40_asComplex.map (r • 𝟙 M.val)
  let e : L.obj (X (n + 1) ⊞ X n) ≅ termPresheaf (M.val ⋙ scalarConeFunctor r) n :=
    L.mapBiprod _ _ ≪≫ (HomologicalComplex.homotopyCofiber.XIsoBiprod a n (n + 1) rfl).symm ≪≫
      (HomologicalComplex.Hom.isoApp (diagramScalarConeIso r M.val) n).symm
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mp (X (n + 1) ⊞ X n).property, ?_⟩
  exact Injective.of_iso (ObjectProperty.isoMk _ e) (inferInstanceAs (Injective (X (n + 1) ⊞ X n)))

private def scalarCone_model {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M : HyperModel J F) (r : Habiro) :
    HyperModel J (F ⋙ scalarConeFunctor r) where
  val := M.val ⋙ scalarConeFunctor r
  isSheaf n := (scalarCone_terms M r n).choose
  injective n := (scalarCone_terms M r n).choose_spec
  bounded := by
    obtain ⟨b, hb⟩ := M.bounded
    refine ⟨b - 1, fun n hn U => ?_⟩
    exact (mappingCone.isZero_X_iff _ n).mpr ⟨hb (n + 1) (by omega) U, hb n (by omega) U⟩
  unit := Functor.whiskerRight M.unit (scalarConeFunctor r)
  isLocal := localQuasiIso_scalarCone M.unit M.isLocal r

/-- Once the scalar acts by zero, the inclusion into its cone is monic and the projection
is epic. An isomorphism on cones therefore detects both properties of the reduced map. -/
private theorem reducedTriangle_cancel {T T' : Triangle D} (u : T ⟶ T')
    (hT : T ∈ distTriang D) (hT' : T' ∈ distTriang D)
    (hz : T.mor₁ = 0) (hz' : T'.mor₁ = 0) (hu : IsIso u.hom₃) :
    Mono u.hom₂ ∧ Epi u.hom₁ := by
  have := T.mono₂ hT hz
  have := T'.epi₃ hT' hz'
  exact ⟨mono_of_mono_fac u.comm₂.symm,
    (CategoryTheory.shiftFunctor D (1 : ℤ)).epi_of_epi_map (epi_of_epi_fac u.comm₃)⟩

private theorem scalarCone_detects_reduction (r : Habiro) {K L : Cx} (f : K ⟶ L)
    (hf : QuasiIso (scalarConeMap r f)) :
    IsIso ((derivedReduction r).map (DerivedCategory.Q.map f)) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let R := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  let Q := DerivedCategory.Q (C := ModH)
  have e : (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let u := Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ e)
  have hzero (X : Cx) : R.map (Q.map (r • 𝟙 X)) = 0 := by
    rw [Functor.map_smul, Q.map_id]
    exact derivedReduction_map_scalar r _
  have hi : IsIso (Q.map (scalarConeMap r f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  obtain ⟨hm, he⟩ := reducedTriangle_cancel (R.mapTriangle.map u)
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (hzero K) (hzero L) (R.map_isIso (Q.map (scalarConeMap r f)))
  have : Mono (R.map (Q.map f)) := hm
  have : Epi (R.map (Q.map f)) := he
  exact isIso_of_mono_of_epi (R.map (Q.map f))

private theorem reduction_scalarCone {P Q : Cx} (f : P ⟶ Q) (t r : Habiro)
    (hf : IsIso ((derivedReduction r).map (DerivedCategory.Q.map f))) :
    IsIso ((derivedReduction r).map (DerivedCategory.Q.map (scalarConeMap t f))) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let R := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have e : (t • 𝟙 P) ≫ f = f ≫ (t • 𝟙 Q) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let u := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ e)
  exact isIso₃_of_isIso₁₂ (R.mapTriangle.map u)
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)) hf hf

end ScalarConeModels

section Reduction

variable {Y : SmSch}

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The affine unit modulo h.
This case uses just the comparison with integral forms. -/
theorem affine_unit_reduction_h
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))
    (U : Y.obj.AffineEtaleᵒᵖ) :
    IsIso ((derivedReduction (ι h)).map (DerivedCategory.Q.map (M.unit.app U))) :=
  scalarCone_detects_reduction _ _ (AffineDescent.atOne Y (scalarCone_model M (ι h)) U)

/-- Paper: Complete Theorem I.2.3.3.1, p. 65, equation (I.2.3.3.1). On a smooth affine `U = Spec(A)` the
complex `C_ℋ(A) /ᴸ c` computes the étale cohomology of `𝒞_ℋ(A) /ᴸ c`: for any model `N` of the étale
hypersheafification of `U ↦ C_ℋ(A_U) /ᴸ c` the map `C_ℋ(A_U) /ᴸ c ⟶ RΓ(U_ét, −)` is a
quasi-isomorphism. Here `U` is any affine étale chart of a smooth scheme `X`, in particular `X` itself
when it is affine. -/
theorem affine_reduction_descent {c : S} (hc : c ∈ primePowerScalars)
    (N : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y ⋙ scalarConeFunctor (ι c)))
    (U : (Y.obj.AffineEtale)ᵒᵖ) : QuasiIso (N.unit.app U) := by
  obtain ⟨T⟩ := exists_threeValues Y
  let M := T.et
  apply AffineDescent.unit_quasiIso_of_model (scalarCone_model M (ι c)) N U
  apply AffineDescent.scalarCone_of_reduction (primePowerScalars_regular hc) (M.unit.app U)
  -- Test all scalars on the cone of the same unreduced unit. On this cone
  -- invertibility is closed under multiplication, giving the last step of p. 66.
  obtain ⟨W, v, w, hd⟩ := Pretriangulated.distinguished_cocone_triangle
    (DerivedCategory.Q.map (M.unit.app U))
  apply (isIso_derivedReduction_map_iff hd (primePowerScalars_regular hc)).mpr
  clear N
  induction hc using Submonoid.closure_induction with
  | mem t ht =>
    have hr : IsSMulRegular Habiro (ι t) := primePowerScalars_regular (Submonoid.subset_closure ht)
    apply (isIso_derivedReduction_map_iff hd hr).mp
    apply scalarCone_detects_reduction
    rcases ht with ht | ⟨p, a, hp, ha, rfl⟩
    · rw [Set.mem_singleton_iff.mp ht]
      exact AffineDescent.atOne Y (scalarCone_model M (ι h)) U
    · apply AffineDescent.atRoot p a hp ha (scalarCone_model M (ι (cycl (p ^ a)))) U
      exact reduction_scalarCone (M.unit.app U) _ (ι h) (affine_unit_reduction_h M U)
  | one => rw [map_one, one_smul]; infer_instance
  | mul x y _ _ hx hy =>
    rw [map_mul, mul_smul, ← Category.id_comp (ι y • 𝟙 W), ← Linear.smul_comp]
    infer_instance

/-- Paper: Complete Theorem I.2.3.3.1, p. 65, equation (I.2.3.3.1). The same statement for the
hypersheaf `𝒞_ℋ(A)` before reduction: the map `C_ℋ(A_U) ⟶ RΓ(U_ét, 𝒞_ℋ(A_U))` is an isomorphism after
derived reduction by `c`. -/
theorem affine_unit_reduction {c : S} (hc : c ∈ primePowerScalars)
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))
    (U : (Y.obj.AffineEtale)ᵒᵖ) :
    IsIso ((derivedReduction (ι c)).map (DerivedCategory.Q.map (M.unit.app U))) := by
  exact scalarCone_detects_reduction (ι c) (M.unit.app U)
    (affine_reduction_descent hc (scalarCone_model M (ι c)) U)

end Reduction

section ReducedSections

open CochainComplex CochainComplex.mappingCone Pretriangulated

variable {C : Type*} [Category.{0} C]

private theorem w353_8_diagram_KInjective (F : Cᵒᵖ ⥤ Cx)
    (hF : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero ((F.obj U).X n))
    (hI : ∀ n, Injective (termPresheaf F n)) :
    (sw339_40_asComplex.obj F).IsKInjective := by
  obtain ⟨b, hb⟩ := hF
  have := sw339_40_diagram_isStrictlyGE F b hb
  have (n : ℤ) : Injective ((sw339_40_asComplex.obj F).X n) := hI n
  exact CochainComplex.isKInjective_of_injective _ b

/-- Invertibility of the reduced map on each chart makes the scalar invertible on the diagram cone. -/
private theorem w353_8_reduced_scalar_quasiIso (r : Habiro) (hr : IsSMulRegular Habiro r)
    {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G)
    (hf : ∀ U, IsIso ((derivedReduction r).map (DerivedCategory.Q.map (f.app U)))) :
    QuasiIso (r • 𝟙 (mappingCone (sw339_40_asComplex.map f))) := by
  let v := sw339_40_asComplex.map f
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun U => ?_
  let E := ((evaluation Cᵒᵖ ModH).obj U).mapHomologicalComplex upZ
  let e := mappingCone.mapHomologicalComplexIso v ((evaluation Cᵒᵖ ModH).obj U)
  change QuasiIso (E.map (r • 𝟙 (mappingCone v)))
  have he : E.map (r • 𝟙 (mappingCone v)) = r • 𝟙 (E.obj (mappingCone v)) := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  have hc : (r • 𝟙 (E.obj (mappingCone v))) ≫ e.hom =
      e.hom ≫ (r • 𝟙 (mappingCone (E.map v))) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rw [he, ← quasiIso_iff_comp_right _ e.hom, hc, quasiIso_iff_comp_left]
  change QuasiIso (r • 𝟙 (mappingCone (f.app U)))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id]
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _) hr).mp
    (hf U)

/-- A chartwise isomorphism after reduction descends to sections of K-injective diagrams. -/
private theorem w353_8_sectionsReduction_isIso [HasLimitsOfShape Cᵒᵖ ModH]
    [HasLimitsOfShape Cᵒᵖ Cx] (r : Habiro) (hr : IsSMulRegular Habiro r)
    {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) (hF : (sw339_40_asComplex.obj F).IsKInjective)
    (hG : (sw339_40_asComplex.obj G).IsKInjective)
    (hf : ∀ U, IsIso ((derivedReduction r).map (DerivedCategory.Q.map (f.app U)))) :
    IsIso ((derivedReduction r).map (sectionsMap f)) := by
  let u := sw339_40_asComplex.map f
  have hK : (mappingCone u).IsKInjective := by
    rw [isKInjective_iff_rightOrthogonal] at hF hG ⊢
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished u) hF hG
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  let : L.Additive := Functor.additive_of_preserves_binary_products L
  let : L.Linear Habiro := ⟨fun f r => by
    apply limit.hom_ext
    intro U
    change limMap (r • f) ≫ _ = (r • limMap f) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]⟩
  let E := L.mapHomologicalComplex upZ
  let a := r • 𝟙 (mappingCone u)
  have ha : QuasiIso a := w353_8_reduced_scalar_quasiIso r hr f hf
  obtain ⟨h, hh⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp ha
  have hscalar : QuasiIso (r • 𝟙 (E.obj (mappingCone u))) := by
    rw [← E.map_id, ← Functor.map_smul]
    change QuasiIso (E.map a)
    rw [← hh]
    exact (L.mapHomotopyEquiv h).quasiIso_hom
  let e := mappingCone.mapHomologicalComplexIso u L
  have hcone : QuasiIso (r • 𝟙 (mappingCone (E.map u))) := by
    apply (quasiIso_iff_comp_left e.hom _).mp
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp]
    exact (quasiIso_iff_comp_right _ e.hom).mpr hscalar
  have hi : IsIso ((derivedReduction r).map (DerivedCategory.Q.map (E.map u))) := by
    apply (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished _) hr).mpr
    rw [← DerivedCategory.Q.map_id, ← Functor.map_smul]
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hcone
  let b (P : Cᵒᵖ ⥤ Cx) : limit P ≅ E.obj (sw339_40_asComplex.obj P) :=
    (limit.isLimit P).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval P)
  have hn : limMap f ≫ (b G).hom = (b F).hom ≫ E.map u := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality f
  let B := DerivedCategory.Q ⋙ derivedReduction r
  change IsIso (B.map (limMap f))
  rw [← isIso_comp_right_iff _ (B.map (b G).hom), ← B.map_comp, hn, B.map_comp]
  exact IsIso.comp_isIso' (B.map_isIso (b F).hom) hi

end ReducedSections

section EtaleRestriction

private def w353_8_affineOpens (Y : SmSch) : AffOpens Y ⥤ Y.obj.Opens where
  obj U := U.1
  map f := homOfLE (leOfHom f)

private def w353_8_affineOpensFullyFaithful (Y : SmSch) : (w353_8_affineOpens Y).FullyFaithful where
  preimage f := homOfLE (leOfHom f)

private theorem w353_8_affineOpensCoverDense (Y : SmSch) :
    (w353_8_affineOpens Y).IsCoverDense (Opens.grothendieckTopology Y.obj) where
  is_cover U x hx := by
    obtain ⟨V, hV, hxV, hVU⟩ := affine_isOpenBasis Y x U hx
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, Category.id_comp _⟩, hxV⟩

private def w353_8_chartComparison (Y : SmSch) :
    openChart Y ⋙ Scheme.AffineEtale.Spec Y.obj ≅ w353_8_affineOpens Y ⋙ opensToEtale Y.obj :=
  NatIso.ofComponents (fun U =>
    { hom := MorphismProperty.Over.homMk U.2.isoSpec.inv (U.2.isoSpec_inv_ι) trivial
      inv := MorphismProperty.Over.homMk U.2.isoSpec.hom U.2.isoSpec_hom_fromSpec trivial
      hom_inv_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.inv_hom_id
      inv_hom_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.hom_inv_id }) (fun {_ V} _ =>
    @Subsingleton.elim _ (subsingleton_hom_opensToEtale _ (V : AffOpens Y).1) _ _)

private theorem w353_8_zariskiInduced (Y : SmSch) :
    zariski Y = (w353_8_affineOpens Y).inducedTopology (Opens.grothendieckTopology Y.obj) := by
  let := (w353_8_affineOpensFullyFaithful Y).full
  let := (w353_8_affineOpensFullyFaithful Y).faithful
  let := w353_8_affineOpensCoverDense Y
  ext U sieve
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro h x hx
    obtain ⟨V, f, hf, hxV⟩ := h x hx
    exact ⟨V.1, (w353_8_affineOpens Y).map f, Sieve.image_mem_functorPushforward _ sieve hf, hxV⟩
  · intro h x hx
    obtain ⟨V, f, ⟨W, g, k, hk, rfl⟩, hxV⟩ := h x hx
    exact ⟨W, g, hk, (leOfHom k) hxV⟩

/-- Restriction to affine opens preserves injectives, via the dense bases of the étale and
Zariski sites and the exact inverse image of the morphism between them. -/
private theorem w353_8_restrictSheafInjective (Y : SmSch)
    (E : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (hE : Injective E) :
    ∃ h : Presheaf.IsSheaf (zariski Y) ((openChart Y).op ⋙ E.obj),
      Injective (⟨(openChart Y).op ⋙ E.obj, h⟩ : Sheaf (zariski Y) ModH) := by
  rw [w353_8_zariskiInduced]
  let := (w353_8_affineOpensFullyFaithful Y).full
  let := (w353_8_affineOpensFullyFaithful Y).faithful
  let := w353_8_affineOpensCoverDense Y
  let O := Opens.grothendieckTopology Y.obj
  let J := (w353_8_affineOpens Y).inducedTopology O
  let s := Scheme.AffineEtale.sheafEquiv Y.obj ModH
  let z := (w353_8_affineOpens Y).sheafInducedTopologyEquivOfIsCoverDense O ModH
  let u := opensToEtale Y.obj
  let P := u.sheafPushforwardContinuous ModH O Y.obj.smallEtaleTopology
  let L := Functor.sheafPullbackConstruction.sheafPullback u ModH O Y.obj.smallEtaleTopology
  let adj : L ⊣ P := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
  let : PreservesFiniteLimits (u.op.lan : (_ ⥤ ModH) ⥤ (_ ⥤ ModH)) :=
    Stacks.Topology.lan_preservesFiniteLimits_of_flat u (fun W => by
      have : IsFiltered (CostructuredArrow u.op W) :=
        IsFiltered.of_equivalence (structuredArrowOpEquivalence u (unop W))
      infer_instance)
  let : PreservesFiniteLimits L := by
    change PreservesFiniteLimits (sheafToPresheaf O ModH ⋙ u.op.lan ⋙
      presheafToSheaf Y.obj.smallEtaleTopology ModH)
    infer_instance
  let F := s.functor.obj E
  have hF := s.functor.injective_obj_of_injective hE
  have hP := adj.map_injective F hF
  have hZ := z.inverse.injective_obj_of_injective hP
  let e₁ : (Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj ≅ E.obj :=
    (sheafToPresheaf _ _).mapIso (s.unitIso.app E).symm
  let e₂ : (openChart Y).op ⋙ ((Scheme.AffineEtale.Spec Y.obj).op ⋙ F.obj) ≅
      (z.inverse.obj (P.obj F)).obj :=
    Functor.isoWhiskerRight (NatIso.op (w353_8_chartComparison Y)).symm F.obj
  let e := e₂.symm ≪≫ Functor.isoWhiskerLeft (openChart Y).op e₁
  let h := (Presheaf.isSheaf_of_iso_iff (J := J) e).1 (z.inverse.obj (P.obj F)).property
  refine ⟨h, ?_⟩
  exact Injective.of_iso ((fullyFaithfulSheafToPresheaf J ModH).preimageIso
    (X := z.inverse.obj (P.obj F)) (Y := (⟨_, h⟩ : Sheaf J ModH)) e) hZ

private theorem w353_8_sectionsRestrict_natural {Y : SmSch} {F G : (AffOpens Y)ᵒᵖ ⥤ Cx}
    (f : F ⟶ G) :
    sectionsMap f ≫ sectionsRestrict (connIncl Y) G =
      sectionsRestrict (connIncl Y) F ≫ sectionsMap (Functor.whiskerLeft (connIncl Y).op f) := by
  unfold sectionsMap sectionsRestrict globalSections
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  apply limit.hom_ext
  intro U
  simp only [Category.assoc, limMap_π, limit.pre_π_assoc, limit.pre_π, Functor.whiskerLeft_app]

end EtaleRestriction

section GlobalReduction

variable {Y : SmSch}

/-- Once the reduced étale unit is objectwise an equivalence, restriction to affine
opens supplies another Zariski model of the reduced complex. Comparing models avoids
any dependence on descent for the unreduced complex on connected affine opens. -/
private theorem zariski_unit_of_affine (T : ThreeValues Y) {c : S} (hc : c ∈ primePowerScalars)
    (hAff : ∀ U, IsIso ((derivedReduction (ι c)).map (DerivedCategory.Q.map (T.et.unit.app U))))
    (W : (AffOpens Y)ᵒᵖ) :
    IsIso ((derivedReduction (ι c)).map (DerivedCategory.Q.map (T.zar.unit.app W))) := by
  let M := scalarCone_model T.et (ι c)
  let V := (openChart Y).op ⋙ M.val
  let u := Functor.whiskerLeft (openChart Y).op M.unit
  have hV (n : ℤ) : ∃ h : Presheaf.IsSheaf (zariski Y) (termPresheaf V n),
      Injective (⟨_, h⟩ : Sheaf (zariski Y) ModH) :=
    w353_8_restrictSheafInjective Y ⟨_, M.isSheaf n⟩ (M.injective n)
  have hu (U) : QuasiIso (u.app U) :=
    AffineDescent.scalarCone_of_reduction (primePowerScalars_regular hc) _
      (hAff ((openChart Y).op.obj U))
  let N : HyperModel (zariski Y) (openRule Y ⋙ scalarConeFunctor (ι c)) := {
    val := V
    isSheaf := fun n => (hV n).choose
    injective := fun n => (hV n).choose_spec
    bounded := M.bounded.imp fun _ hb n hn U => hb n hn ((openChart Y).op.obj U)
    unit := u
    isLocal := by
      intro n
      have hi : IsIso (Functor.whiskerRight u (HomologicalComplex.homologyFunctor ModH upZ n)) := by
        rw [NatTrans.isIso_iff_isIso_app]
        intro U
        exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hu U) n)
      exact (zariski Y).W.of_isIso (Functor.whiskerRight u (HomologicalComplex.homologyFunctor ModH upZ n)) }
  exact scalarCone_detects_reduction _ _
    (AffineDescent.unit_quasiIso_of_model N (scalarCone_model T.zar (ι c)) W (hu W))

private theorem zariskiToEtale_of_affine (T : ThreeValues Y) {c : S} (hc : c ∈ primePowerScalars)
    (hAff : ∀ U, IsIso ((derivedReduction (ι c)).map (DerivedCategory.Q.map (T.et.unit.app U)))) :
    IsIso ((derivedReduction (ι c)).map T.zariskiToEtale) := by
  let Z := w353_8_restrictModel T.zar
  let V := (openChart Y).op ⋙ T.et.val
  let u := (connIncl Y).op
  let f := Functor.whiskerLeft u T.zarEt
  have hV (n : ℤ) : ∃ h : Presheaf.IsSheaf (zariski Y) (termPresheaf V n),
      Injective (⟨_, h⟩ : Sheaf (zariski Y) ModH) :=
    w353_8_restrictSheafInjective Y ⟨_, T.et.isSheaf n⟩ (T.et.injective n)
  have hI (n : ℤ) : Injective (termPresheaf (u ⋙ V) n) := by
    obtain ⟨h, h'⟩ := hV n
    let A := (connIncl Y).sheafPushforwardContinuous ModH (connZariski Y) (zariski Y)
    exact sw339_40_presheaf_injective (A.obj ⟨_, h⟩) (A.injective_obj_of_injective h')
  have hbounded : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero (((u ⋙ V).obj U).X n) :=
    T.et.bounded.imp fun _ hb n hn U => hb n hn ((openChart Y).op.obj (u.obj U))
  let R := derivedReduction (ι c)
  have hred : IsIso (R.map (sectionsMap f)) := by
    refine w353_8_sectionsReduction_isIso (ι c) (primePowerScalars_regular hc) f
      (w353_8_diagram_KInjective Z.val Z.bounded (sw339_40_conn_injective T.zar))
      (w353_8_diagram_KInjective _ hbounded hI) ?_
    intro U
    let W := u.obj U
    have hz := zariski_unit_of_affine T hc hAff W
    have he : T.zar.unit.app W ≫ T.zarEt.app W =
        T.et.unit.app ((openChart Y).op.obj W) :=
      congrArg (fun g => g.app W) T.unit_zarEt
    change IsIso (R.map (DerivedCategory.Q.map (T.zarEt.app W)))
    rw [← isIso_comp_left_iff (R.map (DerivedCategory.Q.map (T.zar.unit.app W))) _,
      ← R.map_comp, ← DerivedCategory.Q.map_comp, he]
    exact hAff ((openChart Y).op.obj W)
  have := w353_8_sectionsRestrict_isIso T.zar.val T.zar.isSheaf
  have := w353_8_sectionsRestrict_isIso V fun n => (hV n).choose
  have hi : IsIso (R.map (sectionsMap T.zarEt)) := by
    rw [← isIso_comp_right_iff _ (R.map (sectionsRestrict (connIncl Y) V)), ← R.map_comp,
      w353_8_sectionsRestrict_natural, R.map_comp]
    exact IsIso.comp_isIso' (R.map_isIso _) hred
  change IsIso (R.map (sectionsMap T.zarEt ≫ (restrictIso T.et).inv))
  rw [R.map_comp]
  exact IsIso.comp_isIso' hi (R.map_isIso _)

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. For a product `c` of powers of `h` and of the
`Φ_{p^a}(q)` the map from the Zariski to the étale hypercohomology is an isomorphism after
derived reduction by `c`. -/
theorem zariskiToEtale_reduction (T : ThreeValues Y) {c : S} (hc : c ∈ primePowerScalars) :
    IsIso ((derivedReduction (ι c)).map T.zariskiToEtale) := by
  exact zariskiToEtale_of_affine T hc (affine_unit_reduction hc T.et)

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The comparison modulo h between the
Zariski and étale hypercohomologies, via the integral de Rham calculation. -/
theorem zariskiToEtale_reduction_h (T : ThreeValues Y) :
    IsIso ((derivedReduction (ι h)).map T.zariskiToEtale) :=
  zariskiToEtale_of_affine T h_mem_primePowerScalars (affine_unit_reduction_h T.et)

end GlobalReduction

/-! ### Descent on connected affines by cyclotomic reduction -/

section ConnectedComparison

variable {Y : SmSch}

local notation "loc" => (ModuleCat.restrictScalars ι ⋙ ModuleCat.localizedModuleFunctor
  primePowerScalars : ModH ⥤ (ModuleCat (Localization primePowerScalars) : Type 1))
local notation "L" => Functor.mapHomologicalComplex (loc) upZ

private theorem conn_localized (R : HyperModel ⊥ (connRule Y))
    (n : ℕ) (hn : 1 < n) {U V : ConnOpens Y} (i : V ⟶ U) :
    QuasiIso ((L).map (scalarConeMap (ι (cycl n)) (R.val.map i.op))) := by
  let t := ι (cycl n)
  let T := scalarConeFunctor t ⋙ (L)
  have hu (W) : QuasiIso (T.map (R.unit.app W)) := by
    have : IsIso (DerivedCategory.Q.map (R.unit.app W)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (sw339_40_bot_quasiIso R.isLocal W)
    have : QuasiIso (scalarConeMap t (R.unit.app W)) :=
      AffineDescent.scalarCone_of_reduction
        (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨n, hn, rfl⟩)).left.isSMulRegular _
        (Functor.map_isIso _ _)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology (scalarConeMap t (R.unit.app W)) (loc)
  have h : QuasiIso (T.map ((connRule Y).map i.op)) :=
    Mixed.restriction primePowerScalars (fun _ _ hp ha => cycl_mem_primePowerScalars hp ha)
      hn ((Descent.chartRings Y).map ((openChart Y).op.map ((connIncl Y).op.map i.op)))
  change QuasiIso (T.map (R.val.map i.op))
  rw [← quasiIso_iff_comp_left (T.map (R.unit.app (op U))), ← T.map_comp, ← R.unit.naturality,
    T.map_comp]
  infer_instance

private theorem conn_complete (R : HyperModel ⊥ (connRule Y)) (U : (ConnOpens Y)ᵒᵖ) :
    IsCyclotomicallyComplete (DerivedCategory.Q.obj (R.val.obj U)) := by
  let A := (Descent.chartRings Y).obj ((openChart Y).op.obj ((connIncl Y).op.obj U))
  have : IsIso (DerivedCategory.Q.map (R.unit.app U)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (sw339_40_bot_quasiIso R.isLocal U)
  intro W hw f
  rw [← cancel_mono (inv (DerivedCategory.Q.map (R.unit.app U))), zero_comp]
  exact (habiroCohomologyComplex_isCyclotomicCompletion A).complete W hw _

private theorem conn_comparison (T : ThreeValues Y) (R : HyperModel ⊥ (connRule Y))
    (g : R.val ⟶ (w353_8_restrictModel T.zar).val)
    (hg : R.unit ≫ g = (w353_8_restrictModel T.zar).unit) :
    QuasiIso (sw339_40_asComplex.map g) := by
  let M := w353_8_restrictModel T.zar
  refine ConnectedDescent.of_reductions primePowerScalars (sw339_40_asComplex.map g)
    (sw339_40_resolution_injective R) (sw339_40_conn_injective T.zar) ?_ ?_
    M.isSheaf ?_ (conn_complete R) (fun _ h => primePowerScalars_regular h)
    h_mem_primePowerScalars ?_ (conn_localized R) scalarCone_detects_reduction reduction_scalarCone
  · obtain ⟨b, hb⟩ := R.bounded
    exact ⟨b, fun n hn => (CochainComplex.isStrictlyGE_iff _ _).mp
      (sw339_40_diagram_isStrictlyGE R.val b hb) n hn⟩
  · obtain ⟨b, hb⟩ := M.bounded
    exact ⟨b, fun n hn => (CochainComplex.isStrictlyGE_iff _ _).mp
      (sw339_40_diagram_isStrictlyGE M.val b hb) n hn⟩
  · let F := sw339_40_asComplex (C := ConnOpens Y) ⋙
      (presheafToSheaf (connZariski Y) ModH).mapHomologicalComplex upZ
    have h : QuasiIso (sw339_40_asComplex.map R.unit) :=
      (HomologicalComplex.quasiIso_iff_evaluation _).mpr (sw339_40_bot_quasiIso R.isLocal)
    have : QuasiIso (F.map R.unit) := HomologicalComplex.quasiIso_map_of_preservesHomology
      (sw339_40_asComplex.map R.unit) (presheafToSheaf (connZariski Y) ModH)
    change QuasiIso (F.map g)
    rw [← quasiIso_iff_comp_left (F.map R.unit), ← F.map_comp, hg]
    exact (localQuasiIso_iff_sheafify _ _).mp M.isLocal
  · intro s hs U
    let F := DerivedCategory.Q ⋙ derivedReduction (ι s)
    have : IsIso (DerivedCategory.Q.map (R.unit.app U)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (sw339_40_bot_quasiIso R.isLocal U)
    have : IsIso (F.map (R.unit.app U)) := (derivedReduction (ι s)).map_isIso _
    change IsIso (F.map (g.app U))
    rw [← isIso_comp_left_iff (F.map (R.unit.app U)), ← F.map_comp, ← NatTrans.comp_app, hg]
    exact zariski_unit_of_affine T hs (affine_unit_reduction hs T.et) ((connIncl Y).op.obj U)

end ConnectedComparison

section Connected

variable {Y : SmSch}

/-- Paper: Complete Theorem I.2.3.2.1, p. 64. Resolutions and comparison maps as in
`zariski_sections_connected` exist for every model of the Zariski hypersheafification. -/
theorem exists_connected_comparison (Z : HyperModel (zariski Y) (openRule Y)) :
    ∃ (R : HyperModel ⊥ (connRule Y)) (c : R.val ⟶ (connIncl Y).op ⋙ Z.val),
      R.unit ≫ c = Functor.whiskerLeft (connIncl Y).op Z.unit := by
  apply sw339_40_comparison
  · refine ⟨-1, fun n hn U => ?_⟩
    let V := (openChart Y).op.obj ((connIncl Y).op.obj U)
    have := sw339_40_chart_bound Y V
    exact ((chartRule Y).obj V).isZero_of_isStrictlyGE (-1) n hn
  · obtain ⟨b, hb⟩ := Z.bounded
    exact ⟨b, fun n hn U => hb n hn _⟩
  · exact sw339_40_conn_injective Z

/-- Paper: Complete Theorem I.2.3.2.1, p. 64. On the basis `𝒰°` of nonempty connected affine opens
the affine rule computes its Zariski hypersheafification: for every model of the latter the map
`C_ℋ(A_U) ⟶ RΓ(U, −)` is a quasi-isomorphism for each `U` in `𝒰°`. -/
theorem connected_affine_descent (M : HyperModel (connZariski Y) (connRule Y)) (U : (ConnOpens Y)ᵒᵖ) :
    QuasiIso (M.unit.app U) := by
  obtain ⟨T⟩ := exists_threeValues Y
  let N := w353_8_restrictModel T.zar
  apply AffineDescent.unit_quasiIso_of_model N M U
  obtain ⟨R, g, hg⟩ := exists_connected_comparison T.zar
  have h : QuasiIso (g.app U) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mp (conn_comparison T R g hg) U
  have := sw339_40_bot_quasiIso R.isLocal U
  change QuasiIso ((Functor.whiskerLeft (connIncl Y).op T.zar.unit).app U)
  rw [← hg, NatTrans.comp_app]
  exact (quasiIso_iff_comp_left (R.unit.app U) (g.app U)).mpr h

/-- Paper: Complete Theorem I.2.3.2.1, p. 64, equation (I.2.3.2.1). The derived sections
`C_ℋ^Zar(X)` of the Zariski hypersheafification of the affine rule on all affine opens agree with
the derived limit `R lim C_ℋ(A_U)` over `U` in `𝒰°`.

Here `Z` is a model of the Zariski hypersheafification, `R` is an injective resolution of the diagram
`U ↦ C_ℋ(A_U)` on `𝒰°`, so that `R.sections` is the derived limit, and `c` is a map of `R` to the
restriction of `Z` under the affine rule. Restriction of sections of `Z` to `𝒰°` and the map
induced by `c` are both isomorphisms. -/
theorem zariski_sections_connected (Z : HyperModel (zariski Y) (openRule Y))
    (R : HyperModel ⊥ (connRule Y)) (c : R.val ⟶ (connIncl Y).op ⋙ Z.val)
    (hc : R.unit ≫ c = Functor.whiskerLeft (connIncl Y).op Z.unit) :
    IsIso (sectionsRestrict (connIncl Y) Z.val) ∧ IsIso (sectionsMap c) := by
  refine ⟨w353_8_sectionsRestrict_isIso Z.val Z.isSheaf, ?_⟩
  let M := w353_8_restrictModel Z
  obtain ⟨b, hb⟩ := M.bounded
  have := sw339_40_diagram_isStrictlyGE M.val b hb
  have (n : ℤ) : Injective ((sw339_40_asComplex.obj M.val).X n) :=
    sw339_40_conn_injective Z n
  refine w353_8_sectionsMap_isIso c (sw339_40_resolution_KInjective R)
    (CochainComplex.isKInjective_of_injective (sw339_40_asComplex.obj M.val) b) ?_
  intro U
  have := sw339_40_bot_quasiIso R.isLocal U
  apply (quasiIso_iff_comp_left (R.unit.app U) (c.app U)).mp
  rw [← NatTrans.comp_app, hc]
  exact connected_affine_descent M U

/-- Paper: Complete Theorem I.2.3.2.1, p. 64, equation (I.2.3.2.1). The resulting isomorphism
`C_ℋ^Zar(X) ≃ R lim C_ℋ(A_U)` over the nonempty connected affine opens. -/
theorem zariski_sections_iso (Z : HyperModel (zariski Y) (openRule Y))
    (R : HyperModel ⊥ (connRule Y)) : Nonempty (Z.sections ≅ R.sections) := by
  obtain ⟨R', c, hc⟩ := exists_connected_comparison Z
  obtain ⟨hZ, hR⟩ := zariski_sections_connected Z R' c hc
  obtain ⟨e⟩ := sw339_40_resolution_sections_iso R' R
  exact ⟨@asIso _ _ _ _ _ hZ ≪≫ (@asIso _ _ _ _ _ hR).symm ≪≫ e⟩

end Connected

/-! ### Comparison with the site and witnesses for the models -/

section WitnessModels

private theorem sw339_40_cone_bounds {C : Type*} [Category.{0} C]
    (F : Cᵒᵖ ⥤ Cx) (cs : List Habiro) (G : Cx ⥤ Cx)
    (h : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero (((F ⋙ G).obj U).X n)) :
    ∃ b : ℤ, ∀ n < b, ∀ U,
      IsZero (((F ⋙ cs.foldl (fun G c => G ⋙ scalarConeFunctor c) G).obj U).X n) := by
  induction cs generalizing G with
  | nil => exact h
  | cons c cs ih =>
    apply ih
    obtain ⟨b, hb⟩ := h
    refine ⟨b - 1, fun n hn U => ?_⟩
    exact (CochainComplex.mappingCone.isZero_X_iff _ n).mpr
      ⟨hb (n + 1) (by omega) U, hb n (by omega) U⟩

private theorem sw339_40_site_etale_resolution (Y : SmSch) (T : ThreeValues Y) :
    ∃ (R : HyperModel ⊥ (chartRule Y)) (s : R.val ⟶ T.site.val) (d : R.val ⟶ T.et.val),
      R.unit ≫ s = T.site.unit ∧ R.unit ≫ d = T.et.unit := by
  let F := T.site.val
  let G := T.et.val
  have hFG : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero (((F ⊞ G).obj U).X n) := by
    obtain ⟨bF, hF⟩ := T.site.bounded
    obtain ⟨bG, hG⟩ := T.et.bounded
    refine ⟨min bF bG, fun n hn U => ?_⟩
    let E := (evaluation (Y.obj.AffineEtale)ᵒᵖ Cx).obj U ⋙ HomologicalComplex.eval ModH upZ n
    have := preservesBinaryBiproducts_of_preservesBinaryProducts E
    have hz : IsZero (E.obj F ⊞ E.obj G) := (biprod_isZero_iff _ _).mpr
      ⟨hF n (lt_of_lt_of_le hn (min_le_left _ _)) U, hG n (lt_of_lt_of_le hn (min_le_right _ _)) U⟩
    exact hz.of_iso (E.mapBiprod F G)
  have hI (n : ℤ) : Injective (termPresheaf (F ⊞ G) n) := by
    let E := (Functor.whiskeringRight (Y.obj.AffineEtale)ᵒᵖ Cx ModH).obj
      (HomologicalComplex.eval ModH upZ n)
    have := preservesBinaryBiproducts_of_preservesBinaryProducts E
    have hF : Injective (E.obj F) := sw339_40_resolution_injective T.site n
    have hG : Injective (E.obj G) := sw339_40_presheaf_injective
      (⟨_, T.et.isSheaf n⟩ : Sheaf (Scheme.AffineEtale.topology Y.obj) ModH) (T.et.injective n)
    exact Injective.of_iso (E.mapBiprod F G).symm inferInstance
  have hchart : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero (((chartRule Y).obj U).X n) :=
    ⟨-1, fun n hn U => by
      have := sw339_40_chart_bound Y U
      exact ((chartRule Y).obj U).isZero_of_isStrictlyGE (-1) n hn⟩
  obtain ⟨R, f, hf⟩ := sw339_40_comparison (biprod.lift T.site.unit T.et.unit) hchart hFG hI
  refine ⟨R, f ≫ biprod.fst, f ≫ biprod.snd, ?_, ?_⟩
  · rw [← Category.assoc, hf, biprod.lift_fst]
  · rw [← Category.assoc, hf, biprod.lift_snd]

end WitnessModels

section SiteReduction

variable {Y : SmSch}

private theorem siteToZariski_of_affine (T : ThreeValues Y) {c : S} (hc : c ∈ primePowerScalars)
    (hAff : ∀ U, IsIso ((derivedReduction (ι c)).map (DerivedCategory.Q.map (T.et.unit.app U)))) :
    IsIso ((derivedReduction (ι c)).map T.siteToZariski) := by
  obtain ⟨I, s, d, hs, hd⟩ := sw339_40_site_etale_resolution Y T
  let T' : ThreeValues Y := { T with
    site := I
    siteZar := Functor.whiskerLeft (openChart Y).op s ≫ T.siteZar
    unit_siteZar := by
      rw [← Category.assoc, ← Functor.whiskerLeft_comp, hs, T.unit_siteZar] }
  let R := derivedReduction (ι c)
  let : HasLimitsOfShape (Y.obj.AffineEtale)ᵒᵖ ModH :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  have hk : (sw339_40_asComplex.obj T.et.val).IsKInjective :=
    w353_8_diagram_KInjective _ T.et.bounded fun n =>
      sw339_40_presheaf_injective ⟨_, T.et.isSheaf n⟩ (T.et.injective n)
  have hred : IsIso (R.map (sectionsMap d)) := by
    refine w353_8_sectionsReduction_isIso (ι c) (primePowerScalars_regular hc) d
      (sw339_40_resolution_KInjective I) hk ?_
    intro U
    have : QuasiIso (I.unit.app U) := sw339_40_bot_quasiIso I.isLocal U
    have : IsIso (R.map (DerivedCategory.Q.map (I.unit.app U))) := R.map_isIso _
    have he : I.unit.app U ≫ d.app U = T.et.unit.app U := congrArg (fun g => g.app U) hd
    rw [← isIso_comp_left_iff (R.map (DerivedCategory.Q.map (I.unit.app U))) _,
      ← R.map_comp, ← DerivedCategory.Q.map_comp, he]
    exact hAff U
  have hcomp : IsIso (R.map T'.siteToZariski ≫ R.map T'.zariskiToEtale) := by
    rw [← R.map_comp, T'.siteToZariski_zariskiToEtale d hd]
    exact hred
  have := zariskiToEtale_of_affine T' hc hAff
  have hsite : IsIso (R.map T'.siteToZariski) :=
    IsIso.of_isIso_comp_right _ (R.map T'.zariskiToEtale)
  obtain ⟨a, b, _, hab, _⟩ := T.independence T'
  change IsIso (R.map T.siteToZariski)
  rw [← isIso_comp_right_iff _ (R.map b.hom), ← R.map_comp, hab, R.map_comp]
  exact IsIso.comp_isIso' (R.map_isIso a.hom) hsite

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. For a product `c` of powers of `h` and of the
`Φ_{p^a}(q)` the map from the cohomology of the `q`-crystalline site to the Zariski hypercohomology
is an isomorphism after derived reduction by `c`. -/
theorem siteToZariski_reduction (T : ThreeValues Y) {c : S} (hc : c ∈ primePowerScalars) :
    IsIso ((derivedReduction (ι c)).map T.siteToZariski) := by
  exact siteToZariski_of_affine T hc (affine_unit_reduction hc T.et)

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. The comparison modulo h from the
q-crystalline site to Zariski hypercohomology, via the integral de Rham calculation. -/
theorem siteToZariski_reduction_h (T : ThreeValues Y) :
    IsIso ((derivedReduction (ι h)).map T.siteToZariski) :=
  siteToZariski_of_affine T h_mem_primePowerScalars (affine_unit_reduction_h T.et)

end SiteReduction


/-- Paper: Complete §§I.2.3.1–I.2.3.3, pp. 63–65. Joint non-vacuity witness for the models: for every
smooth scheme `Y` and every finite list `cs` of scalars there is a single `ThreeValues` structure whose
site and étale models admit a strict map `d` under the unit (`T.site.unit ≫ d = T.et.unit`), together
with models of the Zariski hypersheafification on the connected opens and of the étale
hypersheafification of the iterated cones of the affine rule. -/
theorem models_witness (Y : SmSch) (cs : List Habiro) :
    ∃ (T : ThreeValues Y) (d : T.site.val ⟶ T.et.val),
      T.site.unit ≫ d = T.et.unit ∧
      Nonempty (HyperModel (connZariski Y) (connRule Y)) ∧
      Nonempty (HyperModel (Scheme.AffineEtale.topology Y.obj)
        (chartRule Y ⋙ cs.foldl (fun G c => G ⋙ scalarConeFunctor c) (𝟭 Cx))) := by
  obtain ⟨T⟩ := exists_threeValues Y
  obtain ⟨R, s, d, hs, hd⟩ := sw339_40_site_etale_resolution Y T
  let T' : ThreeValues Y :=
    { T with
      site := R
      siteZar := Functor.whiskerLeft (openChart Y).op s ≫ T.siteZar
      unit_siteZar := by
        rw [← Category.assoc, ← Functor.whiskerLeft_comp, hs, T.unit_siteZar] }
  refine ⟨T', d, hd, ?_, ?_⟩
  · apply exists_hyperModel
    refine ⟨-1, fun n hn U => ?_⟩
    let V := (openChart Y).op.obj ((connIncl Y).op.obj U)
    have := sw339_40_chart_bound Y V
    exact ((chartRule Y).obj V).isZero_of_isStrictlyGE (-1) n hn
  · apply exists_hyperModel
    apply sw339_40_cone_bounds
    refine ⟨-1, fun n hn U => ?_⟩
    have := sw339_40_chart_bound Y U
    exact ((chartRule Y).obj U).isZero_of_isStrictlyGE (-1) n hn

/-! ### The projective line at a point of order three over `𝔽₄` -/

section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line `Proj ℤ[T₀, T₁]` is smooth over `ℤ`. -/
theorem projectiveLine_smooth : Descent.smoothSchemes
    (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℤ 1)) := by
  have hs := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff ℤ 1
  have he : specZIsTerminal.from (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℤ 1)) =
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℤ 1 := specZIsTerminal.hom_ext _ _
  show Smooth (specZIsTerminal.from _)
  rw [he]
  exact hs

/-- Paper: Complete §I.2.3.3, p. 66. The projective line `X = ℙ¹_ℤ`. -/
@[expose] def projectiveLine : SmSch :=
  ⟨Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℤ 1), projectiveLine_smooth⟩

/-- Paper: Complete §I.2.3.3, p. 66, equation (I.2.3.3.4). The residue field
`k = ℤ[q]/(2, Φ₃(q))`, with four elements. -/
@[expose] def F4 : Type := S ⧸ (Ideal.span {(2 : S), cycl 3} : Ideal S)

instance instCommRingF4 : CommRing F4 :=
  inferInstanceAs (CommRing (S ⧸ (Ideal.span {(2 : S), cycl 3} : Ideal S)))

/-- The residue map `ℤ[q] ⟶ k`. -/
@[expose] def toF4 : S →+* F4 := Ideal.Quotient.mk (Ideal.span {(2 : S), cycl 3} : Ideal S)

section i23Swp_F4

open Polynomial

private theorem i23Swp_irred : Irreducible (cyclotomic 3 (ZMod 2)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_cyclotomic]
    simp only [Finset.mem_Icc]
    rw [Nat.totient_prime Nat.prime_three]
    omega
  · intro x hx
    rw [cyclotomic_three, IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    revert hx
    revert x
    decide

private noncomputable def i23Swp_phi : S →+* AdjoinRoot (cyclotomic 3 (ZMod 2)) :=
  (AdjoinRoot.mk _).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)))

private theorem i23Swp_phi_surj : Function.Surjective i23Swp_phi :=
  (AdjoinRoot.mk_surjective).comp (Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod 2))))

private theorem i23Swp_phi_ker : RingHom.ker i23Swp_phi = (Ideal.span {(2 : S), cycl 3} : Ideal S) := by
  apply le_antisymm
  · intro x hx
    have hx' : AdjoinRoot.mk (cyclotomic 3 (ZMod 2)) (x.map (Int.castRingHom (ZMod 2))) = 0 := hx
    rw [AdjoinRoot.mk_eq_zero] at hx'
    obtain ⟨g, hg⟩ := hx'
    obtain ⟨g', rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod 2))) g
    have hc : (cycl 3).map (Int.castRingHom (ZMod 2)) = cyclotomic 3 (ZMod 2) :=
      map_cyclotomic_int 3 (ZMod 2)
    have hz : x - cycl 3 * g' ∈ RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod 2))) := by
      rw [RingHom.mem_ker]
      change (x - cycl 3 * g').map (Int.castRingHom (ZMod 2)) = 0
      rw [Polynomial.map_sub, Polynomial.map_mul, hc, hg, sub_self]
    rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom] at hz
    have h2 : x - cycl 3 * g' ∈ (Ideal.span {(2 : S), cycl 3} : Ideal S) := by
      have hle : (Ideal.span {((2 : ℕ) : ℤ)} : Ideal ℤ).map (Polynomial.C : ℤ →+* S) ≤
          (Ideal.span {(2 : S), cycl 3} : Ideal S) := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, rfl, rfl⟩
        exact Ideal.subset_span (Or.inl (by simp))
      exact hle hz
    have h3 : cycl 3 * g' ∈ (Ideal.span {(2 : S), cycl 3} : Ideal S) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
    simpa using Ideal.add_mem _ h2 h3
  · refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · refine (RingHom.mem_ker (f := i23Swp_phi)).mpr ?_
      change AdjoinRoot.mk (cyclotomic 3 (ZMod 2)) ((2 : S).map (Int.castRingHom (ZMod 2))) = 0
      rw [Polynomial.map_ofNat]
      have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
      rw [h2, map_zero]
    · refine (RingHom.mem_ker (f := i23Swp_phi)).mpr ?_
      change AdjoinRoot.mk (cyclotomic 3 (ZMod 2)) ((cycl 3).map (Int.castRingHom (ZMod 2))) = 0
      rw [show (cycl 3).map (Int.castRingHom (ZMod 2)) = cyclotomic 3 (ZMod 2) from
        map_cyclotomic_int 3 (ZMod 2), AdjoinRoot.mk_self]

private noncomputable def i23Swp_F4Equiv : F4 ≃+* AdjoinRoot (cyclotomic 3 (ZMod 2)) :=
  (Ideal.quotEquivOfEq i23Swp_phi_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective i23Swp_phi_surj)

end i23Swp_F4

/-- The ring `k` is a field. -/
theorem isField_F4 : IsField F4 := by
  have : Fact (Irreducible (Polynomial.cyclotomic 3 (ZMod 2))) := ⟨i23Swp_irred⟩
  exact i23Swp_F4Equiv.toMulEquiv.isField
    (Field.toIsField (AdjoinRoot (Polynomial.cyclotomic 3 (ZMod 2))))

/-- The field `k` has four elements. -/
theorem card_F4 : Nat.card F4 = 4 := by
  have : Fact (Irreducible (Polynomial.cyclotomic 3 (ZMod 2))) := ⟨i23Swp_irred⟩
  rw [Nat.card_congr i23Swp_F4Equiv.toEquiv]
  have hf : Polynomial.cyclotomic 3 (ZMod 2) ≠ 0 := (Polynomial.cyclotomic.monic 3 (ZMod 2)).ne_zero
  have hfin := (AdjoinRoot.powerBasis hf).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    (AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime Nat.prime_three]
  norm_num

theorem toF4_a : toF4 (a 3) = 0 := by
  have h3 : toF4 (cycl 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
  have hd : (Polynomial.X : S) ^ 3 - 1 = cycl 3 * (Polynomial.X - 1) := by
    rw [cycl, Polynomial.cyclotomic_three]; ring
  have hx : toF4 (1 - Polynomial.X ^ (2 + 1)) = 0 := by
    rw [show (1 : S) - Polynomial.X ^ (2 + 1) = -(cycl 3 * (Polynomial.X - 1)) by rw [← hd]; ring,
      map_neg, map_mul, h3, zero_mul, neg_zero]
  rw [a_succ, map_mul, hx, mul_zero]

/-- Paper: Complete §I.2.3.3, p. 66, equation (I.2.3.3.4). The point of `ℋ` with values in `k`, where
`q` has order three. -/
@[expose] def pointF4 : Habiro →+* F4 := habiroPoint toF4 3 toF4_a

/-- Paper: Complete §I.2.3.3, p. 66, equation (I.2.3.3.4). The complex `K = C_ℋ^ét(X) ⊗ᴸ_ℋ k` for
the projective line `X = ℙ¹_ℤ`. -/
@[expose] def lineFibre (T : ThreeValues projectiveLine) : DerivedCategory (ModuleCat.{0} F4) :=
  derivedBaseChange pointF4 T.et.sections

section FibreReduction

open Pretriangulated CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings

private def sw339_40_extension : D ⥤ DerivedCategory (ModuleCat.{0} F4) :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} pointF4).functor

private theorem sw339_40_fibre_scalar_zero (L : D) (r : Habiro) (hr : pointF4 r = 0) :
    sw339_40_extension.map (r • 𝟙 L) = 0 := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative L
  let T := derivedExtensionScalarsGeneral.{0, 0, 0} pointF4
  have := T.comparison_isIso_of_kFlat P hP
  have hscalar : (extensionOfScalarsComplexGeneral.{0, 0, 0} pointF4).map (r • 𝟙 P) = 0 := by
    change DerivedCategory.Q.map _ = 0
    rw [← Functor.map_zero DerivedCategory.Q]
    congr 1
    ext n : 1
    simp only [Functor.mapHomologicalComplex_map_f, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.zero_f_apply]
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    let M := (ModuleCat.restrictScalars pointF4).obj (ModuleCat.of F4 F4)
    let one : M := (1 : F4)
    change TensorProduct.tmul Habiro one (r • x) = 0
    have hzero : r • one = 0 := by
      change pointF4 r * (1 : F4) = 0
      rw [hr, zero_mul]
    rw [← TensorProduct.smul_tmul, hzero, TensorProduct.zero_tmul]
  have hq : sw339_40_extension.map (r • 𝟙 (DerivedCategory.Q.obj P)) = 0 := by
    change T.functor.map (r • 𝟙 (DerivedCategory.Q.obj P)) = 0
    have he := T.comparison.naturality (r • 𝟙 P)
    change T.functor.map (DerivedCategory.Q.map (r • 𝟙 P)) ≫ T.comparison.app P =
      T.comparison.app P ≫ (extensionOfScalarsComplexGeneral.{0, 0, 0} pointF4).map (r • 𝟙 P) at he
    rw [Functor.map_smul, DerivedCategory.Q.map_id, hscalar, comp_zero] at he
    exact (cancel_mono (T.comparison.app P)).mp (he.trans zero_comp.symm)
  have he : e.hom ≫ (r • 𝟙 L) = (r • 𝟙 (DerivedCategory.Q.obj P)) ≫ e.hom := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  apply (cancel_epi (sw339_40_extension.map e.hom)).mp
  rw [← sw339_40_extension.map_comp, he, sw339_40_extension.map_comp, hq, zero_comp, comp_zero]

private theorem fibre_iso_of_reduction {L M : D} (f : L ⟶ M)
    {c : S} (hc : c ∈ primePowerScalars) (hz : pointF4 (ι c) = 0)
    (hf : IsIso ((derivedReduction (ι c)).map f)) : IsIso (sw339_40_extension.map f) := by
  obtain ⟨W, u, v, h⟩ := distinguished_cocone_triangle f
  have hi := (isIso_derivedReduction_map_iff h (primePowerScalars_regular hc)).mp hf
  let E := (derivedExtensionScalarsGeneral.{0, 0, 0} pointF4).functor
  have hi' := E.map_isIso (ι c • 𝟙 W)
  have hzero : E.map (ι c • 𝟙 W) = 0 := sw339_40_fibre_scalar_zero W _ hz
  rw [hzero] at hi'
  have hW : IsZero (E.obj W) := (IsZero.iff_id_eq_zero _).2
    ((IsIso.hom_inv_id (0 : E.obj W ⟶ E.obj W)).symm.trans zero_comp)
  exact (Triangle.isZero₃_iff_isIso₁ _ (E.map_distinguished _ h)).mp hW

end FibreReduction

/-- Paper: Complete Proposition I.2.3.3.2, p. 66, equation (I.2.3.3.5). For every `m ≥ 1` there is a
`k`-linear injection of `H¹(ℙ¹_k, 𝒪(−2m))` in `H^{m+1}(K)`. -/
theorem line_cohomology_injection (T : ThreeValues projectiveLine) (m : ℕ) (hm : 1 ≤ m) :
    ∃ f : Stacks.ProjectiveSpace.Cohomology.twistCohomology F4 1 (-(2 * m : ℤ)) 1 ⟶
        (DerivedCategory.homologyFunctor (ModuleCat.{0} F4) (m + 1)).obj (lineFibre T),
      Function.Injective f.hom := by
  have hc : cycl 3 ∈ primePowerScalars := by
    simpa only [pow_one] using cycl_mem_primePowerScalars (a := 1) Nat.prime_three le_rfl
  have hpoint : pointF4 (ι (cycl 3)) = 0 := by
    rw [pointF4, habiroPoint_algebraMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
  have h2 : (2 : F4) = 0 := by
    rw [← map_ofNat toF4 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  have : Nontrivial F4 := isField_F4.nontrivial
  refine LineDescent.injection pointF4 isField_F4 projectiveLine_smooth T h2 hpoint ?_ ?_ m hm
  · intro U
    exact fibre_iso_of_reduction _ hc hpoint (affine_unit_reduction hc T.et U)
  · intro A
    have ht : IsTaylorOrCyclotomic (cycl 3) := Or.inr ⟨3, by decide, rfl⟩
    have hu := isIso_habiroCohomologyComplexUnit_reduction ht (s := 1) le_rfl
    rw [pow_one] at hu
    exact fibre_iso_of_reduction _ hc hpoint ((NatTrans.isIso_iff_isIso_app _).mp hu A)

/-- Paper: Complete Proposition I.2.3.3.2, p. 66. The dimension of `H^{m+1}(K)` over `k` is at least
`2m − 1`. It is measured by the cardinal rank, which does not presuppose finiteness. -/
theorem line_cohomology_rank (T : ThreeValues projectiveLine) (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m - 1 : ℕ) : Cardinal) ≤ Module.rank F4
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} F4) (m + 1)).obj (lineFibre T)) := by
  let : Field F4 := isField_F4.toField
  let d : ℤ := -(2 * m : ℤ)
  let monomial (i : Fin (2 * m - 1)) :
      Stacks.ProjectiveSpace.Cohomology.negativeLaurentMonomials 1 d :=
    ⟨![ -((i : ℤ) + 1), (i : ℤ) + 1 + d], by
      rw [Stacks.ProjectiveSpace.Cohomology.mem_negativeLaurentMonomials, Fin.sum_univ_two,
        Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hi := i.isLt
      dsimp only [d]
      exact ⟨by ring, by omega, by omega⟩⟩
  have hmonomial : Function.Injective monomial := by
    intro i j hij
    have he := congrArg (fun e : Stacks.ProjectiveSpace.Cohomology.negativeLaurentMonomials 1 d =>
      e.val 0) hij
    simp only [monomial, Matrix.cons_val_zero] at he
    exact Fin.ext (by omega)
  have hd : d < 0 := by dsimp only [d]; omega
  let e := Stacks.ProjectiveSpace.Cohomology.twistCohomologyIsoNegative F4 1 d hd
  let b := Stacks.ProjectiveSpace.Cohomology.negativeTwistPartBasis F4 1 d
  obtain ⟨f, hf⟩ := line_cohomology_injection T m hm
  have hi := (b.linearIndependent.comp monomial hmonomial).map'
    (f.hom.comp e.symm.toLinearEquiv.toLinearMap)
    (LinearMap.ker_eq_bot.mpr (hf.comp e.symm.toLinearEquiv.injective))
  simpa only [Cardinal.mk_fin] using hi.cardinal_le_rank

/-- The cohomology of an object of the derived category vanishes in all large degrees. -/
@[expose] def IsBoundedAbove (K : D) : Prop :=
  ∃ N : ℤ, ∀ n > N, IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) n).obj K)

/-- Paper: Complete Proposition I.2.3.3.2, p. 66. Non-vacuity of `IsBoundedAbove`: the module `ℋ[0]`
has bounded-above cohomology, so the predicate is not constantly false. -/
theorem bounded_witness :
    IsBoundedAbove ((DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      (ModuleCat.of Habiro Habiro)) := by
  refine ⟨0, fun n hn => ?_⟩
  have h := ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Habiro) n).app
    ((HomologicalComplex.single (ModuleCat.{0} Habiro) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of Habiro Habiro)))
  exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ n
    (ne_of_gt hn)) h

section FibreBoundedness

open Pretriangulated CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings

private theorem sw339_40_fibre_unbounded (T : ThreeValues projectiveLine) (L : D)
    (e : sw339_40_extension.obj L ≅ lineFibre T) : ¬ IsBoundedAbove L := by
  rintro ⟨N, hN⟩
  have hL : L.IsLE N := (DerivedCategory.isLE_iff L N).2 hN
  have hExt : (sw339_40_extension.obj L).IsLE N :=
    (derivedExtensionScalarsGeneral.{0, 0, 0} pointF4).maps_t_le L N
  let m := max 1 (N.toNat + 1)
  have hm : 1 ≤ m := le_max_left _ _
  have hmN : N < (m : ℤ) + 1 := by
    have h := le_max_right 1 (N.toNat + 1)
    omega
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} F4) ((m : ℤ) + 1)
  have hz : IsZero (H.obj (lineFibre T)) :=
    (DerivedCategory.isZero_of_isLE (sw339_40_extension.obj L) N _ hmN).of_iso (H.mapIso e).symm
  let : Field F4 := isField_F4.toField
  have hs : Subsingleton (H.obj (lineFibre T)) := ModuleCat.subsingleton_of_isZero hz
  have hzero : Module.rank F4 (H.obj (lineFibre T)) = 0 := rank_subsingleton' _ _
  have hr : ((2 * m - 1 : ℕ) : Cardinal) ≤ Module.rank F4 (H.obj (lineFibre T)) :=
    line_cohomology_rank T m hm
  rw [hzero] at hr
  exact (not_le_of_gt (Nat.cast_pos.mpr (show 0 < 2 * m - 1 by omega))) hr

/-- Paper: Complete Proposition I.2.3.3.2, p. 66. The cohomology of the structure sheaf on the
`q`-crystalline site of `ℙ¹_ℤ` is not bounded above. -/
theorem line_site_unbounded (T : ThreeValues projectiveLine) : ¬ IsBoundedAbove T.site.sections := by
  let f := T.siteToZariski ≫ T.zariskiToEtale
  have hc : cycl 3 ∈ primePowerScalars := by
    simpa only [pow_one] using cycl_mem_primePowerScalars (a := 1) Nat.prime_three le_rfl
  have := siteToZariski_reduction T hc
  have := zariskiToEtale_reduction T hc
  have hf : IsIso ((derivedReduction (algebraMap _ Habiro (cycl 3))).map f) := by
    dsimp only [f]
    rw [Functor.map_comp]
    infer_instance
  have hpoint : pointF4 (algebraMap _ Habiro (cycl 3)) = 0 := by
    rw [pointF4, habiroPoint_algebraMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
  let E := (derivedExtensionScalarsGeneral.{0, 0, 0} pointF4).functor
  have hmap : IsIso (E.map f) := fibre_iso_of_reduction f hc hpoint hf
  exact sw339_40_fibre_unbounded T _ (@asIso _ _ _ _ (E.map f) hmap)


/-- Paper: Complete Proposition I.2.3.3.2, p. 66. The étale hypercohomology `C_ℋ^ét(ℙ¹_ℤ)` is not
bounded above. -/
theorem line_etale_unbounded (T : ThreeValues projectiveLine) : ¬ IsBoundedAbove T.et.sections := by
  exact sw339_40_fibre_unbounded T _ (Iso.refl _)

end FibreBoundedness

end ProjectiveLine

end Masullo.Complete.Globalisation
