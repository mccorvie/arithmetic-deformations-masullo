module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Cohomology_Imports

/-!
# Cohomology of diagram décalage and exact sheafification

Paper: BMS, Lemma 6.4 and the flat change of topos lemma.
Write the cohomology quotient by μ-torsion as the image of multiplication
by μ. Both the epimorphism onto this image and its monomorphism into
ordinary cohomology are natural, including in restriction maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open Masullo.Complete.EInfinity.BEDecalage
attribute [local instance] HasDerivedCategory.standard

section
variable {C D : Type*} [Category* C] [Category* D]

/-- The two natural maps presenting cohomology of décalage as a quotient
and as a subobject of ordinary cohomology. -/
structure CohomologyImage (σ : 𝟭 D ⟶ 𝟭 D) (F G : C ⥤ D) where
  quotient : F ⟶ G
  inclusion : G ⟶ F
  epi (X : C) : Epi (quotient.app X)
  mono (X : C) : Mono (inclusion.app X)
  fac (X : C) : quotient.app X ≫ inclusion.app X = σ.app (F.obj X)

variable {σ : 𝟭 D ⟶ 𝟭 D} {F G : C ⥤ D}

private def identifyImages [Abelian D] {H : C ⥤ D}
    (d : CohomologyImage σ F G) (e : CohomologyImage σ F H) : G ≅ H := by
  have : Epi d.quotient := (NatTrans.epi_iff_epi_app _).mpr d.epi
  have : Epi e.quotient := (NatTrans.epi_iff_epi_app _).mpr e.epi
  have := strongEpi_of_epi d.quotient
  have := strongEpi_of_epi e.quotient
  have : Mono d.inclusion := (NatTrans.mono_iff_mono_app _).mpr d.mono
  have : Mono e.inclusion := (NatTrans.mono_iff_mono_app _).mpr e.mono
  have a : d.quotient ≫ d.inclusion = Functor.whiskerLeft F σ :=
    NatTrans.ext (funext d.fac)
  have b : e.quotient ≫ e.inclusion = Functor.whiskerLeft F σ :=
    NatTrans.ext (funext e.fac)
  exact image.isoStrongEpiMono _ _ a ≪≫ (image.isoStrongEpiMono _ _ b).symm

private theorem identifyImages_quotient [Abelian D] {H : C ⥤ D}
    (d : CohomologyImage σ F G) (e : CohomologyImage σ F H) :
    d.quotient ≫ (identifyImages d e).hom = e.quotient := by
  have : Mono e.inclusion := (NatTrans.mono_iff_mono_app _).mpr e.mono
  rw [← cancel_mono e.inclusion]
  simp only [identifyImages, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    image.isoStrongEpiMono_inv_comp_mono, image.isoStrongEpiMono_hom_comp_ι]
  exact NatTrans.ext (funext fun X => (d.fac X).trans (e.fac X).symm)

private def transport {F' G' : C ⥤ D} (d : CohomologyImage σ F G)
    (a : F' ≅ F) (b : G' ≅ G) : CohomologyImage σ F' G' where
  quotient := a.hom ≫ d.quotient ≫ b.inv
  inclusion := b.hom ≫ d.inclusion ≫ a.inv
  epi X := by have := d.epi X; simp only [NatTrans.comp_app]; infer_instance
  mono X := by have := d.mono X; simp only [NatTrans.comp_app]; infer_instance
  fac X := by
    have h : a.hom.app X ≫ σ.app (F.obj X) = σ.app (F'.obj X) ≫ a.hom.app X :=
      σ.naturality (a.hom.app X)
    simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc (d.quotient.app X), d.fac, ← Category.assoc, h,
      Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _

private def pre {B : Type*} [Category* B] (U : B ⥤ C) (d : CohomologyImage σ F G) :
    CohomologyImage σ (U ⋙ F) (U ⋙ G) where
  quotient := Functor.whiskerLeft U d.quotient
  inclusion := Functor.whiskerLeft U d.inclusion
  epi X := d.epi (U.obj X)
  mono X := d.mono (U.obj X)
  fac X := d.fac (U.obj X)

private def post {B : Type*} [Category* B] (U : D ⥤ B)
    [U.PreservesEpimorphisms] [U.PreservesMonomorphisms] (d : CohomologyImage σ F G)
    (τ : 𝟭 B ⟶ 𝟭 B) (h : ∀ X, U.map (σ.app X) = τ.app (U.obj X)) :
    CohomologyImage τ (F ⋙ U) (G ⋙ U) where
  quotient := Functor.whiskerRight d.quotient U
  inclusion := Functor.whiskerRight d.inclusion U
  epi X := by have := d.epi X; exact U.map_epi _
  mono X := by have := d.mono X; exact U.map_mono _
  fac X := (U.map_comp _ _).symm.trans ((congrArg U.map (d.fac X)).trans (h _))

private theorem leftScalar (L : C ⥤ D) (R : D ⥤ C) (a : L ⊣ R)
    (ρ : 𝟭 C ⟶ 𝟭 C) (τ : 𝟭 D ⟶ 𝟭 D) (h : ∀ Y, R.map (τ.app Y) = ρ.app (R.obj Y))
    (X : C) : L.map (ρ.app X) = τ.app (L.obj X) := by
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h]
  exact (a.unit.naturality (ρ.app X)).symm.trans (ρ.naturality (a.unit.app X)).symm

/-- Any isomorphism on ordinary cohomology induces an isomorphism
on the natural cohomology image. -/
theorem CohomologyImage.isIso_map [Balanced D] (d : CohomologyImage σ F G)
    {X Y : C} (f : X ⟶ Y) (h : IsIso (F.map f)) : IsIso (G.map f) := by
  have := d.epi Y
  have := d.mono X
  have he : Epi (d.quotient.app X ≫ G.map f) := by rw [← d.quotient.naturality]; infer_instance
  have hm : Mono (G.map f ≫ d.inclusion.app Y) := by rw [d.inclusion.naturality]; infer_instance
  have := epi_of_epi (d.quotient.app X) (G.map f)
  have := mono_of_mono (G.map f) (d.inclusion.app Y)
  exact isIso_of_mono_of_epi _

end

section
open HomologicalComplex
universe v
variable {A : Type 1} [CommRing A] (μ : A) (i : ℤ)

/-- Scalar multiplication on modules. -/
@[expose] def moduleScalar : 𝟭 (ModuleCat.{1} A) ⟶ 𝟭 (ModuleCat.{1} A) where
  app M := ModuleCat.ofHom (μ • (LinearMap.id : M →ₗ[A] M))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun z => (map_smul f.hom μ z).symm)

/-- Scalar multiplication on a diagram, computed at each object. -/
@[expose] def diagramScalar (S : Type 1) [Category.{v} S] :
    𝟭 (S ⥤ ModuleCat.{1} A) ⟶ 𝟭 (S ⥤ ModuleCat.{1} A) where
  app F := Functor.whiskerLeft F (moduleScalar μ)
  naturality _ _ f := NatTrans.ext (funext fun s => (moduleScalar μ).naturality (f.app s))

/-- Scalar multiplication on sheaves of modules. -/
@[expose] def sheafScalar {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) :
    𝟭 (Sheaf J (ModuleCat.{1} A)) ⟶ 𝟭 (Sheaf J (ModuleCat.{1} A)) where
  app F := ⟨(diagramScalar μ _).app F.obj⟩
  naturality _ _ f := Sheaf.hom_ext ((diagramScalar μ _).naturality f.hom)

private def quotientMap :
    homologyFunctor (ModuleCat.{1} A) (.up ℤ) i ⟶
      etaComplex μ ⋙ homologyFunctor (ModuleCat.{1} A) (.up ℤ) i where
  app K := ModuleCat.ofHom (onCohomology μ K i)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (onCohomology_natural μ f i x).symm)

private theorem quotient_epi (K : CochainComplex (ModuleCat.{1} A) ℤ) : Epi ((quotientMap μ i).app K) :=
  (ModuleCat.epi_iff_surjective _).mpr (onCohomology_surjective μ K i)

private def includeMap (K : CochainComplex (ModuleCat.{1} A) ℤ) :
    (etaObj μ K).homology i →ₗ[A] K.homology i :=
  LinearMap.liftOfSurjective (onCohomology_surjective μ K i)
    ⟨μ • (LinearMap.id : K.homology i →ₗ[A] K.homology i), by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
      exact (onCohomology_zero_iff μ K i z).mp hz⟩

private theorem include_apply (K : CochainComplex (ModuleCat.{1} A) ℤ) (z : K.homology i) :
    includeMap μ i K (onCohomology μ K i z) = μ • z :=
  LinearMap.equivOfSurjective_apply _ _

private def inclusionMap :
    etaComplex μ ⋙ homologyFunctor (ModuleCat.{1} A) (.up ℤ) i ⟶
      homologyFunctor (ModuleCat.{1} A) (.up ℤ) i where
  app K := ModuleCat.ofHom (includeMap μ i K)
  naturality K L f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := onCohomology_surjective μ K i x
    change includeMap μ i L ((homologyMap ((etaComplex μ).map f) i).hom _) =
      (homologyMap f i).hom (includeMap μ i K _)
    rw [onCohomology_natural, include_apply, include_apply, map_smul]

private theorem inclusion_mono (K : CochainComplex (ModuleCat.{1} A) ℤ) :
    Mono ((inclusionMap μ i).app K) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero (includeMap μ i K)).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := onCohomology_surjective μ K i x
  rw [include_apply] at hx
  exact (onCohomology_zero_iff μ K i z).mpr hx

private def complexImage :
    CohomologyImage (moduleScalar μ) (homologyFunctor (ModuleCat.{1} A) (.up ℤ) i)
      (leta μ ⋙ homologyFunctor (ModuleCat.{1} A) (.up ℤ) i) := by
  let t := Functor.whiskerRight (comparison μ) (homologyFunctor (ModuleCat.{1} A) (.up ℤ) i)
  have : IsIso t := (NatTrans.isIso_iff_isIso_app _).mpr fun K =>
    (quasiIsoAt_iff_isIso_homologyMap _ i).mp ((quasiIso_iff _).mp (comparison_quasiIso μ K) i)
  exact transport ⟨quotientMap μ i, inclusionMap μ i, quotient_epi μ i, inclusion_mono μ i,
    fun K => ModuleCat.hom_ext (LinearMap.ext (include_apply μ i K))⟩
    (Iso.refl _) (asIso t)

end

section
open HomologicalComplex
variable (S : Type 1) [SmallCategory S] {A : Type 1} [CommRing A] (μ : A) (i : ℤ)

private def pointwise (K : CochainComplex (S ⥤ ModuleCat.{1} A) ℤ) :
    K.asFunctor ⋙ (homologyFunctor (ModuleCat.{1} A) (.up ℤ) i) ≅ K.homology i := by
  refine NatIso.ofComponents (fun s => (K.sc i).mapHomologyIso ((evaluation S (ModuleCat.{1} A)).obj s)) ?_
  intro s t f
  have h := (K.sc i).homologyMap_mapNatTrans ((evaluation S (ModuleCat.{1} A)).map f)
  have h' := congrArg (fun a => a ≫ ((K.sc i).mapHomologyIso ((evaluation S (ModuleCat.{1} A)).obj t)).hom) h
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  exact h'

private def diagramIso :
    complexOfFunctorsToFunctorToComplex ⋙
        (Functor.whiskeringRight S _ _).obj (homologyFunctor (ModuleCat.{1} A) (.up ℤ) i) ≅
      homologyFunctor (S ⥤ ModuleCat.{1} A) (.up ℤ) i := by
  refine NatIso.ofComponents (fun K => pointwise S i K) ?_
  intro K L f
  apply NatTrans.ext
  funext s
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (S ⥤ ModuleCat.{1} A) (.up ℤ) i).map f) ((evaluation S (ModuleCat.{1} A)).obj s)

private def indexImage {C : Type*} [Category* C] {F G : C ⥤ ModuleCat.{1} A}
    (d : CohomologyImage (moduleScalar μ) F G) :
    CohomologyImage (diagramScalar μ S) ((Functor.whiskeringRight S _ _).obj F)
      ((Functor.whiskeringRight S _ _).obj G) where
  quotient := (Functor.whiskeringRight S _ _).map d.quotient
  inclusion := (Functor.whiskeringRight S _ _).map d.inclusion
  epi K := by
    apply NatTrans.epi_iff_epi_app _ |>.mpr
    exact fun s => d.epi (K.obj s)
  mono K := by
    apply NatTrans.mono_iff_mono_app _ |>.mpr
    exact fun s => d.mono (K.obj s)
  fac K := NatTrans.ext (funext fun s => d.fac (K.obj s))

private def diagramImage :
    CohomologyImage (diagramScalar μ S) (homologyFunctor (S ⥤ ModuleCat.{1} A) (.up ℤ) i)
      (etaDiagram S μ ⋙ homologyFunctor (S ⥤ ModuleCat.{1} A) (.up ℤ) i) :=
  transport (pre complexOfFunctorsToFunctorToComplex (indexImage S μ (complexImage μ i)))
    (diagramIso S i).symm (Functor.isoWhiskerLeft (etaDiagram S μ) (diagramIso S i).symm)

end

section
open DerivedCategory
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian E]

private def descend (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {σ : 𝟭 E ⟶ 𝟭 E} (F G : D ⥤ E) (d : CohomologyImage σ (L ⋙ F) (L ⋙ G)) : CohomologyImage σ F G := by
  let V := (Functor.whiskeringLeft C D E).obj L
  have : V.Full := Localization.full_whiskeringLeft L W E
  have : V.Faithful := Localization.faithful_whiskeringLeft L W E
  refine ⟨V.preimage d.quotient, V.preimage d.inclusion, ?_, ?_, ?_⟩
  · refine (NatTrans.epi_iff_epi_app _).mp (V.epi_of_epi_map ?_)
    rw [V.map_preimage]
    exact (NatTrans.epi_iff_epi_app _).mpr d.epi
  · refine (NatTrans.mono_iff_mono_app _).mp (V.mono_of_mono_map ?_)
    rw [V.map_preimage]
    exact (NatTrans.mono_iff_mono_app _).mpr d.mono
  · have e : V.preimage d.quotient ≫ V.preimage d.inclusion = Functor.whiskerLeft F σ := by
      apply V.map_injective
      rw [V.map_comp, V.map_preimage, V.map_preimage]
      exact NatTrans.ext (funext fun K => d.fac K)
    exact fun K => NatTrans.congr_app e K

variable (S : Type 1) [SmallCategory S] {A : Type 1} [CommRing A] (μ : A) (i : ℤ)

/-- The natural quotient and inclusion on cohomology descend through
localization at quasi-isomorphisms. -/
def derivedEtaImage :
    CohomologyImage (diagramScalar μ S) (homologyFunctor (S ⥤ ModuleCat.{1} A) i)
      (derivedEtaDiagram S μ ⋙ homologyFunctor (S ⥤ ModuleCat.{1} A) i) := by
  let e := homologyFunctorFactors (S ⥤ ModuleCat.{1} A) i
  let b := Localization.fac _ (etaDiagram_inverts S μ) Q
  refine descend Q (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ)) _ _ ?_
  exact transport (diagramImage S μ i) e ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight b _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e)

end

section
open DerivedCategory Stacks.DerivedFunctor Stacks.Cohomology.SiteCohomologyPresheaf

private def exactRetract {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M]
    [Abelian N] [IsGrothendieckAbelian.{1} M] (F : M ⥤ N) (V : N ⥤ M)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : F ⋙ V ≅ 𝟭 M) :
    totalRightDerived F ⋙ V.mapDerivedCategory ≅ 𝟭 _ := by
  let W := HomotopyCategory.quasiIso M (.up ℤ)
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  have := Functor.isRightDerivedFunctor_of_inverts W _ (𝟭 M).mapDerivedCategoryFactorsh
  refine Iso.trans ?_ (Functor.mapDerivedCategoryIdIso M)
  refine Functor.rightDerivedNatIso _ _
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (𝟭 M).mapDerivedCategoryFactorsh.inv W ?_
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso e (.up ℤ)) Qh

variable (C : Type 1) [Category.{0} C] (A : Type 1) [CommRing A] (μ : A) (i : ℤ)

/-- The quotient and inclusion on cohomology of presheaf décalage, after
returning from the small indexing category. -/
def presheafEtaImage :
    CohomologyImage (diagramScalar μ Cᵒᵖ) (homologyFunctor (Cᵒᵖ ⥤ ModuleCat.{1} A) i)
      (presheafEta C A μ ⋙ homologyFunctor (Cᵒᵖ ⥤ ModuleCat.{1} A) i) := by
  let S := AsSmall.{1} Cᵒᵖ
  let L := (Functor.whiskeringLeft S Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let R := (Functor.whiskeringLeft Cᵒᵖ S (ModuleCat.{1} A)).obj AsSmall.up
  let a := pre L.mapDerivedCategory (post R (derivedEtaImage S μ i)
    (diagramScalar μ Cᵒᵖ) (fun _ => rfl))
  exact transport a (Functor.isoWhiskerRight (L.mapDerivedCategoryHomologyIso i) R).symm
    (Functor.isoWhiskerLeft L.mapDerivedCategory (Functor.isoWhiskerLeft (derivedEtaDiagram S μ)
      (R.mapDerivedCategoryHomologyIso i)))

variable {C} (J : GrothendieckTopology C)

local instance cohomologySheafGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

private theorem sheafifyScalar :
    ∀ X, (presheafToSheaf J (ModuleCat.{1} A)).map ((diagramScalar μ Cᵒᵖ).app X) =
      (sheafScalar μ J).app ((presheafToSheaf J _).obj X) :=
  leftScalar _ _ (sheafificationAdjunction J _) _ _ (fun _ => rfl)

/-- Presheaf décalage preserves all morphisms inverted by exact
sheafification, including maps which are only locally quasi-isomorphisms. -/
theorem presheafEta_localIso {X Y : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)} (f : X ⟶ Y)
    (h : IsIso ((presheafToSheaf J _).mapDerivedCategory.map f)) :
    IsIso ((presheafToSheaf J _).mapDerivedCategory.map ((presheafEta C A μ).map f)) := by
  let F := presheafToSheaf J (ModuleCat.{1} A)
  apply (F.isIso_mapDerivedCategory_map_iff _).mpr
  exact fun n => (post F (presheafEtaImage C A μ n)
    (sheafScalar μ J) (sheafifyScalar A μ J)).isIso_map f
    ((F.isIso_mapDerivedCategory_map_iff f).mp h n)

/-- The quotient and inclusion for sheaf décalage on the unbounded
derived category. Sheafification preserves both maps by exactness. -/
def sheafifiedEtaImage :
    CohomologyImage (sheafScalar μ J) (homologyFunctor (Sheaf J (ModuleCat.{1} A)) i)
      (sheafifiedEta J A μ ⋙ homologyFunctor (Sheaf J (ModuleCat.{1} A)) i) := by
  let F := presheafToSheaf J (ModuleCat.{1} A)
  let U := sheafToPresheaf J (ModuleCat.{1} A)
  let S := totalRightDerived U
  let H := homologyFunctor (Sheaf J (ModuleCat.{1} A)) i
  let d := pre S (post F (presheafEtaImage C A μ i)
    (sheafScalar μ J) (sheafifyScalar A μ J))
  let e := exactRetract U F (asIso (sheafificationAdjunction J (ModuleCat.{1} A)).counit)
  let a := F.mapDerivedCategoryHomologyIso i
  exact transport d ((Functor.isoWhiskerRight e.symm H) ≪≫ Functor.isoWhiskerLeft S a)
    (Functor.isoWhiskerLeft (S ⋙ presheafEta C A μ) a)

end

section
open DerivedCategory
variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
    (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (μ : A) (u : C ⥤ B)
    [u.IsContinuous J K] [RepresentablyFlat u]

/-- Exactness identifies cohomology of inverse image with inverse image
of cohomology, naturally in the input complex. -/
def pullHomologyIso (i : ℤ) :
    derivedPull J K A u ⋙ homologyFunctor (Sheaf K (ModuleCat.{1} A)) i ≅
      homologyFunctor (Sheaf J (ModuleCat.{1} A)) i ⋙ u.sheafPullback (ModuleCat.{1} A) J K := by
  have := inverseImageLex J K A u
  have := (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).isLeftAdjoint
  have : (u.sheafPullback (ModuleCat.{1} A) J K).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.isoWhiskerRight (derivedPullExactIso J K A u) _ ≪≫
    (u.sheafPullback (ModuleCat.{1} A) J K).mapDerivedCategoryHomologyIso i

/-- Cohomology of the inverse image of décalage as a quotient and
subobject of the cohomology of the inverse image. -/
def pullEtaImage (i : ℤ) :
    CohomologyImage (sheafScalar μ K) (derivedPull J K A u ⋙ homologyFunctor (Sheaf K (ModuleCat.{1} A)) i)
      ((sheafifiedEta J A μ ⋙ derivedPull J K A u) ⋙
        homologyFunctor (Sheaf K (ModuleCat.{1} A)) i) := by
  have := inverseImageLex J K A u
  have := (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).isLeftAdjoint
  let e := pullHomologyIso J K A u i
  exact transport (post (u.sheafPullback (ModuleCat.{1} A) J K) (sheafifiedEtaImage A μ i J)
    (sheafScalar μ K) (leftScalar _ _ (u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K)
      _ _ (fun _ => rfl)))
    e (Functor.isoWhiskerLeft (sheafifiedEta J A μ) e)

/-- Paper: BMS, flat change of topos. The two orders of décalage and
inverse image have canonically isomorphic cohomology sheaves. -/
def etaPullCohomologyIso (i : ℤ) :
    (sheafifiedEta J A μ ⋙ derivedPull J K A u) ⋙ homologyFunctor (Sheaf K (ModuleCat.{1} A)) i ≅
    (derivedPull J K A u ⋙ sheafifiedEta K A μ) ⋙ homologyFunctor (Sheaf K (ModuleCat.{1} A)) i :=
  identifyImages (pullEtaImage J K A μ u i)
    (pre (derivedPull J K A u) (sheafifiedEtaImage A μ i K))

/-- The canonical cohomology isomorphism respects the quotient projections. -/
theorem etaPullCohomologyIso_quotient (i : ℤ) (M : DerivedCategory (Sheaf J (ModuleCat.{1} A))) :
    (pullEtaImage J K A μ u i).quotient.app M ≫ (etaPullCohomologyIso J K A μ u i).hom.app M =
      (sheafifiedEtaImage A μ i K).quotient.app ((derivedPull J K A u).obj M) :=
  NatTrans.congr_app (identifyImages_quotient (pullEtaImage J K A μ u i)
    (pre (derivedPull J K A u) (sheafifiedEtaImage A μ i K))) M

/-- To identify the given comparison it suffices to compute its action
on the quotient projections. -/
theorem sheafifiedEtaPull_isIso_of_cohomology
    (hq : ∀ i M, (pullEtaImage J K A μ u i).quotient.app M ≫
      (homologyFunctor (Sheaf K (ModuleCat.{1} A)) i).map ((sheafifiedEtaPull J K A μ u).app M) =
        (sheafifiedEtaImage A μ i K).quotient.app ((derivedPull J K A u).obj M)) :
    IsIso (sheafifiedEtaPull J K A μ u) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun M => (DerivedCategory.isIso_iff _ _).mpr ?_
  intro i
  have := (pullEtaImage J K A μ u i).epi M
  have e := (cancel_epi _).mp ((hq i M).trans (etaPullCohomologyIso_quotient J K A μ u i M).symm)
  rw [e]
  infer_instance

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
