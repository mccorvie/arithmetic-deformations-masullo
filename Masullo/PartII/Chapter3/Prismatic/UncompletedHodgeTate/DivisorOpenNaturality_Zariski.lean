module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Sheaves
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.ZariskiRestriction
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Homology.QuasiIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleZariskiCohomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.FilteredColimits.GlobalCohomologyOnALargeSite
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.LeftKanExtensionExactness
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Cotangent.ExtendedMooreBaseChange
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DenseBasis

/-! # Zariski sheaves on a smooth scheme

Complete, Part II, §II.3.1.3, p. 176. The comparison of the two descriptions of the cohomology of
differential forms is made with sheaves of modules on the Zariski site. Affine open subsets detect
quasi-isomorphisms, direct image and restriction from the étale site preserve injectives, and global
sections are the limit of the sections over affine open subsets.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.Complete.UncompletedCrystalline

section AffineBasis

variable (Y : Scheme.{0})

private def affineOpenInclusion : Y.affineOpens ⥤ Y.Opens :=
  Monotone.functor (f := fun U : Y.affineOpens => U.val) fun _ _ h => h

private instance affineOpenInclusion_full : (affineOpenInclusion Y).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩

private instance affineOpenInclusion_faithful : (affineOpenInclusion Y).Faithful where
  map_injective _ := Subsingleton.elim _ _

private instance affineOpenInclusion_coverDense :
    (affineOpenInclusion Y).IsCoverDense (Opens.grothendieckTopology Y) where
  is_cover U := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, rfl⟩, hxV⟩

private def affineOpenTopology : GrothendieckTopology Y.affineOpens :=
  (affineOpenInclusion Y).inducedTopology (Opens.grothendieckTopology Y)

private instance affineOpenInclusion_dense :
    (affineOpenInclusion Y).IsDenseSubsite (affineOpenTopology Y)
      (Opens.grothendieckTopology Y) := by
  unfold affineOpenTopology
  infer_instance

end AffineBasis

private theorem equivalence_injectives {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) : E.functor.PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms E.symm.toAdjunction

section Sections

variable (Y : Scheme.{0}) (R : Type) [CommRing R]
local notation "V" => (ModuleCat R : Type 1)
local notation "K" => Y.smallEtaleTopology
local notation "L" => Opens.grothendieckTopology Y
local notation "J" => affineOpenTopology Y

/-- Paper: Complete §II.3.1.3, p. 176. The sections of a Zariski sheaf over the affine open
subsets. -/
@[expose] def affineOpenSections : Sheaf L V ⥤ ((Y.affineOpens)ᵒᵈ ⥤ V) where
  obj S :=
    { obj := fun U => S.obj.obj (op (OrderDual.ofDual U).val)
      map := fun f => S.obj.map (homOfLE (leOfHom f)).op
      map_id := fun _ => S.obj.map_id _
      map_comp := fun _ _ => S.obj.map_comp _ _ }
  map f :=
    { app := fun U => f.hom.app (op (OrderDual.ofDual U).val)
      naturality := fun _ _ u => f.hom.naturality _ }

private def basisSheaf : Sheaf L V ⥤ Sheaf J V :=
  (affineOpenInclusion Y).sheafPushforwardContinuous V J L

private instance basisSheaf_equivalence : (basisSheaf Y R).IsEquivalence := by
  unfold basisSheaf
  infer_instance

private def affineOpenSectionsIso : affineOpenSections Y R ≅ basisSheaf Y R ⋙ sheafToPresheaf J V ⋙
    (Functor.whiskeringLeft _ _ V).obj (orderDualEquivalence Y.affineOpens).functor :=
  Iso.refl _

/-- Paper: Complete §II.3.1.3, p. 176. Sections over affine open subsets are left exact. -/
instance instAffineOpenSectionsLimits : PreservesFiniteLimits (affineOpenSections Y R) :=
  preservesFiniteLimits_of_natIso (affineOpenSectionsIso Y R).symm

/-- Paper: Complete §II.3.1.3, p. 176. Sections over affine open subsets are additive. -/
instance instAffineOpenSectionsAdditive : (affineOpenSections Y R).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Paper: Complete §II.3.1.3, p. 176. The sections of an injective sheaf over the affine open
subsets form an injective diagram. -/
instance instAffineOpenSectionsInjectives : (affineOpenSections Y R).PreservesInjectiveObjects := by
  have : (basisSheaf Y R).PreservesInjectiveObjects :=
    equivalence_injectives (basisSheaf Y R).asEquivalence
  have : (sheafToPresheaf J V).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction J V)
  let e := orderDualEquivalence Y.affineOpens
  have : ((Functor.whiskeringLeft _ _ V).obj e.functor).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (e.toAdjunction.whiskerLeft V)
  change (basisSheaf Y R ⋙ sheafToPresheaf J V ⋙
    (Functor.whiskeringLeft _ _ V).obj e.functor).PreservesInjectiveObjects
  infer_instance

/-- Paper: Complete §II.3.1.3, p. 176. Sections of a Zariski sheaf over the whole scheme. -/
@[expose] def zariskiGlobal : Sheaf L V ⥤ V :=
  sheafToPresheaf L V ⋙ (evaluation _ V).obj (op ⊤)

/-- Paper: Complete §II.3.1.3, p. 176. Global sections are additive. -/
instance instZariskiGlobalAdditive : (zariskiGlobal Y R).Additive := ⟨by intros; rfl⟩

private def zariskiGlobalIso : zariskiGlobal Y R ≅ affineOpenSections Y R ⋙ lim :=
  let W := (orderDualEquivalence Y.affineOpens).functor
  let e := Stacks.Cohomology.ColimitsOfCohomology.denseSubsite_globalSectionsIso J L
    (affineOpenInclusion Y) V
  (Sheaf.ΓNatIsoSheafSections L V isTerminalTop).symm ≪≫ e.symm ≪≫
    Functor.isoWhiskerLeft (basisSheaf Y R) (Sheaf.ΓNatIsoLim J V ≪≫
      Functor.isoWhiskerLeft (sheafToPresheaf J V) (Functor.Initial.limIso W).symm)

private theorem opensRestriction_injective :
    ((opensToEtale Y).sheafPushforwardContinuous V L K).PreservesInjectiveObjects := by
  let u := opensToEtale Y
  have : PreservesFiniteLimits (u.op.lan : (Y.Opensᵒᵖ ⥤ V) ⥤ Y.Etaleᵒᵖ ⥤ V) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro I _ _
    apply preservesLimitsOfShape_of_evaluation _ I
    intro W
    have : IsFiltered (CostructuredArrow u.op W) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence u W.unop)
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit V u.op W).symm
  have : PreservesFiniteLimits (u.sheafPullback V L K) := inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (u.sheafAdjunctionContinuous V L K)

/-- Paper: Complete §II.3.1.3, p. 176. Affine open subsets detect quasi-isomorphisms of Zariski
sheaves. -/
theorem quasiIso_of_affineOpens {P Q : CochainComplex (Sheaf L V) ℕ} (φ : P ⟶ Q)
    (h : ∀ U : (Y.affineOpens)ᵒᵈ, QuasiIso
      (((affineOpenSections Y R ⋙ (evaluation _ V).obj U).mapHomologicalComplex (.up ℕ)).map φ)) :
    QuasiIso φ := by
  let T := affineOpenSections Y R
  let e := orderDualEquivalence Y.affineOpens
  have h₁ : QuasiIso ((T.mapHomologicalComplex (.up ℕ)).map φ) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr h
  let E := (Functor.whiskeringLeft _ _ V).obj e.inverse ⋙ presheafToSheaf J V
  have : E.Additive := Functor.additive_of_preserves_binary_products _
  have h₂ : QuasiIso ((E.mapHomologicalComplex (.up ℕ)).map
    ((T.mapHomologicalComplex (.up ℕ)).map φ)) := HomologicalComplex.quasiIso_map_of_preservesHomology _ E
  let a : T ⋙ E ≅ basisSheaf Y R :=
    Functor.isoWhiskerLeft (basisSheaf Y R) (asIso (sheafificationAdjunction J V).counit) ≪≫
      Functor.rightUnitor _
  have : (basisSheaf Y R).Additive := Functor.additive_of_iso a
  have h₃ : QuasiIso (((basisSheaf Y R).mapHomologicalComplex (.up ℕ)).map φ) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      ((NatIso.mapHomologicalComplex a (.up ℕ)).app P)
      ((NatIso.mapHomologicalComplex a (.up ℕ)).app Q)
      ((NatIso.mapHomologicalComplex a (.up ℕ)).hom.naturality φ).symm)).mp h₂
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ (basisSheaf Y R)).mp h₃

end Sections

section Acyclic

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Paper: Complete §II.3.1.3, p. 176. A quasi-isomorphism between complexes with acyclic terms is
preserved by an additive functor. -/
theorem quasiIso_of_acyclic {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] {P Q : CochainComplex C ℕ} (φ : P ⟶ Q) [QuasiIso φ]
    (hP : ∀ a, F.rightAcyclic (P.X a)) (hQ : ∀ a, F.rightAcyclic (Q.X a)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map φ) := by
  let u := ComplexShape.embeddingUpNat
  have hx {P : CochainComplex C ℕ} (hP : ∀ a, F.rightAcyclic (P.X a)) (n : ℤ) :
      F.rightAcyclic ((P.extend u).X n) := by
    by_cases hn : 0 ≤ n
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact F.rightAcyclic.prop_of_iso (P.extendXIso u (i := a) rfl).symm (hP a)
    · have := (CochainComplex.isZero_of_isStrictlyGE (P.extend u) 0 n (lt_of_not_ge hn)).injective
      exact F.rightAcyclic_of_injective _
  have h := F.quasiIso_mapHomologicalComplex_of_rightAcyclic (HomologicalComplex.extendMap φ u)
    ⟨0, inferInstance⟩ ⟨0, inferInstance⟩ (hx hP) (hx hQ)
  have hn := HomologicalComplex.mapHomologicalComplexExtendIso_hom_naturality F P φ u
  have h' : QuasiIso (HomologicalComplex.extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) u) := by
    rw [← quasiIso_iff_comp_right _ (HomologicalComplex.mapHomologicalComplexExtendIso F Q u).hom, hn]
    infer_instance
  exact (HomologicalComplex.quasiIso_extendMap_iff _ u).mp h'

variable (Y : Scheme.{0}) (R : Type) [CommRing R]
local notation "V" => (ModuleCat R : Type 1)
local notation "L" => Opens.grothendieckTopology Y

/-- Paper: Complete §II.3.1.3, p. 176. A quasi-isomorphism of complexes of Zariski sheaves with
acyclic terms induces a quasi-isomorphism on global sections. -/
theorem quasiIso_zariskiGlobal {P Q : CochainComplex (Sheaf L V) ℕ} (φ : P ⟶ Q)
    (h : ∀ U : (Y.affineOpens)ᵒᵈ, QuasiIso
      (((affineOpenSections Y R ⋙ (evaluation _ V).obj U).mapHomologicalComplex (.up ℕ)).map φ))
    (hP : ∀ a, lim.rightAcyclic ((affineOpenSections Y R).obj (P.X a)))
    (hQ : ∀ a, Injective (Q.X a)) :
    QuasiIso (((zariskiGlobal Y R).mapHomologicalComplex (.up ℕ)).map φ) := by
  let T := affineOpenSections Y R
  have h₁ : QuasiIso ((T.mapHomologicalComplex (.up ℕ)).map φ) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr h
  have h₂ := quasiIso_of_acyclic lim ((T.mapHomologicalComplex (.up ℕ)).map φ) hP (fun a => by
    have := hQ a
    have : Injective (T.obj (Q.X a)) := T.injective_obj_of_injective this
    exact lim.rightAcyclic_of_injective (T.obj (Q.X a)))
  let a : T ⋙ lim ≅ zariskiGlobal Y R := (zariskiGlobalIso Y R).symm
  have : (T ⋙ lim).Additive := inferInstance
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((NatIso.mapHomologicalComplex a (.up ℕ)).app P)
    ((NatIso.mapHomologicalComplex a (.up ℕ)).app Q)
    ((NatIso.mapHomologicalComplex a (.up ℕ)).hom.naturality φ).symm)).mp h₂

end Acyclic

section Push

variable {Y X : Scheme.{0}} (f : Y ⟶ X) (R : Type) [CommRing R]
local notation "V" => (ModuleCat R : Type 1)

/-- Paper: Complete §II.3.1.3, p. 176. Direct image of Zariski sheaves. -/
@[expose] def zariskiPush : Sheaf (Opens.grothendieckTopology Y) V ⥤
    Sheaf (Opens.grothendieckTopology X) V :=
  TopCat.Sheaf.pushforward V f.base

/-- Paper: Complete §II.3.1.3, p. 176. Direct image is additive. -/
instance instZariskiPushAdditive : (zariskiPush f R).Additive := ⟨by intros; rfl⟩

/-- Paper: Complete §II.3.1.3, p. 176. Direct image preserves injective sheaves. -/
instance instZariskiPushInjectives : (zariskiPush f R).PreservesInjectiveObjects := by
  have : PreservesFiniteLimits (TopCat.Sheaf.pullback V f.base) := by
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction V f.base)

end Push

section Restrict

variable {k : Type} [CommRing k] (X : (smoothOver k).FullSubcategory)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver k)

/-- Paper: Complete §II.3.1.3, p. 176. The open subschemes of a smooth scheme. -/
@[expose] def openPiece : X.obj.left.Opens ⥤ Sm := opensToEtale X.obj.left ⋙ forget X

/-- Paper: Complete §II.3.1.3, p. 176. The inclusion of an open subscheme. -/
@[expose] def openIncl (U : X.obj.left.Opens) : (openPiece X).obj U ⟶ X :=
  ObjectProperty.homMk (Over.homMk U.ι)

/-- Paper: Complete §II.3.1.3, p. 176. Maps to an open subscheme are determined by their composite with
the inclusion. -/
theorem openIncl_mono {Z : Sm} {U : X.obj.left.Opens} {a b : Z ⟶ (openPiece X).obj U}
    (h : a ≫ openIncl X U = b ≫ openIncl X U) : a = b := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact (cancel_mono U.ι).mp (congrArg (fun z => z.hom.left) h)

/-- Paper: Complete §II.3.1.3, p. 176. Inclusions of open subschemes are compatible. -/
theorem openIncl_naturality {U W : X.obj.left.Opens} (i : U ⟶ W) :
    (openPiece X).map i ≫ openIncl X W = openIncl X U := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact X.obj.left.homOfLE_ι i.le

/-- Paper: Complete §II.3.1.3, p. 176. The whole scheme as an open subscheme. -/
instance instOpenInclTopIsIso : IsIso (openIncl X ⊤) := by
  have h : IsIso (openIncl X ⊤).hom.left := (Scheme.topIso X.obj.left).isIso_hom
  have : IsIso ((Over.forget _).map ((smoothOver k).ι.map (openIncl X ⊤))) := h
  have : IsIso ((smoothOver k).ι.map (openIncl X ⊤)) := isIso_of_reflects_iso _ (Over.forget _)
  exact isIso_of_reflects_iso _ (smoothOver k).ι

variable {X} {Y : (smoothOver k).FullSubcategory} (f : Y ⟶ X)

/-- Paper: Complete §II.3.1.3, p. 176. The restriction of a morphism to open subschemes. -/
@[expose] def openMap {U : X.obj.left.Opens} {W : Y.obj.left.Opens} (h : W ≤ f.hom.left ⁻¹ᵁ U) :
    (openPiece Y).obj W ⟶ (openPiece X).obj U :=
  ObjectProperty.homMk (Over.homMk (f.hom.left.resLE U W h) (by
    change f.hom.left.resLE U W h ≫ U.ι ≫ X.obj.hom = W.ι ≫ Y.obj.hom
    rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w f.hom]))

/-- Paper: Complete §II.3.1.3, p. 176. The restriction of a morphism commutes with inclusions. -/
theorem openMap_incl {U : X.obj.left.Opens} {W : Y.obj.left.Opens} (h : W ≤ f.hom.left ⁻¹ᵁ U) :
    openMap f h ≫ openIncl X U = openIncl Y W ≫ f := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact Scheme.Hom.resLE_comp_ι _ _

/-- Paper: Complete §II.3.1.3, p. 176. Restrictions of a morphism to smaller open subschemes agree. -/
theorem openMap_naturality {U U' : X.obj.left.Opens} {W W' : Y.obj.left.Opens} (i : U' ⟶ U)
    (i' : W' ⟶ W) (h : W ≤ f.hom.left ⁻¹ᵁ U) (h' : W' ≤ f.hom.left ⁻¹ᵁ U') :
    openMap f h' ≫ (openPiece X).map i = (openPiece Y).map i' ≫ openMap f h := by
  apply openIncl_mono
  rw [Category.assoc, Category.assoc, openIncl_naturality, openMap_incl, openMap_incl,
    ← Category.assoc, openIncl_naturality]

variable (X) (R : Type) [CommRing R]
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k

/-- Paper: Complete §II.3.1.3, p. 176. The restriction to the Zariski site of `X` of a sheaf on all
smooth schemes. -/
@[expose] def openRestrict : Sheaf J V ⥤ Sheaf (Opens.grothendieckTopology X.obj.left) V where
  obj S := ⟨(openPiece X).op ⋙ S.obj, by
    have := forget_continuous X
    exact (((forget X).sheafPushforwardContinuous V X.obj.left.smallEtaleTopology J ⋙
      (opensToEtale X.obj.left).sheafPushforwardContinuous V _ _).obj S).property⟩
  map a := ⟨Functor.whiskerLeft (openPiece X).op a.hom⟩

/-- Paper: Complete §II.3.1.3, p. 176. Restriction to the Zariski site is additive. -/
instance instOpenRestrictAdditive : (openRestrict X R).Additive := ⟨by intros; rfl⟩

private theorem basis_small : EssentiallySmall.{0} (smoothAlgebras k).FullSubcategoryᵒᵖ := by
  have := smoothAlgebras_essentiallySmall k
  infer_instance

/-- Paper: Complete §II.3.1.3, p. 176. Restriction to the Zariski site preserves injective
sheaves. -/
instance instOpenRestrictInjectives : (openRestrict X R).PreservesInjectiveObjects := by
  have := forget_continuous X
  have := basis_small (k := k)
  have : (smoothSpec k).Full := (smoothSpec_fullyFaithful k).full
  have : (smoothSpec k).Faithful := (smoothSpec_fullyFaithful k).faithful
  have := smoothSpec_dense k
  constructor
  intro I hi
  let P := (forget X).sheafPushforwardContinuous V X.obj.left.smallEtaleTopology J
  have hP : Injective (P.obj I) := by
    apply (sheafToPresheaf X.obj.left.smallEtaleTopology V).injective_of_map_injective
    let E := ModuleCat.uliftFunctor.{1,0} R
    apply ((Functor.whiskeringRight _ _ _).obj E).injective_of_map_injective
    have h := AffineRestriction.dense_local (smoothSpec k) J E I hi
    exact AffineRestriction.restrict_injective (forget X).op (forget_exactIndex X) _ h.injective_full
  have := opensRestriction_injective X.obj.left R
  exact ((opensToEtale X.obj.left).sheafPushforwardContinuous V
    (Opens.grothendieckTopology X.obj.left) _).injective_obj_of_injective hP

/-- Paper: Complete §II.3.1.3, p. 176. Global sections of the restriction are the sections over
`X`. -/
@[expose] def openRestrictGlobal : sectionsAt X R ≅ openRestrict X R ⋙ zariskiGlobal X.obj.left R :=
  NatIso.ofComponents (fun S => S.obj.mapIso (asIso (openIncl X ⊤)).op)
    (fun a => (a.hom.naturality (openIncl X ⊤).op).symm)

variable {X}

/-- Paper: Complete §II.3.1.3, p. 176. Pullback along `f` of the sections of a sheaf on all smooth
schemes. -/
@[expose] def openRestrictMap : openRestrict X R ⟶ openRestrict Y R ⋙ zariskiPush f.hom.left R where
  app S := ⟨{
    app := fun U => S.obj.map (openMap f (le_refl (f.hom.left ⁻¹ᵁ U.unop))).op
    naturality := fun _ _ i => (S.obj.map_comp _ _).symm.trans
      ((congrArg S.obj.map (congrArg Quiver.Hom.op (openMap_naturality f i.unop
        ((Opens.map f.hom.left.base).map i.unop) _ _))).trans (S.obj.map_comp _ _)) }⟩
  naturality _ _ a := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    (a.hom.naturality (openMap f (le_refl (f.hom.left ⁻¹ᵁ U.unop))).op).symm))

end Restrict

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
