module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Forms
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Kan
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Cover
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.AlgebraicGeometry.AffineCohomologyGlue.AffineOpenVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.RestrictScalarsCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Comparison of the resolutions of the forms on the divisor fibres

Complete, Part II, §II.3.1.3, p. 176. The cohomology of `Ω^j_{X_D/D}` is computed by an injective
resolution on `X_D`, and the cohomology of the étale sheaf of `T ↦ Ω^j_{T_D/D}` by an injective
resolution on all smooth schemes. On the Zariski site of `X` the two resolutions are
quasi-isomorphic. The comparison commutes up to homotopy with the pullbacks along every map of smooth
schemes, because the direct image of an injective sheaf is injective.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADIV Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.ADII.Scholze (smoothAlgebras)
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section DegreeZero

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]

private def degreeZero (F : D ⥤ E) [F.Additive] {S : D} {K : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ D).obj S ⟶ K) :
    (CochainComplex.single₀ E).obj (F.obj S) ⟶ (F.mapHomologicalComplex (.up ℕ)).obj K :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨F.map (a.f 0), by
    change F.map (a.f 0) ≫ F.map (K.d 0 1) = 0
    rw [← F.map_comp, a.comm, HomologicalComplex.single_obj_d, zero_comp, F.map_zero]⟩

private theorem degreeZero_f (F : D ⥤ E) [F.Additive] {S : D} {K : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ D).obj S ⟶ K) : (degreeZero F a).f 0 = F.map (a.f 0) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem single_ext {S : D} {K : CochainComplex D ℕ}
    {a b : (CochainComplex.single₀ D).obj S ⟶ K} (h : a.f 0 = b.f 0) : a = b :=
  HomologicalComplex.from_single_hom_ext h

private theorem degreeZero_quasiIso (F : D ⥤ E) [F.Additive] {S : D} {K : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ D).obj S ⟶ K)
    (h : QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map a)) : QuasiIso (degreeZero F a) := by
  let e := (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).app S
  have he : degreeZero F a = e.inv ≫ (F.mapHomologicalComplex (.up ℕ)).map a := by
    apply single_ext
    rw [degreeZero_f]
    have h₁ := HomologicalComplex.singleMapHomologicalComplex_inv_app_self F (.up ℕ) 0 S
    refine Eq.trans ?_ (congrArg (fun z => z ≫ F.map (a.f 0)) h₁).symm
    change F.map (a.f 0) = (𝟙 _ ≫ F.map (𝟙 _)) ≫ F.map (a.f 0)
    rw [F.map_id, Category.comp_id, Category.id_comp]
  rw [he]
  infer_instance

private theorem map_degreeZero_quasiIso {E' : Type*} [Category* E'] [Abelian E'] (F : D ⥤ E)
    [F.Additive] (H : E ⥤ E') [H.Additive] {S : D} {K : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ D).obj S ⟶ K)
    (h : QuasiIso (((F ⋙ H).mapHomologicalComplex (.up ℕ)).map a)) :
    QuasiIso ((H.mapHomologicalComplex (.up ℕ)).map (degreeZero F a)) := by
  let e := (HomologicalComplex.singleMapHomologicalComplex H (.up ℕ) 0).app (F.obj S)
  have h' : QuasiIso (degreeZero (F ⋙ H) a) := degreeZero_quasiIso _ a h
  have he : e.inv ≫ (H.mapHomologicalComplex (.up ℕ)).map (degreeZero F a) =
      degreeZero (F ⋙ H) a := by
    apply single_ext
    rw [degreeZero_f]
    have h₁ := HomologicalComplex.singleMapHomologicalComplex_inv_app_self H (.up ℕ) 0 (F.obj S)
    refine (congrArg (fun z => z ≫ H.map ((degreeZero F a).f 0)) h₁).trans ?_
    rw [degreeZero_f]
    change (𝟙 _ ≫ H.map (𝟙 _)) ≫ H.map (F.map (a.f 0)) = H.map (F.map (a.f 0))
    rw [H.map_id, Category.comp_id, Category.id_comp]
  have h₂ : QuasiIso (e.inv ≫ (H.mapHomologicalComplex (.up ℕ)).map (degreeZero F a)) := by
    rw [he]
    exact h'
  exact (quasiIso_iff_comp_left _ _).mp h₂

private theorem exists_extension (F : D ⥤ E) [F.Additive] {S : D} {K : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ D).obj S ⟶ K) (ha : QuasiIso (degreeZero F a))
    {L : CochainComplex E ℕ} (hL : ∀ i, Injective (L.X i)) (u : F.obj S ⟶ L.X 0)
    (hu : u ≫ L.d 0 1 = 0) :
    ∃ c : (F.mapHomologicalComplex (.up ℕ)).obj K ⟶ L, F.map (a.f 0) ≫ c.f 0 = u := by
  obtain ⟨c, hc⟩ := CochainComplex.exists_desc_of_quasiIso (degreeZero F a)
    ((CochainComplex.fromSingle₀Equiv _ _).symm ⟨u, hu⟩)
  refine ⟨c, ?_⟩
  have h := congrArg (fun z => z.f 0) hc
  rw [← degreeZero_f]
  exact h.trans (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _)

private theorem extension_unique (F : D ⥤ E) [F.Additive] {S : D} {K : CochainComplex D ℕ}
    (a : (CochainComplex.single₀ D).obj S ⟶ K) (ha : QuasiIso (degreeZero F a))
    {L : CochainComplex E ℕ} (hL : ∀ i, Injective (L.X i))
    {c c' : (F.mapHomologicalComplex (.up ℕ)).obj K ⟶ L}
    (h : F.map (a.f 0) ≫ c.f 0 = F.map (a.f 0) ≫ c'.f 0) : Nonempty (Homotopy c c') := by
  refine CochainComplex.nonempty_homotopy_of_precomp_quasiIso (degreeZero F a)
    (Homotopy.ofEq (single_ext ?_))
  refine (congrArg (fun z => z ≫ c.f 0) (degreeZero_f F a)).trans (h.trans ?_)
  exact (congrArg (fun z => z ≫ c'.f 0) (degreeZero_f F a)).symm

private theorem extension_quasiIso {D' E' : Type*} [Category* D'] [Category* E'] [Abelian D']
    [Abelian E'] (F : D ⥤ E) [F.Additive] (F' : D' ⥤ E) [F'.Additive] (H : E ⥤ E') [H.Additive]
    {S : D} {K : CochainComplex D ℕ} (a : (CochainComplex.single₀ D).obj S ⟶ K)
    {S' : D'} {K' : CochainComplex D' ℕ} (b : (CochainComplex.single₀ D').obj S' ⟶ K')
    (u : F.obj S ⟶ F'.obj S')
    (c : (F.mapHomologicalComplex (.up ℕ)).obj K ⟶ (F'.mapHomologicalComplex (.up ℕ)).obj K')
    (hc : F.map (a.f 0) ≫ c.f 0 = u ≫ F'.map (b.f 0))
    (ha : QuasiIso (((F ⋙ H).mapHomologicalComplex (.up ℕ)).map a))
    (hb : QuasiIso (((F' ⋙ H).mapHomologicalComplex (.up ℕ)).map b)) (hu : IsIso (H.map u)) :
    QuasiIso ((H.mapHomologicalComplex (.up ℕ)).map c) := by
  have ha' := degreeZero_quasiIso (F ⋙ H) a ha
  have hb' := degreeZero_quasiIso (F' ⋙ H) b hb
  let c' : ((F ⋙ H).mapHomologicalComplex (.up ℕ)).obj K ⟶
      ((F' ⋙ H).mapHomologicalComplex (.up ℕ)).obj K' := (H.mapHomologicalComplex (.up ℕ)).map c
  have he : degreeZero (F ⋙ H) a ≫ c' =
      (CochainComplex.single₀ E').map (H.map u) ≫ degreeZero (F' ⋙ H) b := by
    apply single_ext
    refine (congrArg (fun z => z ≫ H.map (c.f 0)) (degreeZero_f (F ⋙ H) a)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun y z => y ≫ z)
      (HomologicalComplex.single_map_f_self (.up ℕ) 0 (H.map u))
      (degreeZero_f (F' ⋙ H) b)).symm
    have h := congrArg H.map hc
    rw [H.map_comp, H.map_comp] at h
    refine h.trans ?_
    change _ = (𝟙 _ ≫ H.map u ≫ 𝟙 _) ≫ H.map (F'.map (b.f 0))
    rw [Category.id_comp, Category.comp_id]
  have h₂ : QuasiIso (degreeZero (F ⋙ H) a ≫ c') := by
    rw [he]
    infer_instance
  exact (quasiIso_iff_comp_left _ _).mp h₂

/-- The single complex of an acyclic object, with an injective resolution. -/
private theorem resolution_quasiIso [EnoughInjectives D] (F : D ⥤ E) [F.Additive] {S : D}
    {K : CochainComplex D ℕ} (a : (CochainComplex.single₀ D).obj S ⟶ K) [QuasiIso a]
    (hS : F.rightAcyclic S) (hK : ∀ i, Injective (K.X i)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map a) := by
  refine quasiIso_of_acyclic F a (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero => exact hS
    | succ i =>
      have := (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 S (i + 1)
        (Nat.succ_ne_zero i)).injective
      exact F.rightAcyclic_of_injective _
  · have := hK i
    exact F.rightAcyclic_of_injective _

end DegreeZero

section Affine

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (X : (smoothOver (A ⧸ G.I)).FullSubcategory) (j : ℕ)

local notation "C" => Coeff n M
local notation "V" => (ModuleCat (Coeff n M) : Type 1)
local notation "g" => fibreStr n M X
local notation "q" => fibreProj n M X

private theorem proj_affine : IsAffineHom q := by
  have hb : IsAffineHom (divisorBase n M) := isAffineHom_of_isAffine (divisorBase n M)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback X.obj.hom (divisorBase n M)).flip hb

private instance enoughInjectives_forms {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of C)) :
    EnoughInjectives (_root_.SheafOfModules.{0} (formBaseRing s)) :=
  IsGrothendieckAbelian.enoughInjectives

open Stacks.Cohomology.ModuleComparison in
private theorem forms_acyclic {W : (fibre n M X).Opens} (hW : IsAffineOpen W) :
    let F := _root_.SheafOfModules.evaluation.{0} (formBaseRing g) (op W)
    letI : F.Additive := ⟨by intros; rfl⟩
    F.rightAcyclic (relForms g j) := by
  intro F
  let : F.Additive := ⟨by intros; rfl⟩
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived F _).mpr
  intro i hi
  let E := Scheme.Hom.relativeDifferentialForms g (j : ℤ)
  have : E.IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentialForms g j
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup (formBaseRing g) W i _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen _ E W hW i hi).of_iso
    (hgroupRestrictScalarsIso ψ W i E)

private def openSectionsAt (U : (X.obj.left.affineOpens)ᵒᵈ) :
    Sheaf (Opens.grothendieckTopology X.obj.left) V ⥤ V :=
  affineOpenSections X.obj.left C ⋙ (evaluation _ V).obj U

private instance openSectionsAt_additive (U : (X.obj.left.affineOpens)ᵒᵈ) :
    (openSectionsAt n M X U).Additive := ⟨by intros; rfl⟩

private theorem fibre_quasiIso (U : (X.obj.left.affineOpens)ᵒᵈ) :
    QuasiIso (((fibreSheaf n M X ⋙ openSectionsAt n M X U).mapHomologicalComplex (.up ℕ)).map
      (formsAugmentation g j)) := by
  let W := q ⁻¹ᵁ (OrderDual.ofDual U).val
  have := proj_affine n M X
  have hW : IsAffineOpen W := (OrderDual.ofDual U).property.preimage q
  let F := _root_.SheafOfModules.evaluation.{0} (formBaseRing g) (op W)
  let : F.Additive := ⟨by intros; rfl⟩
  have h := resolution_quasiIso F (formsAugmentation g j) (forms_acyclic n M X j hW)
    (formsResolution_injective g j)
  let F₁ := forget₂ (ModuleCat.{0} ((formBaseRing g).obj.obj (op W))) Ab
  have h₁ : QuasiIso ((F₁.mapHomologicalComplex (.up ℕ)).map
    ((F.mapHomologicalComplex (.up ℕ)).map (formsAugmentation g j))) := inferInstance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (((fibreSheaf n M X ⋙ openSectionsAt n M X U).mapHomologicalComplex (.up ℕ)).map
      (formsAugmentation g j)) (forget₂ V Ab)).mp h₁

private theorem fibre_limit_acyclic {N : _root_.SheafOfModules.{0} (formBaseRing g)}
    (hN : Injective N) :
    lim.rightAcyclic ((affineOpenSections X.obj.left C).obj ((fibreSheaf n M X).obj N)) := by
  let r : (X.obj.left.affineOpens)ᵒᵈ ⥤ (fibre n M X).Opensᵒᵖ :=
    { obj := fun U => op (q ⁻¹ᵁ (OrderDual.ofDual U).val)
      map := fun f => (homOfLE ((Opens.map (q).base).monotone (leOfHom f))).op }
  refine cover_injective_acyclic r (formBaseRing g) (globalAction g) (fun z => ?_) N hN
  exact
    { nonempty := by
        obtain ⟨_, ⟨W, hW, rfl⟩, hz, _⟩ :=
          X.obj.left.isBasis_affineOpens.exists_subset_of_mem_open
            (a := q z) (show q z ∈ (⊤ : X.obj.left.Opens) from trivial)
            (⊤ : X.obj.left.Opens).isOpen
        exact ⟨⟨OrderDual.toDual ⟨W, hW⟩, hz⟩⟩
      cocone_objs := fun U U₂ => by
        let U' := OrderDual.ofDual U.val
        let V' := OrderDual.ofDual U₂.val
        obtain ⟨_, ⟨W, hW, rfl⟩, hz, hWV⟩ :=
          X.obj.left.isBasis_affineOpens.exists_subset_of_mem_open
            (a := q z) (show q z ∈ U'.val ⊓ V'.val from ⟨U.property, U₂.property⟩)
            (U'.val ⊓ V'.val).isOpen
        exact ⟨⟨OrderDual.toDual ⟨W, hW⟩, hz⟩,
          homOfLE (show W ≤ U'.val from hWV.trans inf_le_left),
          homOfLE (show W ≤ V'.val from hWV.trans inf_le_right), trivial⟩
      cocone_maps := fun _ _ _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩ }

local notation "J" => smoothTopology (A ⧸ G.I)
local notation "W" => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)

private theorem exists_affineSpec {U : X.obj.left.Opens} (hU : IsAffineOpen U) :
    ∃ T : (smoothAlgebras (A ⧸ G.I)).FullSubcategory,
      Nonempty ((openPiece X).obj U ≅ (smoothSpec (A ⧸ G.I)).obj (op T)) := by
  have := hU.isOpenImmersion_fromSpec
  let c : X.obj.left.AffineEtale := Scheme.AffineEtale.mk hU.fromSpec
  let e : (openPiece X).obj U ≅ (affineForget X).obj c :=
    (smoothOver (A ⧸ G.I)).isoMk (Over.isoMk hU.isoSpec (by
      change hU.isoSpec.hom ≫ hU.fromSpec ≫ X.obj.hom = U.ι ≫ X.obj.hom
      rw [← Category.assoc, ← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]))
  exact ⟨(chartFunctor X).obj (op c), ⟨e ≪≫ chartSpec X c⟩⟩

private theorem piece_acyclic {U : X.obj.left.Opens} (hU : IsAffineOpen U) :
    (sectionsAt ((openPiece X).obj U) C).rightAcyclic W := by
  obtain ⟨T, ⟨e⟩⟩ := exists_affineSpec X hU
  let a : sectionsAt ((smoothSpec (A ⧸ G.I)).obj (op T)) C ≅ sectionsAt ((openPiece X).obj U) C :=
    Functor.isoWhiskerLeft (sheafToPresheaf J V) ((evaluation _ V).mapIso e.op)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro i hi
  exact ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mp
    (formUnit_acyclic n M T j) i hi).of_iso ((Functor.rightDerivedIsoOfNatIso a i).app W).symm

private theorem restrict_quasiIso {I : CochainComplex (Sheaf J V) ℕ}
    (w : (CochainComplex.single₀ _).obj W ⟶ I) [QuasiIso w] (hI : ∀ a, Injective (I.X a))
    (U : (X.obj.left.affineOpens)ᵒᵈ) :
    QuasiIso (((openRestrict X C ⋙ openSectionsAt n M X U).mapHomologicalComplex (.up ℕ)).map w) :=
  resolution_quasiIso (sectionsAt ((openPiece X).obj (OrderDual.ofDual U).val) C) w
    (piece_acyclic n M X j (OrderDual.ofDual U).property) hI

end Affine

section Compare

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (X : (smoothOver (A ⧸ G.I)).FullSubcategory) (j : ℕ)

local notation "C" => Coeff n M
local notation "V" => (ModuleCat (Coeff n M) : Type 1)
local notation "g" => fibreStr n M X
local notation "J" => smoothTopology (A ⧸ G.I)
local notation "W" => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)

variable {I : CochainComplex (Sheaf (smoothTopology (A ⧸ G.I)) (ModuleCat.{0} (Coeff n M))) ℕ}
  (w : (CochainComplex.single₀ _).obj
    ((sheafOf (A ⧸ G.I) (Coeff n M)).obj (formRow n M j)) ⟶ I)

/-- Paper: Complete §II.3.1.3, p. 176. The resolution of the forms on `X_D`, on the Zariski site of
`X`. -/
@[expose] def fibreComplex : CochainComplex (Sheaf (Opens.grothendieckTopology X.obj.left) V) ℕ :=
  ((fibreSheaf n M X).mapHomologicalComplex (.up ℕ)).obj (formsResolution g j)

/-- Paper: Complete §II.3.1.3, p. 176. A complex of étale sheaves on all smooth schemes, on the
Zariski site of `X`. -/
@[expose] def restrictComplex (I : CochainComplex (Sheaf (smoothTopology (A ⧸ G.I)) V) ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology X.obj.left) V) ℕ :=
  ((openRestrict X C).mapHomologicalComplex (.up ℕ)).obj I

private theorem fibre_degreeZero :
    QuasiIso (degreeZero (fibreSheaf n M X) (formsAugmentation g j)) :=
  quasiIso_of_affineOpens _ _ _ fun U =>
    map_degreeZero_quasiIso (fibreSheaf n M X) (openSectionsAt n M X U) _
      (fibre_quasiIso n M X j U)

private theorem restrict_injective (hI : ∀ a, Injective (I.X a)) (a : ℕ) :
    Injective ((restrictComplex n M X I).X a) := by
  have := hI a
  exact (openRestrict X C).injective_obj_of_injective this

include w in
/-- Paper: Complete §II.3.1.3, p. 176. The two resolutions are compared by a map which extends the
comparison of the sheaves of forms. -/
theorem exists_compare (hI : ∀ a, Injective (I.X a)) :
    ∃ c : fibreComplex n M X j ⟶ restrictComplex n M X I,
      (fibreSheaf n M X).map ((formsAugmentation g j).f 0) ≫ c.f 0 =
        formsComparison n M X j ≫ (openRestrict X C).map (w.f 0) := by
  refine exists_extension (fibreSheaf n M X) (formsAugmentation g j) (fibre_degreeZero n M X j)
    (L := restrictComplex n M X I) (restrict_injective n M X hI) _ ?_
  have h := congrArg (openRestrict X C).map (w.comm 0 1)
  rw [(openRestrict X C).map_comp, HomologicalComplex.single_obj_d, zero_comp,
    (openRestrict X C).map_zero] at h
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => formsComparison n M X j ≫ z) h).trans
    comp_zero)

/-- Paper: Complete §II.3.1.3, p. 176. The comparison of the two resolutions is a quasi-isomorphism on
global sections. -/
theorem compare_quasiIso [QuasiIso w] (hI : ∀ a, Injective (I.X a))
    (c : fibreComplex n M X j ⟶ restrictComplex n M X I)
    (hc : (fibreSheaf n M X).map ((formsAugmentation g j).f 0) ≫ c.f 0 =
      formsComparison n M X j ≫ (openRestrict X C).map (w.f 0)) :
    QuasiIso (((zariskiGlobal X.obj.left C).mapHomologicalComplex (.up ℕ)).map c) := by
  refine quasiIso_zariskiGlobal _ _ c (fun U => ?_)
    (fun a => fibre_limit_acyclic n M X (formsResolution_injective g j a))
    (restrict_injective n M X hI)
  exact extension_quasiIso (fibreSheaf n M X) (openRestrict X C) (openSectionsAt n M X U)
    (formsAugmentation g j) w (formsComparison n M X j) c hc (fibre_quasiIso n M X j U)
    (restrict_quasiIso n M X j w hI U)
    (formsComparison_isIso n M j (OrderDual.ofDual U).property)

variable {X} {Y : (smoothOver (A ⧸ G.I)).FullSubcategory} (f : Y ⟶ X)

/-- Paper: Complete §II.3.1.3, p. 176. Pullback along `f_D` of the resolution of the forms, on the
Zariski site of `X`. -/
@[expose] def fibreComplexMap : fibreComplex n M X j ⟶
    ((zariskiPush f.hom.left C).mapHomologicalComplex (.up ℕ)).obj (fibreComplex n M Y j) where
  f a := fibreSheafMap n M f ((formsLift _ _ _ (fibreMap_str n M f) j).f a)
  comm' a b _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    overMap_comm (fibreMap_str n M f) _ _ _ _
      ((formsLift _ _ _ (fibreMap_str n M f) j).comm a b) _))

/-- Paper: Complete §II.3.1.3, p. 176. Pullback along `f` of a complex of étale sheaves, on the Zariski
site of `X`. -/
@[expose] def restrictComplexMap (I : CochainComplex (Sheaf (smoothTopology (A ⧸ G.I)) V) ℕ) :
    restrictComplex n M X I ⟶
      ((zariskiPush f.hom.left C).mapHomologicalComplex (.up ℕ)).obj (restrictComplex n M Y I) where
  f a := (openRestrictMap f C).app (I.X a)
  comm' a b _ := ((openRestrictMap f C).naturality (I.d a b)).symm

private theorem fibreSheafMap_comp {P P' : _root_.SheafOfModules.{0} (formBaseRing g)}
    {Q Q' : _root_.SheafOfModules.{0} (formBaseRing (fibreStr n M Y))}
    (d : P ⟶ P') (e : Q ⟶ Q') (b : P ⟶ (basePush _ _ _ (fibreMap_str n M f)).obj Q)
    (b' : P' ⟶ (basePush _ _ _ (fibreMap_str n M f)).obj Q')
    (h : d ≫ b' = b ≫ (basePush _ _ _ (fibreMap_str n M f)).map e) :
    (fibreSheaf n M X).map d ≫ fibreSheafMap n M f b' =
      fibreSheafMap n M f b ≫ (zariskiPush f.hom.left C).map ((fibreSheaf n M Y).map e) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    (overMap_comm (fibreMap_str n M f) _ _ _ _ h.symm _).symm))

/-- Paper: Complete §II.3.1.3, p. 176. The comparison of the two resolutions commutes, up to homotopy,
with the pullbacks along every map of smooth schemes. -/
theorem compare_homotopy (hI : ∀ a, Injective (I.X a))
    (c : fibreComplex n M X j ⟶ restrictComplex n M X I)
    (hc : (fibreSheaf n M X).map ((formsAugmentation g j).f 0) ≫ c.f 0 =
      formsComparison n M X j ≫ (openRestrict X C).map (w.f 0))
    (c' : fibreComplex n M Y j ⟶ restrictComplex n M Y I)
    (hc' : (fibreSheaf n M Y).map ((formsAugmentation (fibreStr n M Y) j).f 0) ≫ c'.f 0 =
      formsComparison n M Y j ≫ (openRestrict Y C).map (w.f 0)) :
    Nonempty (Homotopy (fibreComplexMap n M j f ≫
      ((zariskiPush f.hom.left C).mapHomologicalComplex (.up ℕ)).map c')
        (c ≫ restrictComplexMap n M f I)) := by
  let P := zariskiPush f.hom.left C
  have hL (a : ℕ) : Injective
      (((P.mapHomologicalComplex (.up ℕ)).obj (restrictComplex n M Y I)).X a) := by
    have := restrict_injective n M Y hI a
    exact P.injective_obj_of_injective this
  refine extension_unique (fibreSheaf n M X) (formsAugmentation g j) (fibre_degreeZero n M X j)
    hL ?_
  have h₁ := fibreSheafMap_comp n M f ((formsAugmentation g j).f 0)
    ((formsAugmentation (fibreStr n M Y) j).f 0) _ _
    (formsLift_zero _ _ _ (fibreMap_str n M f) j)
  have h₂ := (P.map_comp _ _).symm.trans ((congrArg P.map hc').trans (P.map_comp _ _))
  have h₃ := formsComparison_naturality n M f j
  have h₄ := (openRestrictMap f C).naturality (w.f 0)
  have hl : (fibreSheaf n M X).map ((formsAugmentation g j).f 0) ≫
      (fibreComplexMap n M j f).f 0 ≫ P.map (c'.f 0) =
      formsComparison n M X j ≫ (openRestrictMap f C).app _ ≫
        P.map ((openRestrict Y C).map (w.f 0)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ P.map (c'.f 0)) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z) h₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) h₃).trans ?_)
    exact Category.assoc _ _ _
  have hr : (fibreSheaf n M X).map ((formsAugmentation g j).f 0) ≫
      c.f 0 ≫ (openRestrictMap f C).app (I.X 0) =
      formsComparison n M X j ≫ (openRestrictMap f C).app _ ≫
        P.map ((openRestrict Y C).map (w.f 0)) := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ (openRestrictMap f C).app (I.X 0)) hc).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (fun z => formsComparison n M X j ≫ z) h₄)
  exact hl.trans hr.symm

end Compare

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
