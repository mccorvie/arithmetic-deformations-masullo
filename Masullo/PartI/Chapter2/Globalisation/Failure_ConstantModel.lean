module
public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import Mathlib.RingTheory.Flat.Localization
import StacksFrontier.Homology.ExtendScalars.Flat
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! Complete, Proposition I.2.3.4.1 (proof), p. 67.

A model of a constant module placed in degree zero computes ordinary abelian
sheaf cohomology. Forgetting Habiro scalars preserves injectives because Habiro
is flat over the integers. The resulting bounded-below injective model is a
K-injective representative of the constant abelian sheaf in degree zero.

The proof of integer flatness is the private argument of `Topologies_Affine`.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.ConstantModel
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Hab
open HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "G" => forget₂ ModH Ab
local notation "Cx" => CochainComplex ModH ℤ
local notation "upZ" => ComplexShape.up ℤ

private theorem integer_dvd (r : ℕ) {n : ℤ} (hn : n ≠ 0)
    (w : Polynomial ℤ) (hw : a r ∣ n • w) : a r ∣ w := by
  induction r generalizing w with
  | zero => rw [a, Finset.prod_range_zero]; exact one_dvd w
  | succ r ih =>
    have ha : a r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr fun h0 => (Nat.succ_ne_zero i)
        (by simpa using (congrArg Polynomial.natDegree h0).symm)
    rw [a_succ] at hw ⊢
    obtain ⟨v, rfl⟩ := ih w ((Dvd.intro _ rfl).trans hw)
    rw [← mul_smul_comm, mul_dvd_mul_iff_left ha] at hw
    refine mul_dvd_mul_left _ ?_
    have hm := Polynomial.monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero r)
    rw [← neg_sub, neg_dvd, ← map_one Polynomial.C] at hw ⊢
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm] at hw ⊢
    rw [Polynomial.smul_modByMonic] at hw
    exact (smul_eq_zero.mp hw).resolve_left hn

private theorem flat_habiro : (algebraMap ℤ Habiro).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  have : Module.IsTorsionFree ℤ Habiro := ⟨fun n hn => by
    refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx => ?_
    apply Subtype.ext
    funext r
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (proj r x)
    have h₁ : proj r (n • x) = 0 := (congrArg (proj r) hx).trans (map_zero _)
    rw [map_zsmul, ← hw, ← map_zsmul] at h₁
    have h₂ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₁)
    refine (proj_apply r x).symm.trans (Eq.trans ?_
      ((map_zero (proj r)).symm.trans (proj_apply r 0)))
    exact hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (integer_dvd r hn.ne_zero w h₂)))⟩
  infer_instance

section Site
variable {C : Type*} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J ModH] [HasSheafify J Ab]
  [J.HasSheafCompose G]

private theorem forget_injective (I : Sheaf J ModH) (hI : Injective I) :
    Injective ((sheafCompose J G).obj I) := by
  let f := algebraMap ℤ Habiro
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} f flat_habiro
  let E := (forget₂ (ModuleCat.{0} ℤ) Ab).asEquivalence
  have : (Sheaf.composeAndSheafify J
      (E.inverse ⋙ ModuleCat.extendScalars.{0,0,0} f)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  exact (Sheaf.adjunction J
    (E.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj f))).map_injective I hI

private def abDiagramComplex (F : Cᵒᵖ ⥤ CochainComplex Ab ℤ) :
    CochainComplex (Cᵒᵖ ⥤ Ab) ℤ where
  X n := F ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft F (dNatTrans _ _ i j)
  shape i j hij := NatTrans.ext (funext fun U => (F.obj U).shape i j hij)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def abDiagramHomologyIso (F : Cᵒᵖ ⥤ CochainComplex Ab ℤ) (n : ℤ) :
    (abDiagramComplex F).homology n ≅ F ⋙ homologyFunctor Ab upZ n :=
  NatIso.ofComponents (fun U => (((abDiagramComplex F).sc n).mapHomologyIso ((evaluation _ Ab).obj U)).symm)
    (fun {V W} f => by
      have h := NatTrans.app_homology ((evaluation _ Ab).map f) ((abDiagramComplex F).sc n)
      refine (congrArg (· ≫ _) h).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

variable {J} {F : Cᵒᵖ ⥤ Cx}

private def abSheafComplex (N : HyperModel J F) : CochainComplex (Sheaf J Ab) ℤ where
  X n := (sheafCompose J G).obj ⟨termPresheaf N.val n, N.isSheaf n⟩
  d i j := ⟨Functor.whiskerRight (Functor.whiskerLeft N.val (dNatTrans _ _ i j)) G⟩
  shape i j hij := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    change (G).map ((N.val.obj U).d i j) = 0
    rw [(N.val.obj U).shape i j hij, Functor.map_zero]
  d_comp_d' i j k _ _ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    change (G).map ((N.val.obj U).d i j) ≫ (G).map ((N.val.obj U).d j k) = 0
    rw [← Functor.map_comp, (N.val.obj U).d_comp_d, Functor.map_zero]

private theorem abSheafComplex_injective (N : HyperModel J F) (n : ℤ) :
    Injective ((abSheafComplex N).X n) := forget_injective J _ (N.injective n)

private theorem abSheafComplex_bounded (N : HyperModel J F) : ∃ b : ℤ, (abSheafComplex N).IsStrictlyGE b := by
  obtain ⟨b, hb⟩ := N.bounded
  refine ⟨b, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_⟩
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change 𝟙 ((G).obj ((N.val.obj U).X n)) = 0
  exact ((G).map_isZero (hb n hn U)).eq_of_src _ _

private def abSheafHomologyIso (N : HyperModel J F) (n : ℤ) :
    (abSheafComplex N).homology n ≅
      (presheafToSheaf J Ab).obj (homologyPresheaf N.val n ⋙ G) := by
  let K := abSheafComplex N
  let U := sheafToPresheaf J Ab
  let A := presheafToSheaf J Ab
  let L := (U.mapHomologicalComplex upZ).obj K
  let F' := N.val ⋙ (G).mapHomologicalComplex upZ
  let e₀ : L.homology n ≅ F' ⋙ homologyFunctor Ab upZ n := abDiagramHomologyIso F' n
  let e₁ : (A.mapHomologicalComplex upZ).obj L ≅ K :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ A)) upZ).symm.app K ≪≫
      (NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction J Ab).counit) upZ).app K ≪≫
      (Functor.mapHomologicalComplexIdIso _ upZ).app K
  let e₂ := (Functor.associator N.val ((G).mapHomologicalComplex upZ) (homologyFunctor Ab upZ n)) ≪≫
    Functor.isoWhiskerLeft N.val (StacksDraft.DerivedCategoryHomology.mapHomologicalComplexHomologyIso G upZ n) ≪≫
    (Functor.associator N.val (homologyFunctor ModH upZ n) G).symm
  exact (homologyFunctor _ upZ n).mapIso e₁.symm ≪≫ (L.sc n).mapHomologyIso A ≪≫ A.mapIso (e₀ ≪≫ e₂)

private theorem abLocalHomologyIso [J.WEqualsLocallyBijective ModH] [J.WEqualsLocallyBijective Ab]
    (N : HyperModel J F) (n : ℤ) :
    Nonempty ((presheafToSheaf J Ab).obj (homologyPresheaf F n ⋙ G) ≅
      (abSheafComplex N).homology n) := by
  let v := Functor.whiskerRight N.unit (homologyFunctor ModH upZ n)
  let w := Functor.whiskerRight v G
  have hv := N.isLocal n
  have hw : J.W w := (J.W_iff_isLocallyBijective _).mpr
      ⟨(Presheaf.isLocallyInjective_forget_iff J w).mp
        ((Presheaf.isLocallyInjective_forget_iff J v).mpr hv.isLocallyInjective),
       (Presheaf.isLocallySurjective_iff_whisker_forget J w).mpr
        ((Presheaf.isLocallySurjective_iff_whisker_forget J v).mp hv.isLocallySurjective)⟩
  have hi : IsIso ((presheafToSheaf J Ab).map w) := (J.W_iff _).mp hw
  exact ⟨@asIso _ _ _ _ ((presheafToSheaf J Ab).map w) hi ≪≫ (abSheafHomologyIso N n).symm⟩

end Site

section DerivedSections

private theorem homology_of_KInjective_single {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [EnoughInjectives A] (Ev : A ⥤ B) [Ev.Additive]
    (K : CochainComplex A ℤ) [K.IsKInjective] (M : A)
    (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor A 0).obj M) (n : ℕ) :
    Nonempty (((Ev.mapHomologicalComplex upZ).obj K).homology (n : ℤ) ≅ (Ev.rightDerived n).obj M) := by
  let I := injectiveResolution M
  have : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  let eI := e ≪≫ (DerivedCategory.singleFunctorIsoCompQ A 0).app M ≪≫ asIso (DerivedCategory.Q.map I.ι')
  let q := HomotopyCategory.quotient A upZ
  let c := DerivedCategory.quotientCompQhIso A
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) I.cochainComplex).surjective
    (c.hom.app K ≫ eI.hom ≫ c.inv.app I.cochainComplex)
  obtain ⟨f, rfl⟩ := q.map_surjective g
  have hf : DerivedCategory.Q.map f = eI.hom := by
    apply (cancel_epi (c.hom.app K)).mp
    rw [← DerivedCategory.quotientCompQhIso_hom_naturality, hg]
    simp only [Category.assoc, c, Iso.inv_hom_id_app, Category.comp_id]
  have hq : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (by rw [hf]; infer_instance)
  have heq := (CochainComplex.IsKInjective.quasiIso_iff f).mp hq
  obtain ⟨v, hv⟩ := Ev.homotopyEquivalences_mapHomologicalComplex_map f heq
  have hv' := v.quasiIso_hom
  rw [hv] at hv'
  have : IsIso ((homologyFunctor B upZ (n : ℤ)).map ((Ev.mapHomologicalComplex upZ).map f)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (((quasiIso_iff _).mp hv') (n : ℤ))
  let e₀ := asIso ((homologyFunctor B upZ (n : ℤ)).map ((Ev.mapHomologicalComplex upZ).map f))
  let e₁ := mapHomologicalComplexExtendIso Ev I.cocomplex ComplexShape.embeddingUpNat
  let L := (Ev.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  exact ⟨e₀ ≪≫ (homologyFunctor B upZ (n : ℤ)).mapIso e₁.symm ≪≫
    L.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl ≪≫
    (I.isoRightDerivedObj Ev n).symm⟩

end DerivedSections

section Constant
variable {C : Type*} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J ModH] [HasSheafify J Ab] [J.HasSheafCompose G]
  [J.WEqualsLocallyBijective ModH] [J.WEqualsLocallyBijective Ab]
  (M : ModH)
local notation "F" => (Functor.obj (Functor.const Cᵒᵖ) (Functor.obj (CochainComplex.singleFunctor ModH 0) M))
local notation "MC" => (Functor.obj (constantSheaf J Ab) (Functor.obj G M))

private theorem abModel_single (N : HyperModel J F) :
    Nonempty (DerivedCategory.Q.obj (abSheafComplex N) ≅
      (DerivedCategory.singleFunctor (Sheaf J Ab) 0).obj MC) := by
  let K := abSheafComplex N
  let D := DerivedCategory.Q.obj K
  let P := (CochainComplex.singleFunctor ModH 0).obj M
  let A := presheafToSheaf J Ab
  have hz (n : ℤ) (hn : n ≠ 0) : IsZero ((DerivedCategory.homologyFunctor (Sheaf J Ab) n).obj D) := by
    obtain ⟨e⟩ := abLocalHomologyIso N n
    have hP : IsZero (P.homology n) := (exactAt_single_obj upZ 0 M n hn).isZero_homology
    have hF : IsZero (homologyPresheaf F n ⋙ G) := Functor.isZero _ fun _ => (G).map_isZero hP
    exact (A.map_isZero hF).of_iso
      ((DerivedCategory.homologyFunctorFactors (Sheaf J Ab) n).app K ≪≫ e.symm)
  have h0 : Nonempty ((DerivedCategory.homologyFunctor (Sheaf J Ab) 0).obj D ≅ MC) := by
    obtain ⟨e⟩ := abLocalHomologyIso N 0
    let e₀ : homologyPresheaf F 0 ⋙ G ≅ (Functor.const Cᵒᵖ).obj ((G).obj M) :=
      Functor.isoWhiskerRight (Functor.constComp Cᵒᵖ P (homologyFunctor ModH upZ 0)) G ≪≫
      Functor.constComp Cᵒᵖ (P.homology 0) G ≪≫
      (Functor.const Cᵒᵖ).mapIso ((G).mapIso (singleObjHomologySelfIso upZ 0 M))
    exact ⟨(DerivedCategory.homologyFunctorFactors (Sheaf J Ab) 0).app K ≪≫ e.symm ≪≫ A.mapIso e₀⟩
  have : D.IsGE 0 := (DerivedCategory.isGE_iff D 0).mpr fun n hn => hz n (by omega)
  have : D.IsLE 0 := (DerivedCategory.isLE_iff D 0).mpr fun n hn => hz n (by omega)
  obtain ⟨Z, ⟨e⟩⟩ := D.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨e₀⟩ := h0
  let e' : Z ≅ MC := ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Z).symm ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso e.symm ≪≫ e₀
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e'⟩

variable [EssentiallySmall.{0} C]

attribute [local instance] Stacks.Cohomology.FreeYonedaUnivLE.enoughInjectives_essentiallySmallSite
  Stacks.Cohomology.FreeYonedaUnivLE.hasExt_essentiallySmallSite

/-- Paper: Complete Proposition I.2.3.4.1 (proof), p. 67. The homology of the
value of a constant-coefficient hypermodel is ordinary cohomology over that object. -/
public theorem constant_model_homology (N : HyperModel J F) (U : C) (n : ℕ) :
    Nonempty ((G).obj ((N.val.obj (op U)).homology (n : ℤ)) ≅ Sheaf.H'.{0} MC n U) := by
  let K := abSheafComplex N
  obtain ⟨e⟩ := abModel_single J M N
  obtain ⟨b, hb⟩ := abSheafComplex_bounded N
  have : K.IsStrictlyGE b := hb
  have (q : ℤ) : Injective (K.X q) := abSheafComplex_injective N q
  have : K.IsKInjective := CochainComplex.isKInjective_of_injective _ b
  let Ev := sheafToPresheaf J Ab ⋙ (evaluation _ Ab).obj (op U)
  let : EnoughInjectives (Sheaf J Ab) := Stacks.Cohomology.FreeYonedaUnivLE.enoughInjectives_essentiallySmallSite J
  obtain ⟨e₀⟩ := homology_of_KInjective_single Ev K MC e n
  let e₁ := Stacks.Cohomology.FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomologyOfEssentiallySmall J MC n U
  let K₀ := N.val.obj (op U)
  let e₂ := (K₀.sc (n : ℤ)).mapHomologyIso G
  exact ⟨e₂.symm ≪≫ e₀ ≪≫ e₁⟩

end Constant

end Masullo.Complete.Globalisation.ConstantModel
