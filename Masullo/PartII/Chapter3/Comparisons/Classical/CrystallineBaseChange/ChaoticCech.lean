module

public import Masullo.Foundations.PrismaticSite.TestSections
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ChaoticNerve
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearUnit
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FunctorialResolutions
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Total
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Stacks, Tag 07JM: the derived limit of a diagram of modules is computed by the alternating
complex of its values on the coproducts of a weakly initial object. -/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex Masullo.Foundations.PrismaticSite

universe u

namespace Masullo.ADIV.PrimeComparison.ChaoticNerve

variable {C : Type (u + 1)} [SmallCategory C] {R : Type (u + 1)} [CommRing R]
variable (F : SimplexCategory ⥤ C)

variable (R) in
/-- The alternating complex of a diagram on the simplicial object F. -/
@[expose] def cochains : (C ⥤ ModuleCat.{u + 1} R) ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ :=
  (Functor.whiskeringLeft _ _ _).obj F ⋙ alternatingCofaceMapComplex _

private theorem cochains_d (M : C ⥤ ModuleCat.{u + 1} R) (n : ℕ) :
    ((cochains R F).obj M).d n (n + 1) = AlternatingCofaceMapComplex.objD (F ⋙ M) n :=
  Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (F ⋙ M) n

private theorem comp_objD (X : CosimplicialObject (ModuleCat.{u + 1} R))
    {A : ModuleCat.{u + 1} R} (f : A ⟶ X.obj ⦋0⦌) (h : f ≫ X.δ (0 : Fin 2) = f ≫ X.δ 1) :
    f ≫ AlternatingCofaceMapComplex.objD X 0 = 0 := by
  dsimp only [AlternatingCofaceMapComplex.objD]
  rw [Preadditive.comp_sum, Fin.sum_univ_two, Preadditive.comp_zsmul, Preadditive.comp_zsmul, h]
  simp

private theorem restriction_d (M : C ⥤ ModuleCat.{u + 1} R) :
    limit.π M (F.obj ⦋0⦌) ≫ ((cochains R F).obj M).d 0 1 = 0 :=
  (congrArg (limit.π M (F.obj ⦋0⦌) ≫ ·) (cochains_d F M 0)).trans
    (comp_objD (F ⋙ M) (limit.π M (F.obj ⦋0⦌))
      ((limit.w M (F.map (SimplexCategory.δ 0))).trans
        (limit.w M (F.map (SimplexCategory.δ 1))).symm))

private def augmentation :
    (lim : (C ⥤ ModuleCat.{u + 1} R) ⥤ _) ⋙ CochainComplex.single₀ _ ⟶ cochains R F where
  app M := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨limit.π M (F.obj ⦋0⦌), restriction_d F M⟩
  naturality M N f := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
    refine (congrArg (_ ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := (cochains R F).obj N) (limit.π N (F.obj ⦋0⦌)) _)).trans
      (Eq.trans ?_ (congrArg (· ≫ ((cochains R F).map f).f 0)
        (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (cochains R F).obj M) (limit.π M (F.obj ⦋0⦌)) _).symm))
    exact limMap_π f (F.obj ⦋0⦌)

private theorem augmentation_f_zero (M : C ⥤ ModuleCat.{u + 1} R) :
    ((augmentation F).app M).f 0 = limit.π M (F.obj ⦋0⦌) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

variable {F}

private theorem mono_restriction (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} R) : Mono (limit.π M (F.obj ⦋0⦌)) where
  right_cancellation g h e := by
    refine limit.hom_ext fun c => ?_
    obtain ⟨s⟩ := hF.weak c
    rw [← limit.w M s, ← Category.assoc, e, Category.assoc]

private theorem exists_section (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} R) (x : M.obj (F.obj ⦋0⦌))
    (hx : (AlternatingCofaceMapComplex.objD (F ⋙ M) 0).hom x = 0) :
    ∃ y : (lim.obj M : ModuleCat.{u + 1} R), (limit.π M (F.obj ⦋0⦌)).hom y = x := by
  have hd : (M.map (F.map (SimplexCategory.δ (0 : Fin 2)))).hom x =
      (M.map (F.map (SimplexCategory.δ (1 : Fin 2)))).hom x := by
    have h := (objD_apply M 0 x).symm.trans hx
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
      at h
    exact add_neg_eq_zero.mp h
  let s (c : C) := (hF.weak c).some
  let k : Cone M :=
    { pt := ModuleCat.of R R
      π :=
        { app c := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ ((M.map (s c)).hom x))
          naturality c d f := by
            refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
            change (1 : R) • (M.map (s d)).hom x = (M.map f).hom ((1 : R) • (M.map (s c)).hom x)
            rw [one_smul, one_smul, map_eq_of_faces hF M x hd (s d) (s c ≫ f)]
            exact ConcreteCategory.congr_hom (M.map_comp _ _) x } }
  refine ⟨(limit.lift M k).hom (1 : R), ?_⟩
  refine (ConcreteCategory.congr_hom (limit.lift_π k (F.obj ⦋0⦌)) (1 : R)).trans ?_
  change (1 : R) • (M.map (s _)).hom x = x
  rw [one_smul, map_eq_of_faces hF M x hd (s _) (𝟙 _), M.map_id]
  rfl

private theorem exact_of_eq {X : ShortComplex (ModuleCat.{u + 1} R)} (h : X.Exact)
    {f : X.X₁ ⟶ X.X₂} {g : X.X₂ ⟶ X.X₃} (hf : f = X.f) (hg : g = X.g) :
    (ShortComplex.mk f g (by rw [hf, hg]; exact ShortComplex.zero X)).Exact := by
  subst f g
  exact h

private theorem quasiIso_augmentation (hF : IsNerve F) (J : C ⥤ ModuleCat.{u + 1} R) [Injective J] :
    QuasiIso ((augmentation F).app J) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have hz := augmentation_f_zero F J
      constructor
      · refine exact_of_eq (X := ShortComplex.mk _ _ (restriction_d F J)) ?_ hz rfl
        refine (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ?_
        exact exists_section hF J x
          ((congrArg (fun d => d.hom x) (cochains_d F J 0)).symm.trans hx)
      · exact (congrArg (fun f => Mono f) hz).mpr (mono_restriction hF J)
    all_goals rfl
  | succ n =>
    refine (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n)).mpr ?_
    refine (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mpr ?_
    refine (ShortComplex.moduleCat_exact_iff _).mpr fun z hz => ?_
    obtain ⟨y, hy⟩ := exact_succ hF J n z
      ((congrArg (fun d => d.hom z) (cochains_d F J (n + 1))).symm.trans hz)
    exact ⟨y, (congrArg (fun d => d.hom y) (cochains_d F J n)).trans hy⟩

private theorem exists_diagramResolutions :
    Nonempty (Masullo.ADIII.Resolutions (C ⥤ ModuleCat.{u + 1} R)) := by
  exact Masullo.ADIV.PrimeComparison.LinearCech.exists_resolutions.{u + 1} _

private def singleExtend (E : Type*) [Category* E] [Abelian E] :
    CochainComplex.single₀ E ⋙ embeddingUpNat.extendFunctor E ≅ single E (.up ℤ) 0 := by
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  refine NatIso.ofComponents (fun X ↦ extendSingleIso embeddingUpNat X 0 0 h) ?_
  intro X Y f
  apply to_single_hom_ext
  change (extendMap ((single E (.up ℕ) 0).map f) embeddingUpNat ≫
    (extendSingleIso embeddingUpNat Y 0 0 h).hom).f 0 =
    ((extendSingleIso embeddingUpNat X 0 0 h).hom ≫ (single E (.up ℤ) 0).map f).f 0
  rw [comp_f, comp_f, extendMap_f _ embeddingUpNat h, extendSingleIso_hom_f,
    extendSingleIso_hom_f, single_map_f_self, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private def evalExtend (E : Type*) [Category* E] [Abelian E] (n : ℕ) :
    embeddingUpNat.extendFunctor E ⋙ HomologicalComplex.eval E (.up ℤ) (n : ℤ) ≅
      HomologicalComplex.eval E (.up ℕ) n :=
  NatIso.ofComponents (fun K ↦ K.extendXIso embeddingUpNat (i := n) rfl) (fun {K L} f ↦ by
    change (extendMap f embeddingUpNat).f (n : ℤ) ≫ _ = _ ≫ f.f n
    refine (congrArg (· ≫ _) (extendMap_f f embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)).trans ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

private abbrev extended (F : SimplexCategory ⥤ C) :
    (C ⥤ ModuleCat.{u + 1} R) ⥤ CochainComplex (ModuleCat.{u + 1} R) ℤ :=
  cochains R F ⋙ embeddingUpNat.extendFunctor _

private instance additive_cochains (F : SimplexCategory ⥤ C) : (cochains R F).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun _ => rfl

private theorem extended_neg (F : SimplexCategory ⥤ C) (M : C ⥤ ModuleCat.{u + 1} R) (i : ℤ)
    (hi : i < 0) : IsZero (((extended F).obj M).X i) :=
  isZero_extend_X _ embeddingUpNat i (fun n ↦ by change (n : ℤ) ≠ i; omega)

/-- Each column is evaluation at an object, or zero. -/
private theorem quasiIso_column (F : SimplexCategory ⥤ C) {K L : CochainComplex (C ⥤ ModuleCat.{u + 1} R) ℕ}
    (f : K ⟶ L) [QuasiIso f] (i : ℤ) :
    QuasiIso (((extended F ⋙ HomologicalComplex.eval _ (.up ℤ) i ⋙ 𝟭 _).mapHomologicalComplex
      (.up ℕ)).map f) := by
  by_cases hi : i < 0
  · have (M : CochainComplex (C ⥤ ModuleCat.{u + 1} R) ℕ) : IsZero
        (((extended F ⋙ HomologicalComplex.eval _ (.up ℤ) i ⋙ 𝟭 _).mapHomologicalComplex
          (.up ℕ)).obj M) := by
      rw [IsZero.iff_id_eq_zero]
      ext n : 1
      exact (extended_neg F (M.X n) i hi).eq_of_src _ _
    have : IsIso (((extended F ⋙ HomologicalComplex.eval _ (.up ℤ) i ⋙ 𝟭 _).mapHomologicalComplex
        (.up ℕ)).map f) := (this K).isIso (this L) _
    infer_instance
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  let a : extended (R := R) F ⋙ HomologicalComplex.eval _ (.up ℤ) (n : ℤ) ⋙ 𝟭 _ ≅
      (evaluation C (ModuleCat.{u + 1} R)).obj (F.obj ⦋n⦌) :=
    Functor.isoWhiskerLeft (cochains R F) (evalExtend _ n)
  let b := NatIso.mapHomologicalComplex a (.up ℕ)
  have h : QuasiIso ((((evaluation C (ModuleCat.{u + 1} R)).obj
      (F.obj ⦋n⦌)).mapHomologicalComplex (.up ℕ)).map f) :=
    quasiIso_map_of_preservesHomology _ _
  refine (quasiIso_iff_comp_right _ (b.hom.app _)).mp ?_
  rw [b.hom.naturality]
  exact (quasiIso_iff_comp_left (b.hom.app _) _).mpr h

/-- Stacks, Tag 07JM. The derived limit of a diagram is the alternating complex of its values
on the coproducts of a weakly initial object. -/
theorem derivedLimit_nerve {F : SimplexCategory ⥤ C} (hF : IsNerve F)
    (M : C ⥤ ModuleCat.{u + 1} R) :
    Nonempty (DerivedCategory.Plus.ι.obj (testDiagramSections M) ≅
      LinearCech.derivedCoface (F ⋙ M)) := by
  obtain ⟨r⟩ := exists_diagramResolutions (C := C) (R := R)
  let P : (C ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R := lim
  let ε : P ⋙ single _ (.up ℤ) 0 ⟶ extended F :=
    Functor.whiskerLeft P (singleExtend _).inv ≫
      Functor.whiskerRight (augmentation F) (embeddingUpNat.extendFunctor _)
  have hε (J : C ⥤ ModuleCat.{u + 1} R) (_ : Injective J) : QuasiIso (ε.app J) := by
    have := quasiIso_augmentation hF J
    have : QuasiIso (extendMap ((augmentation F).app J) embeddingUpNat) :=
      (quasiIso_extendMap_iff _ _).mpr this
    exact quasiIso_comp (hφ' := this) ((singleExtend _).inv.app (P.obj J)) _
  obtain ⟨φ, hφ⟩ := r.total_rows (extended F) P (extended_neg F) ε hε
  obtain ⟨α, hα⟩ := r.total_columns (extended F) (extended_neg F) (ModuleCat.{u + 1} R)
  have := r.qi M
  have hα' : QuasiIso (α.app M) := hα M (𝟭 _) (quasiIso_column F (r.ι.app M))
  have := hφ M
  have := r.inj M
  let I : InjectiveResolution M := { cocomplex := r.I.obj M, ι := r.ι.app M }
  exact ⟨(asIso (DerivedCategory.Q.map (α.app M)) ≪≫
    (asIso (DerivedCategory.Q.map (φ.app M))).symm ≪≫
    DerivedCategory.Q.mapIso (Stacks.Cohomology.mapCochainComplexIso P I).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (Stacks.Cohomology.mapResolutionIsoRightDerived P I)).symm⟩

end Masullo.ADIV.PrimeComparison.ChaoticNerve
