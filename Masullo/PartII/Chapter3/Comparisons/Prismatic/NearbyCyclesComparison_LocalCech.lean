module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.ChaoticCech
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Fixed
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Semilinear

/-!
# Exact functors of compatible families on a nerve

Complete, Theorem II.3.8.4.1, p. 211; Stacks, Tag 07JM. Let `N` be the nerve of a weakly initial
object of a small category and `L` an exact functor from modules to abelian groups, for instance
a localization. The alternating complex of the values `L (M (N n))` computes the derived functors
of `M ↦ L (lim M)`. The comparison is compatible with semilinear transformations of `L`.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyCech

open Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal

section Exactness

variable {A : Type u} [CommRing A] (S : Submonoid A)

instance instLocalizationHomology : (additiveLocalization S).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun X hX => by
    rw [ShortComplex.ab_exact_iff_function_exact]
    exact IsLocalizedModule.map_exact S (LocalizedModule.mkLinearMap S X.X₁)
      (LocalizedModule.mkLinearMap S X.X₂) (LocalizedModule.mkLinearMap S X.X₃) X.f.hom X.g.hom
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact X).mp hX)

end Exactness

variable {C : Type (u + 1)} [SmallCategory C] {R : Type (u + 1)} [CommRing R]
variable (N : SimplexCategory ⥤ C)

section Limit

private theorem cochains_d (M : C ⥤ ModuleCat.{u + 1} R) (n : ℕ) :
    ((cochains R N).obj M).d n (n + 1) = AlternatingCofaceMapComplex.objD (N ⋙ M) n :=
  Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (N ⋙ M) n

private theorem comp_objD (X : CosimplicialObject (ModuleCat.{u + 1} R))
    {A : ModuleCat.{u + 1} R} (f : A ⟶ X.obj ⦋0⦌) (h : f ≫ X.δ (0 : Fin 2) = f ≫ X.δ 1) :
    f ≫ AlternatingCofaceMapComplex.objD X 0 = 0 := by
  dsimp only [AlternatingCofaceMapComplex.objD]
  rw [Preadditive.comp_sum, Fin.sum_univ_two, Preadditive.comp_zsmul, Preadditive.comp_zsmul, h]
  simp

private theorem restriction_d (M : C ⥤ ModuleCat.{u + 1} R) :
    limit.π M (N.obj ⦋0⦌) ≫ ((cochains R N).obj M).d 0 1 = 0 :=
  (congrArg (limit.π M (N.obj ⦋0⦌) ≫ ·) (cochains_d N M 0)).trans
    (comp_objD (N ⋙ M) (limit.π M (N.obj ⦋0⦌))
      ((limit.w M (N.map (SimplexCategory.δ 0))).trans
        (limit.w M (N.map (SimplexCategory.δ 1))).symm))

private def augmentation :
    (lim : (C ⥤ ModuleCat.{u + 1} R) ⥤ _) ⋙ CochainComplex.single₀ _ ⟶ cochains R N where
  app M := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨limit.π M (N.obj ⦋0⦌), restriction_d N M⟩
  naturality M M' f := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
    refine (congrArg (_ ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := (cochains R N).obj M') (limit.π M' (N.obj ⦋0⦌)) _)).trans
      (Eq.trans ?_ (congrArg (· ≫ ((cochains R N).map f).f 0)
        (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (cochains R N).obj M) (limit.π M (N.obj ⦋0⦌)) _).symm))
    exact limMap_π f (N.obj ⦋0⦌)

private theorem augmentation_f_zero (M : C ⥤ ModuleCat.{u + 1} R) :
    ((augmentation N).app M).f 0 = limit.π M (N.obj ⦋0⦌) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

variable {N}

private theorem mono_restriction (hF : IsNerve N) (M : C ⥤ ModuleCat.{u + 1} R) :
    Mono (limit.π M (N.obj ⦋0⦌)) where
  right_cancellation g h e := by
    refine limit.hom_ext fun c => ?_
    obtain ⟨s⟩ := hF.weak c
    rw [← limit.w M s, ← Category.assoc, e, Category.assoc]

private theorem exists_section (hF : IsNerve N) (M : C ⥤ ModuleCat.{u + 1} R) (x : M.obj (N.obj ⦋0⦌))
    (hx : (AlternatingCofaceMapComplex.objD (N ⋙ M) 0).hom x = 0) :
    ∃ y : (lim.obj M : ModuleCat.{u + 1} R), (limit.π M (N.obj ⦋0⦌)).hom y = x := by
  have hd : (M.map (N.map (SimplexCategory.δ (0 : Fin 2)))).hom x =
      (M.map (N.map (SimplexCategory.δ (1 : Fin 2)))).hom x := by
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
  refine (ConcreteCategory.congr_hom (limit.lift_π k (N.obj ⦋0⦌)) (1 : R)).trans ?_
  change (1 : R) • (M.map (s _)).hom x = x
  rw [one_smul, map_eq_of_faces hF M x hd (s _) (𝟙 _), M.map_id]
  rfl

private theorem exact_of_eq {X : ShortComplex (ModuleCat.{u + 1} R)} (h : X.Exact)
    {f : X.X₁ ⟶ X.X₂} {g : X.X₂ ⟶ X.X₃} (hf : f = X.f) (hg : g = X.g) :
    (ShortComplex.mk f g (by rw [hf, hg]; exact ShortComplex.zero X)).Exact := by
  subst f g
  exact h

private theorem quasiIso_augmentation (hF : IsNerve N) (J : C ⥤ ModuleCat.{u + 1} R) [Injective J] :
    QuasiIso ((augmentation N).app J) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have hz := augmentation_f_zero N J
      constructor
      · refine exact_of_eq (X := ShortComplex.mk _ _ (restriction_d N J)) ?_ hz rfl
        refine (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ?_
        exact exists_section hF J x
          ((congrArg (fun d => d.hom x) (cochains_d N J 0)).symm.trans hx)
      · exact (congrArg (fun f => Mono f) hz).mpr (mono_restriction hF J)
    all_goals rfl
  | succ n =>
    refine (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n)).mpr ?_
    refine (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mpr ?_
    refine (ShortComplex.moduleCat_exact_iff _).mpr fun z hz => ?_
    obtain ⟨y, hy⟩ := exact_succ hF J n z
      ((congrArg (fun d => d.hom z) (cochains_d N J (n + 1))).symm.trans hz)
    exact ⟨y, (congrArg (fun d => d.hom y) (cochains_d N J n)).trans hy⟩

end Limit

section Coefficients

variable (L : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1}) [L.Additive]

/-- Apply `L` to the compatible families. -/
@[expose] def familySections : (C ⥤ ModuleCat.{u + 1} R) ⥤ AddCommGrpCat.{u + 1} := lim ⋙ L

/-- The alternating complex of the values of `L` on the nerve. -/
@[expose] def nerveCochains : (C ⥤ ModuleCat.{u + 1} R) ⥤ CochainComplex AddCommGrpCat.{u + 1} ℕ :=
  (Functor.whiskeringLeft _ _ _).obj N ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙
    alternatingCofaceMapComplex _

instance instFamilySectionsAdditive : (familySections (C := C) L).Additive := by
  unfold familySections
  infer_instance

instance instNerveCochainsAdditive : (nerveCochains N L).Additive where
  map_add {_ _ f g} := HomologicalComplex.hom_ext _ _ fun n =>
    L.map_add (f := f.app (N.obj ⦋n⦌)) (g := g.app (N.obj ⦋n⦌))

private theorem nerveCochains_d (M : C ⥤ ModuleCat.{u + 1} R) (n : ℕ) :
    ((nerveCochains N L).obj M).d n (n + 1) = L.map (((cochains R N).obj M).d n (n + 1)) := by
  have h₁ : ((nerveCochains N L).obj M).d n (n + 1) =
      AlternatingCofaceMapComplex.objD ((N ⋙ M) ⋙ L) n :=
    Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d ((N ⋙ M) ⋙ L) n
  rw [h₁, cochains_d]
  exact ((L.map_sum (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) •
    (N ⋙ M).map (SimplexCategory.δ i)) Finset.univ).trans
      (Finset.sum_congr rfl fun i _ => L.map_zsmul)).symm

private theorem family_d (M : C ⥤ ModuleCat.{u + 1} R) :
    L.map (limit.π M (N.obj ⦋0⦌)) ≫ ((nerveCochains N L).obj M).d 0 1 = 0 := by
  exact (congrArg (_ ≫ ·) (nerveCochains_d N L M 0)).trans ((L.map_comp _ _).symm.trans
    ((congrArg L.map (restriction_d N M)).trans (L.map_zero _ _)))

/-- Restrict a compatible family to the weakly initial object. -/
def familyAugmentation : familySections (C := C) L ⋙ CochainComplex.single₀ _ ⟶ nerveCochains N L where
  app M := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨L.map (limit.π M (N.obj ⦋0⦌)), family_d N L M⟩
  naturality M M' f := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
    refine (congrArg (_ ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := (nerveCochains N L).obj M') (L.map (limit.π M' (N.obj ⦋0⦌))) _)).trans
      (Eq.trans ?_ (congrArg (· ≫ ((nerveCochains N L).map f).f 0)
        (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (nerveCochains N L).obj M) (L.map (limit.π M (N.obj ⦋0⦌))) _).symm))
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (limMap_π f (N.obj ⦋0⦌))).trans (L.map_comp _ _))

theorem familyAugmentation_zero (M : C ⥤ ModuleCat.{u + 1} R) :
    ((familyAugmentation N L).app M).f 0 = L.map (limit.π M (N.obj ⦋0⦌)) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def nerveIso (M : C ⥤ ModuleCat.{u + 1} R) :
    (L.mapHomologicalComplex (.up ℕ)).obj ((cochains R N).obj M) ≅ (nerveCochains N L).obj M :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun i j h => by
    obtain rfl : i + 1 = j := h
    exact (Category.id_comp _).trans ((nerveCochains_d N L M i).trans (Category.comp_id _).symm)

variable {N}

/-- On injective diagrams the alternating complex resolves the compatible families. -/
theorem quasiIso_familyAugmentation [L.PreservesHomology] (hN : IsNerve N)
    (J : C ⥤ ModuleCat.{u + 1} R) (hJ : Injective J) :
    QuasiIso ((familyAugmentation N L).app J) := by
  have h := quasiIso_augmentation hN J
  have h' : QuasiIso ((L.mapHomologicalComplex (.up ℕ)).map ((augmentation N).app J)) :=
    quasiIso_map_of_preservesHomology _ _
  have e : (familyAugmentation N L).app J =
      (singleMapHomologicalComplex L (.up ℕ) 0).inv.app _ ≫
        (L.mapHomologicalComplex (.up ℕ)).map ((augmentation N).app J) ≫ (nerveIso N L J).hom := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe]
    refine (familyAugmentation_zero N L J).trans ?_
    have a : ((singleMapHomologicalComplex L (.up ℕ) 0).inv.app (lim.obj J)).f 0 = 𝟙 _ :=
      (singleMapHomologicalComplex_inv_app_self _ _ _ _).trans (by
        refine (congrArg (_ ≫ ·) (L.map_id _)).trans (Category.comp_id _))
    change _ = ((singleMapHomologicalComplex L (.up ℕ) 0).inv.app (lim.obj J)).f 0 ≫
      L.map (((augmentation N).app J).f 0) ≫ 𝟙 _
    rw [a, augmentation_f_zero]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hs : IsIso ((singleMapHomologicalComplex L (.up ℕ) 0).inv.app (lim.obj J)) :=
    ((singleMapHomologicalComplex L (.up ℕ) 0).app (lim.obj J)).symm.isIso_hom
  have hr : QuasiIso ((L.mapHomologicalComplex (.up ℕ)).map ((augmentation N).app J) ≫
      (nerveIso N L J).hom) := (quasiIso_iff_comp_right _ _).mpr h'
  rw [e]
  have hq : QuasiIso ((singleMapHomologicalComplex L (.up ℕ) 0).inv.app (lim.obj J)) :=
    @quasiIso_of_isIso _ _ _ _ _ _ _ _ hs inferInstance inferInstance
  exact quasiIso_comp (hφ := hq) (hφ' := hr) _ _

section Twist

variable (σ : R →+* R) {L} (t : ModuleCat.restrictScalars.{u + 1} σ ⋙ L ⟶ L)

variable (C) in
/-- Twist the scalars of a diagram. -/
@[expose] def diagramTwist : (C ⥤ ModuleCat.{u + 1} R) ⥤ C ⥤ ModuleCat.{u + 1} R :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{u + 1} σ)

/-- A semilinear transformation on the compatible families. -/
@[expose] def familyUntwist : diagramTwist C σ ⋙ familySections L ⟶ familySections L where
  app M := L.map (preservesLimitIso (ModuleCat.restrictScalars.{u + 1} σ) M).inv ≫ t.app (lim.obj M)
  naturality M M' f := by
    have h := congrArg L.map (twistFamilyNat σ f)
    rw [L.map_comp, L.map_comp] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (t.naturality (lim.map f))

variable (N) in
/-- A semilinear transformation on the alternating complexes. -/
@[expose] def cochainUntwist : diagramTwist C σ ⋙ nerveCochains N L ⟶ nerveCochains N L where
  app M := (alternatingCofaceMapComplex _).map (Functor.whiskerLeft (N ⋙ M) t)
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun n => t.naturality (f.app (N.obj ⦋n⦌))

/-- The augmentation is compatible with semilinear transformations. -/
theorem familyAugmentation_untwist (M : C ⥤ ModuleCat.{u + 1} R) :
    (familyAugmentation N L).app ((diagramTwist C σ).obj M) ≫ (cochainUntwist N σ t).app M =
      (CochainComplex.single₀ _).map ((familyUntwist σ t).app M) ≫ (familyAugmentation N L).app M := by
  let U := ModuleCat.restrictScalars.{u + 1} σ
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
  refine (congrArg (· ≫ _) (familyAugmentation_zero N L _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (familyAugmentation_zero N L M)).symm)
  change L.map (limit.π (M ⋙ U) (N.obj ⦋0⦌)) ≫ t.app (M.obj (N.obj ⦋0⦌)) =
    (L.map (preservesLimitIso U M).inv ≫ t.app (lim.obj M)) ≫ L.map (limit.π M (N.obj ⦋0⦌))
  have h := t.naturality (limit.π M (N.obj ⦋0⦌))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) (Eq.trans (congrArg L.map ?_) (L.map_comp _ _))
  exact (preservesLimitIso_inv_π U M (N.obj ⦋0⦌)).symm

end Twist

end Coefficients

end Masullo.Foundations.PrismaticSite.NearbyCech
