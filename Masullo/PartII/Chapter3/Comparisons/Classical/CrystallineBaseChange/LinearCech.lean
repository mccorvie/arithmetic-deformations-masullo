module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearAugmentation
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FunctorialResolutions
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearSheaves
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Total
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! The linear Čech complex computes derived global sections over the base ring. -/

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
  Crystalline.GlobalCrystallineSituation.SmallSite.instWEqualsLocallyBijectiveAddCommGrpCat

attribute [local instance] HasDerivedCategory.standard

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open AlgebraicGeometry ComplexShape HomologicalComplex

universe u

namespace Masullo.ADIV.PrimeComparison.LinearCech

variable {S : Crystalline.GlobalCrystallineSituation.{u}}

private def singleExtend (C : Type*) [Category* C] [Abelian C] :
    CochainComplex.single₀ C ⋙ embeddingUpNat.extendFunctor C ≅ single C (.up ℤ) 0 := by
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  refine NatIso.ofComponents (fun X ↦ extendSingleIso embeddingUpNat X 0 0 h) ?_
  intro X Y f
  apply to_single_hom_ext
  change (extendMap ((single C (.up ℕ) 0).map f) embeddingUpNat ≫
    (extendSingleIso embeddingUpNat Y 0 0 h).hom).f 0 =
    ((extendSingleIso embeddingUpNat X 0 0 h).hom ≫ (single C (.up ℤ) 0).map f).f 0
  rw [comp_f, comp_f, extendMap_f _ embeddingUpNat h, extendSingleIso_hom_f,
    extendSingleIso_hom_f, single_map_f_self, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private def evalExtend (C : Type*) [Category* C] [Abelian C] (n : ℕ) :
    embeddingUpNat.extendFunctor C ⋙ HomologicalComplex.eval C (.up ℤ) (n : ℤ) ≅
      HomologicalComplex.eval C (.up ℕ) n :=
  NatIso.ofComponents (fun K ↦ K.extendXIso embeddingUpNat (i := n) rfl) (fun {K L} f ↦ by
    change (extendMap f embeddingUpNat).f (n : ℤ) ≫ _ = _ ≫ f.f n
    refine (congrArg (· ≫ _) (extendMap_f f embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)).trans ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

private theorem grothendieck_modules (Λ : Type u) [Ring Λ] :
    IsGrothendieckAbelian.{u + 1} (ModuleCat.{u + 1} Λ) := by
  refine { ab5OfSize := ⟨fun D _ _ ↦ ?_⟩ }
  exact HasExactColimitsOfShape.domain_of_functor D
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

private theorem exists_siteResolutions :
    Nonempty (Masullo.ADIII.Resolutions (BaseModuleSheaf S)) := by
  have := grothendieck_modules.{u} Γ(S.S.scheme, ⊤)
  have : IsGrothendieckAbelian.{u + 1} (BaseModuleSheaf S) :=
    Sheaf.isGrothendieckAbelian_of_small (smallTopology S) (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤))
  exact exists_resolutions.{u + 1} (BaseModuleSheaf S)

section Column

variable (T : SimplicialObject (ℕ ⥤ CrystallineThickening S))

private instance additive_linearSections : (linearSections T).Additive where
  map_add {G H f g} := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ limit.hom_ext fun e ↦ ?_
    let a := (T.obj (op ⦋n⦌)).op
    refine (limMap_π (Functor.whiskerLeft a (f + g).hom) e).trans ?_
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ (limMap (Functor.whiskerLeft a f.hom))
      (limMap (Functor.whiskerLeft a g.hom)) (limit.π (a ⋙ H.obj) e)).symm
    rw [limMap_π, limMap_π]
    exact Preadditive.comp_add _ _ _ _ _ _

private abbrev extended : BaseModuleSheaf S ⥤ CochainComplex (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) ℤ :=
  linearSections T ⋙ embeddingUpNat.extendFunctor _

private theorem extended_neg (N : BaseModuleSheaf S) (i : ℤ) (hi : i < 0) :
    IsZero (((extended T).obj N).X i) :=
  isZero_extend_X _ embeddingUpNat i (fun n ↦ by change (n : ℤ) ≠ i; omega)

private abbrev toGroups := forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}

/-- A column of the linear Čech complex, after forgetting the module structure. -/
private def columnIso (n : ℕ) :
    extended T ⋙ HomologicalComplex.eval _ (.up ℤ) (n : ℤ) ⋙ toGroups ≅
      baseForget S ⋙ levelTowerFunctor (T.obj (op ⦋n⦌)) ⋙ lim :=
  Functor.isoWhiskerLeft (linearSections T) (Functor.isoWhiskerRight (evalExtend _ n) toGroups) ≪≫
    Functor.isoWhiskerRight (linearSectionsForget T) (HomologicalComplex.eval _ _ n)

private theorem isZero_row (F : BaseModuleSheaf S ⥤ AddCommGrpCat.{u + 1}) [F.Additive]
    (hF : ∀ N, IsZero (F.obj N)) {K L : CochainComplex (BaseModuleSheaf S) ℕ} (f : K ⟶ L) :
    QuasiIso ((F.mapHomologicalComplex _).map f) := by
  have (M : CochainComplex (BaseModuleSheaf S) ℕ) : IsZero ((F.mapHomologicalComplex _).obj M) := by
    rw [IsZero.iff_id_eq_zero]
    ext n : 1
    exact (hF _).eq_of_src _ _
  have : IsIso ((F.mapHomologicalComplex _).map f) := (this K).isIso (this L) _
  infer_instance

private theorem vanishing_zero (F : Sheaf (smallTopology S) AddCommGrpCat.{u + 1}) (h : IsZero F) :
    VanishingOnLevels07Q9 T F := fun _ _ n _ ↦
  (((sectionsFunctorOver S _).rightDerived n).map_isZero h).of_iso
    (overCohomologyIsoRightDerivedSections S _ F n)

private theorem transitions_zero (F : Sheaf (smallTopology S) AddCommGrpCat.{u + 1})
    (h : IsZero F) : HasSurjectiveLevelTransitions T F := fun n e _ ↦
  have : Subsingleton (F.obj.obj (op ((T.obj (op ⦋n⦌)).obj e))) :=
    AddCommGrpCat.subsingleton_of_isZero ((sectionsFunctorOver S _).map_isZero h)
  ⟨0, Subsingleton.elim _ _⟩

variable {T} in
private theorem quasiIso_column (hT : HasAffineMonoLevels T) (R : Masullo.ADIII.Resolutions (BaseModuleSheaf S))
    (N : BaseModuleSheaf S) (hv : VanishingOnLevels07Q9 T ((baseForget S).obj N))
    (hs : HasSurjectiveLevelTransitions T ((baseForget S).obj N)) (i : ℤ) :
    QuasiIso (((extended T ⋙ HomologicalComplex.eval _ (.up ℤ) i ⋙ toGroups).mapHomologicalComplex
      (.up ℕ)).map (R.ι.app N)) := by
  by_cases hi : i < 0
  · exact isZero_row _
      (fun M ↦ toGroups.map_isZero (extended_neg T M i hi)) _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  let a := NatIso.mapHomologicalComplex (columnIso T n) (.up ℕ)
  have hz (k : ℕ) (hk : k ≠ 0) :
      IsZero ((((baseForget S).mapHomologicalComplex (.up ℕ)).obj
        ((CochainComplex.single₀ _).obj N)).X k) :=
    (baseForget S).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk)
  have := R.qi N
  have h := quasiIso_row (T := T) (((baseForget S).mapHomologicalComplex (.up ℕ)).map (R.ι.app N))
    (fun k ↦ by
      by_cases hk : k = 0
      · subst k; exact hv
      · exact vanishing_zero T _ (hz k hk))
    (fun k ↦ by
      by_cases hk : k = 0
      · subst k; exact hs
      · exact transitions_zero T _ (hz k hk))
    (fun k ↦ have := R.inj N k
      vanishingOnLevels07Q9_of_vanishing07JJ hT (vanishing_baseForget ((R.I.obj N).X k)))
    (fun k ↦ have := R.inj N k
      transitions_baseForget hT ((R.I.obj N).X k)) n
  have h' : QuasiIso (((baseForget S ⋙ levelTowerFunctor (T.obj (op ⦋n⦌)) ⋙ lim).mapHomologicalComplex
      (.up ℕ)).map (R.ι.app N)) := h
  refine (quasiIso_iff_comp_right _ (a.hom.app _)).mp ?_
  rw [a.hom.naturality]
  exact (quasiIso_iff_comp_left (a.hom.app _) _).mpr h'

end Column

section WholeSpace

variable [IsAffine S.X] [IsAffine S.S.scheme]

/-- The limits of sections of a module sheaf along the crystalline pro-covering compute its
derived global sections, with the action of the global functions on the base. -/
theorem linear_comparison (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (N : BaseModuleSheaf S) (hv : Vanishing07JJ S ((baseForget S).obj N))
    (hs : HasSurjectiveLevelTransitions (wholeSpaceSystem S hp) ((baseForget S).obj N)) :
    Nonempty (DerivedCategory.Q.obj
        (((linearSections (wholeSpaceSystem S hp)).obj N).extend embeddingUpNat) ≅
      DerivedCategory.Plus.ι.obj ((baseLinearGlobalSections S).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj N))) := by
  let T := wholeSpaceSystem S hp
  have hT := hasAffineMonoLevels_wholeSpaceSystem hp
  obtain ⟨R⟩ := exists_siteResolutions (S := S)
  let P := baseLinearGlobalSections S
  let ε : P ⋙ single _ (.up ℤ) 0 ⟶ extended T :=
    Functor.whiskerLeft P (singleExtend _).inv ≫
      Functor.whiskerRight (augmentation T) (embeddingUpNat.extendFunctor _)
  have hε (J : BaseModuleSheaf S) (_ : Injective J) : QuasiIso (ε.app J) := by
    have := quasiIso_augmentation hp J
    have : QuasiIso (extendMap ((augmentation T).app J) embeddingUpNat) :=
      (quasiIso_extendMap_iff _ _).mpr this
    exact quasiIso_comp (hφ' := this) ((singleExtend _).inv.app (P.obj J)) _
  obtain ⟨φ, hφ⟩ := R.total_rows (extended T) P (extended_neg T) ε hε
  obtain ⟨α, hα⟩ := R.total_columns (extended T) (extended_neg T) AddCommGrpCat.{u + 1}
  have hα' : QuasiIso (α.app N) := (quasiIso_map_iff_of_preservesHomology _ toGroups).mp
    (hα N toGroups (quasiIso_column hT R N (vanishingOnLevels07Q9_of_vanishing07JJ hT hv) hs))
  have := hφ N
  have := R.qi N
  have := R.inj N
  let I : InjectiveResolution N := { cocomplex := R.I.obj N, ι := R.ι.app N }
  exact ⟨asIso (DerivedCategory.Q.map (α.app N)) ≪≫
    (asIso (DerivedCategory.Q.map (φ.app N))).symm ≪≫
    DerivedCategory.Q.mapIso (Stacks.Cohomology.mapCochainComplexIso P I).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (Stacks.Cohomology.mapResolutionIsoRightDerived P I)⟩

end WholeSpace

end Masullo.ADIV.PrimeComparison.LinearCech
