module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.TowerSections
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.WholeSpaceSystemDerived
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearSheaves

/-! The linear Čech complex of the crystalline pro-covering of an affine scheme, and its
augmentation by global sections. -/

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
open scoped AlgebraicGeometry

universe u

namespace Masullo.ADIV.PrimeComparison.LinearCech

variable {S : Crystalline.GlobalCrystallineSituation.{u}}

section Definitions

variable (T : SimplicialObject (ℕ ⥤ CrystallineThickening S))

/-- The Čech complex of module sheaves: its degree n term is the limit over the levels of the
sections on the n-th tower, with its module structure over the base. -/
@[expose] def linearSections :
    BaseModuleSheaf S ⥤ CochainComplex (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) ℕ :=
  sheafToPresheaf _ _ ⋙ terms T _ ⋙ alternatingCofaceMapComplex _

/-- Forgetting the module structure gives the abelian Čech complex. -/
@[expose] def linearSectionsForget :
    linearSections T ⋙ (forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤))
        AddCommGrpCat.{u + 1}).mapHomologicalComplex _ ≅
      baseForget S ⋙ sheafToPresheaf _ _ ⋙ sectionsComplexFunctor T :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ _)
    (complexMap T (forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}))

theorem linearSectionsForget_π (G : BaseModuleSheaf S) (n : ℕ) (e : ℕᵒᵖ) :
    ((linearSectionsForget T).hom.app G).f n ≫
        limit.π ((T.obj (op ⦋n⦌)).op ⋙ ((baseForget S).obj G).obj) e =
      (forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}).map
        (limit.π ((T.obj (op ⦋n⦌)).op ⋙ G.obj) e) := by
  refine (congrArg (· ≫ _) ?_).trans (preservesLimitIso_hom_π (forget₂ _ _)
    ((T.obj (op ⦋n⦌)).op ⋙ G.obj) e)
  exact Category.id_comp _

/-- Restriction of global sections to the levels in degree zero. -/
@[expose] def restriction (G : BaseModuleSheaf S) :
    (baseLinearGlobalSections S).obj G ⟶ ((linearSections T).obj G).X 0 :=
  limit.lift ((T.obj (op ⦋0⦌)).op ⋙ G.obj)
    { pt := (baseLinearGlobalSections S).obj G
      π :=
        { app e := Sheaf.ΓRes G (op ((T.obj (op ⦋0⦌)).obj e.unop))
          naturality _ _ _ := (Category.id_comp _).trans (Sheaf.ΓRes_map G _).symm } }

theorem restriction_π (G : BaseModuleSheaf S) (e : ℕᵒᵖ) :
    restriction T G ≫ limit.π ((T.obj (op ⦋0⦌)).op ⋙ G.obj) e =
      Sheaf.ΓRes G (op ((T.obj (op ⦋0⦌)).obj e.unop)) :=
  limit.lift_π _ _

private theorem restriction_δ (G : BaseModuleSheaf S) (i : Fin 2) (e : ℕᵒᵖ) :
    (restriction T G ≫ ((terms T _).obj G.obj).δ i) ≫
        limit.π ((T.obj (op ⦋1⦌)).op ⋙ G.obj) e =
      Sheaf.ΓRes G (op ((T.obj (op ⦋1⦌)).obj e.unop)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (restriction T G ≫ ·)
    (limMap_π (Functor.whiskerRight (NatTrans.op (T.map (SimplexCategory.δ i).op)) G.obj) e)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (restriction_π T G e)).trans ?_)
  exact Sheaf.ΓRes_map G _

private theorem comp_objD {V : Type*} [Category* V] [Preadditive V] (X : CosimplicialObject V)
    {A : V} (f : A ⟶ X.obj ⦋0⦌) (h : f ≫ X.δ (0 : Fin 2) = f ≫ X.δ 1) :
    f ≫ AlternatingCofaceMapComplex.objD X 0 = 0 := by
  dsimp only [AlternatingCofaceMapComplex.objD]
  rw [Preadditive.comp_sum, Fin.sum_univ_two, Preadditive.comp_zsmul, Preadditive.comp_zsmul, h]
  simp

theorem restriction_d (G : BaseModuleSheaf S) :
    restriction T G ≫ ((linearSections T).obj G).d 0 1 = 0 := by
  have h : restriction T G ≫ ((terms T _).obj G.obj).δ (0 : Fin 2) =
      restriction T G ≫ ((terms T _).obj G.obj).δ 1 :=
    limit.hom_ext fun e ↦ (restriction_δ T G 0 e).trans (restriction_δ T G 1 e).symm
  exact (congrArg (restriction T G ≫ ·) (Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d
    ((terms T _).obj G.obj) 0)).trans (comp_objD ((terms T _).obj G.obj) (restriction T G) h)

/-- The natural augmentation of the linear Čech complex by global sections. -/
@[expose] def augmentation : baseLinearGlobalSections S ⋙ CochainComplex.single₀ _ ⟶ linearSections T where
  app G := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨restriction T G, restriction_d T G⟩
  naturality G H f := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
    refine (congrArg (_ ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := (linearSections T).obj H) (restriction T H) _)).trans
      (Eq.trans ?_ (congrArg (· ≫ ((linearSections T).map f).f 0)
        (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (linearSections T).obj G) (restriction T G) _).symm))
    refine limit.hom_ext fun e ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restriction_π T H e)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (restriction T G ≫ ·)
      (limMap_π (Functor.whiskerLeft (T.obj (op ⦋0⦌)).op f.hom) e)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (restriction_π T G e)).symm
    exact Sheaf.ΓRes_naturality f _

theorem augmentation_f_zero (G : BaseModuleSheaf S) :
    ((augmentation T).app G).f 0 = restriction T G :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end Definitions

section Rows

open Stacks.ProCech

variable {T : SimplicialObject (ℕ ⥤ CrystallineThickening S)}

/-- Every object lies over the whole scheme. -/
private theorem liesTop (B : CrystallineThickening S) : LiesOver S ⊤ B := le_top

private instance : (LiesOver S ⊤).ι.EssSurj where
  mem_essImage X := ⟨⟨X, liesTop X⟩, ⟨Iso.refl _⟩⟩

private instance : (LiesOver S ⊤).ι.IsEquivalence where

private def sectionsIso (G : BaseModuleSheaf S) :
    (forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}).obj
        ((baseLinearGlobalSections S).obj G) ≅ sectionsOver (LiesOver S ⊤) ((baseForget S).obj G).obj :=
  ((Functor.Initial.isLimitWhiskerEquiv (LiesOver S ⊤).ι.op _).symm
    (isLimitOfPreserves (forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1})
      (Sheaf.isLimitConeΓ G))).conePointUniqueUpToIso (limit.isLimit _)

private theorem sectionsIso_π (G : BaseModuleSheaf S) (B : CrystallineThickening S)
    (hB : LiesOver S ⊤ B) :
    (sectionsIso G).hom ≫ sectionsOverπ (LiesOver S ⊤) ((baseForget S).obj G).obj B hB =
      (forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}).map
        (Sheaf.ΓRes G (op B)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _
    (op (⟨B, hB⟩ : (LiesOver S ⊤).FullSubcategory))

private theorem restriction_exact (hT : IsOpenProCovering S ⊤ T) (G : BaseModuleSheaf S) :
    (ShortComplex.mk _ _ (restriction_d T G)).Exact ∧ Mono (restriction T G) := by
  let F := forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}
  let H := (baseForget S).obj G
  let c := (linearSectionsForget T).app G
  let q (n : ℕ) : F.obj (((linearSections T).obj G).X n) ≅
      (Stacks.ProCech.sectionsComplex T H.obj).X n := (HomologicalComplex.eval _ _ n).mapIso c
  have hc : F.map (restriction T G) ≫ (q 0).hom =
      (sectionsIso G).hom ≫ Stacks.ProCech.augmentation hT.liesOver H.obj := by
    refine limit.hom_ext fun e ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (linearSectionsForget_π T G 0 e)).trans ?_)
    refine (F.map_comp _ _).symm.trans ((congrArg F.map (restriction_π T G e)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (_ ≫ ·) (augmentation_π hT.liesOver H.obj e.unop)).trans
      (sectionsIso_π G _ _)).symm
  have hd : F.map (((linearSections T).obj G).d 0 1) ≫ (q 1).hom =
      (q 0).hom ≫ (Stacks.ProCech.sectionsComplex T H.obj).d 0 1 := (c.hom.comm 0 1).symm
  have h1 := augmentation_exact H (liesOver_of_hom S ⊤) hT.liesOver
    hT.affine_covers hT.reach hT.isProProductAt
  have h2 := mono_augmentation H (liesOver_of_hom S ⊤) hT.liesOver hT.affine_covers hT.reach
  constructor
  · rw [← ShortComplex.exact_map_iff_of_faithful _ F]
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (sectionsIso G) (q 0) (q 1)
      hc.symm hd.symm)).mpr h1
  · have : Mono (F.map (restriction T G) ≫ (q 0).hom) := hc ▸ mono_comp _ _
    exact F.mono_of_mono_map (mono_of_mono _ (q 0).hom)

end Rows

section WholeSpace

open AlgebraicGeometry

variable [IsAffine S.X] [IsAffine S.S.scheme]

private theorem isZero_cohomology (J : BaseModuleSheaf S) [Injective J] (j : ℕ) (hj : 0 < j) :
    IsZero ((cohomologyFunctor S j).obj ((baseForget S).obj J)) :=
  ((Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).mp
    (rightAcyclic_globalSections_baseForget_obj_of_injective S J) j hj).of_iso
      ((rightDerivedGlobalSectionsIso S j).app _).symm

private theorem exactAt_linearSections (hp : IsNilpotent (S.p : Γ(S.X, ⊤)))
    [WholeSpacePresentation S hp] (J : BaseModuleSheaf S) [Injective J] (j : ℕ) (hj : 0 < j) :
    ((linearSections (wholeSpaceSystem S hp)).obj J).ExactAt j := by
  let F := forget₂ (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤)) AddCommGrpCat.{u + 1}
  have h : ((F.mapHomologicalComplex _).obj
      ((linearSections (wholeSpaceSystem S hp)).obj J)).ExactAt j :=
    (((isZero_cohomology J j hj).of_iso (wholeSpaceSystemDerivedHomologyIsoOfAbelian hp _
      (vanishing_baseForget J) (transitions_baseForget (hasAffineMonoLevels_wholeSpaceSystem hp) J)
      j)) |> (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr).of_iso
        ((linearSectionsForget (wholeSpaceSystem S hp)).app J).symm
  exact (ShortComplex.exact_map_iff_of_faithful _ F).mp h

private theorem exact_of_eq {V : Type*} [Category* V] [Limits.HasZeroMorphisms V]
    {X : ShortComplex V} (h : X.Exact) {f : X.X₁ ⟶ X.X₂} {g : X.X₂ ⟶ X.X₃}
    (hf : f = X.f) (hg : g = X.g) : (ShortComplex.mk f g (by rw [hf, hg]; exact ShortComplex.zero X)).Exact := by
  subst f g
  exact h

/-- On an injective module sheaf the Čech complex resolves the global sections. -/
theorem quasiIso_augmentation (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (J : BaseModuleSheaf S) [Injective J] :
    QuasiIso ((augmentation (wholeSpaceSystem S hp)).app J) := by
  have h := restriction_exact (isOpenProCovering_wholeSpaceSystem hp) J
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · have hz := augmentation_f_zero (wholeSpaceSystem S hp) J
      constructor
      · exact exact_of_eq h.1 hz rfl
      · exact (congrArg (fun f ↦ Mono f) hz).mpr h.2
    all_goals rfl
  | succ n =>
    exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n)).mpr
      (exactAt_linearSections hp J _ (Nat.succ_pos n))

end WholeSpace

end Masullo.ADIV.PrimeComparison.LinearCech
