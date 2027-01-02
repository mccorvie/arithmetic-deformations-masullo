module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Semilinear
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.TotalRowComparison
import StacksFrontier.Algebra.Homology.TotalComplexFiniteSupport

/-!
# Row and column maps with a common corner

Used for Complete, Theorem II.3.8.4.1, p. 211. Let `F` be a functor to complexes augmented by a
functor `P`. For a complex `K` augmented by an object `M` there are two maps to the total complex
of `F K`: from `P K` along the rows and from `F M` along the columns. Here they are given by the
inclusions of summands, and `corner_square` shows that they agree on `P M`, which sits in
bidegree `(0, 0)` of both. This is what allows one to follow a section through the comparison.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory Limits HomologicalComplex ComplexShape NearbyTotal
open StacksDraft.TotalComplexQuasiIso

section Units

variable (B : Type*) [Category* B] [Abelian B] [HasCoproducts.{0} B]

/-- Extension by zero of an object placed in degree zero. -/
@[expose] def singleExt : CochainComplex.single₀ B ⋙ embeddingUpNat.extendFunctor B ≅ single B (.up ℤ) 0 :=
  NatIso.ofComponents (fun X ↦ extendSingleIso embeddingUpNat X 0 0 rfl) (by
    intro X Y f
    have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
    apply to_single_hom_ext
    change (extendMap ((single B (.up ℕ) 0).map f) embeddingUpNat ≫
      (extendSingleIso embeddingUpNat Y 0 0 h).hom).f 0 =
      ((extendSingleIso embeddingUpNat X 0 0 h).hom ≫ (single B (.up ℤ) 0).map f).f 0
    rw [comp_f, comp_f, extendMap_f _ embeddingUpNat h, extendSingleIso_hom_f,
      extendSingleIso_hom_f, single_map_f_self, single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc])

/-- A complex maps to the total complex of its terms, each placed in column degree zero. -/
def rowUnit : embeddingUpNat.extendFunctor B ⟶
    (single B (.up ℤ) 0).mapHomologicalComplex (.up ℕ) ⋙ totalize B where
  app K := totalSingleRowZeroUnit (K.extend embeddingUpNat) ≫
    HomologicalComplex₂.total.map
      (mapHomologicalComplexExtendIso (single B (.up ℤ) 0) K embeddingUpNat).inv (.up ℤ)
  naturality K L f := by
    have h₁ := totalSingleRowZeroUnit_naturality (extendMap f embeddingUpNat)
    have h₂ := mapHomologicalComplexExtendIso_inv_naturality (single B (.up ℤ) 0) _ f embeddingUpNat
    have h₃ := congrArg (fun z => HomologicalComplex₂.total.map z (.up ℤ)) h₂
    rw [HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_comp] at h₃
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

/-- A complex maps to the total complex of itself, placed in row zero. -/
def columnUnit : 𝟭 (CochainComplex B ℤ) ⟶ CochainComplex.single₀ _ ⋙ totalize B where
  app W := (shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app W ≫ totalSingleColumnUnit W 0 ≫
    HomologicalComplex₂.total.map ((singleExt (CochainComplex B ℤ)).inv.app W) (.up ℤ)
  naturality W W' f := by
    have h₁ := (shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.naturality f
    have h₂ := totalSingleColumnUnit_naturality f 0
    have h₃ := congrArg (fun z => HomologicalComplex₂.total.map z (.up ℤ))
      ((singleExt (CochainComplex B ℤ)).inv.naturality f)
    rw [HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_comp] at h₃
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

variable {B}

theorem rowUnit_isIso (K : CochainComplex B ℕ) : IsIso ((rowUnit B).app K) := by
  have h₁ := isIso_totalSingleRowZeroUnit (K.extend embeddingUpNat)
  have h₂ : IsIso (HomologicalComplex₂.total.map
      (mapHomologicalComplexExtendIso (single B (.up ℤ) 0) K embeddingUpNat).inv (.up ℤ)) :=
    Functor.map_isIso (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)) _
  exact IsIso.comp_isIso' h₁ h₂

theorem columnUnit_isIso (W : CochainComplex B ℤ) : IsIso ((columnUnit B).app W) := by
  have h₁ := isIso_totalSingleColumnUnit W 0
  have h₂ : IsIso (HomologicalComplex₂.total.map
      ((singleExt (CochainComplex B ℤ)).inv.app W) (.up ℤ)) :=
    Functor.map_isIso (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)) _
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h₁ h₂)

private theorem ι_map {M N : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (φ : M ⟶ N) :
    M.ιTotal (.up ℤ) 0 0 0 rfl ≫ (HomologicalComplex₂.total.map φ (.up ℤ)).f 0 =
      (φ.f 0).f 0 ≫ N.ιTotal (.up ℤ) 0 0 0 rfl :=
  HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _

private theorem rowUnit_zero (K : CochainComplex B ℕ) :
    ((rowUnit B).app K).f 0 = (K.extendXIso embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫
      (singleObjXSelf (.up ℤ) 0 (K.X 0)).inv ≫
      ((((single B (.up ℤ) 0).mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat
        (i := 0) (i' := 0) rfl).inv.f 0 ≫
      HomologicalComplex₂.ιTotal _ (.up ℤ) 0 0 0 rfl := by
  let G := single B (.up ℤ) 0
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  have e : (mapHomologicalComplexExtendIso G K embeddingUpNat).inv.f 0 =
      G.map (K.extendXIso embeddingUpNat h).hom ≫
        (((G.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat h).inv := by
    have h' := mapHomologicalComplexExtendIso_hom_f G K embeddingUpNat h
    rw [← cancel_epi ((mapHomologicalComplexExtendIso G K embeddingUpNat).hom.f 0), ← comp_f,
      Iso.hom_inv_id, h', Category.assoc, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id,
      Category.id_comp, Iso.hom_inv_id]
    rfl
  have t := ι_map (mapHomologicalComplexExtendIso G K embeddingUpNat).inv
  refine (Category.assoc (singleObjXSelf (.up ℤ) 0 ((K.extend embeddingUpNat).X 0)).inv _ _).trans ?_
  refine (congrArg (_ ≫ ·) t).trans ?_
  rw [e, comp_f, Category.assoc]
  have n : (singleObjXSelf (.up ℤ) 0 ((K.extend embeddingUpNat).X 0)).inv ≫
      (G.map (K.extendXIso embeddingUpNat h).hom).f 0 =
      (K.extendXIso embeddingUpNat h).hom ≫ (singleObjXSelf (.up ℤ) 0 (K.X 0)).inv := by
    rw [single_map_f_self, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans (Category.assoc _ _ _))

private theorem columnUnit_zero (W : CochainComplex B ℤ) :
    ((columnUnit B).app W).f 0 = (singleObjXSelf (.up ℕ) 0 W).inv.f 0 ≫
      (((CochainComplex.single₀ _).obj W).extendXIso embeddingUpNat (i := 0) (i' := 0) rfl).inv.f 0 ≫
      HomologicalComplex₂.ιTotal _ (.up ℤ) 0 0 0 rfl := by
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  let s := (singleExt (CochainComplex B ℤ)).inv.app W
  have e : s.f 0 = (singleObjXSelf (.up ℤ) 0 W).hom ≫ (singleObjXSelf (.up ℕ) 0 W).inv ≫
      (((CochainComplex.single₀ _).obj W).extendXIso embeddingUpNat h).inv :=
    extendSingleIso_inv_f embeddingUpNat W 0 0 h
  have t := ι_map (M := (single _ (.up ℤ) 0).obj W) s
  have z : ((shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app W).f 0 = 𝟙 _ := by
    rw [CochainComplex.shiftFunctorZero_inv_app_f]
    simp [XIsoOfEq]
  have u : (totalSingleColumnUnit W 0).f 0 = (singleObjXSelf (.up ℤ) 0 W).inv.f 0 ≫
      HomologicalComplex₂.ιTotal _ (.up ℤ) 0 0 0 rfl := by rfl
  change ((shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app W).f 0 ≫
    (totalSingleColumnUnit W 0).f 0 ≫ (HomologicalComplex₂.total.map s (.up ℤ)).f 0 = _
  rw [z]
  refine (Category.id_comp _).trans ((congrArg (· ≫ _) u).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) t).trans ?_)
  have n : (singleObjXSelf (.up ℤ) 0 W).inv.f 0 ≫ (s.f 0).f 0 = (singleObjXSelf (.up ℕ) 0 W).inv.f 0 ≫
      (((CochainComplex.single₀ _).obj W).extendXIso embeddingUpNat h).inv.f 0 := by
    rw [e, ← comp_f, Iso.inv_hom_id_assoc, comp_f]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans (Category.assoc _ _ _))

private theorem corner_comp {D : Type*} [Category* D] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ A₁₀ : D}
    (a : A₁ ≅ A₂) (b : A₂ ≅ A₃) (e : A₄ ≅ A₃) (z : A₅ ≅ A₃) (d : A₆ ≅ A₅) (i : A₆ ⟶ A₇) (τ : A₇ ⟶ A₈)
    {M : A₆ ⟶ A₉} {μ : A₅ ⟶ A₁₀} (w : A₁ ⟶ A₁₀) (g : A₁₀ ⟶ A₉) (j : A₉ ⟶ A₈)
    (t : i ≫ τ = M ≫ j) (hM : M = d.hom ≫ μ ≫ g) (hμ : μ = (z.hom ≫ b.inv ≫ a.inv) ≫ w) :
    (a.hom ≫ b.hom ≫ e.inv) ≫ (e.hom ≫ z.inv ≫ d.inv ≫ i) ≫ τ = w ≫ g ≫ j := by
  simp only [Category.assoc, t, hM, hμ, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The two ways of placing an object in bidegree `(0, 0)` agree. -/
theorem units_corner (X : B) :
    (rowUnit B).app ((CochainComplex.single₀ B).obj X) ≫
        (totalize B).map ((singleMapHomologicalComplex (single B (.up ℤ) 0) (.up ℕ) 0).hom.app X) =
      (singleExt B).hom.app X ≫ (columnUnit B).app ((single B (.up ℤ) 0).obj X) := by
  rw [← cancel_epi ((singleExt B).inv.app X), Iso.inv_hom_id_app_assoc]
  apply from_single_hom_ext
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  let G := single B (.up ℤ) 0
  let m := (singleMapHomologicalComplex G (.up ℕ) 0).hom.app X
  have t := ι_map (extendMap m embeddingUpNat)
  have e : (extendMap m embeddingUpNat).f 0 = _ := extendMap_f m embeddingUpNat h
  have hm : m.f 0 = G.map (singleObjXSelf (.up ℕ) 0 X).hom ≫ (singleObjXSelf (.up ℕ) 0 (G.obj X)).inv :=
    singleMapHomologicalComplex_hom_app_self _ _ _ _
  have hs : ((singleExt B).inv.app X).f 0 = (singleObjXSelf (.up ℤ) 0 X).hom ≫
      (singleObjXSelf (.up ℕ) 0 X).inv ≫
        (((CochainComplex.single₀ _).obj X).extendXIso embeddingUpNat h).inv :=
    extendSingleIso_inv_f embeddingUpNat X 0 0 h
  change ((singleExt B).inv.app X).f 0 ≫ ((rowUnit B).app ((CochainComplex.single₀ B).obj X)).f 0 ≫
    (HomologicalComplex₂.total.map (extendMap m embeddingUpNat) (.up ℤ)).f 0 =
      ((columnUnit B).app (G.obj X)).f 0
  rw [rowUnit_zero, columnUnit_zero, hs]
  have n₁ : (m.f 0).f 0 = ((singleObjXSelf (.up ℤ) 0 _).hom ≫ (singleObjXSelf (.up ℕ) 0 X).hom ≫
      (singleObjXSelf (.up ℤ) 0 X).inv) ≫ (singleObjXSelf (.up ℕ) 0 (G.obj X)).inv.f 0 := by
    rw [hm, comp_f, single_map_f_self]
  have n₂ : ((extendMap m embeddingUpNat).f 0).f 0 = _ := congrArg (fun z => z.f 0) e
  exact corner_comp (singleObjXSelf (.up ℤ) 0 X) (singleObjXSelf (.up ℕ) 0 X).symm
    (extendXIso _ embeddingUpNat h) (singleObjXSelf (.up ℤ) 0 _)
    ((HomologicalComplex.eval B (.up ℤ) 0).mapIso (extendXIso _ embeddingUpNat h)) _ _ _ _ _ t n₂ n₁

end Units

section Comparison

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasCoproducts.{0} B]
variable {P : A ⥤ B} {F : A ⥤ CochainComplex B ℤ}
  [P.PreservesZeroMorphisms] [F.PreservesZeroMorphisms]

/-- The map from the sections of a complex to the total complex, along the rows. -/
def rowComparison (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (K : CochainComplex A ℕ) :
    ((P.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat ⟶ (totalOf F).obj K :=
  (rowUnit B).app _ ≫ (totalize B).map (augmentTerms ε K)

/-- The map from `F` of an object to the total complex of an augmented complex, along the columns. -/
def columnComparison (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    {M : A} {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    F.obj M ⟶ (totalOf F).obj K :=
  (columnUnit B).app _ ≫ (totalize B).map
    ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫ (F.mapHomologicalComplex (.up ℕ)).map ι)

theorem rowComparison_naturality (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) {K L : CochainComplex A ℕ}
    (f : K ⟶ L) :
    extendMap ((P.mapHomologicalComplex (.up ℕ)).map f) embeddingUpNat ≫ rowComparison ε L =
      rowComparison ε K ≫ (totalOf F).map f := by
  have h := (rowUnit B).naturality ((P.mapHomologicalComplex (.up ℕ)).map f)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
  exact (NatTrans.mapHomologicalComplex ε (.up ℕ)).naturality f

theorem columnComparison_naturality {M N : A} {K L : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) (κ : (CochainComplex.single₀ A).obj N ⟶ L)
    (g : M ⟶ N) (f : K ⟶ L) (h : (CochainComplex.single₀ A).map g ≫ κ = ι ≫ f) :
    F.map g ≫ columnComparison F κ = columnComparison F ι ≫ (totalOf F).map f := by
  have h' := (columnUnit B).naturality (F.map g)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
  have e := (singleMapHomologicalComplex F (.up ℕ) 0).inv.naturality g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (((F.mapHomologicalComplex (.up ℕ)).map_comp _ _).symm.trans
    ((congrArg (F.mapHomologicalComplex (.up ℕ)).map h).trans
      ((F.mapHomologicalComplex (.up ℕ)).map_comp _ _)))

theorem quasiIso_rowComparison (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (K : CochainComplex A ℕ)
    (hε : ∀ n, QuasiIso (ε.app (K.X n))) : QuasiIso (rowComparison ε K) := by
  have := rowUnit_isIso ((P.mapHomologicalComplex (.up ℕ)).obj K)
  exact (quasiIso_iff_comp_left _ _).mpr (quasiIso_totalize_rows _
    (fun _ _ h ↦ isZero_single_obj_X _ _ _ _ (ne_of_lt h)) (fun _ _ h ↦ hF _ _ h) hε)

theorem quasiIso_columnComparison (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    {M : A} {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ K)
    (hι : ∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i).mapHomologicalComplex (.up ℕ)).map ι)) :
    QuasiIso (columnComparison F ι) := by
  have h : QuasiIso ((totalize B).map ((F.mapHomologicalComplex (.up ℕ)).map ι)) :=
    quasiIso_totalize_columns _ (fun _ _ h ↦ hF _ _ h) (fun _ _ h ↦ hF _ _ h) hι
  have := columnUnit_isIso (F.obj M)
  refine (quasiIso_iff_comp_left _ _).mpr ?_
  rw [Functor.map_comp]
  exact (quasiIso_iff_comp_left _ _).mpr h

/-- Apply a functor to an augmentation. -/
@[expose] def augmentedSection (P : A ⥤ B) [P.PreservesZeroMorphisms] {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    (CochainComplex.single₀ B).obj (P.obj M) ⟶ (P.mapHomologicalComplex (.up ℕ)).obj K :=
  (singleMapHomologicalComplex P (.up ℕ) 0).inv.app M ≫ (P.mapHomologicalComplex (.up ℕ)).map ι

private theorem corner_terms (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    (singleMapHomologicalComplex (single B (.up ℤ) 0) (.up ℕ) 0).hom.app (P.obj M) ≫
        (CochainComplex.single₀ _).map (ε.app M) ≫ augmentedSection F ι =
      ((single B (.up ℤ) 0).mapHomologicalComplex (.up ℕ)).map (augmentedSection P ι) ≫
        augmentTerms ε K := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  cases n with
  | succ n =>
    refine IsZero.eq_of_src ?_ _ _
    exact (single B (.up ℤ) 0).map_isZero (isZero_single_obj_X (.up ℕ) 0 (P.obj M) (n + 1) (by simp))
  | zero =>
    let G := single B (.up ℤ) 0
    have h₁ : ((singleMapHomologicalComplex G (.up ℕ) 0).hom.app (P.obj M)).f 0 =
        G.map (singleObjXSelf (.up ℕ) 0 _).hom ≫ (singleObjXSelf (.up ℕ) 0 _).inv :=
      singleMapHomologicalComplex_hom_app_self _ _ _ _
    have h₂ : ((CochainComplex.single₀ _).map (ε.app M)).f 0 =
        (singleObjXSelf (.up ℕ) 0 _).hom ≫ ε.app M ≫ (singleObjXSelf (.up ℕ) 0 _).inv :=
      single_map_f_self _ _ _
    have h₃ : (augmentedSection F ι).f 0 = ((singleObjXSelf (.up ℕ) 0 _).hom ≫
        F.map (singleObjXSelf (.up ℕ) 0 _).inv) ≫ F.map (ι.f 0) :=
      congrArg (· ≫ F.map (ι.f 0)) (singleMapHomologicalComplex_inv_app_self _ _ _ _)
    have h₄ : (augmentedSection P ι).f 0 = ((singleObjXSelf (.up ℕ) 0 _).hom ≫
        P.map (singleObjXSelf (.up ℕ) 0 _).inv) ≫ P.map (ι.f 0) :=
      congrArg (· ≫ P.map (ι.f 0)) (singleMapHomologicalComplex_inv_app_self _ _ _ _)
    have n := ε.naturality ((singleObjXSelf (.up ℕ) 0 M).inv ≫ ι.f 0)
    change ((singleMapHomologicalComplex G (.up ℕ) 0).hom.app (P.obj M)).f 0 ≫
      ((CochainComplex.single₀ _).map (ε.app M)).f 0 ≫ (augmentedSection F ι).f 0 =
        G.map ((augmentedSection P ι).f 0) ≫ ε.app (K.X 0)
    rw [h₁, h₂, h₃, h₄]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, ← P.map_comp]
    rw [← n, G.map_comp, Category.assoc]
    exact congrArg (G.map _ ≫ ·) (Iso.inv_hom_id_assoc (singleObjXSelf (.up ℕ) 0 (G.obj (P.obj M))) _)

/-- The maps along the rows and along the columns agree on the object in bidegree `(0, 0)`. -/
theorem corner_square (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    ((singleExt B).inv.app (P.obj M) ≫ extendMap (augmentedSection P ι) embeddingUpNat) ≫
      rowComparison ε K = ε.app M ≫ columnComparison F ι := by
  let t := totalize B
  have c := (congrArg ((singleExt B).inv.app (P.obj M) ≫ ·) (units_corner (P.obj M))).trans
    (Iso.inv_hom_id_app_assoc (singleExt B) (P.obj M) _)
  have n₁ := (rowUnit B).naturality (augmentedSection P ι)
  have n₂ := (columnUnit B).naturality (ε.app M)
  have e := congrArg t.map (corner_terms ε ι)
  rw [t.map_comp, t.map_comp, t.map_comp] at e
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans (Category.assoc _ _ _)))) ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₂).trans
    (Category.assoc _ _ _))).symm
  refine (congrArg (fun z => (singleExt B).inv.app (P.obj M) ≫ (rowUnit B).app _ ≫ z) e.symm).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) c)
  exact (congrArg ((singleExt B).inv.app (P.obj M) ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

section Twist

variable {T : A ⥤ A} [T.PreservesZeroMorphisms]

/-- A transformation `T ⋙ F ⟶ F` on total complexes. -/
@[expose] def totalUntwist (w : T ⋙ F ⟶ F) (K : CochainComplex A ℕ) :
    (totalOf F).obj ((T.mapHomologicalComplex (.up ℕ)).obj K) ⟶ (totalOf F).obj K :=
  (totalize B).map (untwistTerms w K)

theorem rowComparison_untwist (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (u : T ⋙ P ⟶ P) (w : T ⋙ F ⟶ F)
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X)
    (K : CochainComplex A ℕ) :
    extendMap (untwistTerms u K) embeddingUpNat ≫ rowComparison ε K =
      rowComparison ε ((T.mapHomologicalComplex (.up ℕ)).obj K) ≫ totalUntwist w K := by
  have e := (rowUnit B).naturality (untwistTerms u K)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
  exact HomologicalComplex.hom_ext _ _ fun n => (h (K.X n)).symm

private theorem untwist_terms (w : T ⋙ F ⟶ F) {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    (CochainComplex.single₀ _).map (w.app M) ≫ augmentedSection F ι =
      augmentedSection F (twistedAugmentation T ι) ≫ untwistTerms w K := by
  apply HomologicalComplex.from_single_hom_ext
  have hs (X : A) : ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app X).f 0 =
      (singleObjXSelf (.up ℕ) 0 (F.obj X)).hom ≫ F.map (singleObjXSelf (.up ℕ) 0 X).inv :=
    singleMapHomologicalComplex_inv_app_self _ _ _ _
  have ht : (twistedAugmentation T ι).f 0 = (singleObjXSelf (.up ℕ) 0 (T.obj M)).hom ≫
      T.map (singleObjXSelf (.up ℕ) 0 M).inv ≫ T.map (ι.f 0) :=
    (congrArg (· ≫ T.map (ι.f 0)) (singleMapHomologicalComplex_inv_app_self _ _ _ _)).trans
      (Category.assoc _ _ _)
  have hl : ((CochainComplex.single₀ _).map (w.app M)).f 0 =
      (singleObjXSelf (.up ℕ) 0 _).hom ≫ w.app M ≫ (singleObjXSelf (.up ℕ) 0 _).inv :=
    single_map_f_self _ _ _
  have hw := w.naturality ((singleObjXSelf (.up ℕ) 0 M).inv ≫ ι.f 0)
  change ((CochainComplex.single₀ _).map (w.app M)).f 0 ≫
      ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M).f 0 ≫ F.map (ι.f 0) =
    (((singleMapHomologicalComplex F (.up ℕ) 0).inv.app (T.obj M)).f 0 ≫
      F.map ((twistedAugmentation T ι).f 0)) ≫ w.app (K.X 0)
  rw [hs, hs, hl, ht]
  have e₁ : F.map ((singleObjXSelf (.up ℕ) 0 (T.obj M)).hom ≫
      T.map (singleObjXSelf (.up ℕ) 0 M).inv ≫ T.map (ι.f 0)) =
      F.map (singleObjXSelf (.up ℕ) 0 (T.obj M)).hom ≫
        (T ⋙ F).map ((singleObjXSelf (.up ℕ) 0 M).inv ≫ ι.f 0) := by
    rw [F.map_comp, Functor.comp_map, T.map_comp]
  rw [e₁]
  simp only [Category.assoc]
  rw [hw, Iso.inv_hom_id_assoc, ← F.map_comp, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
    Category.id_comp]
  rfl

theorem columnComparison_untwist (w : T ⋙ F ⟶ F) {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    w.app M ≫ columnComparison F ι =
      columnComparison F (twistedAugmentation T ι) ≫ totalUntwist w K := by
  have e := (columnUnit B).naturality (w.app M)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map (untwist_terms w ι)) ((totalize B).map_comp _ _)))

end Twist

section Totals

variable {P' : A ⥤ B} {F' : A ⥤ CochainComplex B ℤ} [P'.PreservesZeroMorphisms]
  [F'.PreservesZeroMorphisms] {T : A ⥤ A} [T.PreservesZeroMorphisms] (τ : F ⟶ F')

/-- The map of total complexes induced by a transformation. -/
@[expose] def totalChange (K : CochainComplex A ℕ) : (totalOf F).obj K ⟶ (totalOf F').obj K :=
  (totalize B).map ((NatTrans.mapHomologicalComplex τ (.up ℕ)).app K)

theorem totalChange_naturality {K L : CochainComplex A ℕ} (f : K ⟶ L) :
    (totalOf F).map f ≫ totalChange τ L = totalChange τ K ≫ (totalOf F').map f := by
  refine ((totalize B).map_comp _ _).symm.trans (Eq.trans (congrArg (totalize B).map ?_)
    ((totalize B).map_comp _ _))
  exact (NatTrans.mapHomologicalComplex τ (.up ℕ)).naturality f

theorem totalChange_untwist (w : T ⋙ F ⟶ F) (w' : T ⋙ F' ⟶ F')
    (h : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X) (K : CochainComplex A ℕ) :
    totalUntwist w K ≫ totalChange τ K =
      totalChange τ ((T.mapHomologicalComplex (.up ℕ)).obj K) ≫ totalUntwist w' K := by
  refine ((totalize B).map_comp _ _).symm.trans (Eq.trans (congrArg (totalize B).map ?_)
    ((totalize B).map_comp _ _))
  exact HomologicalComplex.hom_ext _ _ fun n => h (K.X n)

theorem rowComparison_change (σ : P ⟶ P') (ε : P ⋙ single B (.up ℤ) 0 ⟶ F)
    (ε' : P' ⋙ single B (.up ℤ) 0 ⟶ F')
    (h : ∀ X, ε.app X ≫ τ.app X = (single B (.up ℤ) 0).map (σ.app X) ≫ ε'.app X)
    (K : CochainComplex A ℕ) :
    extendMap ((NatTrans.mapHomologicalComplex σ (.up ℕ)).app K) embeddingUpNat ≫ rowComparison ε' K =
      rowComparison ε K ≫ totalChange τ K := by
  have e := (rowUnit B).naturality ((NatTrans.mapHomologicalComplex σ (.up ℕ)).app K)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
  exact HomologicalComplex.hom_ext _ _ fun n => (h (K.X n)).symm

private theorem change_terms {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    (CochainComplex.single₀ _).map (τ.app M) ≫ augmentedSection F' ι =
      augmentedSection F ι ≫ (NatTrans.mapHomologicalComplex τ (.up ℕ)).app K := by
  apply HomologicalComplex.from_single_hom_ext
  have hs (G : A ⥤ CochainComplex B ℤ) [G.PreservesZeroMorphisms] :
      ((singleMapHomologicalComplex G (.up ℕ) 0).inv.app M).f 0 =
      (singleObjXSelf (.up ℕ) 0 (G.obj M)).hom ≫ G.map (singleObjXSelf (.up ℕ) 0 M).inv :=
    singleMapHomologicalComplex_inv_app_self _ _ _ _
  have hl : ((CochainComplex.single₀ _).map (τ.app M)).f 0 =
      (singleObjXSelf (.up ℕ) 0 _).hom ≫ τ.app M ≫ (singleObjXSelf (.up ℕ) 0 _).inv :=
    single_map_f_self _ _ _
  have n₁ := τ.naturality (singleObjXSelf (.up ℕ) 0 M).inv
  have n₂ := τ.naturality (ι.f 0)
  change ((CochainComplex.single₀ _).map (τ.app M)).f 0 ≫
      ((singleMapHomologicalComplex F' (.up ℕ) 0).inv.app M).f 0 ≫ F'.map (ι.f 0) =
    (((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M).f 0 ≫ F.map (ι.f 0)) ≫ τ.app (K.X 0)
  rw [hs, hs, hl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁.symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) n₂.symm)

theorem columnComparison_change {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    τ.app M ≫ columnComparison F' ι = columnComparison F ι ≫ totalChange τ K := by
  have e := (columnUnit B).naturality (τ.app M)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map (change_terms τ ι)) ((totalize B).map_comp _ _)))

end Totals

end Comparison

end Masullo.Foundations.PrismaticSite.NearbyRoof
