module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitPointResolution
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.TotalRowComparison
import StacksFrontier.Algebra.Homology.TotalComplexFiniteSupport

/-!
# Total complexes and semilinear coefficients

Used for Complete, Theorem II.3.8.4.1, p. 211. Let `P` be an additive functor and `F` a functor to
complexes augmented by `P`, for instance sections and their Čech complex. We compare `P` of a
resolution with `F` of the resolved object by the total complex of `F` of the resolution.

Both comparison maps are natural in the resolution and in the pair `(P, F)`. They are therefore
compatible with a twist `T` of the coefficients and transformations `P ∘ T ⟶ P` and `F ∘ T ⟶ F`.
This is what identifies the Frobenius of derived sections with the Frobenius of Čech cochains.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyTotal

open CategoryTheory Limits HomologicalComplex ComplexShape
open StacksDraft.TotalComplexQuasiIso

section Assembly

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

variable (B) in
/-- The total complex of a sequence of complexes placed in nonnegative degrees. -/
@[expose] def totalize : CochainComplex (CochainComplex B ℤ) ℕ ⥤ CochainComplex B ℤ :=
  embeddingUpNat.extendFunctor _ ⋙ HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)

private theorem extend_neg {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℕ) (p : ℤ)
    (hp : p < 0) : IsZero ((K.extend embeddingUpNat).X p) :=
  K.isZero_extend_X embeddingUpNat p (fun n ↦ by change (n : ℤ) ≠ p; omega)

private theorem extend_below (K : CochainComplex (CochainComplex B ℤ) ℕ)
    (hK : ∀ n q, q < 0 → IsZero ((K.X n).X q)) (p q : ℤ) (hq : q < 0) :
    IsZero (((K.extend embeddingUpNat).X p).X q) := by
  by_cases hp : p < 0
  · exact (eval B (.up ℤ) q).map_isZero (extend_neg K p hp)
  · have h : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (le_of_not_gt hp)
    exact (hK p.toNat q hq).of_iso ((eval B (.up ℤ) q).mapIso (K.extendXIso embeddingUpNat h))

/-- A map which is a quasi-isomorphism in every row induces one on total complexes. -/
theorem quasiIso_totalize_rows {K L : CochainComplex (CochainComplex B ℤ) ℕ} (f : K ⟶ L)
    (hK : ∀ n q, q < 0 → IsZero ((K.X n).X q)) (hL : ∀ n q, q < 0 → IsZero ((L.X n).X q))
    (hf : ∀ n, QuasiIso (f.f n)) : QuasiIso ((totalize B).map f) := by
  refine quasiIso_total_map (extendMap f embeddingUpNat) 0 (fun p q h ↦ extend_below K hK p q h)
    (fun p h ↦ extend_neg K p h) (fun p q h ↦ extend_below L hL p q h)
    (fun p h ↦ extend_neg L p h) fun p ↦ ?_
  by_cases hp : p < 0
  · have : IsIso ((extendMap f embeddingUpNat).f p) :=
      (extend_neg K p hp).isIso (extend_neg L p hp) _
    infer_instance
  · have h : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (le_of_not_gt hp)
    have := hf p.toNat
    rw [extendMap_f f embeddingUpNat h]
    infer_instance

private theorem quasiIso_extend_map {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    (G : A ⥤ C) [G.PreservesZeroMorphisms] {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hf : QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (extendMap f embeddingUpNat)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso G K embeddingUpNat).symm
      (mapHomologicalComplexExtendIso G L embeddingUpNat).symm
      (mapHomologicalComplexExtendIso_inv_naturality G K f embeddingUpNat).symm)).mpr
    ((quasiIso_extendMap_iff _ _).mpr hf)

/-- A map which is a quasi-isomorphism in every column induces one on total complexes. -/
theorem quasiIso_totalize_columns {K L : CochainComplex (CochainComplex B ℤ) ℕ} (f : K ⟶ L)
    (hK : ∀ n q, q < 0 → IsZero ((K.X n).X q)) (hL : ∀ n q, q < 0 → IsZero ((L.X n).X q))
    (hf : ∀ q, QuasiIso (((eval B (.up ℤ) q).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((totalize B).map f) := by
  let g := extendMap f embeddingUpNat
  have hq := StacksDraft.TotalRowComparison.quasiIso_total_map_flip g
    (fun p q h ↦ extend_below K hK p q h) (fun p h ↦ extend_neg K p h)
    (fun p q h ↦ extend_below L hL p q h) (fun p h ↦ extend_neg L p h)
    (fun q ↦ quasiIso_extend_map (eval B (.up ℤ) q) f (hf q))
  exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (HomologicalComplex₂.totalFlipIso (K.extend embeddingUpNat) (.up ℤ))
        (HomologicalComplex₂.totalFlipIso (L.extend embeddingUpNat) (.up ℤ))
        (totalFlipIso_naturality g).symm)).mp hq

private def oneRow :
    𝟭 (CochainComplex B ℤ) ≅ (single B (.up ℤ) 0).mapHomologicalComplex (.up ℤ) ⋙
      HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ) := by
  refine NatIso.ofComponents (fun W ↦ @asIso _ _ _ _ (totalSingleRowZeroUnit W)
    (isIso_totalSingleRowZeroUnit W)) ?_
  intro X Y f
  exact (totalSingleRowZeroUnit_naturality f).symm

private def oneColumn :
    𝟭 (CochainComplex B ℤ) ≅ single (CochainComplex B ℤ) (.up ℤ) 0 ⋙
      HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ) := by
  refine (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm ≪≫
    NatIso.ofComponents (fun W ↦ @asIso _ _ _ _ (totalSingleColumnUnit W 0)
      (isIso_totalSingleColumnUnit W 0)) ?_
  intro X Y f
  exact totalSingleColumnUnit_naturality f 0

/-- Extension by zero of an object in degree zero. -/
def singleExtend (C : Type*) [Category* C] [Abelian C] :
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

private def rowExtend : embeddingUpNat.extendFunctor B ⋙ (single B (.up ℤ) 0).mapHomologicalComplex (.up ℤ) ≅
    (single B (.up ℤ) 0).mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor _ :=
  NatIso.ofComponents (fun K ↦ (mapHomologicalComplexExtendIso (single B (.up ℤ) 0) K embeddingUpNat).symm)
    (fun f ↦ mapHomologicalComplexExtendIso_inv_naturality (single B (.up ℤ) 0) _ f embeddingUpNat)

variable (B) in
/-- A complex is the total complex of its terms, each placed in column degree zero. -/
def rowIso : embeddingUpNat.extendFunctor B ≅
    (single B (.up ℤ) 0).mapHomologicalComplex (.up ℕ) ⋙ totalize B :=
  Functor.isoWhiskerLeft (embeddingUpNat.extendFunctor B) oneRow ≪≫
    Functor.isoWhiskerRight rowExtend (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))

variable (B) in
/-- A complex is the total complex of itself, placed in row zero. -/
def columnIso : 𝟭 (CochainComplex B ℤ) ≅ CochainComplex.single₀ _ ⋙ totalize B :=
  oneColumn ≪≫ Functor.isoWhiskerRight (singleExtend _).symm
    (HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ))

end Assembly

section Comparison

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasCoproducts.{0} B]
variable {P : A ⥤ B} {F : A ⥤ CochainComplex B ℤ}
  [P.PreservesZeroMorphisms] [F.PreservesZeroMorphisms]

variable (F) in
/-- The total complex of `F` of a complex. -/
@[expose] def totalOf : CochainComplex A ℕ ⥤ CochainComplex B ℤ :=
  F.mapHomologicalComplex (.up ℕ) ⋙ totalize B

/-- The terms of the augmentation, as a map of double complexes. -/
@[expose] def augmentTerms (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (K : CochainComplex A ℕ) :
    ((single B (.up ℤ) 0).mapHomologicalComplex (.up ℕ)).obj
        ((P.mapHomologicalComplex (.up ℕ)).obj K) ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj K :=
  (NatTrans.mapHomologicalComplex ε (.up ℕ)).app K

/-- The map from the sections of a complex to the total complex. -/
def rowMap (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (K : CochainComplex A ℕ) :
    ((P.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat ⟶ (totalOf F).obj K :=
  (rowIso B).hom.app _ ≫ (totalize B).map (augmentTerms ε K)

/-- The map from `F` of an object to the total complex of an augmented complex. -/
def columnMap (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    {M : A} {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    F.obj M ⟶ (totalOf F).obj K :=
  (columnIso B).hom.app _ ≫ (totalize B).map
    ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫ (F.mapHomologicalComplex (.up ℕ)).map ι)

theorem rowMap_def (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (K : CochainComplex A ℕ) :
    rowMap ε K = (rowIso B).hom.app _ ≫ (totalize B).map (augmentTerms ε K) := by rfl

theorem columnMap_def {M : A} {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    columnMap F ι = (columnIso B).hom.app _ ≫ (totalize B).map
      ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app M ≫
        (F.mapHomologicalComplex (.up ℕ)).map ι) := by rfl

theorem rowMap_naturality (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) {K L : CochainComplex A ℕ} (f : K ⟶ L) :
    extendMap ((P.mapHomologicalComplex (.up ℕ)).map f) embeddingUpNat ≫ rowMap ε L =
      rowMap ε K ≫ (totalOf F).map f := by
  have h := (rowIso B).hom.naturality ((P.mapHomologicalComplex (.up ℕ)).map f)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
  exact (NatTrans.mapHomologicalComplex ε (.up ℕ)).naturality f

theorem columnMap_naturality {M N : A} {K L : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) (κ : (CochainComplex.single₀ A).obj N ⟶ L)
    (g : M ⟶ N) (f : K ⟶ L) (h : (CochainComplex.single₀ A).map g ≫ κ = ι ≫ f) :
    F.map g ≫ columnMap F κ = columnMap F ι ≫ (totalOf F).map f := by
  have h' := (columnIso B).hom.naturality (F.map g)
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

theorem quasiIso_rowMap (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (K : CochainComplex A ℕ)
    (hε : ∀ n, QuasiIso (ε.app (K.X n))) : QuasiIso (rowMap ε K) :=
  (quasiIso_iff_comp_left _ _).mpr (quasiIso_totalize_rows _
    (fun _ _ h ↦ isZero_single_obj_X _ _ _ _ (ne_of_lt h)) (fun _ _ h ↦ hF _ _ h) hε)

theorem quasiIso_columnMap (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    {M : A} {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ K)
    (hι : ∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i).mapHomologicalComplex (.up ℕ)).map ι)) :
    QuasiIso (columnMap F ι) := by
  have h : QuasiIso ((totalize B).map ((F.mapHomologicalComplex (.up ℕ)).map ι)) :=
    quasiIso_totalize_columns _ (fun _ _ h ↦ hF _ _ h) (fun _ _ h ↦ hF _ _ h) hι
  refine (quasiIso_iff_comp_left _ _).mpr ?_
  rw [Functor.map_comp]
  exact (quasiIso_iff_comp_left _ _).mpr h

end Comparison

end Masullo.Foundations.PrismaticSite.NearbyTotal
