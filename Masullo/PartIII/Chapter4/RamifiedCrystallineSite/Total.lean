module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.TotalComplex
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.TotalRowComparison
import StacksFrontier.Algebra.Homology.TotalComplexFiniteSupport
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitPointResolution

/-! Totalization of the two Čech augmentations in Complete III.4.2.3.4. -/

public section

noncomputable section

namespace Masullo.ADIII.Resolutions

open CategoryTheory Limits HomologicalComplex ComplexShape
open StacksDraft.TotalComplexQuasiIso

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasCoproducts.{0} B]

local notation "Tot" => HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)

private def extendMapIso {C : Type*} [Category* C] [Abelian C]
    (F : A ⥤ C) [F.PreservesZeroMorphisms] :
    embeddingUpNat.extendFunctor A ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor C :=
  NatIso.ofComponents (fun K ↦ (mapHomologicalComplexExtendIso F K embeddingUpNat).symm)
    (fun f ↦ mapHomologicalComplexExtendIso_inv_naturality F _ f embeddingUpNat)

private theorem extend_neg (K : CochainComplex A ℕ) (p : ℤ) (hp : p < 0) :
    IsZero ((K.extend embeddingUpNat).X p) :=
  K.isZero_extend_X embeddingUpNat p (fun n ↦ by change (n : ℤ) ≠ p; omega)

private def oneRow :
    𝟭 (CochainComplex B ℤ) ≅
      (single B (.up ℤ) 0).mapHomologicalComplex (.up ℤ) ⋙ Tot := by
  refine NatIso.ofComponents (fun W ↦ @asIso _ _ _ _ (totalSingleRowZeroUnit W)
    (isIso_totalSingleRowZeroUnit W)) ?_
  intro X Y f
  exact (totalSingleRowZeroUnit_naturality f).symm

private def oneColumn :
    𝟭 (CochainComplex B ℤ) ≅ single (CochainComplex B ℤ) (.up ℤ) 0 ⋙ Tot := by
  refine (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm ≪≫
    NatIso.ofComponents (fun W ↦ @asIso _ _ _ _ (totalSingleColumnUnit W 0)
      (isIso_totalSingleColumnUnit W 0)) ?_
  intro X Y f
  exact totalSingleColumnUnit_naturality f 0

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

variable (R : Resolutions A) (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]

private theorem extended_injective (X : A) (p : ℤ) :
    Injective (((R.I.obj X).extend embeddingUpNat).X p) := by
  by_cases hp : p < 0
  · exact (extend_neg _ p hp).injective
  · have h : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (le_of_not_gt hp)
    exact Injective.of_iso ((R.I.obj X).extendXIso embeddingUpNat h).symm (R.inj _ _)

/-- A complex functor augmented by direct image can be applied termwise to a resolution.
If the augmentation is a quasi-isomorphism on injectives, so is its totalization. -/
theorem total_rows (P : A ⥤ B) [P.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (ε : P ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) :
    ∃ φ : R.I ⋙ P.mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor B ⟶
        R.I ⋙ F.mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor _ ⋙ Tot,
      ∀ X, QuasiIso (φ.app X) := by
  let S := embeddingUpNat.extendFunctor A
  let G := P.mapHomologicalComplex (.up ℤ)
  let a : P.mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor B ≅
      S ⋙ (P ⋙ single B (.up ℤ) 0).mapHomologicalComplex (.up ℤ) ⋙ Tot :=
    (extendMapIso P).symm ≪≫ Functor.isoWhiskerLeft (S ⋙ G) oneRow
  let b := Functor.isoWhiskerRight (extendMapIso F) Tot
  let m := Functor.whiskerLeft S (Functor.whiskerRight (NatTrans.mapHomologicalComplex ε (.up ℤ)) Tot)
  refine ⟨Functor.whiskerLeft R.I (a.hom ≫ m ≫ b.hom), fun X ↦ ?_⟩
  let K := R.I.obj X
  let L := K.extend embeddingUpNat
  refine (quasiIso_iff_comp_left (a.hom.app K) _).mpr
    ((quasiIso_iff_comp_right _ (b.hom.app K)).mpr ?_)
  exact quasiIso_total_map ((NatTrans.mapHomologicalComplex ε (.up ℤ)).app L) 0
    (fun p q h ↦ isZero_single_obj_X _ _ _ _ (ne_of_lt h))
    (fun p h ↦ (P ⋙ single B (.up ℤ) 0).map_isZero (extend_neg K p h))
    (fun p q h ↦ hF (L.X p) q h)
    (fun p h ↦ F.map_isZero (extend_neg K p h))
    (fun p ↦ hε _ (extended_injective R X p))

section EvaluatedTotal

variable {D : Type*} [Category* D] [Abelian D] [HasCoproducts.{0} D]
    (E : B ⥤ D) [E.Additive]

open HomologicalComplex₂.TotalMap

private theorem quasiIso_total_sections
    {K L : CochainComplex (CochainComplex B ℤ) ℤ} (f : K ⟶ L)
    (hk : ∀ p q, q < 0 → IsZero ((K.X p).X q)) (hk' : ∀ p, p < 0 → IsZero (K.X p))
    (hl : ∀ p q, q < 0 → IsZero ((L.X p).X q)) (hl' : ∀ p, p < 0 → IsZero (L.X p))
    (hf : ∀ q, QuasiIso (((eval B (.up ℤ) q ⋙ E).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map ((Tot).map f)) := by
  let G := E.mapHomologicalComplex (.up ℤ)
  let g := (G.mapHomologicalComplex (.up ℤ)).map f
  have hq := StacksDraft.TotalRowComparison.quasiIso_total_map_flip g
    (fun p q h ↦ E.map_isZero (hk p q h)) (fun p h ↦ G.map_isZero (hk' p h))
    (fun p q h ↦ E.map_isZero (hl p q h)) (fun p h ↦ G.map_isZero (hl' p h)) hf
  have ht : QuasiIso (HomologicalComplex₂.total.map g (.up ℤ)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk ((mapBicomplex E K).totalFlipIso (.up ℤ))
        ((mapBicomplex E L).totalFlipIso (.up ℤ)) (totalFlipIso_naturality g).symm)).mp hq
  let i := totalIsoOfFinite E K (finite_not_isZero_of_bounded K 0 hk hk')
  let j := totalIsoOfFinite E L (finite_not_isZero_of_bounded L 0 hl hl')
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk i j
    (totalMap_naturality E K f).symm)).mp ht

private theorem quasiIso_sections_extend
    {C : Type*} [Category* C] [Abelian C] (G : A ⥤ C) [G.PreservesZeroMorphisms]
    {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hf : QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (extendMap f embeddingUpNat)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso G K embeddingUpNat).symm
      (mapHomologicalComplexExtendIso G L embeddingUpNat).symm
      (mapHomologicalComplexExtendIso_inv_naturality G K f embeddingUpNat).symm)).mpr
    ((quasiIso_extendMap_iff _ _).mpr hf)

private theorem quasiIso_resolve (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hf : ∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i ⋙ E).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map
      ((Tot).map (extendMap ((F.mapHomologicalComplex (.up ℕ)).map f) embeddingUpNat))) := by
  let G := E.mapHomologicalComplex (.up ℤ)
  let S := embeddingUpNat.extendFunctor A
  let T := F.mapHomologicalComplex (.up ℤ)
  have h := quasiIso_total_sections E (T.map (S.map f))
    (fun _ q h ↦ hF _ q h) (fun p h ↦ F.map_isZero (extend_neg _ p h))
    (fun _ q h ↦ hF _ q h) (fun p h ↦ F.map_isZero (extend_neg _ p h))
    (fun q ↦ quasiIso_sections_extend (F ⋙ eval B (.up ℤ) q ⋙ E) f (hf q))
  let e := Functor.isoWhiskerRight (extendMapIso F) (Tot ⋙ G)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app K) (e.app L)
    (e.hom.naturality f).symm)).mp h

end EvaluatedTotal

/-- The augmentation by the coefficient resolution is natural for all sheaves.
It becomes a quasi-isomorphism under any additive evaluation for which it
is a quasi-isomorphism separately in each Čech degree. -/
theorem total_columns (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (D : Type*) [Category* D] [Abelian D] [HasCoproducts.{0} D] :
    ∃ α : F ⟶ R.I ⋙ F.mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor _ ⋙ Tot,
      ∀ (X : A) (E : B ⥤ D) [E.Additive],
        (∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i ⋙ E).mapHomologicalComplex (.up ℕ)).map
          (R.ι.app X))) →
        QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map (α.app X)) := by
  let G := F.mapHomologicalComplex (.up ℕ)
  let S := embeddingUpNat.extendFunctor (CochainComplex B ℤ)
  let i : CochainComplex.single₀ A ⋙ G ⋙ S ≅ F ⋙ single (CochainComplex B ℤ) (.up ℤ) 0 :=
    Functor.isoWhiskerRight (singleMapHomologicalComplex F (.up ℕ) 0) S ≪≫
      Functor.isoWhiskerLeft F (singleExtend _)
  let j : F ≅ CochainComplex.single₀ A ⋙ G ⋙ S ⋙ Tot :=
    Functor.isoWhiskerLeft F oneColumn ≪≫ Functor.isoWhiskerRight i.symm Tot
  refine ⟨j.hom ≫ Functor.whiskerRight R.ι (G ⋙ S ⋙ Tot), fun X E _ h ↦ ?_⟩
  let H := E.mapHomologicalComplex (.up ℤ)
  rw [NatTrans.comp_app, H.map_comp]
  exact (quasiIso_iff_comp_left (H.map (j.hom.app X)) _).mpr
    (quasiIso_resolve F E hF (R.ι.app X) h)

end Masullo.ADIII.Resolutions
