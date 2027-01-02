module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Canonical maps between resolved values of a functor

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `F` be an additive functor and let `K` be an injective resolution of `X`. We write
`resolved F K` for the complex `F K` in the derived category. A map `g : X ⟶ X'` and
resolutions `K`, `K'` define one map `resolvedMap F g K K'`. It is computed by every extension
of `g` to the resolutions (`resolvedMap_eq`), so it is compatible with identities and
compositions and no choice is involved.

An exact functor which preserves injective objects carries resolutions to resolutions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory

section Resolved

variable {E D : Type*} [Category* E] [Abelian E] [Category* D] [Abelian D]
  [HasDerivedCategory D] (F : E ⥤ D) [F.Additive]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- The value of an additive functor on an injective resolution, in the derived category. -/
@[expose] def resolved {X : E} (K : InjectiveResolution X) : DerivedCategory D :=
  Q.obj ((mc F).obj K.cochainComplex)

/-- An extension of a map of objects to given injective resolutions. -/
@[expose] def extension {X X' : E} (g : X ⟶ X') (K : InjectiveResolution X)
    (K' : InjectiveResolution X') : InjectiveResolution.Hom K K' g :=
  ⟨InjectiveResolution.desc g K' K, congr($(InjectiveResolution.desc_commutes g K' K).f 0)⟩

/-- The canonical map between resolved values induced by a map of objects. -/
@[expose] def resolvedMap {X X' : E} (g : X ⟶ X') (K : InjectiveResolution X)
    (K' : InjectiveResolution X') : resolved F K ⟶ resolved F K' :=
  Q.map ((mc F).map (extension g K K').hom')

/-- Any map of complexes which extends `g` up to homotopy computes the canonical map. -/
theorem resolvedMap_of_homotopy {X X' : E} (g : X ⟶ X') (K : InjectiveResolution X)
    (K' : InjectiveResolution X') (x : K.cochainComplex ⟶ K'.cochainComplex)
    (h : Homotopy (K.ι' ≫ x) ((CochainComplex.singleFunctor E 0).map g ≫ K'.ι')) :
    resolvedMap F g K K' = Q.map ((mc F).map x) := by
  have := CochainComplex.isKInjective_of_injective K'.cochainComplex 0
  obtain ⟨t⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso K.ι'
    ((Homotopy.ofEq (extension g K K').ι'_comp_hom').trans h.symm)
  exact Q_map_eq_of_homotopy _ (F.mapHomotopy t)

/-- Any map of resolutions over `g` computes the canonical map. -/
theorem resolvedMap_eq {X X' : E} {g : X ⟶ X'} {K : InjectiveResolution X}
    {K' : InjectiveResolution X'} (x : InjectiveResolution.Hom K K' g) :
    resolvedMap F g K K' = Q.map ((mc F).map x.hom') :=
  resolvedMap_of_homotopy F g K K' x.hom' (Homotopy.ofEq x.ι'_comp_hom')

/-- The canonical map over the identity is the identity. -/
theorem resolvedMap_id {X : E} (K : InjectiveResolution X) :
    resolvedMap F (𝟙 X) K K = 𝟙 _ := by
  rw [resolvedMap_of_homotopy F (𝟙 X) K K (𝟙 _) (Homotopy.ofEq (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])),
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Canonical maps compose. The resolution in the middle is arbitrary. -/
@[reassoc]
theorem resolvedMap_comp {X X' X'' : E} (g : X ⟶ X') (h : X' ⟶ X'') (K : InjectiveResolution X)
    (K' : InjectiveResolution X') (K'' : InjectiveResolution X'') :
    resolvedMap F g K K' ≫ resolvedMap F h K' K'' = resolvedMap F (g ≫ h) K K'' := by
  refine Eq.trans ?_ (resolvedMap_of_homotopy F (g ≫ h) K K''
    ((extension g K K').hom' ≫ (extension h K' K'').hom') (Homotopy.ofEq ?_)).symm
  · rw [(mc F).map_comp, Q.map_comp]
    rfl
  · rw [(extension g K K').ι'_comp_hom'_assoc, (extension h K' K'').ι'_comp_hom',
      Functor.map_comp, Category.assoc]

/-- The canonical isomorphism between resolved values of isomorphic objects. -/
@[expose] def resolvedIso {X X' : E} (e : X ≅ X') (K : InjectiveResolution X)
    (K' : InjectiveResolution X') : resolved F K ≅ resolved F K' where
  hom := resolvedMap F e.hom K K'
  inv := resolvedMap F e.inv K' K
  hom_inv_id := by rw [resolvedMap_comp, e.hom_inv_id, resolvedMap_id]
  inv_hom_id := by rw [resolvedMap_comp, e.inv_hom_id, resolvedMap_id]

/-- The comparison of two resolutions of one object is compatible with a third one. -/
theorem resolvedIso_trans {X X' X'' : E} (e : X ≅ X') (e' : X' ≅ X'') (K : InjectiveResolution X)
    (K' : InjectiveResolution X') (K'' : InjectiveResolution X'') :
    resolvedIso F e K K' ≪≫ resolvedIso F e' K' K'' = resolvedIso F (e ≪≫ e') K K'' :=
  Iso.ext (resolvedMap_comp F e.hom e'.hom K K' K'')

variable (E) in
/-- The functor which resolves every object and applies `F`. Every other choice of
resolutions gives a canonically isomorphic value, by `resolvedFunctorIso`. -/
@[expose] def resolvedFunctor [EnoughInjectives E] : E ⥤ DerivedCategory D where
  obj X := resolved F (InjectiveResolution.of X)
  map g := resolvedMap F g _ _
  map_id _ := resolvedMap_id F _
  map_comp g h := (resolvedMap_comp F g h _ _ _).symm

/-- The value of the functor computed by an arbitrary resolution. -/
@[expose] def resolvedFunctorIso [EnoughInjectives E] {X : E} (K : InjectiveResolution X) :
    (resolvedFunctor E F).obj X ≅ resolved F K :=
  resolvedIso F (Iso.refl X) _ K

/-- The computation by arbitrary resolutions is natural. -/
theorem resolvedFunctorIso_naturality [EnoughInjectives E] {X X' : E} (g : X ⟶ X')
    (K : InjectiveResolution X) (K' : InjectiveResolution X') :
    (resolvedFunctor E F).map g ≫ (resolvedFunctorIso F K').hom =
      (resolvedFunctorIso F K).hom ≫ resolvedMap F g K K' := by
  refine (resolvedMap_comp F g (𝟙 X') _ _ K').trans
    (Eq.trans ?_ (resolvedMap_comp F (𝟙 X) g _ K K').symm)
  rw [Category.comp_id, Category.id_comp]

end Resolved

section Image

variable {E D : Type*} [Category* E] [Abelian E] [Category* D] [Abelian D]
  (H : E ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [H.PreservesInjectiveObjects]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "mn" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "sg" => HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℕ) 0

/-- The image of an injective resolution under an exact functor preserving injective objects. -/
@[expose] def imageResolution {X : E} (K : InjectiveResolution X) :
    InjectiveResolution (H.obj X) where
  cocomplex := (mn H).obj K.cocomplex
  injective n := H.injective_obj (K.cocomplex.X n)
  ι := (sg).inv.app X ≫ (mn H).map K.ι

/-- The image of a map of resolutions. -/
@[expose] def imageHom {X X' : E} {g : X ⟶ X'} {K : InjectiveResolution X}
    {K' : InjectiveResolution X'} (x : InjectiveResolution.Hom K K' g) :
    InjectiveResolution.Hom (imageResolution H K) (imageResolution H K') (H.map g) where
  hom := (mn H).map x.hom
  ι_f_zero_comp_hom_f_zero := by
    have h : (imageResolution H K).ι ≫ (mn H).map x.hom =
        (CochainComplex.single₀ D).map (H.map g) ≫ (imageResolution H K').ι := by
      change ((sg).inv.app X ≫ (mn H).map K.ι) ≫ (mn H).map x.hom = _ ≫ (sg).inv.app X' ≫ _
      rw [Category.assoc, ← (mn H).map_comp, x.ι_comp_hom, (mn H).map_comp]
      exact ((sg).inv.naturality_assoc g _).symm
    exact congr($(h).f 0)

/-- A natural transformation of exact functors gives a map of image resolutions. -/
@[expose] def imageTrans {H H' : E ⥤ D} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] [H.PreservesInjectiveObjects] [H'.Additive]
    [PreservesFiniteLimits H'] [PreservesFiniteColimits H'] [H'.PreservesInjectiveObjects]
    (a : H ⟶ H') {X : E} (K : InjectiveResolution X) :
    InjectiveResolution.Hom (imageResolution H K) (imageResolution H' K) (a.app X) where
  hom := (NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app K.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    simp only [imageResolution, HomologicalComplex.comp_f, Category.assoc,
      Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f, a.naturality]
    simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      CochainComplex.single₀, HomologicalComplex.single_map_f_self]

/-- The image resolution extended by zero is the image of the extended resolution. -/
@[expose] def imageComplexIso {X : E} (K : InjectiveResolution X) :
    (mc H).obj K.cochainComplex ≅ (imageResolution H K).cochainComplex :=
  HomologicalComplex.mapExtendIso H K.cocomplex ComplexShape.embeddingUpNat

private theorem extend_natural {H H' : E ⥤ D} [H.Additive] [H'.Additive] (a : H ⟶ H')
    {K K' : CochainComplex E ℕ} (x : K ⟶ K')
    (y : (mn H).obj K ⟶ (mn H').obj K')
    (h : ∀ n, y.f n = H.map (x.f n) ≫ a.app (K'.X n)) :
    (mc H).map (HomologicalComplex.extendMap x ComplexShape.embeddingUpNat) ≫
        (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app _ ≫
        (HomologicalComplex.mapExtendIso H' K' ComplexShape.embeddingUpNat).hom =
      (HomologicalComplex.mapExtendIso H K ComplexShape.embeddingUpNat).hom ≫
        HomologicalComplex.extendMap y ComplexShape.embeddingUpNat := by
  ext i
  simp only [HomologicalComplex.comp_f, HomologicalComplex.mapExtendIso_hom_f]
  change H.map (HomologicalComplex.extend.mapX x (ComplexShape.embeddingUpNat.r i)) ≫
    a.app (HomologicalComplex.extend.X K' (ComplexShape.embeddingUpNat.r i)) ≫ _ =
      _ ≫ HomologicalComplex.extend.mapX y (ComplexShape.embeddingUpNat.r i)
  generalize ComplexShape.embeddingUpNat.r i = o
  rcases o with _ | n
  · exact (isZero_zero D).eq_of_tgt _ _
  · rw [HomologicalComplex.mapExtendXIso_hom_some, HomologicalComplex.mapExtendXIso_hom_some]
    exact (congrArg (H.map (x.f n) ≫ ·) (Category.comp_id _)).trans
      ((h n).symm.trans (Category.id_comp _).symm)

/-- Naturality of the comparison for maps of resolutions. -/
theorem imageComplexIso_natural {X X' : E} {g : X ⟶ X'} {K : InjectiveResolution X}
    {K' : InjectiveResolution X'} (x : InjectiveResolution.Hom K K' g) :
    (mc H).map x.hom' ≫ (imageComplexIso H K').hom =
      (imageComplexIso H K).hom ≫ (imageHom H x).hom' := by
  refine Eq.trans ?_ (extend_natural (𝟙 H) x.hom ((mn H).map x.hom)
    (fun n => (Category.comp_id _).symm))
  rw [NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  exact congrArg ((mc H).map x.hom' ≫ ·) (Category.id_comp _).symm

/-- Naturality of the comparison for transformations of functors. -/
theorem imageComplexIso_trans {H H' : E ⥤ D} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] [H.PreservesInjectiveObjects] [H'.Additive]
    [PreservesFiniteLimits H'] [PreservesFiniteColimits H'] [H'.PreservesInjectiveObjects]
    (a : H ⟶ H') {X : E} (K : InjectiveResolution X) :
    (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K.cochainComplex ≫
        (imageComplexIso H' K).hom =
      (imageComplexIso H K).hom ≫ (imageTrans a K).hom' := by
  refine Eq.trans ?_ (extend_natural a (𝟙 K.cocomplex)
    ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app K.cocomplex) (fun n => by
      rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl))
  rw [HomologicalComplex.extendMap_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

omit [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects] in
private theorem extend_component (K : CochainComplex E ℕ) {o : Option ℕ} {n : ℕ} (h : o = some n) :
    H.map (HomologicalComplex.extend.XIso K h).inv ≫ (HomologicalComplex.mapExtendXIso H K o).hom =
      (HomologicalComplex.extend.XIso ((mn H).obj K) h).inv := by
  subst h
  rw [HomologicalComplex.mapExtendXIso_hom_some]
  exact (Category.comp_id _).trans (H.map_id _)

/-- The augmentation of the image resolution is the image of the augmentation. -/
theorem imageResolution_augmentation {X : E} (K : InjectiveResolution X) :
    (imageResolution H K).ι' =
      (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).inv.app X ≫
        (mc H).map K.ι' ≫ (imageComplexIso H K).hom := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [InjectiveResolution.ι'_f_zero, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, InjectiveResolution.ι'_f_zero,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  have h₀ : (imageResolution H K).ι.f 0 = H.map (K.ι.f 0) := by
    change ((sg).inv.app X).f 0 ≫ H.map (K.ι.f 0) = _
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    exact (congrArg (· ≫ _) ((congrArg (𝟙 _ ≫ ·) (H.map_id _)).trans (Category.comp_id _))).trans
      (Category.id_comp _)
  have h₁ : H.map (K.cochainComplexXIso 0 0 rfl).inv ≫ (imageComplexIso H K).hom.f 0 =
      ((imageResolution H K).cochainComplexXIso 0 0 rfl).inv := by
    have h := extend_component H K.cocomplex
      (ComplexShape.embeddingUpNat.r_eq_some (i := 0) (i' := 0) rfl)
    rw [← HomologicalComplex.mapExtendIso_hom_f] at h
    exact h
  rw [h₀, H.map_comp, H.map_comp]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc _ (HomologicalComplex.singleObjXSelf _ _ X).hom, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg (fun t => _ ≫ _ ≫ t) h₁.symm

end Image

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
