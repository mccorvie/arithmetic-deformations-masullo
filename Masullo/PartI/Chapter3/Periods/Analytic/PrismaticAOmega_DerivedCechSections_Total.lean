module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.QuasiIsoToDerivedCechCohomology

/-!
# The total complex of a cosimplicial complex

Paper: BMS §5. Let `X` be a cosimplicial object in cochain complexes of an abelian category. We form
the double complex of the alternating sums of the coface maps and its total complex. All of this takes
place before any passage to the derived category.

* `cechDouble`, `cechTotal`: the double complex and its total complex, functorial in `X`. The first
  degree is the degree of the complexes and the second degree is the cosimplicial degree.
* `cechAugment`: the map from a complex `K` to the total complex given by an augmentation `K ⟶ X`.
* `cechAugment_naturality`: naturality in `K` and `X`.
* `cechProjection`, `cechAugment_projection`: the projection to cosimplicial degree zero.
* `cechAugment_quasiIso`: if the complexes are uniformly bounded below and the augmented cochain
  complex of complexes is exact, then `cechAugment` is a quasi-isomorphism.

Scope: the total complex is formed with coproducts. For uniformly bounded below complexes only
finitely many terms in each total degree are nonzero, so it agrees with the total complex formed with
products. This is the only case in which `cechAugment_quasiIso` applies.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology ComplexShape
open StacksDraft.TotalComplexQuasiIso

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- The cochain complex of complexes given by the alternating sums of the coface maps. -/
@[expose] def cechColumns : CosimplicialObject (CochainComplex B ℤ) ⥤
    CochainComplex (CochainComplex B ℤ) ℕ := alternatingCofaceMapComplex _

theorem cechColumns_X (X : CosimplicialObject (CochainComplex B ℤ)) (n : ℕ) :
    (cechColumns.obj X).X n = X.obj ⦋n⦌ := rfl

theorem cechColumns_d (X : CosimplicialObject (CochainComplex B ℤ)) (n : ℕ) :
    (cechColumns.obj X).d n (n + 1) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i :=
  CochainComplex.of_d (fun n : ℕ => X.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD X) n

/-- The double complex of a cosimplicial complex. Its term in the degrees `p` and `n ≥ 0` is the term
in degree `p` of the complex `X ⦋n⦌`. It vanishes for `n < 0`. -/
@[expose] def cechDouble : CosimplicialObject (CochainComplex B ℤ) ⥤
    HomologicalComplex₂ B (up ℤ) (up ℤ) :=
  cechColumns ⋙ embeddingUpNat.extendFunctor _ ⋙ HomologicalComplex₂.flipFunctor _ _ _

/-- The terms of the double complex. -/
@[expose] def cechDoubleTerm (X : CosimplicialObject (CochainComplex B ℤ)) (p : ℤ) (n : ℕ) :
    ((cechDouble.obj X).X p).X (n : ℤ) ≅ (X.obj ⦋n⦌).X p :=
  (HomologicalComplex.eval _ _ p).mapIso
    (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)

/-- The differential in the cosimplicial direction is the alternating sum of the coface maps. -/
theorem cechDouble_d (X : CosimplicialObject (CochainComplex B ℤ)) (p : ℤ) (n : ℕ) :
    ((cechDouble.obj X).X p).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫ (cechDoubleTerm X p (n + 1)).hom =
      (cechDoubleTerm X p n).hom ≫ ((cechColumns.obj X).d n (n + 1)).f p := by
  have h := HomologicalComplex.extend_d_eq (cechColumns.obj X) embeddingUpNat
    (i := n) (j := n + 1) (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) rfl rfl
  have h' : ((cechColumns.obj X).extend embeddingUpNat).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
      (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
        (i := n + 1) (i' := ((n + 1 : ℕ) : ℤ)) rfl).hom =
      (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl).hom ≫ (cechColumns.obj X).d n (n + 1) := by
    rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun φ => HomologicalComplex.Hom.f φ p) h'

/-- The differential in the direction of the complexes is that of the complexes. -/
theorem cechDouble_d_f (X : CosimplicialObject (CochainComplex B ℤ)) (p p' : ℤ) (n : ℕ) :
    ((cechDouble.obj X).d p p').f (n : ℤ) ≫ (cechDoubleTerm X p' n).hom =
      (cechDoubleTerm X p n).hom ≫ (X.obj ⦋n⦌).d p p' :=
  ((HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
    (i := n) (i' := (n : ℤ)) rfl).hom.comm p p').symm

theorem cechDouble_isZero (X : CosimplicialObject (CochainComplex B ℤ)) (p q : ℤ) (hq : q < 0) :
    IsZero (((cechDouble.obj X).X p).X q) :=
  (HomologicalComplex.eval _ _ p).map_isZero
    ((cechColumns.obj X).isZero_extend_X embeddingUpNat q fun i hi => by
      have hi' : ((i : ℕ) : ℤ) = q := hi
      omega)

section Total

variable [∀ X : CosimplicialObject (CochainComplex B ℤ), (cechDouble.obj X).HasTotal (up ℤ)]

/-- Paper: BMS §5. The total complex of a cosimplicial complex. -/
@[expose] def cechTotal : CosimplicialObject (CochainComplex B ℤ) ⥤ CochainComplex B ℤ where
  obj X := (cechDouble.obj X).total (up ℤ)
  map f := HomologicalComplex₂.total.map (cechDouble.map f) (up ℤ)
  map_id X := by rw [cechDouble.map_id, HomologicalComplex₂.total.map_id]
  map_comp f g := by rw [cechDouble.map_comp, HomologicalComplex₂.total.map_comp]

variable {K L : CochainComplex B ℤ} {X Y : CosimplicialObject (CochainComplex B ℤ)}

/-- The component of an augmentation in cosimplicial degree zero. -/
@[expose] def augmentZero (a : (Functor.const SimplexCategory).obj K ⟶ X) :
    K ⟶ (cechColumns.obj X).X 0 := a.app ⦋0⦌

theorem augmentZero_d (a : (Functor.const SimplexCategory).obj K ⟶ X) :
    augmentZero a ≫ (cechColumns.obj X).d 0 1 = 0 := by
  have h (i : Fin 2) : a.app ⦋0⦌ ≫ X.δ i = a.app ⦋1⦌ :=
    (a.naturality (SimplexCategory.δ i)).symm.trans (Category.id_comp _)
  have h' : a.app ⦋0⦌ ≫ ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • X.δ i = 0 := by
    rw [Preadditive.comp_sum, Fin.sum_univ_two, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
      h 0, h 1]
    simp
  exact (congrArg (a.app ⦋0⦌ ≫ ·) (cechColumns_d X 0)).trans h'

private def rowMap (a : (Functor.const SimplexCategory).obj K ⟶ X) :
    K ⟶ ((cechColumns.obj X).extend embeddingUpNat).X 0 :=
  augmentZero a ≫ (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
    (i := 0) (i' := (0 : ℤ)) rfl).inv

private theorem rowMap_d (a : (Functor.const SimplexCategory).obj K ⟶ X) :
    rowMap a ≫ ((cechColumns.obj X).extend embeddingUpNat).d 0 1 = 0 := by
  rw [rowMap, HomologicalComplex.extend_d_eq (cechColumns.obj X) embeddingUpNat
    (i := 0) (j := 1) (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, augmentZero_d, zero_comp]

private def row (a : (Functor.const SimplexCategory).obj K ⟶ X) : K ⟶ rowZero (cechDouble.obj X) where
  f p := (rowMap a).f p
  comm' p p' _ := (rowMap a).comm p p'

private theorem corner_d (Z : HomologicalComplex₂ B (up ℤ) (up ℤ)) [Z.HasTotal (up ℤ)]
    (f : ∀ p, K.X p ⟶ (Z.X p).X 0) {p p' : ℤ} (hp : (up ℤ).Rel p p')
    (h₁ : f p ≫ (Z.d p p').f 0 = K.d p p' ≫ f p') (h₂ : f p ≫ (Z.X p).d 0 1 = 0) :
    (f p ≫ Z.ιTotal (up ℤ) p 0 p (by simp)) ≫ (Z.total (up ℤ)).d p p' =
      K.d p p' ≫ f p' ≫ Z.ιTotal (up ℤ) p' 0 p' (by simp) := by
  have hp' : p + 1 = p' := hp
  change (_ ≫ _) ≫ (Z.D₁ (up ℤ) p p' + Z.D₂ (up ℤ) p p') = _
  rw [Category.assoc, Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ hp 0 p' (by simp),
    HomologicalComplex₂.d₂_eq _ _ p (show (up ℤ).Rel 0 1 from rfl) p' hp', Preadditive.comp_add,
    Linear.comp_units_smul, Linear.comp_units_smul, ← Category.assoc, ← Category.assoc, h₁, h₂,
    zero_comp, smul_zero, add_zero, show ComplexShape.ε₁ (up ℤ) (up ℤ) (up ℤ) (p, 0) = 1 from rfl,
    one_smul, Category.assoc]

/-- Paper: BMS §5. The map from a complex to the total complex of a cosimplicial complex given by an
augmentation. Its component in degree `p` is the augmentation in cosimplicial degree zero. -/
def cechAugment (a : (Functor.const SimplexCategory).obj K ⟶ X) : K ⟶ cechTotal.obj X where
  f p := (row a).f p ≫ (cechDouble.obj X).ιTotal (up ℤ) p 0 p (by simp)
  comm' _ _ hp := corner_d (cechDouble.obj X) (fun p => (row a).f p) hp
    ((rowMap a).comm _ _) (congrArg (fun φ => HomologicalComplex.Hom.f φ _) (rowMap_d a))

theorem cechAugment_f (a : (Functor.const SimplexCategory).obj K ⟶ X) (p : ℤ) :
    (cechAugment a).f p = (a.app ⦋0⦌).f p ≫ (cechDoubleTerm X p 0).inv ≫
      (cechDouble.obj X).ιTotal (up ℤ) p ((0 : ℕ) : ℤ) p (by simp) := Category.assoc _ _ _

/-- The map to the total complex is natural in the complex and in the cosimplicial complex. -/
theorem cechAugment_naturality (a : (Functor.const SimplexCategory).obj K ⟶ X)
    (b : (Functor.const SimplexCategory).obj L ⟶ Y) (φ : K ⟶ L) (f : X ⟶ Y)
    (h : a ≫ f = (Functor.const SimplexCategory).map φ ≫ b) :
    cechAugment a ≫ cechTotal.map f = φ ≫ cechAugment b := by
  have h₀ : rowMap a ≫ (HomologicalComplex.extendMap (cechColumns.map f) embeddingUpNat).f 0 =
      φ ≫ rowMap b := by
    rw [rowMap, rowMap, HomologicalComplex.extendMap_f (cechColumns.map f) embeddingUpNat
      (i := 0) (i' := (0 : ℤ)) rfl, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (NatTrans.congr_app h ⦋0⦌)
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  have h₁ : (row a).f p ≫ ((cechDouble.map f).f p).f 0 = φ.f p ≫ (row b).f p :=
    congrArg (fun ψ => HomologicalComplex.Hom.f ψ p) h₀
  change ((row a).f p ≫ _) ≫ (HomologicalComplex₂.total.map (cechDouble.map f) (up ℤ)).f p =
    φ.f p ≫ (row b).f p ≫ _
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, h₁, Category.assoc]

section Projection

variable (Z : HomologicalComplex₂ B (up ℤ) (up ℤ)) [Z.HasTotal (up ℤ)]

private def cornerAt (r p q : ℤ) (h : p + q = r) : (Z.X p).X q ⟶ (rowZero Z).X r :=
  if hq : q = 0 then (Z.XXIsoOfEq _ _ _ (by omega : p = r) hq).hom else 0

private theorem cornerAt_zero (r : ℤ) (h : r + 0 = r) : cornerAt Z r r 0 h = 𝟙 _ := by
  rw [cornerAt, dite_eq_left rfl]
  rfl

private theorem cornerAt_ne (r p q : ℤ) (h : p + q = r) (hq : q ≠ 0) : cornerAt Z r p q h = 0 :=
  dite_eq_right hq

private def cornerProj (hZ : ∀ p q : ℤ, q < 0 → IsZero ((Z.X p).X q)) :
    Z.total (up ℤ) ⟶ rowZero Z where
  f r := Z.totalDesc fun p q h => cornerAt Z r p q h
  comm' r r' hr := by
    have hr' : r + 1 = r' := hr
    refine HomologicalComplex₂.total.hom_ext (up ℤ) fun p q h => ?_
    have h' : p + q = r := h
    change _ ≫ _ ≫ (rowZero Z).d r r' = _ ≫ (Z.D₁ (up ℤ) r r' + Z.D₂ (up ℤ) r r') ≫ _
    rw [HomologicalComplex₂.ι_totalDesc_assoc, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      HomologicalComplex₂.d₁_eq _ _ (show (up ℤ).Rel p (p + 1) from rfl) q r' (by
        change p + 1 + q = r'; omega),
      HomologicalComplex₂.d₂_eq _ _ p (show (up ℤ).Rel q (q + 1) from rfl) r' (by
        change p + (q + 1) = r'; omega),
      Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
      HomologicalComplex₂.ι_totalDesc, HomologicalComplex₂.ι_totalDesc]
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = r := by omega
      obtain rfl : p + 1 = r' := hr'
      rw [cornerAt_zero, cornerAt_zero, cornerAt_ne _ _ _ _ _ (by omega), comp_zero, smul_zero,
        add_zero, Category.comp_id, Category.id_comp]
      exact (one_smul _ _).symm
    · rw [cornerAt_ne _ _ _ _ _ hq, cornerAt_ne _ _ _ _ _ hq, zero_comp, comp_zero, smul_zero,
        zero_add]
      by_cases hq' : q = -1
      · exact (hZ p q (by omega)).eq_of_src _ _
      · rw [cornerAt_ne _ _ _ _ _ (by omega), comp_zero, smul_zero]

private theorem corner_proj (hZ : ∀ p q : ℤ, q < 0 → IsZero ((Z.X p).X q)) (p : ℤ) :
    Z.ιTotal (up ℤ) p 0 p (by simp) ≫ (cornerProj Z hZ).f p = 𝟙 _ :=
  (Z.ι_totalDesc _ p 0 (by simp)).trans (cornerAt_zero Z p (by omega))

end Projection

/-- The projection of the total complex to the complex in cosimplicial degree zero. -/
def cechProjection (X : CosimplicialObject (CochainComplex B ℤ)) : cechTotal.obj X ⟶ X.obj ⦋0⦌ :=
  cornerProj (cechDouble.obj X) (cechDouble_isZero X) ≫
    { f := fun p => (cechDoubleTerm X p 0).hom
      comm' := fun p p' _ => (cechDouble_d_f X p p' 0).symm }

/-- The augmentation into the total complex followed by the projection to cosimplicial degree zero is the
augmentation in this degree. -/
theorem cechAugment_projection (a : (Functor.const SimplexCategory).obj K ⟶ X) :
    cechAugment a ≫ cechProjection X = a.app ⦋0⦌ := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  have h := corner_proj (cechDouble.obj X) (cechDouble_isZero X) p
  have h' : (row a).f p ≫ (cechDoubleTerm X p 0).hom = (a.app ⦋0⦌).f p :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cechDoubleTerm X p 0).inv_hom_id).trans
      (Category.comp_id _))
  change ((row a).f p ≫ _) ≫ (cornerProj (cechDouble.obj X) (cechDouble_isZero X)).f p ≫
    (cechDoubleTerm X p 0).hom = _
  rw [Category.assoc, reassoc_of% h]
  exact h'

/-- The double complex of uniformly bounded below complexes has finitely many nonzero terms in each
total degree. -/
theorem cechDouble_finite (m : ℤ) (hm : ∀ n : ℕ, (X.obj ⦋n⦌).IsStrictlyGE m) :
    DiagonalFinite (cechDouble.obj X) := by
  intro r
  refine (Set.finite_Icc m r).subset fun p hp => ?_
  by_contra hpr
  refine hp ?_
  by_cases hq : r - p < 0
  · exact cechDouble_isZero X p _ hq
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
    rw [hn]
    have := hm n
    refine IsZero.of_iso ((X.obj ⦋n⦌).isZero_of_isStrictlyGE m p ?_) (cechDoubleTerm X p n)
    simp only [Set.mem_Icc, not_and_or, not_le] at hpr
    omega

private theorem columns_exact (h : ∀ n : ℕ, (cechColumns.obj X).ExactAt (n + 1)) (p q : ℤ)
    (hq : q ≠ 0) : ((cechDouble.obj X).X p).ExactAt q := by
  have hE : ((cechColumns.obj X).extend embeddingUpNat).ExactAt q := by
    by_cases hq' : q < 0
    · exact HomologicalComplex.extend_exactAt _ embeddingUpNat q fun i hi => by
        have hi' : ((i : ℕ) : ℤ) = q := hi
        omega
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq')
      obtain _ | n := n
      · exact (hq rfl).elim
      · exact (HomologicalComplex.extend_exactAt_iff (cechColumns.obj X) embeddingUpNat
          (j := n + 1) rfl).mpr (h n)
  exact ShortComplex.Exact.map hE (HomologicalComplex.eval B (up ℤ) p)

private theorem row_kernel (a : (Functor.const SimplexCategory).obj K ⟶ X)
    (hm : Mono (augmentZero a))
    (he : (ShortComplex.mk (augmentZero a) ((cechColumns.obj X).d 0 1) (augmentZero_d a)).Exact)
    (p : ℤ) : ∃ hα : (row a).f p ≫ ((cechDouble.obj X).X p).d 0 1 = 0,
      IsIso (kernel.lift (((cechDouble.obj X).X p).d 0 1) ((row a).f p) hα) := by
  have hr : Mono (rowMap a) := by
    rw [rowMap]
    infer_instance
  have hd : (rowMap a) ≫ ((cechColumns.obj X).extend embeddingUpNat).d 0 1 = 0 := rowMap_d a
  let i₀ := HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
    (i := 0) (i' := (0 : ℤ)) rfl
  let i₁ := HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
    (i := 1) (i' := (1 : ℤ)) rfl
  have hc : i₀.inv ≫ ((cechColumns.obj X).extend embeddingUpNat).d 0 1 =
      (cechColumns.obj X).d 0 1 ≫ i₁.inv := by
    rw [HomologicalComplex.extend_d_eq (cechColumns.obj X) embeddingUpNat
      (i := 0) (j := 1) (i' := (0 : ℤ)) (j' := (1 : ℤ)) rfl rfl]
    exact Iso.inv_hom_id_assoc _ _
  have e : ShortComplex.mk (augmentZero a) ((cechColumns.obj X).d 0 1) (augmentZero_d a) ≅
      ShortComplex.mk (rowMap a) _ hd :=
    ShortComplex.isoMk (Iso.refl _) i₀.symm i₁.symm (Category.id_comp _) hc
  have hE : (ShortComplex.mk (rowMap a) _ hd).Exact := ShortComplex.exact_of_iso e he
  have hp := hE.map (HomologicalComplex.eval B (up ℤ) p)
  have hmp : Mono ((row a).f p) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval B (up ℤ) p).map (rowMap a)))
  exact ⟨congrArg (fun φ => HomologicalComplex.Hom.f φ p) hd,
    Stacks.Cohomology.CechTotalComparison.isIso_kernelLift_of_mono_of_exact _ _ _ hp⟩

/-- Paper: BMS §5. Let `K ⟶ X` be an augmented cosimplicial complex which is uniformly bounded below.
If the augmented complex `0 ⟶ K ⟶ X₀ ⟶ X₁ ⟶ ⋯` is exact, then the map from `K` to the total complex is a
quasi-isomorphism. -/
theorem cechAugment_quasiIso (a : (Functor.const SimplexCategory).obj K ⟶ X) (m : ℤ)
    (hX : ∀ n : ℕ, (X.obj ⦋n⦌).IsStrictlyGE m) (hm : Mono (augmentZero a))
    (he : (ShortComplex.mk (augmentZero a) ((cechColumns.obj X).d 0 1) (augmentZero_d a)).Exact)
    (h : ∀ n : ℕ, (cechColumns.obj X).ExactAt (n + 1)) : QuasiIso (cechAugment a) := by
  have hyp : Hypotheses K (cechDouble.obj X) (row a) :=
    { diagonalFinite := cechDouble_finite m hX
      zero_of_neg := cechDouble_isZero X
      exactAt_of_ne_zero := columns_exact h
      inducesIsoKernel := row_kernel a hm he }
  exact quasiIso_comparisonMapP K (cechDouble.obj X) (row a) hyp

end Total

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
