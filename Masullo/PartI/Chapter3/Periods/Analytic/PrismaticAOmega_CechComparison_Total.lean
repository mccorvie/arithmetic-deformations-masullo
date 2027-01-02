module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Total
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import TauCeti.Algebra.Homology.TotalComplex.Homotopy

/-!
# The total complex of a cosimplicial object in degree zero

Paper: BMS §5. Let `X` be a cosimplicial object of an abelian category. Placing every term in degree
zero gives a cosimplicial complex. We identify its total complex with the alternating complex of `X` in
integral degrees. The sign of the total differential in the bidegree `(0, n)` is one, so the
identification involves no sign. We also show that compatible homotopies of cosimplicial complexes give
homotopies of total complexes.

* `degreeZero`: the cosimplicial complex in degree zero.
* `doubleRow`, `doubleRow_hom_f`, `doubleRow_naturality`: the rows of the double complex.
* `degreeZeroTotal`, `degreeZeroTotal_hom_f`, `degreeZeroTotal_naturality`: the identification.
* `CompatibleHomotopies`, `cechTotalHomotopy`: homotopies.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology ComplexShape

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- The cosimplicial complex given by a cosimplicial object in degree zero. -/
@[expose] def degreeZero : CosimplicialObject B ⥤ CosimplicialObject (CochainComplex B ℤ) :=
  (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.single B (up ℤ) 0)

section Chains

private theorem chain_square {P P' R R' S S' T T' W W' : B} (e : P ≅ R) (e' : P' ≅ R') (s : S ≅ R)
    (s' : S' ≅ R') (t : T ≅ S) (t' : T' ≅ S') (φ : R ⟶ R') (ψ : S ⟶ S') (χ : T ⟶ T') (i : T ⟶ W)
    (i' : T' ⟶ W') (ω : W ⟶ W') (hs : s.inv ≫ ψ = φ ≫ s'.inv) (hd : t.inv ≫ χ = ψ ≫ t'.inv)
    (ht : i ≫ ω = χ ≫ i') : (e.hom ≫ φ ≫ e'.inv) ≫ e'.hom ≫ s'.inv ≫ t'.inv ≫ i' =
      (e.hom ≫ s.inv ≫ t.inv ≫ i) ≫ ω := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ht]
  rw [reassoc_of% hd, reassoc_of% hs]

private theorem chain_cancel {R R' S S' T T' : B} (t : T ≅ R) (t' : T' ≅ R') (e : S ≅ R) (e' : S' ≅ R')
    (φ : R ⟶ R') : ((t.hom ≫ e.inv) ≫ (e.hom ≫ φ ≫ e'.inv) ≫ e'.hom ≫ t'.inv) ≫ t'.hom =
      t.hom ≫ φ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end Chains

section Rows

variable (X Y : CosimplicialObject (CochainComplex B ℤ))

/-- The terms of degree `p` of a cosimplicial complex. -/
@[expose] def rowObject (p : ℤ) : CosimplicialObject B := X ⋙ HomologicalComplex.eval B (up ℤ) p

/-- The alternating complex of the terms of degree `p`. -/
def columnsRow (p : ℤ) : ((HomologicalComplex.eval B (up ℤ) p).mapHomologicalComplex (up ℕ)).obj
    (cechColumns.obj X) ≅ (alternatingCofaceMapComplex B).obj (rowObject X p) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro n _ rfl
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    have h : (alternatingCofaceMapComplex B |>.obj (rowObject X p)).d n (n + 1) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (rowObject X p).δ i :=
      CochainComplex.of_d (fun n : ℕ => (rowObject X p).obj ⦋n⦌)
        (AlternatingCofaceMapComplex.objD (rowObject X p)) n
    refine h.trans (Eq.trans ?_
      (congrArg (HomologicalComplex.eval B (up ℤ) p).map (cechColumns_d X n)).symm)
    let ev : (X.obj ⦋n⦌ ⟶ X.obj ⦋n + 1⦌) →+ ((X.obj ⦋n⦌).X p ⟶ (X.obj ⦋n + 1⦌).X p) :=
      (HomologicalComplex.eval B (up ℤ) p).mapAddHom
    exact (Finset.sum_congr rfl fun i _ => (map_zsmul ev _ (X.δ i)).symm).trans
      (map_sum ev (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) • X.δ i) Finset.univ).symm)

theorem columnsRow_hom_f (p : ℤ) (n : ℕ) : (columnsRow X p).hom.f n = 𝟙 _ := by rfl

private theorem extendRow_hom_f (p : ℤ) (n : ℕ) :
    (HomologicalComplex.mapHomologicalComplexExtendIso (HomologicalComplex.eval B (up ℤ) p)
      (cechColumns.obj X) embeddingUpNat).inv.f (n : ℤ) =
    (HomologicalComplex.eval B (up ℤ) p).map (HomologicalComplex.extendXIso (cechColumns.obj X)
      embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom ≫
        (HomologicalComplex.extendXIso (((HomologicalComplex.eval B (up ℤ) p).mapHomologicalComplex
          (up ℕ)).obj (cechColumns.obj X)) embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv := by
  let e := HomologicalComplex.mapHomologicalComplexExtendIso (HomologicalComplex.eval B (up ℤ) p)
    (cechColumns.obj X) embeddingUpNat
  have h : e.hom.f (n : ℤ) = _ := HomologicalComplex.mapHomologicalComplexExtendIso_hom_f
    (HomologicalComplex.eval B (up ℤ) p) (cechColumns.obj X) embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl
  have h1 : e.hom.f (n : ℤ) ≫ e.inv.f (n : ℤ) = 𝟙 _ :=
    congrArg (fun φ => HomologicalComplex.Hom.f φ (n : ℤ)) e.hom_inv_id
  have : IsIso (e.hom.f (n : ℤ)) :=
    ⟨e.inv.f (n : ℤ), h1, congrArg (fun φ => HomologicalComplex.Hom.f φ (n : ℤ)) e.inv_hom_id⟩
  refine (cancel_epi (e.hom.f (n : ℤ))).mp (h1.trans ?_)
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc, Iso.hom_inv_id]

/-- The row of degree `p` of the double complex is the alternating complex of the terms of degree `p`,
in integral degrees. -/
def doubleRow (p : ℤ) : (cechDouble.obj X).X p ≅
    ((alternatingCofaceMapComplex B).obj (rowObject X p)).extend embeddingUpNat :=
  (HomologicalComplex.mapHomologicalComplexExtendIso (HomologicalComplex.eval B (up ℤ) p)
      (cechColumns.obj X) embeddingUpNat).symm ≪≫ (embeddingUpNat.extendFunctor B).mapIso (columnsRow X p)

/-- The components of `doubleRow` are the identifications `cechDoubleTerm`. -/
theorem doubleRow_hom_f (p : ℤ) (n : ℕ) : (doubleRow X p).hom.f (n : ℤ) =
    (cechDoubleTerm X p n).hom ≫ (HomologicalComplex.extendXIso
      ((alternatingCofaceMapComplex B).obj (rowObject X p)) embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl).inv := by
  refine (congrArg₂ (· ≫ ·)
    (extendRow_hom_f X p n)
      (HomologicalComplex.extendMap_f (columnsRow X p).hom embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl)).trans ?_
  rw [columnsRow_hom_f]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Iso.inv_hom_id_assoc _ _).trans (Category.id_comp _)

variable {X Y}

/-- The rows are natural in the cosimplicial complex. -/
theorem doubleRow_naturality (f : X ⟶ Y) (p : ℤ) :
    (cechDouble.map f).f p ≫ (doubleRow Y p).hom = (doubleRow X p).hom ≫
      HomologicalComplex.extendMap ((alternatingCofaceMapComplex B).map
        (Functor.whiskerRight f (HomologicalComplex.eval B (up ℤ) p))) embeddingUpNat := by
  have h := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
    (HomologicalComplex.eval B (up ℤ) p) _ (cechColumns.map f) embeddingUpNat
  have h' : ((HomologicalComplex.eval B (up ℤ) p).mapHomologicalComplex (up ℕ)).map
      (cechColumns.map f) ≫ (columnsRow Y p).hom = (columnsRow X p).hom ≫
        (alternatingCofaceMapComplex B).map
          (Functor.whiskerRight f (HomologicalComplex.eval B (up ℤ) p)) :=
    HomologicalComplex.hom_ext _ _ fun n => (Category.comp_id _).trans (Category.id_comp _).symm
  have h'' := ((embeddingUpNat.extendFunctor B).map_comp _ _).symm.trans
    ((congrArg (embeddingUpNat.extendFunctor B).map h').trans
      ((embeddingUpNat.extendFunctor B).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h'').trans (Category.assoc _ _ _).symm)

/-- The identification of the terms of the double complex is natural. -/
theorem cechDoubleTerm_naturality (f : X ⟶ Y) (p : ℤ) (n : ℕ) :
    (cechDoubleTerm X p n).inv ≫ ((cechDouble.map f).f p).f (n : ℤ) =
      (f.app ⦋n⦌).f p ≫ (cechDoubleTerm Y p n).inv := by
  have h : (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl).inv ≫
        (HomologicalComplex.extendMap (cechColumns.map f) embeddingUpNat).f (n : ℤ) =
      (cechColumns.map f).f n ≫ (HomologicalComplex.extendXIso (cechColumns.obj Y) embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl).inv := by
    rw [HomologicalComplex.extendMap_f (cechColumns.map f) embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl, Iso.inv_hom_id_assoc]
  exact congrArg (fun φ => HomologicalComplex.Hom.f φ p) h

end Rows

section Column

variable (Z : HomologicalComplex₂ B (up ℤ) (up ℤ)) [Z.HasTotal (up ℤ)]

/-- The inclusion of the column of degree zero in the total complex of a double complex whose terms in
the degrees `(1, q)` are zero. -/
private def columnInclusion (hZ : ∀ q, IsZero ((Z.X 1).X q)) : Z.X 0 ⟶ Z.total (up ℤ) where
  f r := Z.ιTotal (up ℤ) 0 r r (by simp)
  comm' r r' hr := by
    have hr' : r + 1 = r' := hr
    change _ ≫ (Z.D₁ (up ℤ) r r' + Z.D₂ (up ℤ) r r') = _
    rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      HomologicalComplex₂.d₁_eq _ _ (show (up ℤ).Rel 0 1 from rfl) r r' (by
        change 1 + r = r'; omega),
      HomologicalComplex₂.d₂_eq _ _ 0 (show (up ℤ).Rel r r' from hr) r' (by simp),
      (hZ r).eq_of_tgt ((Z.d 0 1).f r) 0, zero_comp, smul_zero, zero_add,
      show ComplexShape.ε₂ (up ℤ) (up ℤ) (up ℤ) (0, r) = 1 from Int.negOnePow_zero, one_smul]

private def columnAt (r p q : ℤ) (h : p + q = r) : (Z.X p).X q ⟶ (Z.X 0).X r :=
  if hp : p = 0 then (Z.XXIsoOfEq _ _ _ hp (by omega : q = r)).hom else 0

private theorem columnInclusion_isIso (hZ : ∀ p q, p ≠ 0 → IsZero ((Z.X p).X q)) :
    IsIso (columnInclusion Z fun q => hZ 1 q one_ne_zero) := by
  have (r : ℤ) : IsIso ((columnInclusion Z fun q => hZ 1 q one_ne_zero).f r) := by
    refine ⟨Z.totalDesc fun p q h => columnAt Z r p q h, ?_, ?_⟩
    · refine (Z.ι_totalDesc _ 0 r (by simp)).trans ?_
      rw [columnAt, dite_eq_left rfl]
      rfl
    · refine HomologicalComplex₂.total.hom_ext (up ℤ) fun p q h => ?_
      have h' : p + q = r := h
      by_cases hp : p = 0
      · subst hp
        obtain rfl : q = r := by omega
        rw [HomologicalComplex₂.ι_totalDesc_assoc, columnAt, dite_eq_left rfl]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      · exact (hZ p q hp).eq_of_src _ _
  exact HomologicalComplex.Hom.isIso_of_components _

end Column

section Total

variable [∀ X : CosimplicialObject (CochainComplex B ℤ), (cechDouble.obj X).HasTotal (up ℤ)]
variable (X : CosimplicialObject B)

/-- The double complex of a cosimplicial object in degree zero is zero outside the degrees `(0, q)`. -/
theorem degreeZero_isZero (p q : ℤ) (hp : p ≠ 0) :
    IsZero (((cechDouble.obj (degreeZero.obj X)).X p).X q) := by
  by_cases hq : q < 0
  · exact cechDouble_isZero _ p q hq
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
    exact IsZero.of_iso (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 (X.obj ⦋n⦌) p hp)
      (cechDoubleTerm (degreeZero.obj X) p n)

/-- The terms of degree zero are the given cosimplicial object. -/
@[expose] def degreeZeroRow : rowObject (degreeZero.obj X) 0 ≅ X :=
  Functor.isoWhiskerLeft X (HomologicalComplex.singleCompEvalIsoSelf B (up ℤ) 0)

/-- The row of degree zero of the double complex is the alternating complex in integral degrees. -/
def degreeZeroColumn : (cechDouble.obj (degreeZero.obj X)).X 0 ≅
    ((alternatingCofaceMapComplex B).obj X).extend embeddingUpNat :=
  doubleRow (degreeZero.obj X) 0 ≪≫
    (embeddingUpNat.extendFunctor B).mapIso ((alternatingCofaceMapComplex B).mapIso (degreeZeroRow X))

theorem degreeZeroColumn_hom_f (n : ℕ) : (degreeZeroColumn X).hom.f (n : ℤ) =
    (cechDoubleTerm (degreeZero.obj X) 0 n).hom ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (X.obj ⦋n⦌)).hom ≫
        (HomologicalComplex.extendXIso ((alternatingCofaceMapComplex B).obj X) embeddingUpNat
          (i := n) (i' := (n : ℤ)) rfl).inv := by
  refine (congrArg₂ (· ≫ ·) (doubleRow_hom_f (degreeZero.obj X) 0 n)
    (HomologicalComplex.extendMap_f ((alternatingCofaceMapComplex B).map (degreeZeroRow X).hom)
      embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact Iso.inv_hom_id_assoc _ _

/-- Paper: BMS §5. The alternating complex of a cosimplicial object in integral degrees is the total
complex of the cosimplicial complex in degree zero. -/
def degreeZeroTotal : ((alternatingCofaceMapComplex B).obj X).extend embeddingUpNat ≅
    cechTotal.obj (degreeZero.obj X) :=
  have := columnInclusion_isIso (cechDouble.obj (degreeZero.obj X)) (degreeZero_isZero X)
  (degreeZeroColumn X).symm ≪≫ @asIso _ _ _ _ _ this

/-- In degree `n` the identification is the inclusion of the summand of bidegree `(0, n)`, without a
sign. -/
theorem degreeZeroTotal_hom_f (n : ℕ) : (degreeZeroTotal X).hom.f (n : ℤ) =
    (HomologicalComplex.extendXIso ((alternatingCofaceMapComplex B).obj X) embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl).hom ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (X.obj ⦋n⦌)).inv ≫
        (cechDoubleTerm (degreeZero.obj X) 0 n).inv ≫
          (cechDouble.obj (degreeZero.obj X)).ιTotal (up ℤ) 0 (n : ℤ) (n : ℤ) (by simp) := by
  have h : (degreeZeroColumn X).inv.f (n : ℤ) =
      (HomologicalComplex.extendXIso ((alternatingCofaceMapComplex B).obj X) embeddingUpNat
        (i := n) (i' := (n : ℤ)) rfl).hom ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (X.obj ⦋n⦌)).inv ≫
        (cechDoubleTerm (degreeZero.obj X) 0 n).inv := by
    let a := HomologicalComplex.Hom.isoApp (degreeZeroColumn X) (n : ℤ)
    let e := cechDoubleTerm (degreeZero.obj X) 0 n ≪≫
      HomologicalComplex.singleObjXSelf (up ℤ) 0 (X.obj ⦋n⦌) ≪≫
        (HomologicalComplex.extendXIso ((alternatingCofaceMapComplex B).obj X) embeddingUpNat
          (i := n) (i' := (n : ℤ)) rfl).symm
    have ha : a = e := Iso.ext (degreeZeroColumn_hom_f X n)
    exact (congrArg Iso.inv ha).trans (Category.assoc _ _ _)
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

variable {X}

/-- Maps out of the alternating complex in integral degrees are determined by their components in the
degrees `n ≥ 0`. -/
theorem extend_hom_ext {K : CochainComplex B ℕ} {L : CochainComplex B ℤ}
    {f g : K.extend embeddingUpNat ⟶ L} (h : ∀ n : ℕ, f.f (n : ℤ) = g.f (n : ℤ)) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i < 0
  · exact (K.isZero_extend_X embeddingUpNat i fun n hn => by
      have hn' : ((n : ℕ) : ℤ) = i := hn
      omega).eq_of_src _ _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
    exact h n

/-- The identification with the total complex is natural in the cosimplicial object. -/
theorem degreeZeroTotal_naturality {Y : CosimplicialObject B} (f : X ⟶ Y) :
    HomologicalComplex.extendMap ((alternatingCofaceMapComplex B).map f) embeddingUpNat ≫
      (degreeZeroTotal Y).hom = (degreeZeroTotal X).hom ≫ cechTotal.map (degreeZero.map f) := by
  refine extend_hom_ext fun n => ?_
  have hd : (cechDoubleTerm (degreeZero.obj X) 0 n).inv ≫
      ((cechDouble.map (degreeZero.map f)).f 0).f (n : ℤ) =
        (((degreeZero.map f).app ⦋n⦌).f 0) ≫ (cechDoubleTerm (degreeZero.obj Y) 0 n).inv :=
    cechDoubleTerm_naturality (degreeZero.map f) 0 n
  have hs : (HomologicalComplex.singleObjXSelf (up ℤ) 0 (X.obj ⦋n⦌)).inv ≫
      ((degreeZero.map f).app ⦋n⦌).f 0 =
        f.app ⦋n⦌ ≫ (HomologicalComplex.singleObjXSelf (up ℤ) 0 (Y.obj ⦋n⦌)).inv :=
    (congrArg (_ ≫ ·) (HomologicalComplex.single_map_f_self (up ℤ) 0 (f.app ⦋n⦌))).trans
      (Iso.inv_hom_id_assoc _ _)
  have ht := HomologicalComplex₂.ιTotal_map _ _ (cechDouble.map (degreeZero.map f)) (up ℤ) 0
    (n : ℤ) (n : ℤ) (by simp)
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.extendMap_f ((alternatingCofaceMapComplex B).map f)
    embeddingUpNat (i := n) (i' := (n : ℤ)) rfl) (degreeZeroTotal_hom_f Y n)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (degreeZeroTotal_hom_f X n)).symm)
  exact chain_square _ _ _ _ _ _ _ _ _ _ _ _ hs hd ht

end Total

section Homotopies

variable {X Y : CosimplicialObject (CochainComplex B ℤ)} {f g : X ⟶ Y}
  (h : ∀ n, Homotopy (f.app n) (g.app n))

/-- Homotopies of the components of two maps of cosimplicial complexes are compatible with all simplicial
operators. -/
@[expose] def CompatibleHomotopies : Prop :=
  ∀ {n m : SimplexCategory} (σ : n ⟶ m) (i j : ℤ),
    (h n).hom i j ≫ (Y.map σ).f j = (X.map σ).f i ≫ (h m).hom i j

/-- The homotopies between two degrees as a map of cosimplicial objects. -/
private def homotopyRow (hσ : CompatibleHomotopies h) (i j : ℤ) : rowObject X i ⟶ rowObject Y j where
  app n := (h n).hom i j
  naturality _ _ σ := (hσ σ i j).symm

private def homotopyDouble (hσ : CompatibleHomotopies h) (i j : ℤ) : (cechDouble.obj X).X i ⟶ (cechDouble.obj Y).X j :=
  (doubleRow X i).hom ≫ HomologicalComplex.extendMap
    ((alternatingCofaceMapComplex B).map (homotopyRow h hσ i j)) embeddingUpNat ≫ (doubleRow Y j).inv

private theorem homotopyDouble_f (hσ : CompatibleHomotopies h) (i j : ℤ) (n : ℕ) :
    (homotopyDouble h hσ i j).f (n : ℤ) ≫ (cechDoubleTerm Y j n).hom =
      (cechDoubleTerm X i n).hom ≫ (h ⦋n⦌).hom i j := by
  let a := HomologicalComplex.Hom.isoApp (doubleRow Y j) (n : ℤ)
  let e := cechDoubleTerm Y j n ≪≫ (HomologicalComplex.extendXIso
    ((alternatingCofaceMapComplex B).obj (rowObject Y j)) embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl).symm
  have ha : a.inv = e.inv := congrArg Iso.inv (Iso.ext (doubleRow_hom_f Y j n) : a = e)
  have hm := HomologicalComplex.extendMap_f ((alternatingCofaceMapComplex B).map
    (homotopyRow h hσ i j)) embeddingUpNat (i := n) (i' := (n : ℤ)) rfl
  change ((doubleRow X i).hom.f (n : ℤ) ≫ (HomologicalComplex.extendMap
    ((alternatingCofaceMapComplex B).map (homotopyRow h hσ i j)) embeddingUpNat).f (n : ℤ) ≫
      a.inv) ≫ _ = _
  rw [ha, hm, doubleRow_hom_f]
  exact chain_cancel _ _ _ _ _

/-- Two maps into a row of the double complex agree if they agree in the degrees `n ≥ 0`. -/
private theorem double_hom_ext {i j : ℤ} {u v : (cechDouble.obj X).X i ⟶ (cechDouble.obj Y).X j}
    (huv : ∀ n : ℕ, u.f (n : ℤ) ≫ (cechDoubleTerm Y j n).hom =
      v.f (n : ℤ) ≫ (cechDoubleTerm Y j n).hom) : u = v := by
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  by_cases hm : m < 0
  · exact (cechDouble_isZero X i m hm).eq_of_src _ _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm)
    exact (cancel_mono (cechDoubleTerm Y j n).hom).mp (huv n)

private theorem cechDoubleTerm_map (u : X ⟶ Y) (i : ℤ) (n : ℕ) :
    ((cechDouble.map u).f i).f (n : ℤ) ≫ (cechDoubleTerm Y i n).hom =
      (cechDoubleTerm X i n).hom ≫ (u.app ⦋n⦌).f i :=
  (cancel_epi (cechDoubleTerm X i n).inv).mp ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (cechDoubleTerm_naturality u i n)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ((Category.comp_id _).trans
        (Iso.inv_hom_id_assoc _ _).symm)))))

/-- Compatible homotopies of cosimplicial complexes, as a homotopy of maps of double complexes. -/
private def doubleHomotopy (hσ : CompatibleHomotopies h) : Homotopy (cechDouble.map f) (cechDouble.map g) where
  hom i j := homotopyDouble h hσ i j
  zero i j hij := double_hom_ext fun n => by
    rw [homotopyDouble_f, (h ⦋n⦌).zero i j hij, comp_zero]
    exact zero_comp.symm
  comm i := by
    refine double_hom_ext fun n => ?_
    rw [dNext_eq _ (show (up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (up ℤ).Rel (i - 1) i from sub_add_cancel i 1), cechDoubleTerm_map]
    have hc := (h ⦋n⦌).comm i
    rw [dNext_eq _ (show (up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hc
    have h₁ : (((cechDouble.obj X).d i (i + 1)).f (n : ℤ) ≫ (homotopyDouble h hσ (i + 1) i).f (n : ℤ)) ≫
        (cechDoubleTerm Y i n).hom = (cechDoubleTerm X i n).hom ≫
          (X.obj ⦋n⦌).d i (i + 1) ≫ (h ⦋n⦌).hom (i + 1) i := by
      rw [Category.assoc, homotopyDouble_f, ← Category.assoc, cechDouble_d_f, Category.assoc]
    have h₂ : ((homotopyDouble h hσ i (i - 1)).f (n : ℤ) ≫ ((cechDouble.obj Y).d (i - 1) i).f (n : ℤ)) ≫
        (cechDoubleTerm Y i n).hom = (cechDoubleTerm X i n).hom ≫
          (h ⦋n⦌).hom i (i - 1) ≫ (Y.obj ⦋n⦌).d (i - 1) i := by
      rw [Category.assoc, cechDouble_d_f, ← Category.assoc, homotopyDouble_f, Category.assoc]
    refine (congrArg (_ ≫ ·) hc).trans ?_
    rw [Preadditive.comp_add, Preadditive.comp_add, ← h₁, ← h₂, ← cechDoubleTerm_map g i n]
    exact ((Preadditive.add_comp _ _ _ _ _ _).trans
      (congrArg (· + _) (Preadditive.add_comp _ _ _ _ _ _))).symm

variable [∀ X : CosimplicialObject (CochainComplex B ℤ), (cechDouble.obj X).HasTotal (up ℤ)]

/-- Paper: BMS §5. Homotopies between the components of two maps of cosimplicial complexes, compatible
with all simplicial operators, give a homotopy between the maps of total complexes. -/
def cechTotalHomotopy (hσ : CompatibleHomotopies h) : Homotopy (cechTotal.map f) (cechTotal.map g) :=
  (doubleHomotopy h hσ).totalMap (up ℤ)

end Homotopies

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
