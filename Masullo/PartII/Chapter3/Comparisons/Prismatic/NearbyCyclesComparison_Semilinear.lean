module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Total

/-!
# The semilinear endomorphism of derived sections

Used for Complete, Theorem II.3.8.4.1, p. 211. A semilinear endomorphism of a coefficient sheaf `M`
is a map `φ : M ⟶ T M` with a transformation `P ∘ T ⟶ P`. On an injective resolution it is a
span, because the twist of a resolution must first be compared with a resolution of the twist.

Here the span is identified with the honest endomorphism of the complex `F M`, for a functor `F`
to complexes which computes the derived functors of `P`. All squares commute, so the comparison is
one of complexes with endomorphism and not just of the underlying objects.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyTotal

open CategoryTheory Limits HomologicalComplex ComplexShape

attribute [local instance] HasDerivedCategory.standard

section Twist

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasCoproducts.{0} B]
variable {P : A ⥤ B} {F : A ⥤ CochainComplex B ℤ}
  [P.PreservesZeroMorphisms] [F.PreservesZeroMorphisms]
  {T : A ⥤ A} [T.PreservesZeroMorphisms]

/-- The twist of an augmentation. -/
@[expose] def twistedAugmentation (T : A ⥤ A) [T.PreservesZeroMorphisms] {M : A}
    {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    (CochainComplex.single₀ A).obj (T.obj M) ⟶ (T.mapHomologicalComplex (.up ℕ)).obj K :=
  (singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫ (T.mapHomologicalComplex (.up ℕ)).map ι

/-- The terms of a transformation, as a map of complexes. -/
@[expose] def untwistTerms {C : Type*} [Category* C] [HasZeroMorphisms C] {G : A ⥤ C}
    [G.PreservesZeroMorphisms] (u : T ⋙ G ⟶ G) (K : CochainComplex A ℕ) :
    (G.mapHomologicalComplex (.up ℕ)).obj ((T.mapHomologicalComplex (.up ℕ)).obj K) ⟶
      (G.mapHomologicalComplex (.up ℕ)).obj K :=
  (NatTrans.mapHomologicalComplex u (.up ℕ)).app K

theorem rowMap_untwist (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (u : T ⋙ P ⟶ P) (w : T ⋙ F ⟶ F)
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X)
    (K : CochainComplex A ℕ) :
    extendMap (untwistTerms u K) embeddingUpNat ≫ rowMap ε K =
      rowMap ε ((T.mapHomologicalComplex (.up ℕ)).obj K) ≫ (totalize B).map (untwistTerms w K) := by
  have e := (rowIso B).hom.naturality (untwistTerms u K)
  rw [rowMap_def, rowMap_def]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
  exact HomologicalComplex.hom_ext _ _ fun n => (h (K.X n)).symm

theorem columnMap_untwist (w : T ⋙ F ⟶ F) {M : A} {K : CochainComplex A ℕ}
    (ι : (CochainComplex.single₀ A).obj M ⟶ K) :
    w.app M ≫ columnMap F ι =
      columnMap F (twistedAugmentation T ι) ≫ (totalize B).map (untwistTerms w K) := by
  have e := (columnIso B).hom.naturality (w.app M)
  rw [columnMap_def, columnMap_def]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (((totalize B).map_comp _ _).symm.trans
    (Eq.trans (congrArg (totalize B).map ?_) ((totalize B).map_comp _ _)))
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

end Twist

section Abstract

variable {D : Type*} [Category* D]

private theorem span_square {PI PTI PJ TI TTI TJ FM FTM : D}
    (pf : PI ⟶ PJ) (pv : PTI ⟶ PJ) (pu : PTI ⟶ PI) (xI : PI ⟶ TI) (xT : PTI ⟶ TTI) (xJ : PJ ⟶ TJ)
    (yI : FM ⟶ TI) (yT : FTM ⟶ TTI) (yJ : FTM ⟶ TJ) (tf : TI ⟶ TJ) (tv : TTI ⟶ TJ) (tu : TTI ⟶ TI)
    (g : FM ⟶ FTM) (w : FTM ⟶ FM) [IsIso pv] [IsIso yI] [IsIso yT] [IsIso tv]
    (h₁ : pf ≫ xJ = xI ≫ tf) (h₂ : g ≫ yJ = yI ≫ tf) (h₃ : pv ≫ xJ = xT ≫ tv) (h₄ : yT ≫ tv = yJ)
    (h₅ : pu ≫ xI = xT ≫ tu) (h₆ : w ≫ yI = yT ≫ tu) :
    (pf ≫ inv pv ≫ pu) ≫ xI ≫ inv yI = (xI ≫ inv yI) ≫ g ≫ w := by
  have a : xT = pv ≫ xJ ≫ inv tv := by rw [← Category.assoc, h₃, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]
  have b : tu ≫ inv yI = inv yT ≫ w := by
    rw [IsIso.comp_inv_eq, Category.assoc, h₆, IsIso.inv_hom_id_assoc]
  have c : inv yI ≫ g = tf ≫ inv tv ≫ inv yT := by
    rw [← IsIso.inv_comp, IsIso.eq_comp_inv, Category.assoc, h₄, h₂, IsIso.inv_hom_id_assoc]
  calc (pf ≫ inv pv ≫ pu) ≫ xI ≫ inv yI = pf ≫ inv pv ≫ (pu ≫ xI) ≫ inv yI := by
        simp only [Category.assoc]
    _ = pf ≫ xJ ≫ inv tv ≫ inv yT ≫ w := by
        rw [h₅, Category.assoc, b, a]
        simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = xI ≫ (tf ≫ inv tv ≫ inv yT) ≫ w := by
        rw [← Category.assoc, h₁]
        simp only [Category.assoc]
    _ = (xI ≫ inv yI) ≫ g ≫ w := by
        rw [← c]
        simp only [Category.assoc]

end Abstract

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasCoproducts.{0} B]
variable {P : A ⥤ B} {F : A ⥤ CochainComplex B ℤ}
  [P.PreservesZeroMorphisms] [F.PreservesZeroMorphisms]
  {T : A ⥤ A} [T.PreservesZeroMorphisms]

variable (P) in
/-- A functor applied to a complex in nonnegative degrees, in the derived category. -/
@[expose] def derivedTerms : CochainComplex A ℕ ⥤ DerivedCategory B :=
  P.mapHomologicalComplex (.up ℕ) ⋙ embeddingUpNat.extendFunctor B ⋙ DerivedCategory.Q

/-- Sections of a resolution `I` of `M`, with the endomorphism given by the span `I ⟶ J ⟵ T I ⟶ I`,
are isomorphic to the complex `F M` with its endomorphism. -/
theorem exists_span_iso (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (u : T ⋙ P ⟶ P) (w : T ⋙ F ⟶ F)
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X)
    {M : A} {I J : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj M ⟶ I)
    (κ : (CochainComplex.single₀ A).obj (T.obj M) ⟶ J) (φ : M ⟶ T.obj M) (f : I ⟶ J)
    (v : (T.mapHomologicalComplex (.up ℕ)).obj I ⟶ J)
    (hf : (CochainComplex.single₀ A).map φ ≫ κ = ι ≫ f) (hv : twistedAugmentation T ι ≫ v = κ)
    (hε : ∀ n, QuasiIso (ε.app (I.X n)))
    (hι : ∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i).mapHomologicalComplex (.up ℕ)).map ι))
    (hι' : ∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i).mapHomologicalComplex (.up ℕ)).map
      (twistedAugmentation T ι)))
    (hv' : ∀ i, QuasiIso (((F ⋙ eval B (.up ℤ) i).mapHomologicalComplex (.up ℕ)).map v))
    [IsIso ((derivedTerms P).map v)] :
    ∃ θ : (derivedTerms P).obj I ≅ DerivedCategory.Q.obj (F.obj M),
      ((derivedTerms P).map f ≫ inv ((derivedTerms P).map v) ≫
          DerivedCategory.Q.map (extendMap (untwistTerms u I) embeddingUpNat)) ≫ θ.hom =
        θ.hom ≫ DerivedCategory.Q.map (F.map φ ≫ w.app M) := by
  let Q := DerivedCategory.Q (C := B)
  have q₁ := quasiIso_rowMap hF ε I hε
  have q₂ := quasiIso_columnMap hF ι hι
  have q₃ := quasiIso_columnMap hF _ hι'
  have q₄ : QuasiIso ((totalOf F).map v) :=
    quasiIso_totalize_columns _ (fun _ _ h ↦ hF _ _ h) (fun _ _ h ↦ hF _ _ h) hv'
  have i₁ : IsIso (Q.map (rowMap ε I)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr q₁
  have i₂ : IsIso (Q.map (columnMap F ι)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr q₂
  have : IsIso (Q.map (columnMap F (twistedAugmentation T ι))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr q₃
  have : IsIso (Q.map ((totalOf F).map v)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr q₄
  have sq {X Y Z W : CochainComplex B ℤ} {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W}
      (e : a ≫ b = c ≫ d) : Q.map a ≫ Q.map b = Q.map c ≫ Q.map d := by
    rw [← Q.map_comp, e, Q.map_comp]
  refine ⟨@asIso _ _ _ _ (Q.map (rowMap ε I)) i₁ ≪≫ (@asIso _ _ _ _ (Q.map (columnMap F ι)) i₂).symm, ?_⟩
  refine (span_square ((derivedTerms P).map f) ((derivedTerms P).map v) _ (Q.map (rowMap ε I))
    (Q.map (rowMap ε ((T.mapHomologicalComplex (.up ℕ)).obj I))) (Q.map (rowMap ε J))
    (Q.map (columnMap F ι)) (Q.map (columnMap F (twistedAugmentation T ι))) (Q.map (columnMap F κ))
    (Q.map ((totalOf F).map f)) (Q.map ((totalOf F).map v))
    (Q.map ((totalize B).map (untwistTerms w I))) (Q.map (F.map φ)) (Q.map (w.app M))
    (sq (rowMap_naturality ε f)) (sq (columnMap_naturality ι κ φ f hf))
    (sq (rowMap_naturality ε v)) ?_ (sq (rowMap_untwist ε u w h I))
    (sq (columnMap_untwist w ι))).trans ?_
  · rw [← Q.map_comp]
    refine congrArg Q.map ?_
    have e := columnMap_naturality (F := F) (twistedAugmentation T ι) κ (𝟙 (T.obj M)) v
      ((congrArg (· ≫ κ) ((CochainComplex.single₀ A).map_id _)).trans
        ((Category.id_comp _).trans hv.symm))
    exact e.symm.trans ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _))
  · exact congrArg (_ ≫ ·) (Q.map_comp _ _).symm

end Derived

end Masullo.Foundations.PrismaticSite.NearbyTotal
