module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Fibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Total

/-!
# The explicit roof for Frobenius fixed points

Used for Complete, Theorem II.3.8.4.1, p. 211. The fixed points of a semilinear endomorphism of a
sheaf are defined by the relation `(a, b) ↦ (a - u b, v b - f a)` on an injective resolution. If `F`
is a functor to complexes which computes the same derived functors, for instance a Čech complex, the
fixed points are also the fibre of `1 - ψ` on `F M`.

We write down two maps of complexes with the same target, out of these two fibres, and prove that
both are quasi-isomorphisms. No choice of a map between cones is made. The two maps are strictly
compatible with reduction of the coefficients, and they send an invariant section of `M` to the same
element.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory Category Limits HomologicalComplex NearbyTotal CochainComplex
open ComplexShape (embeddingUpNat)

section Biproducts

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] (G : C ⥤ D) [G.Additive]

private theorem isIso_map_lift {S X₀ Y₀ X Y : C} (p₁ : S ⟶ X₀) (p₂ : S ⟶ Y₀) (i₁ : X₀ ⟶ S)
    (i₂ : Y₀ ⟶ S) (h₁₁ : i₁ ≫ p₁ = 𝟙 _) (h₂₂ : i₂ ≫ p₂ = 𝟙 _) (h₁₂ : i₁ ≫ p₂ = 0)
    (h₂₁ : i₂ ≫ p₁ = 0) (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 S) (a : X₀ ⟶ X) (b : Y₀ ⟶ Y)
    (ha : IsIso (G.map a)) (hb : IsIso (G.map b)) : IsIso (G.map (biprod.lift (p₁ ≫ a) (p₂ ≫ b))) := by
  let l := biprod.lift (p₁ ≫ a) (p₂ ≫ b)
  have l₁ : G.map l ≫ G.map biprod.fst = G.map p₁ ≫ G.map a := by
    rw [← G.map_comp, biprod.lift_fst, G.map_comp]
  have l₂ : G.map l ≫ G.map biprod.snd = G.map p₂ ≫ G.map b := by
    rw [← G.map_comp, biprod.lift_snd, G.map_comp]
  have k₁ : G.map i₁ ≫ G.map l = G.map a ≫ G.map biprod.inl := by
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    apply biprod.hom_ext <;> simp [l, reassoc_of% h₁₁, reassoc_of% h₁₂]
  have k₂ : G.map i₂ ≫ G.map l = G.map b ≫ G.map biprod.inr := by
    rw [← G.map_comp, ← G.map_comp]
    congr 1
    apply biprod.hom_ext <;> simp [l, reassoc_of% h₂₁, reassoc_of% h₂₂]
  refine ⟨G.map biprod.fst ≫ inv (G.map a) ≫ G.map i₁ + G.map biprod.snd ≫ inv (G.map b) ≫ G.map i₂,
    ?_, ?_⟩
  · rw [Preadditive.comp_add, reassoc_of% l₁, reassoc_of% l₂, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc, ← G.map_comp, ← G.map_comp, ← G.map_add, h, G.map_id]
  · rw [Preadditive.add_comp, assoc, assoc, assoc, assoc, k₁, k₂, IsIso.inv_hom_id_assoc,
      IsIso.inv_hom_id_assoc, ← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]

end Biproducts

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasCoproducts.{0} B]
variable {P : A ⥤ B} {F : A ⥤ CochainComplex B ℤ} [P.Additive] [F.Additive]
  {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {M : A}

section Arrows

variable (F) (w : T ⋙ F ⟶ F) (φ : M ⟶ T.obj M)

/-- The endomorphism of `F M` induced by a semilinear endomorphism of `M`. -/
@[expose] def semilinearEnd : F.obj M ⟶ F.obj M := F.map φ ≫ w.app M

variable (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))

/-- The relation defining the fixed points, on total complexes. -/
@[expose] def totalDifferential :
    (totalOf F).obj I.cocomplex ⊞ (totalOf F).obj ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ⟶
      (totalOf F).obj I.cocomplex ⊞ (totalOf F).obj J.cocomplex :=
  biprod.lift (biprod.fst - biprod.snd ≫ totalUntwist w I.cocomplex)
    (biprod.snd ≫ (totalOf F).map (twistComparison T I J) -
      biprod.fst ≫ (totalOf F).map (InjectiveResolution.desc φ J I))

end Arrows

section Rows

variable (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (u : T ⋙ P ⟶ P) (w : T ⋙ F ⟶ F)
  (φ : M ⟶ T.obj M) (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))

/-- A pair of sections of two complexes, mapped along the rows. -/
@[expose] def rowPair (K L : CochainComplex A ℕ) :
    ((P.mapHomologicalComplex (.up ℕ)).obj K ⊞ (P.mapHomologicalComplex (.up ℕ)).obj L).extend
        embeddingUpNat ⟶ (totalOf F).obj K ⊞ (totalOf F).obj L :=
  biprod.lift (extendMap biprod.fst embeddingUpNat ≫ rowComparison ε K)
    (extendMap biprod.snd embeddingUpNat ≫ rowComparison ε L)

theorem rowPair_square
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X) :
    extendMap (fixedDifferential T I J P u φ) embeddingUpNat ≫ rowPair ε I.cocomplex J.cocomplex =
      rowPair ε I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≫
        totalDifferential F w φ I J := by
  let L := P.mapHomologicalComplex (.up ℕ)
  have d₁ : fixedDifferential T I J P u φ ≫ biprod.fst =
      biprod.fst - biprod.snd ≫ untwistTerms u I.cocomplex := biprod.lift_fst _ _
  have d₂ : fixedDifferential T I J P u φ ≫ biprod.snd = biprod.snd ≫ L.map (twistComparison T I J) -
      biprod.fst ≫ L.map (InjectiveResolution.desc φ J I) := biprod.lift_snd _ _
  have n₁ := rowComparison_untwist ε u w h I.cocomplex
  have n₂ := rowComparison_naturality ε (twistComparison T I J)
  have n₃ := rowComparison_naturality ε (InjectiveResolution.desc φ J I)
  have sub {K K' : CochainComplex B ℕ} (a b : K ⟶ K') : extendMap (a - b) embeddingUpNat =
      extendMap a embeddingUpNat - extendMap b embeddingUpNat :=
    (embeddingUpNat.extendFunctor B).map_sub
  apply biprod.hom_ext
  · rw [assoc, rowPair, biprod.lift_fst, ← assoc, ← extendMap_comp, d₁, sub, extendMap_comp,
      Preadditive.sub_comp, assoc, n₁, totalDifferential, assoc, biprod.lift_fst,
      Preadditive.comp_sub, rowPair, biprod.lift_fst, biprod.lift_snd_assoc, assoc]
  · rw [assoc, rowPair, biprod.lift_snd, ← assoc, ← extendMap_comp, d₂, sub, extendMap_comp,
      extendMap_comp, Preadditive.sub_comp, assoc, assoc, n₂, n₃, totalDifferential, assoc,
      biprod.lift_snd, Preadditive.comp_sub, rowPair, biprod.lift_snd_assoc,
      biprod.lift_fst_assoc, assoc, assoc]

theorem quasiIso_rowPair (K L : CochainComplex A ℕ) (hK : QuasiIso (rowComparison ε K))
    (hL : QuasiIso (rowComparison ε L)) : QuasiIso (rowPair ε K L) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have z {X Y : CochainComplex B ℕ} : extendMap (0 : X ⟶ Y) embeddingUpNat = 0 := extendMap_zero _ _ _
  have i (X : CochainComplex B ℕ) : extendMap (𝟙 X) embeddingUpNat = 𝟙 _ := extendMap_id _ _
  have ad {K K' : CochainComplex B ℕ} (a b : K ⟶ K') : extendMap (a + b) embeddingUpNat =
      extendMap a embeddingUpNat + extendMap b embeddingUpNat :=
    (embeddingUpNat.extendFunctor B).map_add
  refine isIso_map_lift DerivedCategory.Q (extendMap biprod.fst embeddingUpNat)
    (extendMap biprod.snd embeddingUpNat) (extendMap biprod.inl embeddingUpNat)
    (extendMap biprod.inr embeddingUpNat) ?_ ?_ ?_ ?_ ?_ _ _
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hK)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hL)
  · rw [← extendMap_comp, biprod.inl_fst, i]
  · rw [← extendMap_comp, biprod.inr_snd, i]
  · rw [← extendMap_comp, biprod.inl_snd, z]
  · rw [← extendMap_comp, biprod.inr_fst, z]
  · rw [← extendMap_comp, ← extendMap_comp, ← ad, biprod.total, i]

end Rows

section Columns

variable (w : T ⋙ F ⟶ F) (φ : M ⟶ T.obj M) (I : InjectiveResolution M)
  (J : InjectiveResolution (T.obj M))

/-- An element of `F M` and its image in the twist, mapped along the columns. -/
@[expose] def columnPair : F.obj M ⟶ (totalOf F).obj I.cocomplex ⊞
    (totalOf F).obj ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) :=
  biprod.lift (columnComparison F I.ι) (F.map φ ≫ columnComparison F (twistedAugmentation T I.ι))

/-- An element of `F M`, mapped along the columns to the first factor. -/
@[expose] def columnFirst : F.obj M ⟶ (totalOf F).obj I.cocomplex ⊞ (totalOf F).obj J.cocomplex :=
  biprod.lift (columnComparison F I.ι) 0

theorem twist_column :
    columnComparison F (twistedAugmentation T I.ι) ≫ (totalOf F).map (twistComparison T I J) =
      columnComparison F J.ι := by
  have hv : twistedAugmentation T I.ι ≫ twistComparison T I J = J.ι := twistComparison_comm T I J
  have e := columnComparison_naturality (F := F) (twistedAugmentation T I.ι) J.ι (𝟙 (T.obj M))
    (twistComparison T I J) ((congrArg (· ≫ J.ι) ((CochainComplex.single₀ A).map_id _)).trans
      ((id_comp _).trans hv.symm))
  exact e.symm.trans ((congrArg (· ≫ _) (F.map_id _)).trans (id_comp _))

theorem columnPair_square :
    (𝟙 _ - semilinearEnd F w φ) ≫ columnFirst I J =
      columnPair φ I ≫ totalDifferential F w φ I J := by
  have n₁ := columnComparison_untwist (F := F) w I.ι
  have n₂ := columnComparison_naturality (F := F) I.ι J.ι φ (InjectiveResolution.desc φ J I)
    (InjectiveResolution.desc_commutes _ _ _).symm
  apply biprod.hom_ext
  · rw [assoc, columnFirst, biprod.lift_fst, totalDifferential, assoc, biprod.lift_fst,
      Preadditive.comp_sub, columnPair, biprod.lift_fst, biprod.lift_snd_assoc, assoc, ← n₁,
      Preadditive.sub_comp, id_comp, semilinearEnd, assoc]
  · rw [assoc, columnFirst, biprod.lift_snd, comp_zero, totalDifferential, assoc, biprod.lift_snd,
      Preadditive.comp_sub, columnPair, biprod.lift_snd_assoc, biprod.lift_fst_assoc, assoc,
      twist_column, n₂, sub_self]

/-- The relation defining the fixed points, on `F` itself. -/
private def plainDifferential : F.obj M ⊞ F.obj (T.obj M) ⟶ F.obj M ⊞ F.obj (T.obj M) :=
  biprod.lift (biprod.fst - biprod.snd ≫ w.app M) (biprod.snd - biprod.fst ≫ F.map φ)

private theorem plain_square : (𝟙 _ - semilinearEnd F w φ) ≫ biprod.inl =
    biprod.lift (𝟙 _) (F.map φ) ≫ plainDifferential w φ := by
  apply biprod.hom_ext <;> simp [plainDifferential, semilinearEnd]

private theorem quasiIso_plain (m : ℕ) :
    QuasiIso (fibreSquare m _ _ (plain_square w φ)) := by
  refine quasiIso_fibreSquare_of_summand m _ _ (plain_square w φ) biprod.fst
    (biprod.fst + biprod.snd ≫ w.app M) ?_ (by simp) (by simp) (K := F.obj (T.obj M))
    (biprod.snd - biprod.fst ≫ F.map φ) biprod.snd ?_ biprod.inr
    (biprod.inr - w.app M ≫ biprod.inl) ?_ ?_ ?_
  · simp [plainDifferential, semilinearEnd]
  · simp [plainDifferential]
  · apply biprod.hom_ext <;> simp [plainDifferential]
  · apply biprod.hom_ext <;> simp
  · apply biprod.hom_ext <;> simp

private theorem column_square : plainDifferential w φ ≫
    biprod.map (columnComparison F I.ι) (columnComparison F J.ι) =
      biprod.map (columnComparison F I.ι) (columnComparison F (twistedAugmentation T I.ι)) ≫
        totalDifferential F w φ I J := by
  have n₁ := columnComparison_untwist (F := F) w I.ι
  have n₂ := columnComparison_naturality (F := F) I.ι J.ι φ (InjectiveResolution.desc φ J I)
    (InjectiveResolution.desc_commutes _ _ _).symm
  apply biprod.hom_ext
  · simp [plainDifferential, totalDifferential, n₁]
  · simp [plainDifferential, totalDifferential, n₂, twist_column]

theorem quasiIso_columnPair (m : ℕ) (h₁ : QuasiIso (columnComparison F I.ι))
    (h₂ : QuasiIso (columnComparison F (twistedAugmentation T I.ι)))
    (h₃ : QuasiIso (columnComparison F J.ι)) :
    QuasiIso (fibreSquare m _ _ (columnPair_square w φ I J)) := by
  have hm {X₀ Y₀ X Y : CochainComplex B ℤ} (a : X₀ ⟶ X) (b : Y₀ ⟶ Y) (ha : QuasiIso a)
      (hb : QuasiIso b) : QuasiIso (biprod.map a b) := by
    have e : biprod.map a b = biprod.lift (biprod.fst ≫ a) (biprod.snd ≫ b) := by
      apply biprod.hom_ext <;> simp
    rw [e]
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
      (isIso_map_lift DerivedCategory.Q biprod.fst biprod.snd biprod.inl biprod.inr (by simp)
        (by simp) (by simp) (by simp) biprod.total a b
        ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha)
        ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hb))
  have q₁ := quasiIso_plain w φ m
  have q₂ := quasiIso_fibreSquare m _ _ (column_square w φ I J) (hm _ _ h₁ h₂) (hm _ _ h₁ h₃)
  have e₁ : biprod.lift (𝟙 _) (F.map φ) ≫
      biprod.map (columnComparison F I.ι) (columnComparison F (twistedAugmentation T I.ι)) =
        columnPair φ I := by
    apply biprod.hom_ext <;> simp [columnPair]
  have e₂ : biprod.inl ≫ biprod.map (columnComparison F I.ι) (columnComparison F J.ι) =
      columnFirst I J := by
    apply biprod.hom_ext <;> simp [columnFirst]
  have e := fibreSquare_comp m _ _ (plain_square w φ) _ _ (column_square w φ I J) (by
    rw [e₁, e₂]
    exact columnPair_square w φ I J)
  have q := quasiIso_comp (hφ := q₁) (hφ' := q₂) _ _
  rw [e] at q
  simp only [e₁, e₂] at q
  exact q

end Columns

section Roof

variable (ε : P ⋙ single B (.up ℤ) 0 ⟶ F) (u : T ⋙ P ⟶ P) (w : T ⋙ F ⟶ F)
  (φ : M ⟶ T.obj M) (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))

/-- The left side of the roof: from the fixed points on a resolution to total complexes. -/
@[expose] def roofLeft
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X) (m : ℕ) :
    finiteFibre m (extendMap (fixedDifferential T I J P u φ) embeddingUpNat) ⟶
      finiteFibre m (totalDifferential F w φ I J) :=
  fibreSquare m _ _ (rowPair_square ε u w φ I J h)

/-- The right side of the roof: from the fibre of `1 - ψ` on `F M` to total complexes. -/
@[expose] def roofRight (m : ℕ) :
    finiteFibre m (𝟙 _ - semilinearEnd F w φ) ⟶ finiteFibre m (totalDifferential F w φ I J) :=
  fibreSquare m _ _ (columnPair_square w φ I J)

theorem quasiIso_roofLeft
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X) (m : ℕ)
    (h₁ : QuasiIso (rowComparison ε I.cocomplex))
    (h₂ : QuasiIso (rowComparison ε ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)))
    (h₃ : QuasiIso (rowComparison ε J.cocomplex)) : QuasiIso (roofLeft ε u w φ I J h m) :=
  quasiIso_fibreSquare m _ _ _ (quasiIso_rowPair ε _ _ h₁ h₂) (quasiIso_rowPair ε _ _ h₁ h₃)

theorem quasiIso_roofRight (m : ℕ) (h₁ : QuasiIso (columnComparison F I.ι))
    (h₂ : QuasiIso (columnComparison F (twistedAugmentation T I.ι)))
    (h₃ : QuasiIso (columnComparison F J.ι)) : QuasiIso (roofRight w φ I J m) :=
  quasiIso_columnPair w φ I J m h₁ h₂ h₃

/-- The left side of the roof commutes with reduction of the coefficients. -/
theorem roofLeft_step
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X) (p m : ℕ) :
    roofLeft ε u w φ I J h (m * p) ≫ finiteFibreStep p m _ =
      finiteFibreStep p m _ ≫ roofLeft ε u w φ I J h m :=
  fibreSquare_step p m _ _ _

/-- The right side of the roof commutes with reduction of the coefficients. -/
theorem roofRight_step (p m : ℕ) :
    roofRight w φ I J (m * p) ≫ finiteFibreStep p m _ =
      finiteFibreStep p m _ ≫ roofRight w φ I J m :=
  fibreSquare_step p m _ _ _

variable {Z : B} (a : Z ⟶ P.obj M)

/-- A section of `P M`, as a cocycle of degree zero in `F M`. -/
@[expose] def cochainSection : (singleFunctor B 0).obj Z ⟶ F.obj M :=
  (single B (.up ℤ) 0).map a ≫ ε.app M

theorem cochainSection_fixed
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X)
    (ha : a ≫ P.map φ ≫ u.app M = a) :
    cochainSection ε a ≫ (𝟙 _ - semilinearEnd F w φ) = 0 := by
  have n := ε.naturality φ
  have e : cochainSection ε a ≫ semilinearEnd F w φ = cochainSection ε a := by
    unfold cochainSection semilinearEnd
    rw [assoc, ← reassoc_of% n, h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, assoc, ha]
  rw [Preadditive.comp_sub, comp_id, e, sub_self]

private theorem map_single_zero {C : Type*} [Category* C] [Abelian C] {N : A} {G : A ⥤ C}
    [G.PreservesZeroMorphisms] {K : CochainComplex A ℕ} (ι : (CochainComplex.single₀ A).obj N ⟶ K) :
    ((singleMapHomologicalComplex G (.up ℕ) 0).inv.app N ≫ (G.mapHomologicalComplex (.up ℕ)).map ι).f 0 =
      G.map (ι.f 0) := by
  have h : ((singleMapHomologicalComplex G (.up ℕ) 0).inv.app N).f 0 =
      (singleObjXSelf (.up ℕ) 0 (G.obj N)).hom ≫ G.map (singleObjXSelf (.up ℕ) 0 N).inv :=
    singleMapHomologicalComplex_inv_app_self _ _ _ _
  refine (congrArg (· ≫ G.map (ι.f 0)) h).trans ?_
  have e₁ : singleObjXSelf (.up ℕ) 0 (G.obj N) = Iso.refl _ := rfl
  have e₂ : singleObjXSelf (.up ℕ) 0 N = Iso.refl _ := rfl
  rw [e₁, e₂]
  exact (congrArg (fun t => (𝟙 _ ≫ t) ≫ _) (G.map_id _)).trans
    ((congrArg (· ≫ _) (id_comp _)).trans (id_comp _))

private theorem resolvedSection_eq (b : Z ⟶ P.obj M) :
    resolvedSection I P b = (CochainComplex.single₀ B).map b ≫ augmentedSection P I.ι := by
  apply (fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  have h₁ : (resolvedSection I P b).f 0 = b ≫ P.map (I.ι.f 0) :=
    fromSingle₀Equiv_symm_apply_f_zero _ _
  have h₂ : ((CochainComplex.single₀ B).map b).f 0 = b := single₀_map_f_zero _
  exact h₁.trans (congrArg₂ (· ≫ ·) h₂ (map_single_zero I.ι)).symm

private theorem resolvedSection_twist (b : Z ⟶ P.obj (T.obj M)) :
    resolvedSection I (T ⋙ P) b =
      (CochainComplex.single₀ B).map b ≫ augmentedSection P (twistedAugmentation T I.ι) := by
  apply (fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  have h₁ : (resolvedSection I (T ⋙ P) b).f 0 = b ≫ P.map (T.map (I.ι.f 0)) :=
    fromSingle₀Equiv_symm_apply_f_zero _ _
  have h₂ : ((CochainComplex.single₀ B).map b).f 0 = b := single₀_map_f_zero _
  have h₃ : (twistedAugmentation T I.ι).f 0 = T.map (I.ι.f 0) :=
    map_single_zero (G := T) I.ι
  exact h₁.trans (congrArg₂ (· ≫ ·) h₂
    ((map_single_zero (twistedAugmentation T I.ι)).trans (congrArg P.map h₃))).symm

private theorem section_row {K : CochainComplex A ℕ} {N : A} (b : Z ⟶ P.obj N)
    (ι : (CochainComplex.single₀ A).obj N ⟶ K) :
    (singleExt B).inv.app Z ≫ extendMap ((CochainComplex.single₀ B).map b ≫ augmentedSection P ι)
        embeddingUpNat ≫ rowComparison ε K =
      (single B (.up ℤ) 0).map b ≫ ε.app N ≫ columnComparison F ι := by
  have n := (singleExt B).inv.naturality b
  rw [← corner_square, extendMap_comp]
  refine Eq.trans ?_ ((congrArg (· ≫ extendMap (augmentedSection P ι) embeddingUpNat ≫
    rowComparison ε K) n.symm).trans ?_)
  · exact (congrArg (_ ≫ ·) (assoc _ _ _)).trans (assoc _ _ _).symm
  · rw [assoc, assoc]

/-- An invariant section has the same image under both sides of the roof. -/
theorem roof_section
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X) (m : ℕ)
    (ha : a ≫ P.map φ ≫ u.app M = a) :
    finiteSection m (integralPair T I P φ a) _ (integralPair_comp T I J P u φ a ha) ≫
        roofLeft ε u w φ I J h m =
      finiteSection m (cochainSection ε a) _ (cochainSection_fixed ε u w φ a h ha) ≫
        roofRight w φ I J m := by
  let K := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let s : (singleFunctor B 0).obj Z ⟶ extend ((P.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⊞
    (P.mapHomologicalComplex (.up ℕ)).obj K) embeddingUpNat := integralPair T I P φ a
  have e : s ≫ rowPair ε I.cocomplex K = cochainSection ε a ≫ columnPair φ I := by
    apply biprod.hom_ext
    · refine (assoc _ _ _).trans ((congrArg (s ≫ ·) (biprod.lift_fst _ _)).trans ?_)
      refine Eq.trans ?_ ((section_row ε a I.ι).trans ?_)
      · refine (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
          (congrArg (· ≫ rowComparison ε I.cocomplex) ?_)))
        refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · embeddingUpNat) ?_)
        exact (biprod.lift_fst _ _).trans (resolvedSection_eq I a)
      · exact (assoc _ _ _).symm.trans ((congrArg (cochainSection ε a ≫ ·)
          (biprod.lift_fst _ _)).symm.trans (assoc _ _ _).symm)
    · refine (assoc _ _ _).trans ((congrArg (s ≫ ·) (biprod.lift_snd _ _)).trans ?_)
      refine Eq.trans ?_ ((section_row ε (a ≫ P.map φ) (twistedAugmentation T I.ι)).trans ?_)
      · refine (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
          (congrArg (· ≫ rowComparison ε K) ?_)))
        refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · embeddingUpNat) ?_)
        exact (biprod.lift_snd _ _).trans (resolvedSection_twist I (a ≫ P.map φ))
      · have n := ε.naturality φ
        refine Eq.trans ?_ ((congrArg (cochainSection ε a ≫ ·)
          (biprod.lift_snd _ _)).symm.trans (assoc _ _ _).symm)
        unfold cochainSection
        rw [Functor.map_comp, assoc, assoc, ← reassoc_of% n]
  have z : (s ≫ rowPair ε I.cocomplex K) ≫ totalDifferential F w φ I J = 0 := by
    rw [assoc, ← rowPair_square ε u w φ I J h, ← assoc, integralPair_comp T I J P u φ a ha, zero_comp]
  exact (finiteSection_square m _ _ _ _ _ _ z rfl).trans
    (finiteSection_square m _ _ _ _ _ _ z e.symm).symm

end Roof

end Masullo.Foundations.PrismaticSite.NearbyRoof
