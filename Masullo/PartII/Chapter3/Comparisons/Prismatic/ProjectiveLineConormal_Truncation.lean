module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The truncation triangles through degree one

Complete, Proposition II.3.8.3.2, p. 210, second assertion (homological algebra). Let `F` be a left
t-exact triangulated functor and let `K` be a connective complex with cohomology objects `Hʲ`.

* The part of `K` in degrees at least two does not contribute to `H²(F K)` if `H⁰(F H²) = 0`
  (`isIso_lower`). Only left t-exactness of `F` is used for the cohomology objects above degree two.
* The part in degree zero does not contribute if `H²(F H⁰) = H³(F H⁰) = 0` (`isIso_upper`).

The remaining part is `H¹[-1]`, and we obtain `H²(F K) ≅ H¹(F H¹)` (`edgeIso`). The isomorphism is given by
the truncation maps `K ← τ^{<2} K → τ^{≥1} τ^{<2} K`. It is the only map with this property
(`edgeIso_unique`), so it does not depend on a spectral sequence or on a choice of its abutment.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

section Homology

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- In a distinguished triangle the first map is an isomorphism on `Hⁱ` if the third object has no
cohomology in degrees `i - 1` and `i`. -/
theorem isIso_homology_first {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) {i j : ℤ}
    (h : i + 1 = j) (h₀ : IsZero ((homologyFunctor C i).obj T.obj₃))
    (h₁ : IsZero ((homologyFunctor C j).obj T.obj₃)) :
    IsIso ((homologyFunctor C j).map T.mor₁) := by
  have := (HomologySequence.mono_homologyMap_mor₁_iff T hT i j h).mpr (h₀.eq_of_src _ _)
  have := (HomologySequence.epi_homologyMap_mor₁_iff T hT j).mpr (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- In a distinguished triangle the second map is an isomorphism on `Hⁱ` if the first object has no
cohomology in degrees `i` and `i + 1`. -/
theorem isIso_homology_second {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) {i j : ℤ}
    (h : i + 1 = j) (h₀ : IsZero ((homologyFunctor C i).obj T.obj₁))
    (h₁ : IsZero ((homologyFunctor C j).obj T.obj₁)) :
    IsIso ((homologyFunctor C i).map T.mor₂) := by
  have := (HomologySequence.mono_homologyMap_mor₂_iff T hT i).mpr (h₀.eq_of_src _ _)
  have := (HomologySequence.epi_homologyMap_mor₂_iff T hT i j h).mpr (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The map from a lower truncation is an isomorphism on cohomology in the lower degrees. -/
theorem isIso_homology_truncLT (K : DerivedCategory C) {n i : ℤ} (h : i < n) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncLTι n).app K)) :=
  isIso_homology_first (TStructure.t.triangleLTGE_distinguished n K) (sub_add_cancel i 1)
    (isZero_of_isGE ((TStructure.t.truncGE n).obj K) n (i - 1) (by lia))
    (isZero_of_isGE ((TStructure.t.truncGE n).obj K) n i h)

/-- The map to an upper truncation is an isomorphism on cohomology in the upper degrees. -/
theorem isIso_homology_truncGE (K : DerivedCategory C) {n i : ℤ} (h : n ≤ i) :
    IsIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ n).app K)) :=
  isIso_homology_second (TStructure.t.triangleLTGE_distinguished n K) rfl
    (isZero_of_isLE ((TStructure.t.truncLT n).obj K) (n - 1) i (by lia))
    (isZero_of_isLE ((TStructure.t.truncLT n).obj K) (n - 1) (i + 1) (by lia))

/-- An object with cohomology only in degree `n` is canonically isomorphic to its cohomology in
degree `n`: there is exactly one isomorphism which is the identity on `Hⁿ`. -/
theorem existsUnique_singleAt (K : DerivedCategory C) (n : ℤ) (h₀ : K.IsGE n) (h₁ : K.IsLE n) :
    ∃! e : K ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj K),
      (homologyFunctor C n).map e.hom ≫ (singleFunctorCompHomologyFunctorIso C n).hom.app _ = 𝟙 _ := by
  obtain ⟨M, ⟨e₀⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K n
  let t := singleFunctorCompHomologyFunctorIso C n
  let m : (homologyFunctor C n).obj K ≅ M := (homologyFunctor C n).mapIso e₀ ≪≫ t.app M
  have hn {M M' : C} (g : M ⟶ M') : (homologyFunctor C n).map ((singleFunctor C n).map g) ≫
      t.hom.app M' = t.hom.app M ≫ g := t.hom.naturality g
  have he : (homologyFunctor C n).map (e₀.hom ≫ (singleFunctor C n).map m.inv) ≫ t.hom.app _ =
      𝟙 _ := by
    rw [Functor.map_comp, Category.assoc, hn]
    exact (Category.assoc _ _ _).symm.trans m.hom_inv_id
  refine ⟨e₀ ≪≫ (singleFunctor C n).mapIso m.symm, he, fun e' he' => ?_⟩
  obtain ⟨g, hg⟩ := (singleFunctor C n).map_surjective
    ((e₀ ≪≫ (singleFunctor C n).mapIso m.symm).inv ≫ e'.hom)
  have hg' : e'.hom = (e₀ ≪≫ (singleFunctor C n).mapIso m.symm).hom ≫ (singleFunctor C n).map g := by
    rw [hg, Iso.hom_inv_id_assoc]
  have h : g = 𝟙 _ := by
    dsimp only at he'
    rw [hg', Functor.map_comp, Category.assoc, hn] at he'
    exact (Category.id_comp g).symm.trans ((congrArg (· ≫ g) he.symm).trans
      ((Category.assoc _ _ _).trans he'))
  refine Iso.ext (hg'.trans ?_)
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The canonical isomorphism of an object concentrated in degree `n` with its cohomology. -/
def singleAt (K : DerivedCategory C) (n : ℤ) (h₀ : K.IsGE n) (h₁ : K.IsLE n) :
    K ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj K) :=
  (existsUnique_singleAt K n h₀ h₁).choose

theorem singleAt_homology (K : DerivedCategory C) (n : ℤ) (h₀ : K.IsGE n) (h₁ : K.IsLE n) :
    (homologyFunctor C n).map (singleAt K n h₀ h₁).hom ≫
      (singleFunctorCompHomologyFunctorIso C n).hom.app _ = 𝟙 _ :=
  (existsUnique_singleAt K n h₀ h₁).choose_spec.1

end Homology

section Edge

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ]

/-- The cohomology of `F` on an object in degree `n`, in terms of the object in degree zero. -/
def singleCohomology (M : C) {n i j : ℤ} (h : n + j = i) :
    (homologyFunctor D i).obj (F.obj ((singleFunctor C n).obj M)) ≅
      (homologyFunctor D j).obj (F.obj ((singleFunctor C 0).obj M)) :=
  (homologyFunctor D i).mapIso (F.mapIso (((singleFunctors C).shiftIso (-n) n 0
      (neg_add_cancel n)).symm.app M) ≪≫ (F.commShiftIso (-n)).app _) ≪≫
    ((homologyFunctor D 0).shiftIso (-n) i j (by lia)).app _

variable [F.IsTriangulated]
  (K : DerivedCategory C)

/-- An object with cohomology only in degree `n` is sent to an object without cohomology in degree
`i` if the value of `F` on the cohomology has none in degree `i - n`. -/
private theorem isZero_heart {n i j : ℤ} (h : n + j = i) (h₀ : K.IsGE n) (h₁ : K.IsLE n) {M : C}
    (e : (homologyFunctor C n).obj K ≅ M)
    (hM : IsZero ((homologyFunctor D j).obj (F.obj ((singleFunctor C 0).obj M)))) :
    IsZero ((homologyFunctor D i).obj (F.obj K)) :=
  hM.of_iso ((homologyFunctor D i).mapIso (F.mapIso (singleAt K n h₀ h₁ ≪≫
    (singleFunctor C n).mapIso e)) ≪≫ singleCohomology F M h)

/-- A lower truncation of an object in degrees `≥ m` is in degrees `≥ m`. -/
private theorem truncLT_ge (n m : ℤ) (h : m ≤ n) (hK : K.IsGE m) :
    ((TStructure.t.truncLT n).obj K).IsGE m := by
  refine (isGE_iff _ _).mpr fun i hi => ?_
  have := isIso_homology_truncLT K (hi.trans_le h)
  exact (isZero_of_isGE K m i hi).of_iso
    (asIso ((homologyFunctor C i).map ((TStructure.t.truncLTι n).app K)))

/-- The middle cohomology object `τ^{≥1} τ^{<2} K`. -/
@[expose] def middle : DerivedCategory C :=
  (TStructure.t.truncGE 1).obj ((TStructure.t.truncLT 2).obj K)

theorem middle_ge : (middle K).IsGE 1 :=
  inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE 1).obj _) 1)

theorem middle_le : (middle K).IsLE 1 := by
  refine (isLE_iff _ _).mpr fun i hi => ?_
  have := isIso_homology_truncGE ((TStructure.t.truncLT 2).obj K) hi.le
  have := TStructure.t.isLE_truncLT_obj K 2 1
  exact (isZero_of_isLE ((TStructure.t.truncLT 2).obj K) 1 i hi).of_iso
    (asIso ((homologyFunctor C i).map ((TStructure.t.truncGEπ 1).app _))).symm

/-- The middle object has the first cohomology of the complex. -/
def middleHomology : (homologyFunctor C 1).obj (middle K) ≅ (homologyFunctor C 1).obj K :=
  have := isIso_homology_truncGE ((TStructure.t.truncLT 2).obj K) (le_refl 1)
  have := isIso_homology_truncLT K (one_lt_two : (1 : ℤ) < 2)
  (asIso ((homologyFunctor C 1).map ((TStructure.t.truncGEπ 1).app
    ((TStructure.t.truncLT 2).obj K)))).symm ≪≫
      asIso ((homologyFunctor C 1).map ((TStructure.t.truncLTι 2).app K))

/-- The middle object is the first cohomology in degree one. -/
def middleIso : middle K ≅ (singleFunctor C 1).obj ((homologyFunctor C 1).obj K) :=
  singleAt (middle K) 1 (middle_ge K) (middle_le K) ≪≫
    (singleFunctor C 1).mapIso (middleHomology K)

variable {K}

/-- The lower truncation computes the second cohomology if `H⁰(F H²)` vanishes. -/
theorem isIso_lower
    (hF : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    (h : IsZero ((homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj
    ((homologyFunctor C 2).obj K))))) :
    IsIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncLTι 2).app K))) := by
  let T := (TStructure.t.truncGE 2).obj K
  have hT : T.IsGE 2 := inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE 2).obj K) 2)
  have h₃ := hF ((TStructure.t.truncGE 3).obj T) 3
    (inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE 3).obj T) 3))
  have i₁ := isIso_homology_truncLT T (by norm_num : (2 : ℤ) < 3)
  have i₂ := isIso_homology_truncGE K (le_refl 2)
  have h₂ : IsZero ((homologyFunctor D 2).obj (F.obj ((TStructure.t.truncLT 3).obj T))) :=
    isZero_heart F _ (add_zero 2) (truncLT_ge T 3 2 (by norm_num) hT)
      (TStructure.t.isLE_truncLT_obj T 3 2)
      (asIso ((homologyFunctor C 2).map ((TStructure.t.truncLTι 3).app T)) ≪≫
        (asIso ((homologyFunctor C 2).map ((TStructure.t.truncGEπ 2).app K))).symm) h
  have hz : IsZero ((homologyFunctor D 2).obj (F.obj T)) :=
    (HomologySequence.exact₂ _ (F.map_distinguished _
      (TStructure.t.triangleLTGE_distinguished 3 T)) 2).isZero_of_both_zeros (h₂.eq_of_src _ _)
        ((isZero_of_isGE (F.obj ((TStructure.t.truncGE 3).obj T)) 3 2 (by norm_num)).eq_of_tgt _ _)
  have := hF T 2 hT
  exact isIso_homology_first (F.map_distinguished _ (TStructure.t.triangleLTGE_distinguished 2 K))
    (by norm_num) (isZero_of_isGE (F.obj T) 2 1 (by norm_num)) hz

/-- The middle object computes the second cohomology of the lower truncation if `H²(F H⁰)` and
`H³(F H⁰)` vanish. -/
theorem isIso_upper (hK : K.IsGE 0)
    (h₂ : IsZero ((homologyFunctor D 2).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃ : IsZero ((homologyFunctor D 3).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K))))) :
    IsIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncGEπ 1).app
      ((TStructure.t.truncLT 2).obj K)))) := by
  let T := (TStructure.t.truncLT 2).obj K
  have i₁ := isIso_homology_truncLT T (zero_lt_one : (0 : ℤ) < 1)
  have i₂ := isIso_homology_truncLT K (two_pos : (0 : ℤ) < 2)
  have hz {i : ℤ} := isZero_heart F ((TStructure.t.truncLT 1).obj T) (zero_add i)
    (truncLT_ge T 1 0 zero_le_one (truncLT_ge K 2 0 zero_le_two hK))
      (TStructure.t.isLE_truncLT_obj T 1 0)
      (asIso ((homologyFunctor C 0).map ((TStructure.t.truncLTι 1).app T)) ≪≫
        asIso ((homologyFunctor C 0).map ((TStructure.t.truncLTι 2).app K)))
  exact isIso_homology_second (F.map_distinguished _ (TStructure.t.triangleLTGE_distinguished 1 T))
    (by norm_num) (hz h₂) (hz h₃)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The edge isomorphism `H²(F K) ≅ H¹(F H¹(K))` of a
connective complex. It is given by the two truncation maps. -/
def edgeIso (hF : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    (hK : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor D 2).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor D 3).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K))))) :
    (homologyFunctor D 2).obj (F.obj K) ≅
      (homologyFunctor D 1).obj (F.obj ((singleFunctor C 0).obj ((homologyFunctor C 1).obj K))) :=
  have := isIso_lower F hF h₀₂
  have := isIso_upper F hK h₂₀ h₃₀
  (asIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncLTι 2).app K)))).symm ≪≫
    asIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncGEπ 1).app
      ((TStructure.t.truncLT 2).obj K)))) ≪≫
    (homologyFunctor D 2).mapIso (F.mapIso (middleIso K)) ≪≫
      singleCohomology F _ (by norm_num)

/-- The edge isomorphism is determined by the truncation maps. -/
theorem edgeIso_truncation
    (hF : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    (hK : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor D 2).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor D 3).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K))))) :
    (homologyFunctor D 2).map (F.map ((TStructure.t.truncLTι 2).app K)) ≫
        (edgeIso F hF hK h₀₂ h₂₀ h₃₀).hom =
      (homologyFunctor D 2).map (F.map ((TStructure.t.truncGEπ 1).app
        ((TStructure.t.truncLT 2).obj K)) ≫ F.map (middleIso K).hom) ≫
          (singleCohomology F _ (by norm_num)).hom := by
  have := isIso_lower F hF h₀₂
  rw [Functor.map_comp, Category.assoc]
  exact IsIso.hom_inv_id_assoc ((homologyFunctor D 2).map
    (F.map ((TStructure.t.truncLTι 2).app K))) _

/-- The edge isomorphism is the only map which is compatible with the two truncation maps. -/
theorem edgeIso_unique
    (hF : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    (hK : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor D 2).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor D 3).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (e : (homologyFunctor D 2).obj (F.obj K) ⟶
      (homologyFunctor D 1).obj (F.obj ((singleFunctor C 0).obj ((homologyFunctor C 1).obj K))))
    (he : (homologyFunctor D 2).map (F.map ((TStructure.t.truncLTι 2).app K)) ≫ e =
      (homologyFunctor D 2).map (F.map ((TStructure.t.truncGEπ 1).app
        ((TStructure.t.truncLT 2).obj K)) ≫ F.map (middleIso K).hom) ≫
          (singleCohomology F _ (by norm_num)).hom) :
    e = (edgeIso F hF hK h₀₂ h₂₀ h₃₀).hom := by
  have := isIso_lower F hF h₀₂
  exact (cancel_epi _).mp (he.trans (edgeIso_truncation F hF hK h₀₂ h₂₀ h₃₀).symm)

/-- The edge isomorphism in terms of the truncation maps and of the unique isomorphism which is the identity
on the first cohomology. -/
theorem edgeIso_def (hF : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    (hK : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor D 0).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor D 2).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor D 3).obj (F.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K))))) :
    ∃ (e : middle K ≅ (singleFunctor C 1).obj ((homologyFunctor C 1).obj (middle K)))
      (_ : (homologyFunctor C 1).map e.hom ≫ (singleFunctorCompHomologyFunctorIso C 1).hom.app _ = 𝟙 _)
      (_ : IsIso ((homologyFunctor C 1).map ((TStructure.t.truncGEπ 1).app ((TStructure.t.truncLT 2).obj K))))
      (_ : IsIso ((homologyFunctor C 1).map ((TStructure.t.truncLTι 2).app K)))
      (_ : IsIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncLTι 2).app K))))
      (_ : IsIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncGEπ 1).app
        ((TStructure.t.truncLT 2).obj K))))),
      edgeIso F hF hK h₀₂ h₂₀ h₃₀ =
        (asIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncLTι 2).app K)))).symm ≪≫
        asIso ((homologyFunctor D 2).map (F.map ((TStructure.t.truncGEπ 1).app
          ((TStructure.t.truncLT 2).obj K)))) ≪≫
        (homologyFunctor D 2).mapIso (F.mapIso (e ≪≫ (singleFunctor C 1).mapIso
          ((asIso ((homologyFunctor C 1).map ((TStructure.t.truncGEπ 1).app
            ((TStructure.t.truncLT 2).obj K)))).symm ≪≫
              asIso ((homologyFunctor C 1).map ((TStructure.t.truncLTι 2).app K))))) ≪≫
        (homologyFunctor D 2).mapIso (F.mapIso (((singleFunctors C).shiftIso (-1) 1 0
          (neg_add_cancel 1)).symm.app _) ≪≫ (F.commShiftIso (-1)).app _) ≪≫
        ((homologyFunctor D 0).shiftIso (-1) 2 1 (by norm_num)).app _ :=
  ⟨singleAt (middle K) 1 (middle_ge K) (middle_le K), singleAt_homology _ 1 _ _,
    isIso_homology_truncGE _ (le_refl 1), isIso_homology_truncLT K one_lt_two,
    isIso_lower F hF h₀₂, isIso_upper F hK h₂₀ h₃₀, rfl⟩

end Edge

end Masullo.ADIV.LineConormal
