module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Charts
import Masullo.PartII.Chapter3.Comparisons.EtaleComparison

/-!
# Étale sections as Frobenius fixed points after inverting the generator

Complete, Theorem II.3.8.4.1 and Equations (II.3.8.4.2)–(II.3.8.4.3), pp. 210–211
(`2:thm:p-etale`, lines 17454–17524).

Let `X` be an object of the derived category of the completed base with a semilinear Frobenius. Its
completed derived extension of scalars `Z` to the perfect prism has an induced semilinear
Frobenius, and so has `(Z ⊗ᴸ ℤ/p ^ r)[1/e]`, since `φ(e)` is congruent to `e ^ p` modulo `p`. All
these maps are characterized by their restrictions, without reference to a Laurent chart.

If `X` is the affine complex of a marked Čech–Alexander diagram, we identify
`(Z ⊗ᴸ ℤ/p ^ r)[1/e]` with the derived reduction of the cochains of the Laurent rings of any Laurent
chart, compatibly with `completedLocalization` and with Frobenius. Therefore the fixed-point complex
of the chart is the fibre of `1 - φ` on `(Z ⊗ᴸ ℤ/p ^ r)[1/e]`, and by `affine_etale` so are the
derived étale sections of `ℤ/p ^ r` on `Spec(T[1/p])`. The marked diagram enters only through its
affine complex and the Frobenius on it.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SemilinearBaseChange
  FiniteFixed ElementInversion
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}

local notation "B" => CompletedBase G p
local notation "q" => algebraMap B B'
local notation "φB" => completedFrobenius p N
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
local notation "Fgt" => forget₂ (ModuleCat B') AddCommGrpCat

section Lift

variable {S : Type u} [CommRing S] (φ : S →+* S)

/-- The underlying complex of abelian groups, in the universe of étale cohomology. -/
@[expose] def liftedGroups (S : Type u) [CommRing S] :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  (forget₂ (ModuleCat S) AddCommGrpCat).mapDerivedCategory ⋙
    AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategory

/-- The endomorphism of the lifted underlying complex given by a semilinear endomorphism. -/
@[expose] def liftedEnd {X : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X) :
    (liftedGroups S).obj X ⟶ (liftedGroups S).obj X :=
  AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategory.map (underlying φ a)

end Lift

section Target

variable (T : PerfectTarget p N B')

local notation "φT" => PerfectTarget.frobenius T
local notation "m" => Ideal.span {(p.val : B'), T.e}
local notation "hm" => Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e))

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The derived extension of scalars to the
perfect prism, completed at `(p,e)`. -/
@[expose] def PerfectTarget.completedExtension :
    DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B') :=
  scalarExtension q ⋙ completionFunctor m hm

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear map on the completed derived
extension of scalars induced by a semilinear map and the Frobenius of the perfect prism. -/
@[expose] def PerfectTarget.completedSemilinear {X : DerivedCategory (ModuleCat.{u} B)}
    (a : X ⟶ (res φB).obj X) :
    T.completedExtension.obj X ⟶ (res φT).obj (T.completedExtension.obj X) :=
  completionFrobenius m hm T.frobenius_ideal (scalarFrobenius T.frobenius_comp a)

/-- For the affine complex of a marked diagram this is the Frobenius `completedDerivedFrobenius`. -/
theorem PerfectTarget.completedSemilinear_affine (D : MarkedDiagram N V p) :
    T.completedSemilinear D.affineFrobenius = T.completedDerivedFrobenius D := rfl

/-- The semilinear map on the completed derived extension of scalars is functorial. -/
theorem PerfectTarget.completedSemilinear_square {X Y : DerivedCategory (ModuleCat.{u} B)}
    (a : X ⟶ (res φB).obj X) (b : Y ⟶ (res φB).obj Y) (g : X ⟶ Y)
    (h : a ≫ (res φB).map g = g ≫ b) :
    T.completedSemilinear a ≫ (res φT).map (T.completedExtension.map g) =
      T.completedExtension.map g ≫ T.completedSemilinear b := by
  have h₁ : scalarFrobenius T.frobenius_comp a ≫ (res φT).map ((scalarExtension q).map g) =
      (scalarExtension q).map g ≫ scalarFrobenius T.frobenius_comp b := by
    apply scalarFrobenius_square
    have h₂ := (scalarFrobenius_unique T.frobenius_comp b _).mp rfl
    have h₃ := (scalarAdjunction q).unit.naturality g
    simp only [Functor.id_map, Functor.comp_map] at h₃
    rw [Adjunction.homEquiv_unit, ← h₃, Category.assoc, h₂,
      Functor.map_comp]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _)
  have h₄ := (completionUnit m hm).naturality ((scalarExtension q).map g)
  apply completionFrobenius_square m hm T.frobenius_ideal (completion_complete m hm _)
  have h₅ := unit_completionFrobenius m hm T.frobenius_ideal (scalarFrobenius T.frobenius_comp b)
  simp only [Functor.id_map] at h₄
  refine (congrArg (fun k => scalarFrobenius T.frobenius_comp a ≫ (res φT).map k) h₄.symm).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ completionFrobenius m hm T.frobenius_ideal
    (scalarFrobenius T.frobenius_comp b)) h₄)
  rw [Functor.map_comp, reassoc_of% h₁, Category.assoc, h₅]

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The object `(Z ⊗ᴸ ℤ/p ^ r)[1/e]` for the
completed derived extension of scalars `Z`. -/
@[expose] def PerfectTarget.generic (r : ℕ) :
    DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B') :=
  T.completedExtension ⋙ reduceInvert T.e (p.val ^ r)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The semilinear Frobenius of
`(Z ⊗ᴸ ℤ/p ^ r)[1/e]`. By `invertedSemilinear_unique` it is the only semilinear map extending the
one on `Z ⊗ᴸ ℤ/p ^ r`. -/
@[expose] def PerfectTarget.genericSemilinear (r : ℕ) {X : DerivedCategory (ModuleCat.{u} B)}
    (a : X ⟶ (res φB).obj X) :
    (T.generic r).obj X ⟶ (res φT).obj ((T.generic r).obj X) :=
  invertedSemilinear T.frobenius_generator r (T.completedSemilinear a)

/-- The semilinear Frobenius of `(Z ⊗ᴸ ℤ/p ^ r)[1/e]` is functorial. -/
theorem PerfectTarget.genericSemilinear_square (r : ℕ) {X Y : DerivedCategory (ModuleCat.{u} B)}
    (a : X ⟶ (res φB).obj X) (b : Y ⟶ (res φB).obj Y) (g : X ⟶ Y)
    (h : a ≫ (res φB).map g = g ≫ b) :
    T.genericSemilinear r a ≫ (res φT).map ((T.generic r).map g) =
      (T.generic r).map g ≫ T.genericSemilinear r b :=
  invertedSemilinear_square _ r _ _ _ _ (T.completedSemilinear_square a b g h)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The Frobenius on the underlying complex of
`(Z ⊗ᴸ ℤ/p ^ r)[1/e]`, in the universe of étale cohomology. -/
@[expose] def PerfectTarget.genericFrobenius (r : ℕ) {X : DerivedCategory (ModuleCat.{u} B)}
    (a : X ⟶ (res φB).obj X) :
    (liftedGroups B').obj ((T.generic r).obj X) ⟶ (liftedGroups B').obj ((T.generic r).obj X) :=
  liftedEnd φT (T.genericSemilinear r a)

end Target

namespace LaurentChart

variable {T : PerfectTarget p N B'} {D : MarkedDiagram N V p} (L : LaurentChart T D)

local notation "φT" => PerfectTarget.frobenius T
local notation "K₀" => affineComplex D.algebras

section Identification

variable {X : DerivedCategory (ModuleCat.{u} B')} {g : X ⟶ L.laurentComplex}

/-- The identification of `(X ⊗ᴸ ℤ/p ^ r)[1/e]` with the reduction of the Laurent cochains given by
a map which is an inversion of `e` modulo `p ^ r`. -/
@[expose] def invertedGroups (r : ℕ)
    (hg : IsInversion T.e ((FiniteFixed.derivedReduction (p.val ^ r)).map g)) :
    (Fgt).mapDerivedCategory.obj ((reduceInvert T.e (p.val ^ r)).obj X) ≅
      DerivedCategory.Q.obj ((reduction (p.val ^ r)).obj L.laurentAbCochains) :=
  (Fgt).mapDerivedCategory.mapIso hg.iso ≪≫ L.laurentReductionGroups r

/-- The identification restricts to the derived reduction of the given map. -/
theorem invertedGroups_restrict (r : ℕ)
    (hg : IsInversion T.e ((FiniteFixed.derivedReduction (p.val ^ r)).map g)) :
    (mapReduction Fgt (p.val ^ r)).hom.app X ≫
        (Fgt).mapDerivedCategory.map ((reduceToInvert T.e (p.val ^ r)).app X) ≫
          (L.invertedGroups r hg).hom =
      (FiniteFixed.derivedReduction (p.val ^ r)).map
          ((Fgt).mapDerivedCategory.map g ≫ L.laurentGroups.hom) ≫
        (derivedReductionIso (p.val ^ r)).hom.app L.laurentAbCochains := by
  have h₁ := congrArg (Fgt).mapDerivedCategory.map hg.toInvert_iso
  have h₂ := (mapReduction Fgt (p.val ^ r)).hom.naturality g
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂
  have h₃ : (Fgt).mapDerivedCategory.map ((reduceToInvert T.e (p.val ^ r)).app X) ≫
      (L.invertedGroups r hg).hom = (Fgt).mapDerivedCategory.map
        ((FiniteFixed.derivedReduction (p.val ^ r)).map g) ≫ (L.laurentReductionGroups r).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (L.laurentReductionGroups r).hom) h₁)
  rw [h₃, ← reassoc_of% h₂]
  simp only [laurentReductionGroups, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The identification takes the semilinear map on the localization to the Frobenius of the Laurent
cochains if the given map is compatible with Frobenius. -/
theorem invertedGroups_frobenius (hD : D.IsCechAlexander) (r : ℕ)
    (hg : IsInversion T.e ((FiniteFixed.derivedReduction (p.val ^ r)).map g))
    (a : X ⟶ (res φT).obj X)
    (h : a ≫ (res φT).map g = g ≫ L.laurentSemilinearFrobenius hD) :
    underlying φT (invertedSemilinear T.frobenius_generator r a) ≫ (L.invertedGroups r hg).hom =
      (L.invertedGroups r hg).hom ≫
        DerivedCategory.Q.map ((reduction (p.val ^ r)).map L.laurentAbFrobenius) := by
  have h₁ := underlying_square φT _ _ _ _
    (invertedSemilinear_iso T.frobenius_generator r a (L.laurentSemilinearFrobenius hD) hg hg h)
  have h₂ := L.laurentReductionGroups_frobenius hD r
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (L.laurentReductionGroups r).hom)
    h₁).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      (Category.assoc _ _ _).symm)))

end Identification

section Affine

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. For the affine complex of the pushouts, the
derived reduction of `affineLocalization` modulo `p ^ r` is the inversion of `e`. -/
@[expose] def affineInvertedGroups (r : ℕ) :
    (Fgt).mapDerivedCategory.obj ((reduceInvert T.e (p.val ^ r)).obj (affineComplex L.charts)) ≅
      DerivedCategory.Q.obj ((reduction (p.val ^ r)).obj L.laurentAbCochains) :=
  L.invertedGroups r (L.toLaurentComplex_isInversion r)

/-- The identification for the affine complex of the pushouts restricts to the derived reduction of
`affineLocalization`. -/
theorem affineInvertedGroups_restrict (r : ℕ) :
    (mapReduction Fgt (p.val ^ r)).hom.app (affineComplex L.charts) ≫
        (Fgt).mapDerivedCategory.map
          ((reduceToInvert T.e (p.val ^ r)).app (affineComplex L.charts)) ≫
          (L.affineInvertedGroups r).hom =
      (FiniteFixed.derivedReduction (p.val ^ r)).map L.affineLocalization ≫
        (derivedReductionIso (p.val ^ r)).hom.app L.laurentAbCochains :=
  (L.invertedGroups_restrict r _).trans (congrArg (fun k =>
    (FiniteFixed.derivedReduction (p.val ^ r)).map k ≫ _) L.toLaurentComplex_groups)

/-- The identification for the affine complex of the pushouts commutes with Frobenius. -/
theorem affineInvertedGroups_frobenius (hD : D.IsCechAlexander) (r : ℕ) :
    underlying φT (invertedSemilinear T.frobenius_generator r (L.affineFrobenius hD)) ≫
        (L.affineInvertedGroups r).hom =
      (L.affineInvertedGroups r).hom ≫
        DerivedCategory.Q.map ((reduction (p.val ^ r)).map L.laurentAbFrobenius) :=
  L.invertedGroups_frobenius hD r _ _ (L.toLaurentComplex_frobenius hD)

end Affine

section Completed

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The map from the completed derived extension of
scalars to the affine complex of the Laurent rings is an inversion of `e` modulo `p ^ r`. -/
theorem completed_isInversion (hD : D.IsCechAlexander) (r : ℕ) :
    IsInversion T.e ((FiniteFixed.derivedReduction (p.val ^ r)).map
      (L.completedBaseChange ≫ L.toLaurentComplex)) := by
  have := L.completedBaseChange_isIso hD
  rw [Functor.map_comp]
  exact (L.toLaurentComplex_isInversion r).isIso_comp _

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The object `(Z ⊗ᴸ ℤ/p ^ r)[1/e]` is the derived
reduction of the Laurent cochains modulo `p ^ r`. -/
@[expose] def completedInvertedGroups (hD : D.IsCechAlexander) (r : ℕ) :
    (Fgt).mapDerivedCategory.obj ((T.generic r).obj K₀) ≅
      DerivedCategory.Q.obj ((reduction (p.val ^ r)).obj L.laurentAbCochains) :=
  L.invertedGroups r (L.completed_isInversion hD r)

/-- The identification for the completed derived extension of scalars restricts to the derived
reduction of `completedLocalization`. -/
theorem completedInvertedGroups_restrict (hD : D.IsCechAlexander) (r : ℕ) :
    (mapReduction Fgt (p.val ^ r)).hom.app (T.completedExtension.obj K₀) ≫
        (Fgt).mapDerivedCategory.map
          ((reduceToInvert T.e (p.val ^ r)).app (T.completedExtension.obj K₀)) ≫
          (L.completedInvertedGroups hD r).hom =
      (FiniteFixed.derivedReduction (p.val ^ r)).map L.completedLocalization ≫
        (derivedReductionIso (p.val ^ r)).hom.app L.laurentAbCochains := by
  have h : (Fgt).mapDerivedCategory.map (L.completedBaseChange ≫ L.toLaurentComplex) ≫
      L.laurentGroups.hom = L.completedLocalization := by
    rw [Functor.map_comp, Category.assoc, L.toLaurentComplex_groups]
    rfl
  exact (L.invertedGroups_restrict r _).trans (congrArg (fun k =>
    (FiniteFixed.derivedReduction (p.val ^ r)).map k ≫ _) h)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The identification for the completed derived
extension of scalars commutes with Frobenius. -/
theorem completedInvertedGroups_frobenius (hD : D.IsCechAlexander) (r : ℕ) :
    underlying φT (T.genericSemilinear r D.affineFrobenius) ≫
        (L.completedInvertedGroups hD r).hom =
      (L.completedInvertedGroups hD r).hom ≫
        DerivedCategory.Q.map ((reduction (p.val ^ r)).map L.laurentAbFrobenius) := by
  refine L.invertedGroups_frobenius hD r _ _ ?_
  have h₁ := L.completedBaseChange_frobenius hD
  have h₂ := L.toLaurentComplex_frobenius hD
  exact (congrArg (T.completedDerivedFrobenius D ≫ ·) ((res φT).map_comp _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (res φT).map L.toLaurentComplex) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (L.completedBaseChange ≫ ·) h₂).trans
        (Category.assoc _ _ _).symm))))

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The identification with the reduction of the
Laurent cochains, in the universe of étale cohomology. -/
@[expose] def liftedInvertedGroups (hD : D.IsCechAlexander) (r : ℕ) :
    (liftedGroups B').obj ((T.generic r).obj K₀) ≅
      FiniteFixed.lift.{u}.obj ((reduction (p.val ^ r)).obj L.laurentCochains) :=
  AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategory.mapIso (L.completedInvertedGroups hD r) ≪≫
    AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategoryFactors.app _

/-- The identification in the universe of étale cohomology commutes with Frobenius. -/
theorem liftedInvertedGroups_frobenius (hD : D.IsCechAlexander) (r : ℕ) :
    T.genericFrobenius r D.affineFrobenius ≫ (L.liftedInvertedGroups hD r).hom =
      (L.liftedInvertedGroups hD r).hom ≫
        FiniteFixed.lift.{u}.map ((reduction (p.val ^ r)).map L.laurentFrobenius) := by
  have h₁ := congrArg AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategory.map
    (L.completedInvertedGroups_frobenius hD r)
  have h₂ := AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategoryFactors.hom.naturality
    ((reduction (p.val ^ r)).map L.laurentAbFrobenius)
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The fixed-point complex of every Laurent chart is
the fibre of `1 - φ` on `(Z ⊗ᴸ ℤ/p ^ r)[1/e]`, where `Z` is the completed derived extension of
scalars of the affine complex of the marked diagram. -/
theorem fixedPoints_isGenericFibre (hD : D.IsCechAlexander) (r : ℕ) :
    ∃ (i : FiniteFixed.lift.{u}.obj (L.fixedPoints r) ⟶
        (liftedGroups B').obj ((T.generic r).obj K₀))
      (j : (liftedGroups B').obj ((T.generic r).obj K₀) ⟶
        (FiniteFixed.lift.{u}.obj (L.fixedPoints r))⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 _ - T.genericFrobenius r D.affineFrobenius) j ∈ distTriang _ :=
  fibre_of_intertwines (L.liftedInvertedGroups hD r) _ _
    (L.liftedInvertedGroups_frobenius hD r) (L.liftedFixedPoints_isFibre r)

end Completed

end LaurentChart

section Etale

variable (T : PerfectTarget p N B') (D : MarkedDiagram N V p)

private theorem fibre_of_iso {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {Y Y' X X' : C} (e : Y' ≅ Y) (k : X' ≅ X) (f : X ⟶ X) (f' : X' ⟶ X')
    (h : f' ≫ k.hom = k.hom ≫ f)
    (ht : ∃ (i : Y ⟶ X) (j : X ⟶ Y⟦(1 : ℤ)⟧), Triangle.mk i (𝟙 _ - f) j ∈ distTriang _) :
    ∃ (i : Y' ⟶ X') (j : X' ⟶ Y'⟦(1 : ℤ)⟧), Triangle.mk i (𝟙 _ - f') j ∈ distTriang _ := by
  obtain ⟨i, j, hT⟩ := fibre_of_intertwines k f' f h ht
  refine ⟨e.hom ≫ i, j ≫ e.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact Category.comp_id _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ?_).trans
      (Category.comp_id _))).trans (Category.id_comp _).symm
    rw [← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The statement of `affine_etale` for the canonical
derived étale sections, without a choice of resolution or terminal object. -/
theorem LaurentChart.etale_fixedPoints {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D) (hD : D.IsCechAlexander) (r : ℕ+) :
    Nonempty (EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r.val) ≅
      FiniteFixed.lift.{u}.obj (L.fixedPoints r.val)) := by
  have h := affine_etale T D hD L r
  have h' := EtaleCoefficients.affine_model_iff T R r
    (FiniteFixed.lift.{u}.obj (L.fixedPoints r.val))
  extract_lets at h h'
  exact h'.mp h

/-- Paper: Complete Theorem II.3.8.4.1 and Equation (II.3.8.4.3), pp. 210–211. Let `X` be an object
with a semilinear Frobenius `a` which is isomorphic to the affine complex of a marked
Čech–Alexander diagram, compatibly with Frobenius. For every `r ≥ 1` the derived étale sections of
`ℤ/p ^ r` on `Spec(T[1/p])` are the fibre of `1 - φ` on `(Z ⊗ᴸ ℤ/p ^ r)[1/e]`, where `Z` is the
completed derived extension of scalars of `X`. -/
theorem etale_isGenericFibre_of_iso (hD : D.IsCechAlexander)
    {X : DerivedCategory (ModuleCat.{u} B)} (a : X ⟶ (res φB).obj X)
    (k : X ≅ affineComplex D.algebras)
    (hk : a ≫ (res φB).map k.hom = k.hom ≫ D.affineFrobenius) (r : ℕ+) :
    ∃ (i : EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r.val) ⟶
        (liftedGroups B').obj ((T.generic r.val).obj X))
      (j : (liftedGroups B').obj ((T.generic r.val).obj X) ⟶
        (EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 _ - T.genericFrobenius r.val a) j ∈ distTriang _ := by
  let L := T.laurentChart D hD
  obtain ⟨e⟩ := L.etale_fixedPoints hD r
  have h := underlying_square T.frobenius _ _ _ _
    (T.genericSemilinear_square r.val a D.affineFrobenius k.hom hk)
  have h₁ := congrArg AddCommGrpCat.uliftFunctor.{u+1,u}.mapDerivedCategory.map h
  rw [Functor.map_comp, Functor.map_comp] at h₁
  exact fibre_of_iso e ((liftedGroups B').mapIso ((T.generic r.val).mapIso k)) _ _ h₁
    (L.fixedPoints_isGenericFibre hD r.val)

/-- Paper: Complete Theorem II.3.8.4.1 and Equation (II.3.8.4.3), pp. 210–211. For every `r ≥ 1` the
derived étale sections of `ℤ/p ^ r` on `Spec(T[1/p])` are the fibre of `1 - φ` on
`(Z ⊗ᴸ ℤ/p ^ r)[1/e]`, where `Z` is the completed derived extension of scalars of the affine complex
of the marked diagram. No Laurent chart occurs in the statement. -/
theorem etale_isGenericFibre (hD : D.IsCechAlexander) (r : ℕ+) :
    ∃ (i : EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r.val) ⟶
        (liftedGroups B').obj ((T.generic r.val).obj (affineComplex D.algebras)))
      (j : (liftedGroups B').obj ((T.generic r.val).obj (affineComplex D.algebras)) ⟶
        (EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk i (𝟙 _ - T.genericFrobenius r.val D.affineFrobenius) j ∈ distTriang _ :=
  etale_isGenericFibre_of_iso T D hD D.affineFrobenius (Iso.refl _)
    ((congrArg (D.affineFrobenius ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)) r

end Etale

end Masullo.ADIV.PrimeComparison
