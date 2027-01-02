module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.HabiroListMaps
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.HabiroListAlgebra
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Cochains
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Specialization

/-!
# Generating lists and normalized cochains over the Habiro ring

Paper: Complete I.1.6.3.1, p. 43. Maps of generating lists, and the map from a list to the common
cosimplicial algebra, act by quasi-isomorphisms on normalized cochains. The two models of normalized
cochains used for lists and for coherent limits are identified, and in these coordinates the map from
a list to the common algebra is `listToHabiro`.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits _root_.Masullo.ADII _root_.Masullo.ADII.Affine Masullo.ADII.Hab
open Masullo.ADII.Scholze
open scoped Classical TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => ModuleCat Habiro
local notation "ExtZ" => ComplexShape.embeddingUpNat.extendFunctor ModH
local notation "Qℕ" => ExtZ ⋙ DerivedCategory.Q

section Substitutions

-- The uniqueness in `exists_substitution` reduces composition to a statement
-- about the indices of the variables in each block.
private theorem substitution_comp_indices (F : EnvelopeData) {r s t : ℕ}
    {R : Type} [CommRing R] [Algebra S R] (P : ToricPresentation r R)
    (T : ToricPresentation s R) (L : ToricPresentation t R)
    (φ ψ χ : R →ₐ[S] R) (v : Fin r → Fin s) (w : Fin s → Fin t) (z : Fin r → Fin t)
    (hv : ∀ i, φ (P.ε (MvPolynomial.X i)) = T.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, ψ (T.ε (MvPolynomial.X i)) = L.ε (MvPolynomial.X (w i)))
    (hz : ∀ i, χ (P.ε (MvPolynomial.X i)) = L.ε (MvPolynomial.X (z i)))
    (h : ∀ i, w (v i) = z i) :
    substitution F P T φ v hv ≫ substitution F T L ψ w hw = substitution F P L χ z hz := by
  refine (exists_substitution F P L χ z hz).unique ?_ (substitution_app F P L χ z hz)
  intro a
  obtain ⟨f, hf, ef, e₁⟩ := substitution_app F P T φ v hv a
  obtain ⟨g, hg, eg, e₂⟩ := substitution_app F T L ψ w hw a
  have hc (x) : (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  have hj (x) (hx : x ∈ (P.blocks a.len).J) : (g.comp f).toRingHom x ∈ (L.blocks a.len).J := by
    rw [hc]
    exact hg _ (hf _ hx)
  refine ⟨g.comp f, hj, RingHom.ext fun x => ?_, ?_⟩
  · rw [hc, ef, eg]
    refine (MvPolynomial.rename_rename _ _ x).trans ?_
    apply congrArg (fun l => MvPolynomial.rename l x)
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h]
  · exact (congrArg₂ (· ≫ ·) e₁ e₂).trans (F.map_comp f g hf hg hj).symm

end Substitutions

section Values

private theorem listSubstitution_values (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i))
    (j : listValues A V hV ⟶ listValues A W hW) :
    listSubstitution A V hV W hW u hu ≫ listToValues A W hW =
      listToValues A V hV ≫ (stages habiroData A).map j := by
  -- Compare both composites with the substitution directly into the values of W.
  let z := listValueIndex A W hW ∘ u
  have hz (i) : (AlgHom.id S (S ⊗[ℤ] A.obj)) ((listPresentation A V hV).ε (MvPolynomial.X i)) =
      (stage A (listValues A W hW)).ε (MvPolynomial.X (z i)) := by
    simpa only [z, Function.comp_apply, listPresentation_eval, MvPolynomial.aeval_X, hu] using
      listValueIndex_eval A W hW (u i)
  refine Eq.trans (b := substitution habiroData (listPresentation A V hV)
    (stage A (listValues A W hW)) (AlgHom.id S _) z hz) ?_ ?_
  · apply substitution_comp_indices
    intro i
    rfl
  · symm
    apply substitution_comp_indices
    intro i
    apply congrArg (listValues A W hW).val.equivFin
    apply Subtype.ext
    simp only [listValueIndex, Equiv.symm_apply_apply]
    exact hu i

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. A map of generating lists commutes, at every level of
the cosimplicial algebras, with the maps to the common algebra. -/
theorem listSubstitution_common (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    listSubstitution A V hV W hW u hu ≫ listToValues A W hW ≫
      colimit.ι (stages habiroData A) (listValues A W hW) =
    listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV) := by
  have hsub : listValues A V hV ≤ listValues A W hW := by
    change (listValues A V hV).val ⊆ (listValues A W hW).val
    rw [listValues_val, listValues_val]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨u i, Finset.mem_univ _, (hu i).symm⟩
  rw [← Category.assoc, listSubstitution_values A V hV W hW u hu (homOfLE hsub),
    Category.assoc, colimit.w]

end Values

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The map of cosimplicial algebras from the completed
nerve of a generating list to the common cosimplicial algebra of `A`. -/
@[expose] def listToCommon (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    cech habiroData (listPresentation A V hV) ⟶ (commonFunctor habiroData).obj A :=
  listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)

section Normalized

/-- A map of cosimplicial algebras gives a quasi-isomorphism of normalized cochains when it gives a
weak equivalence of multiplicative totalizations. -/
theorem quasiIso_of_weak {R : Type} [CommRing R] {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}
    (f : X ⟶ Y)
    (h : RelativeAlgebra.weakEquivalences R ((RelativeAlgebra.functor R).map f)) :
    QuasiIso ((totalization R).map f) := by
  have hX := toNormalizedBar_quasiIso (R := R) X
  have hY := toNormalizedBar_quasiIso (R := R) Y
  have hf : QuasiIso ((RelativeAlgebra.functor R ⋙
    Masullo.ADII.Higher.ChainAlgebra.evaluation (CommRingCat.of R)).map f) := h
  have hn := (toNormalizedBar R).naturality f
  have hc : QuasiIso ((toNormalizedBar R).app X ≫ (totalization R).map f) := by
    rw [← hn]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_left ((toNormalizedBar R).app X) _

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. On normalized cochains, every generating list computes
the common algebra. -/
theorem listToCommon_quasiIso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    QuasiIso ((totalization Habiro).map (listToCommon A V hV)) :=
  quasiIso_of_weak _ (listAlg_weak A V hV)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Every map of generating lists gives a quasi-isomorphism
of normalized cochains. -/
theorem listSubstitution_quasiIso (A : SmoothZ) {n m : ℕ}
    (V : Fin n → A.obj) (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (W : Fin m → A.obj) (hW : Algebra.adjoin ℤ (Set.range W) = ⊤)
    (u : Fin n → Fin m) (hu : ∀ i, V i = W (u i)) :
    QuasiIso ((totalization Habiro).map (listSubstitution A V hV W hW u hu)) := by
  have hW' := listToCommon_quasiIso A W hW
  have hc : QuasiIso ((totalization Habiro).map (listSubstitution A V hV W hW u hu) ≫
      (totalization Habiro).map (listToCommon A W hW)) := by
    rw [← Functor.map_comp]
    exact (congrArg (fun k ↦ QuasiIso ((totalization Habiro).map k))
      (listSubstitution_common A V hV W hW u hu)).mpr (listToCommon_quasiIso A V hV)
  exact quasiIso_of_comp_right _ ((totalization Habiro).map (listToCommon A W hW))

/-- The two complexes of normalized cochains agree. -/
def normalizationComparison :
    RelativeAlgebra.modules Habiro ⋙ RelNormalization.functor Habiro ≅ normalization Habiro :=
  NatIso.ofComponents (G := RelativeAlgebra.cochains Habiro)
    (fun X ↦ SpecialComparison.GaussManin.normalizationIso ((RelativeAlgebra.modules Habiro).obj X))
    (fun f ↦ SpecialComparison.GaussManin.normalizationIso_natural
      ((RelativeAlgebra.modules Habiro).map f)) ≪≫ normalizedCoordinates Habiro

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The complex `C_V(A)` of a generating list is the
normalized total complex of its cosimplicial algebra. -/
def listTotalIso (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    listTotal A V hV ≅
      DerivedCategory.Q.obj ((totalization Habiro).obj (cech habiroData (listPresentation A V hV))) :=
  (Qℕ).mapIso (normalizationComparison.app (cech habiroData (listPresentation A V hV)))

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The normalized cochains of the common cosimplicial
algebra represent `C_ℋ(A)`, naturally in all homomorphisms of smooth algebras. -/
def commonCohomologyIso :
    (commonFunctor habiroData ⋙ totalization Habiro) ⋙ DerivedCategory.Q ≅ habiroCohomology :=
  Functor.isoWhiskerLeft (commonFunctor habiroData)
    (Functor.isoWhiskerRight (normalizedCoordinates Habiro).symm (Qℕ)) ≪≫
      habiroNormalizedToCohomology

/-- The projection from alternating to normalized cochains, followed by the comparison, is the unit of
the cyclotomic completion. -/
theorem commonCohomologyIso_unit (A : SmoothZ) :
    (Qℕ).map (habiroTotalToNormalized.app A ≫
      (normalizedCoordinates Habiro).hom.app ((commonFunctor habiroData).obj A)) ≫
        commonCohomologyIso.hom.app A = habiroCohomologyUnit.app A := by
  have h : (Qℕ).map ((normalizedCoordinates Habiro).hom.app ((commonFunctor habiroData).obj A)) ≫
      commonCohomologyIso.hom.app A = habiroNormalizedToCohomology.hom.app A := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact ((Qℕ).map_comp _ _).symm.trans ((congrArg (Qℕ).map
      ((normalizedCoordinates Habiro).hom_inv_id_app _)).trans ((Qℕ).map_id _))
  refine (congrArg (· ≫ _) ((Qℕ).map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) h).trans (congrArg (fun k ↦ k.app A) habiroNormalizedToCohomology_fac)

private theorem comparison_eq (X : SimplexCategory ⥤ CommAlgCat.{0} Habiro) :
    normalizationComparison.hom.app X =
      RelNormalization.inclusion ((RelativeAlgebra.modules Habiro).obj X) ≫
        (RelativeTotal.projection Habiro).app ((RelativeAlgebra.modules Habiro).obj X) ≫
          (normalizedCoordinates Habiro).hom.app X := by
  let Y := (RelativeAlgebra.modules Habiro).obj X
  have h : (SpecialComparison.GaussManin.normalizationIso Y).hom =
      RelNormalization.inclusion Y ≫ (RelativeTotal.projection Habiro).app Y := by
    refine Eq.trans ?_ (congrArg (· ≫ (RelativeTotal.projection Habiro).app Y)
      (SpecialComparison.GaussManin.normalizationIso_inc Y))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun k ↦ k.app Y)
      (RelativeTotal.inclusion_projection Habiro))).trans (Category.comp_id _))).symm
  exact (congrArg (· ≫ (normalizedCoordinates Habiro).hom.app X) h).trans (Category.assoc _ _ _)

private theorem common_inclusion (A : SmoothZ) :
    (Qℕ).map (normalizationComparison.hom.app ((commonFunctor habiroData).obj A)) ≫
      commonCohomologyIso.hom.app A =
        normalizedCommonInclusion A ≫ habiroCohomologyUnit.app A := by
  refine (congrArg (· ≫ _) ((congrArg (Qℕ).map (comparison_eq _)).trans
    ((Qℕ).map_comp _ _))).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (normalizedCommonInclusion A ≫ ·) (commonCohomologyIso_unit A)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. In these coordinates the map of normalized cochains from
a generating list to the common algebra is the canonical map `C_V(A) → C_ℋ(A)`. -/
theorem listToCommon_habiro (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (listTotalIso A V hV).hom ≫
      DerivedCategory.Q.map ((totalization Habiro).map (listToCommon A V hV)) ≫
        commonCohomologyIso.hom.app A = listToHabiro A V hV := by
  let g := listToCommon A V hV
  have hn : (Qℕ).map (normalizationComparison.hom.app (cech habiroData (listPresentation A V hV))) ≫
      (Qℕ).map ((normalization Habiro).map g) =
        (Qℕ).map ((RelativeAlgebra.modules Habiro ⋙ RelNormalization.functor Habiro).map g) ≫
          (Qℕ).map (normalizationComparison.hom.app ((commonFunctor habiroData).obj A)) :=
    ((Qℕ).map_comp _ _).symm.trans ((congrArg (Qℕ).map
      (normalizationComparison.hom.naturality g).symm).trans ((Qℕ).map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
    ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) ((common_inclusion A).trans
    ((congrArg (normalizedCommonInclusion A ≫ ·) (habiroCohomologyUnit_app A)).trans
      (normalizedCommonInclusion_unit A)))

end Normalized

end Masullo.Complete.EInfinity.HabiroFamily
