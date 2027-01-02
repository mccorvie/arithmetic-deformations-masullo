module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeRoos
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeLift

/-!
# Localization formulas for the two row models and the tensor map

Complete, Theorem II.3.8.2.1, pp. 208–209.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre.Transpose

open CategoryTheory CategoryTheory.Limits DerivedCategory Masullo.Roos HomologicalComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineTower.Marked
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
local notation "emb" => ComplexShape.embeddingUpNat
local notation "lc" => lim.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "D" => I ⥤ ModuleCat R
local notation "Γ" => lim (J := I) (C := ModuleCat R)
local notation "δ" => (Plus.singleFunctorιIso (D) 0 ≪≫ singleFunctorIsoCompQ (D) 0)

section Model
variable {V : I ⥤ ModuleCat.{u} R}

/-- The inverse direction of a row comparison, obtained by the derived unit
and the inverse of the augmentation in the localized category. -/
@[expose] def rowUnit {K : CochainComplex (D) ℤ} [K.IsStrictlyGE 0]
    (a : (CochainComplex.singleFunctor (D) 0).obj V ⟶ K) [QuasiIso a] :
    Q.obj ((lc).obj K) ⟶ derivedRow V :=
  let Z : CochainComplex.Plus (D) := ⟨K, 0, inferInstance⟩
  have h : IsIso (Q.map a) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  let e : (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj Z :=
    Plus.ι.preimageIso ((δ).app V ≪≫ @asIso _ _ _ _ (Q.map a) h)
  Plus.ι.map ((Γ).rightDerivedFunctorPlusUnit.app Z ≫
    (Γ).rightDerivedFunctorPlus.map e.inv)

private theorem rowUnit_natural {K L : CochainComplex (D) ℤ} [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (a : (CochainComplex.singleFunctor (D) 0).obj V ⟶ K)
    (b : (CochainComplex.singleFunctor (D) 0).obj V ⟶ L) [QuasiIso a] [QuasiIso b]
    (g : K ⟶ L) (h : a ≫ g = b) :
    Q.map ((lc).map g) ≫ rowUnit b = rowUnit a := by
  let Z : CochainComplex.Plus (D) := ⟨K, 0, inferInstance⟩
  let T : CochainComplex.Plus (D) := ⟨L, 0, inferInstance⟩
  let t : Z ⟶ T := ObjectProperty.homMk g
  let i : (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj Z :=
    Plus.ι.preimageIso ((δ).app V ≪≫ asIso (Q.map a))
  let j : (Plus.singleFunctor (D) 0).obj V ≅ Plus.Q.obj T :=
    Plus.ι.preimageIso ((δ).app V ≪≫ asIso (Q.map b))
  have w : Plus.Q.map t ≫ j.inv = i.inv := by
    rw [← cancel_epi i.hom, Iso.hom_inv_id, ← Category.assoc, Iso.comp_inv_eq, Category.id_comp]
    apply Plus.ι.map_injective
    dsimp only [i, j]
    rw [Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      Functor.map_preimage, Functor.map_preimage, Iso.trans_hom, Iso.trans_hom,
      asIso_hom, asIso_hom, Category.assoc]
    change _ ≫ Q.map a ≫ Q.map g = _ ≫ Q.map b
    rw [← Q.map_comp, h]
  let U := (Γ).rightDerivedFunctorPlusUnit
  let F := (Γ).rightDerivedFunctorPlus
  change Plus.ι.map (Plus.Q.map ((Γ).mapCochainComplexPlus.map t)) ≫
    Plus.ι.map (U.app T ≫ F.map j.inv) = Plus.ι.map (U.app Z ≫ F.map i.inv)
  erw [← Functor.map_comp, U.naturality_assoc t, ← F.map_comp, w]

/-- Compatibility with the actual resolution arrow, using the two inverse
formulas for the derived units. -/
theorem realize_unit (J : InjectiveResolution V) :
    letI := augmentation_quasi V
    realize J ≫ rowUnit J.ι' = Q.map (strings V).hom ≫ rowUnit (augmentation V) := by
  let := augmentation_quasi V
  exact (Category.assoc _ _ _).trans (congrArg (Q.map (strings V).hom ≫ ·)
    (rowUnit_natural _ _ _ (comparison_fac J)))

end Model

section Reduction
variable (H : Ideal R) (L : I ⥤ CommAlgCat.{u} R)

local notation "S" => R ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "V" => L ⋙ forgetMod R
local notation "W" => L ⋙ cartierFibre H ⋙ forgetMod (S)
local notation "U" => ModuleCat.restrictScalars q
local notation "E" => ModuleCat.extendScalars q
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "C" M:arg => HomologicalComplex.extend (Functor.obj complexFunctor M) emb
attribute [local instance] extensionAdditive

/-- On every chart and simplex take the class modulo the extended ideal. -/
@[expose] def classMap : V ⟶ (W) ⋙ U where
  app i := ModuleCat.ofHom (X := ↑((V).obj i)) (Y := ↑((U).obj ((W).obj i)))
    { toFun := Ideal.Quotient.mk (H.map (algebraMap R (L.obj i)))
      map_add' := map_add _
      map_smul' := fun r x => by
        let T := L.obj i
        let m := Ideal.Quotient.mk (H.map (algebraMap R T))
        let y : T := x
        refine (congrArg m (Algebra.smul_def (A := T) r y)).trans
          ((map_mul m (algebraMap R T r) y).trans ?_)
        exact (Algebra.smul_def (A := T ⧸ H.map (algebraMap R T)) ((q) r) (m y)).symm }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The map used on the ordinary tensor product of the Roos cochains. -/
@[expose] def ordinaryMap :
    (mc (ModuleCat.extendScalars.{u,u,u} q)).obj (C (V)) ⟶ C (W) :=
  (mapHomologicalComplexExtendIso (E) (complexFunctor.obj (V)) emb).inv ≫
    extendMap (reduceProducts H (V)) emb ≫
    extendMap (complexFunctor.map (Functor.isoWhiskerLeft L (baseFibreIso H)).inv) emb

private theorem extend_unit {X : CochainComplex (ModuleCat.{u} R) ℕ}
    {Y : CochainComplex (ModuleCat.{u} (S)) ℕ}
    (f : ((ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (.up ℕ)).obj X ⟶ Y)
    (c : X ⟶ ((U).mapHomologicalComplex (.up ℕ)).obj Y)
    (h : ∀ n, (ModuleCat.extendRestrictScalarsAdj.{u} q).homEquiv (X.X n) (Y.X n) (f.f n) = c.f n)
    (i : ℤ) :
    (ModuleCat.extendRestrictScalarsAdj.{u} q).homEquiv ((X.extend emb).X i) ((Y.extend emb).X i)
      (((mapHomologicalComplexExtendIso (E) X emb).inv ≫ extendMap f emb).f i) =
      (extendMap c emb ≫ (mapHomologicalComplexExtendIso (U) Y emb).hom).f i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let e := X.extendXIso emb (i := n) rfl
    let t := mapHomologicalComplexExtendIso (E) X emb
    have w : (E).map e.inv ≫ t.inv.f (n : ℤ) =
        (((E).mapHomologicalComplex (.up ℕ)).obj X |>.extendXIso emb (i := n) rfl).inv := by
      erw [← cancel_mono (t.hom.f (n : ℤ)), Category.assoc, ← comp_f, Iso.inv_hom_id, id_f,
        Category.comp_id]
      erw [mapHomologicalComplexExtendIso_hom_f _ _ _ (i := n) rfl, Iso.inv_hom_id_assoc]
    apply (cancel_epi e.inv).mp
    erw [← Adjunction.homEquiv_naturality_left, comp_f]
    erw [← Category.assoc, w, extendMap_f f emb (i := n) rfl, Iso.inv_hom_id_assoc,
      Adjunction.homEquiv_naturality_right, h,
      extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := n) rfl, Iso.inv_hom_id_assoc]
  · exact (isZero_extend_X_neg _ i (lt_of_not_ge hi)).eq_of_src _ _

/-- The two degreewise formulas needed from the product and Cartier fibre
comparisons suffice in all integer degrees, including the extension by zero. -/
theorem ordinaryMap_unit
    (products : ∀ n, (ModuleCat.extendRestrictScalarsAdj.{u} q).homEquiv
      ((complexFunctor.obj (V)).X n) ((complexFunctor.obj ((V) ⋙ E)).X n)
      ((reduceProducts H (V)).f n) =
      (onStrings q (Functor.whiskerLeft (V) (ModuleCat.extendRestrictScalarsAdj.{u} q).unit)).f n)
    (classes : ∀ i (x : L.obj i), (baseFibreIso H).hom.app (L.obj i)
        ((classMap H L).app i x) = (ModuleCat.extendRestrictScalarsAdj.{u} q).unit.app
          ((V).obj i) x)
    (i : ℤ) :
    (ModuleCat.extendRestrictScalarsAdj.{u} q).homEquiv ((C (V)).X i) ((C (W)).X i)
      ((ordinaryMap H L).f i) = (cochainMap q (classMap H L)).f i := by
  unfold ordinaryMap cochainMap
  erw [← extendMap_comp]
  apply extend_unit
  intro n
  erw [comp_f, Adjunction.homEquiv_naturality_right, products]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  funext σ
  let j := σ.obj (Fin.last n)
  have t := ConcreteCategory.congr_hom ((baseFibreIso H).hom_inv_id_app (L.obj j))
    ((classMap H L).app j (x σ))
  exact (congrArg (fun z => (baseFibreIso H).inv.app (L.obj j) z)
    (classes j (x σ)).symm).trans t

end Reduction
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre.Transpose
