module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Models
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Descent
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Restriction_Imports

/-! # Descent from a finite family to all affine opens

Complete Proposition I.3.1.4.2, p. 81. The restriction comparison on
the affine nerve is checked on homology via bounded truncations in
`specialized_chart`. Here we apply it to the actual augmentation on
an arbitrary strict representative of that nerve.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.Augmented

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Descent.SmallCharts Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
  Stacks.DerivedProducts.hasProductsOfShape_nat

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : Descent.smoothSchemes.FullSubcategory => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "Sec[" R "," u "]" =>
  (Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 1)) u ⋙ lim)

section Restrict

variable {R : Type} [CommRing R]
local notation "ModR" => (ModuleCat R : Type 1)

private theorem quasi_of_homotopy {X Y : CochainComplex.Plus ModR} (f : X ⟶ Y)
    (h : IsIso (Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map f))) : QuasiIso f.hom := by
  let e := Plus.quotientCompQhIso ModR
  have h' : IsIso (e.hom.app X ≫ Plus.Q.map f) := by
    rw [← e.hom.naturality f]
    exact IsIso.comp_isIso' h (inferInstanceAs (IsIso (e.hom.app Y)))
  have : IsIso (Plus.Q.map f) := IsIso.of_isIso_comp_left (e.hom.app X) _
  exact (isIso_Q_map_iff_quasiIso _ _).mp (Plus.ι.map_isIso (Plus.Q.map f))

private theorem pre_quasi {I P : Type} [SmallCategory I] [SmallCategory P]
    (u : I ⥤ Cᵒᵖ) (r : P ⥤ I) (J : CochainComplex.Plus (Cᵒᵖ ⥤ ModR))
    (hi : ∀ n, Injective (J.obj.X n))
    (h : IsIso ((restrictSections R u r).rightDerivedFunctorPlus.app (Plus.Q.obj J))) :
    QuasiIso (((restrictSections R u r).mapCochainComplexPlus.app J).hom) := by
  let K := (HomotopyCategory.Plus.quotient _).obj J
  let F := Sec[R,u]
  let G := Sec[R,r ⋙ u]
  let α : F ⟶ G := restrictSections R u r
  have hK (H : (Cᵒᵖ ⥤ ModR) ⥤ ModR) [H.Additive] :
      IsIso (H.rightDerivedFunctorPlusUnith.app K) :=
    H.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic K (fun n => by
      have : Injective (K.obj.as.X n) := hi n
      exact H.rightAcyclic_of_injective _)
  have hF := hK F
  have hG := hK G
  have ha : IsIso (α.rightDerivedFunctorPlus.app (Plus.Qh.obj K)) :=
    (NatTrans.isIso_app_iff_of_iso α.rightDerivedFunctorPlus
      ((Plus.quotientCompQhIso _).app J)).mpr h
  have hc : IsIso (Plus.Qh.map (α.mapHomotopyCategoryPlus.app K) ≫
      G.rightDerivedFunctorPlusUnith.app K) := by
    rw [← NatTrans.rightDerivedFunctorPlus_fach_app α K]
    infer_instance
  exact quasi_of_homotopy _ (IsIso.of_isIso_comp_right
    (Plus.Qh.map (α.mapHomotopyCategoryPlus.app K)) (G.rightDerivedFunctorPlusUnith.app K))

private theorem lift_pre {I P : Type} [SmallCategory I] [SmallCategory P]
    (u : I ⥤ Cᵒᵖ) (r : P ⥤ I) (J : CochainComplex.Plus (Cᵒᵖ ⥤ ModR))
    (c : Cone (u ⋙ J.obj.asFunctor)) :
    lift c ≫ ((restrictSections R u r).mapCochainComplexPlus.app J).hom =
      lift (c.whisker r) := by
  refine (isLimitConeOfHasLimitEval (r ⋙ u ⋙ J.obj.asFunctor)).hom_ext ?_
  intro i
  have ht : ((restrictSections R u r).mapCochainComplexPlus.app J).hom ≫
      (coneOfHasLimitEval (r ⋙ u ⋙ J.obj.asFunctor)).π.app i =
      (coneOfHasLimitEval (u ⋙ J.obj.asFunctor)).π.app (r.obj i) :=
    hom_ext _ _ fun n => limit.pre_π (u ⋙ J.obj.X n) r i
  erw [Category.assoc, ht, lift_π, lift_π]
  rfl

private theorem reindex_bound {I P : Type} [SmallCategory I] [SmallCategory P]
    (u : P ⥤ I) {D : I ⥤ CochainComplex ModR ℤ} (h : CochainComplex.plus _ (transpose.obj D)) :
    CochainComplex.plus _ (transpose.obj (u ⋙ D)) :=
  CochainComplex.plus_mapHomologicalComplex_obj
    ((Functor.whiskeringLeft P I ModR).obj u) h

end Restrict

variable (Y : SchFT) {P : Type} [Preorder P] (r : P ⥤ (↥Y.obj.obj.affineOpens)ᵒᵈ)
  (p : Nat.Primes) (n : ℕ) [NeZero n]
local notation "O" => localCycl p n

/-- The comparison for the specified cone follows from its restriction
to a pointwise filtered family of affine opens. Both augmentations are
compared through the same injective resolution of the chart presheaf. -/
public theorem open_from_finite (hn : n = p.val)
    (hf : ∀ x : Y.obj.obj, IsFiltered {i : P // x ∈ (OrderDual.ofDual (r.obj i)).val})
    (hi : ∀ F : (↥Y.obj.obj.affineOpens)ᵒᵈ ⥤ ModuleCat.{0} O,
      Injective F → Injective (r ⋙ F))
    (D : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} O) ℤ)
    (hb : CochainComplex.plus _ (transpose.obj D))
    (e : Plus.Q.obj ⟨transpose.obj D, hb⟩ ≅ chartPlus p n)
    (c : Cone (openCharts Y.obj ⋙ D)) (hc : Computes (c.whisker r)) : Computes c := by
  let u := openCharts Y.obj
  obtain ⟨b, h⟩ := hb
  obtain ⟨J, f, hq, hJ, hj⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (transpose.obj D) b
  let I : CochainComplex.Plus (Cᵒᵖ ⥤ ModuleCat.{0} O) := ⟨J, b, hj⟩
  let a : D ⟶ J.asFunctor := complexOfFunctorsToFunctorToComplex.map f
  have ha : ∀ i, QuasiIso (a.app i) := (HomologicalComplex.quasiIso_iff_evaluation f).mp hq
  let v := Functor.whiskerLeft u a
  let d := (Cone.postcompose v).obj c
  have hd : CochainComplex.plus _ (transpose.obj (u ⋙ J.asFunctor)) :=
    reindex_bound u (D := J.asFunctor) ⟨b, hj⟩
  have hx := reindex_bound u (D := D) ⟨b, h⟩
  have hfin : Computes (d.whisker r) :=
    (post (c.whisker r) (Functor.whiskerLeft r v) (reindex_bound r hx)
      (reindex_bound r hd) (fun i => ha (u.obj (r.obj i)))).mp hc
  have hu (i : ℤ) : Injective (u ⋙ J.X i) := openCharts_injective Y _ (hJ i)
  have hqfin := (acyclic_iff (d.whisker r) (reindex_bound r hd)
    (fun i => by have := hi _ (hu i); exact lim.rightAcyclic_of_injective (r ⋙ u ⋙ J.X i))).mp hfin
  let ei : Plus.Q.obj I ≅ chartPlus p n :=
    Plus.ι.preimageIso (Y := Plus.Q.obj ⟨transpose.obj D, b, h⟩) (asIso (Q.map f)).symm ≪≫ e
  have hr := (NatTrans.isIso_app_iff_of_iso (restrictSections O u r).rightDerivedFunctorPlus ei).mpr
    (specialized_chart Y r p n hn hf)
  have := pre_quasi u r I hJ hr
  apply (post c v hx hd (fun i => ha (u.obj i))).mpr
  apply (acyclic_iff d hd (fun i => lim.rightAcyclic_of_injective (u ⋙ J.X i))).mpr
  apply (quasiIso_iff_comp_right (lift d) ((restrictSections O u r).mapCochainComplexPlus.app I).hom
    (hφ' := this)).mp
  erw [lift_pre u r I d]
  exact hqfin

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.Augmented
