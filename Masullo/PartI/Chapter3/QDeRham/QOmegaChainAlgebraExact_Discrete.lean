module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Totals

/-!
# The discrete algebra comparison under restriction

The discrete embeddings here have source over Ŝ and target over ℋ.
Adapt the degree-zero comparison of Totalization.Core to these two rings.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Totals
open CategoryTheory Limits Masullo.ADII Masullo.ADII.Higher Masullo.ADII.Scholze Masullo.ADII.Hab
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Coeff" => RelativeTotal.restrictAlgebras taylor
local notation "emptyI" => FintypeCat.of (Fin 0)

/-- A diagram of discrete algebras with the prescribed values after Taylor restriction. -/
public structure Discrete where
  embed : CommAlgCat.{0} Sh ⥤ CA
  zero_off (A : CommAlgCat.{0} Sh) (I : FintypeCat.{0}) (p : ℤ) (hp : p ≠ 0) :
    IsZero (((embed.obj A).level I).X p)
  value (A : CommAlgCat.{0} Sh) (I : FintypeCat.{0}) :
    ((embed.obj A).level I).X 0 ≅ ModuleCat.of Habiro ((Coeff).obj A)
  injection (A : CommAlgCat.{0} Sh) {I J : FintypeCat.{0}} (u : I ↪ J) :
    ((embed.obj A).rename u).f 0 ≫ (value A J).hom = (value A I).hom
  map_value {A B : CommAlgCat.{0} Sh} (f : A ⟶ B) (I : FintypeCat.{0}) :
    ((embed.map f).app I).f 0 ≫ (value B I).hom = (value A I).hom ≫ ModuleCat.ofHom ((Coeff).map f).hom.toLinearMap
  unit_value (A : CommAlgCat.{0} Sh) : (value A emptyI).hom (embed.obj A).unit = 1
  mul_value (A : CommAlgCat.{0} Sh) (I J : FintypeCat.{0}) (x : ((embed.obj A).level I).X 0)
      (y : ((embed.obj A).level J).X 0) :
    (value A (FintypeCat.of (I ⊕ J))).hom ((embed.obj A).mul I J 0 0 x y) =
      (value A I).hom x * (value A J).hom y

namespace Discrete

variable (P Q : Discrete)

private def levelMap (A : CommAlgCat.{0} Sh) (I : FintypeCat.{0}) :
    (P.embed.obj A).level I ⟶ (Q.embed.obj A).level I where
  f p := if hp : p = 0 then by subst p; exact (P.value A I).hom ≫ (Q.value A I).inv else 0
  comm' p q hpq := by
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by
        change p + 1 = q at hpq
        omega
      exact (Q.zero_off A I q hq).eq_of_tgt _ _
    · exact (P.zero_off A I p hp).eq_of_src _ _

private theorem levelMap_value (A : CommAlgCat.{0} Sh) (I : FintypeCat.{0}) :
    (P.levelMap Q A I).f 0 ≫ (Q.value A I).hom = (P.value A I).hom := by
  change ((P.value A I).hom ≫ (Q.value A I).inv) ≫ (Q.value A I).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem level_ext {A B : CommAlgCat.{0} Sh} {I J : FintypeCat.{0}}
    {f g : (P.embed.obj A).level I ⟶ (Q.embed.obj B).level J}
    (h : f.f 0 ≫ (Q.value B J).hom = g.f 0 ≫ (Q.value B J).hom) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext p
  by_cases hp : p = 0
  · subst p
    exact (cancel_mono (Q.value B J).hom).mp h
  · exact (P.zero_off A I p hp).eq_of_src _ _

private theorem levelMap_mul (A : CommAlgCat.{0} Sh) (I J : FintypeCat.{0}) (p q : ℤ)
    (x : ((P.embed.obj A).level I).X p) (y : ((P.embed.obj A).level J).X q) :
    (P.levelMap Q A (FintypeCat.of (I ⊕ J))).f (p + q) ((P.embed.obj A).mul I J p q x y) =
      (Q.embed.obj A).mul I J p q ((P.levelMap Q A I).f p x) ((P.levelMap Q A J).f q y) := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      apply (ModuleCat.mono_iff_injective (Q.value A (FintypeCat.of (I ⊕ J))).hom).mp inferInstance
      have hv (K : FintypeCat.{0}) (z : ((P.embed.obj A).level K).X 0) :
          (Q.value A K).hom ((P.levelMap Q A K).f 0 z) = (P.value A K).hom z :=
        ConcreteCategory.congr_hom (P.levelMap_value Q A K) z
      erw [hv, P.mul_value, Q.mul_value, hv, hv]
    · have := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A J q hq)
      rw [Subsingleton.elim y 0]
      simp only [map_zero]
  · have := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A I p hp)
    rw [Subsingleton.elim x 0]
    simp only [map_zero, LinearMap.zero_apply]

private def algebraMap (A : CommAlgCat.{0} Sh) :
    P.embed.obj A ⟶ Q.embed.obj A where
  app := P.levelMap Q A
  natural u := by
    apply P.level_ext Q
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, levelMap_value,
      injection, Category.assoc, injection, levelMap_value]
  unit := by
    apply (ModuleCat.mono_iff_injective (Q.value A emptyI).hom).mp inferInstance
    rw [← ModuleCat.comp_apply, levelMap_value, P.unit_value, Q.unit_value]
  mul := P.levelMap_mul Q A

private theorem algebraMap_inv (A : CommAlgCat.{0} Sh) :
    P.algebraMap Q A ≫ Q.algebraMap P A = 𝟙 _ := by
  apply ChainAlgebra.Hom.ext
  funext I
  change P.levelMap Q A I ≫ Q.levelMap P A I = 𝟙 _
  apply P.level_ext P
  rw [HomologicalComplex.comp_f, Category.assoc, levelMap_value, levelMap_value,
    HomologicalComplex.id_f, Category.id_comp]

/-- The degree-zero identifications determine an isomorphism of discrete embeddings.
It respects every injection and every external product, including opposite nonzero degrees. -/
private def embedIso : P.embed ≅ Q.embed := by
  refine NatIso.ofComponents (fun A => ⟨P.algebraMap Q A, Q.algebraMap P A,
    P.algebraMap_inv Q A, Q.algebraMap_inv P A⟩) ?_
  intro A B f
  apply ChainAlgebra.Hom.ext
  funext I
  change (P.embed.map f).app I ≫ P.levelMap Q B I = P.levelMap Q A I ≫ (Q.embed.map f).app I
  apply P.level_ext Q
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, levelMap_value,
    map_value, Category.assoc, map_value, ← Category.assoc, levelMap_value]

end Discrete

/-- Any such diagram agrees with restriction before the discrete embedding. -/
public def discreteIso (D : Discrete) :
    (Coeff) ⋙ (RelativeAlgebra.discrete Habiro).embed ≅ D.embed :=
  let P := RelativeAlgebra.discrete Habiro
  Discrete.embedIso
    { embed := (Coeff) ⋙ P.embed
      zero_off := fun A => P.zero_off ((Coeff).obj A)
      value := fun A => P.value ((Coeff).obj A)
      injection := fun A {_ _} u => P.injection ((Coeff).obj A) u
      map_value := fun f => P.map_value ((Coeff).map f)
      unit_value := fun A => P.unit_value ((Coeff).obj A)
      mul_value := fun A => P.mul_value ((Coeff).obj A) } D

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Totals
