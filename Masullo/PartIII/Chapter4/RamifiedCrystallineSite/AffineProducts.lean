module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Algebra.Homology.DerivedCategory.QuasiIsoMapOfRightDerivedVanishing
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Homology.DerivedCategory.InverseSystem.KInjectiveTowerCocone

/-! Complete III.4.2.3.4, p. 319. Testing the derived product comparison
on resolutions which compute sections on all affine étale charts. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory Limits Opposite AlgebraicGeometry

section Detection

private theorem sheaf_quasiIso {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    {R : Type 1} [CommRing R] [HasSheafify J (ModuleCat.{1} R)]
    {K L : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ} (f : K ⟶ L)
    (h : QuasiIso (((sheafToPresheaf J (ModuleCat.{1} R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f)) : QuasiIso f := by
  let A := ModuleCat.{1} R
  let e := NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction J A).counit)
    (ComplexShape.up ℤ)
  have h' := HomologicalComplex.quasiIso_map_of_preservesHomology _
    (presheafToSheaf J A) (hφ := h)
  have he := e.hom.naturality f
  rw [← quasiIso_iff_comp_left (e.hom.app K) f]
  exact he ▸ (quasiIso_iff_comp_right _ (e.hom.app L)).mpr h'

/-- A map of complexes is a quasi-isomorphism if it is so on each affine étale chart. -/
theorem affine_quasiIso {R : Type 1} [CommRing R] {S : Scheme.{0}}
    {K L : CochainComplex (Sheaf S.smallEtaleTopology (ModuleCat.{1} R)) ℤ}
    (f : K ⟶ L) (h : ∀ U : S.AffineEtale, QuasiIso
      (((sheafToPresheaf S.smallEtaleTopology (ModuleCat.{1} R) ⋙
        (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec S).obj U))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f)) : QuasiIso f := by
  let A := ModuleCat.{1} R
  let J := Scheme.AffineEtale.topology S
  let P := (Scheme.AffineEtale.Spec S).sheafPushforwardContinuous A J S.smallEtaleTopology
  have : P.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _
  have : HasSheafify J A := by infer_instance
  have : P.Additive := ⟨rfl⟩
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f P).mp
  apply sheaf_quasiIso J
  exact (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun U ↦ h U.unop

end Detection

section Product

private theorem pi_quasiIso {A : Type*} [Category* A] [Abelian A] [HasProductsOfShape ℕ A]
    {R : Type 1} [CommRing R] (G : A ⥤ ModuleCat.{1} R) [G.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) G] {X Y : ℕ → CochainComplex A ℤ} (f : ∀ n, X n ⟶ Y n)
    (h : ∀ n, QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (f n))) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (Limits.Pi.map f)) := by
  let E := G.mapHomologicalComplex (ComplexShape.up ℤ)
  have hp := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{1} R) (I := ℕ)
  let u : Discrete.functor X ⟶ Discrete.functor Y := Discrete.natTrans fun j ↦ f j.as
  exact hp.condition _ _ _ _ (isLimitOfPreserves E (limit.isLimit (Discrete.functor X)))
    (isLimitOfPreserves E (limit.isLimit (Discrete.functor Y)))
    (Functor.whiskerRight u E) (fun j ↦ h j.as)
    (E.map (Limits.Pi.map f)) (fun j ↦ (E.map_comp _ _).symm.trans (congrArg E.map
      (Limits.Pi.map_π f j.as)) |>.trans (E.map_comp _ _))

private theorem pi_localize {A : Type*} [Category* A] [Abelian A] [HasProductsOfShape ℕ A]
    [HasDerivedCategory A] {X Y : ℕ → CochainComplex A ℤ} (f : ∀ n, X n ⟶ Y n)
    [HasProductsOfShape ℕ (DerivedCategory A)] (h : ∀ n, QuasiIso (f n))
    (hY : ∀ n, (Y n).IsKInjective) (hp : QuasiIso (Limits.Pi.map f)) :
    IsIso (piComparison DerivedCategory.Q X) := by
  have := Stacks.InverseSystem.isIso_piComparison_Q_of_isKInjective Y hY
  have he := Stacks.DerivedProducts.piComparison_naturality DerivedCategory.Q X Y f
  have : ∀ n, IsIso (DerivedCategory.Q.map (f n)) := fun n ↦
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h n)
  exact IsIso.of_isIso_fac_right he

private theorem acyclic_extend {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
    {R : Type 1} [CommRing R] (G : A ⥤ ModuleCat.{1} R) [G.Additive]
    (K : CochainComplex A ℕ)
    (h : ∀ i p : ℕ, IsZero ((G.rightDerived (p+1)).obj (K.X i))) :
    ∀ i p, 0 < p → IsZero ((G.rightDerived p).obj
      ((K.extend ComplexShape.embeddingUpNat).X i)) := by
  rintro i (_ | p) hp
  · exact False.elim (Nat.lt_irrefl 0 hp)
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ a, e.f a = i
  · obtain ⟨a, ha⟩ := hi
    exact (h a p).of_iso ((G.rightDerived (p+1)).mapIso (K.extendXIso e ha))
  · have := (K.isZero_extend_X e i (not_exists.mp hi)).injective
    exact G.isZero_rightDerived_obj_injective_succ _ _

end Product

section AffineProducts

variable {R : Type 1} [CommRing R] {S : Scheme.{0}}
local notation "A" => Sheaf S.smallEtaleTopology (ModuleCat R : Type 2)

/-- Paper: Complete III.4.2.3.4, p. 319. If each sheaf in each complex
has no higher cohomology on the affine étale charts, the product of the
complexes extended by zero represents their product after localization. -/
theorem affine_product_comparison [EnoughInjectives A] [HasDerivedCategory A]
    [HasProductsOfShape ℕ (DerivedCategory A)] (K : ℕ → CochainComplex A ℕ)
    (h : ∀ n i (U : S.AffineEtale) (p : ℕ),
      let ev (V : S.AffineEtale) := sheafToPresheaf S.smallEtaleTopology (ModuleCat.{1} R) ⋙
        (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec S).obj V))
      IsZero (((ev U).rightDerived (p+1)).obj ((K n).X i))) :
    IsIso (piComparison DerivedCategory.Q (fun n ↦ (K n).extend ComplexShape.embeddingUpNat)) := by
  let ev (V : S.AffineEtale) := sheafToPresheaf S.smallEtaleTopology (ModuleCat.{1} R) ⋙
    (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec S).obj V))
  let X (n : ℕ) : CochainComplex A ℤ := (K n).extend ComplexShape.embeddingUpNat
  have hX (n) : (X n).IsStrictlyGE 0 := inferInstance
  choose Y f hf hI hY using fun n ↦
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (X n) 0
  have hK (n) : (Y n).IsKInjective := by
    have := hI n
    exact CochainComplex.isKInjective_of_injective (Y n) 0
  apply pi_localize f hf hK
  apply affine_quasiIso
  intro U
  apply pi_quasiIso (ev U)
  intro n
  refine (ev U).quasiIso_mapHomologicalComplex_of_isZero_rightDerived (f n)
    ⟨0, hX n⟩ ⟨0, hY n⟩ (acyclic_extend (ev U) (K n) (fun i ↦ h n i U)) ?_
  rintro i (_ | p) hp
  · exact False.elim (Nat.lt_irrefl 0 hp)
  have := hI n i
  exact (ev U).isZero_rightDerived_obj_injective_succ _ _

end AffineProducts

end Masullo.ADIII
