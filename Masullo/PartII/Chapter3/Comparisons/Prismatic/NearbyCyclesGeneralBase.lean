module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralComparison
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Formal morphisms over a change of prism
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

open scoped TensorProduct

section Quotient

variable {T A : Type u} [CommRing T] [CommRing A] [Algebra T A]

private theorem mapped_quotient (I : Ideal T) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap T A)))))
      (Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap (I.map (algebraMap T A)) (algebraMap T A) Ideal.le_comap_map)))
      (Spec.map (CommRingCat.ofHom (algebraMap T A)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  apply isPullback_SpecMap_of_isPushout
  let e : (A ⊗[T] (T ⧸ I)) ≃+* (A ⧸ I.map (algebraMap T A)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm.toRingEquiv
  refine (CommRingCat.isPushout_tensorProduct T A (T ⧸ I)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) e.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · ext a
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm (a ⊗ₜ[T] 1) = _
    rw [← map_one (Ideal.Quotient.mk I),
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, one_smul]
    rfl
  · ext r
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).symm
      (1 ⊗ₜ[T] Ideal.Quotient.mk I r) = _
    simp [Algebra.algebraMap_eq_smul_one]


private theorem quotient_square (I : Ideal T) (J : Ideal A) (e : I.map (algebraMap T A) = J) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J (algebraMap T A)
        (Ideal.map_le_iff_le_comap.mp e.le))))
      (Spec.map (CommRingCat.ofHom (algebraMap T A)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  subst J
  exact mapped_quotient I

end Quotient

theorem residue_square (n : ℕ) :
    IsPullback (baseMap Q n) (baseChangeLevel a n)
      (Spec.map (CommRingCat.ofHom (residueMap a))) (baseMap P n) := by
  let := (residueMap a).toAlgebra
  exact quotient_square (Ideal.span {(p : R)} ^ (n + 1))
    (Ideal.span {(p : S)} ^ (n + 1))
    (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast])

theorem step_square (n : ℕ) : IsPullback (baseStep Q n) (baseChangeLevel a n)
    (baseChangeLevel a (n + 1)) (baseStep P n) := by
  apply IsPullback.of_right _ (baseChangeLevel_step a n) (residue_square a (n + 1))
  rw [baseStep_comp, baseStep_comp]
  exact residue_square a n

/-- Regard a formal target over the new prism as a target over the original prism. -/
@[expose] def forgetBase : PadicFormalTarget Q ⥤ PadicFormalTarget P where
  obj Y :=
    { level := Y.level
      step := Y.step
      proj := fun n => Y.proj n ≫ baseChangeLevel a n
      cartesian := fun n => (Y.cartesian n).paste_vert (step_square a n) }
  map g :=
    { app := g.app
      «over» := fun n => by rw [← assoc, g.over]
      naturality := g.naturality }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection from the actual base changed formal target. -/
@[expose] def projection (X : PadicFormalTarget P) :
    (forgetBase a).obj (bc a X) ⟶ X where
  app := bcFst a X
  «over» := bcFst_proj a X
  naturality n := bcFst_step a X n

/-- Identity base change, without inserting a fibre product. -/
@[expose] def same (X : PadicFormalTarget P) : (forgetBase (𝟙 P)).obj X ⟶ X where
  app n := 𝟙 (X.level n)
  «over» n := by
    have h : baseChangeLevel (𝟙 P) n = 𝟙 _ := by
      unfold baseChangeLevel
      refine Eq.trans ?_ (Spec.map_id _)
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact congrArg (Ideal.Quotient.mk (Ideal.span {(p : R)} ^ (n + 1)))
        (congrArg (Ideal.Quotient.mk P.obj.prism.ideal) (TauCeti.Prism.Hom.id_apply P.obj.prism x))
    change 𝟙 (X.level n) ≫ X.proj n = X.proj n ≫ baseChangeLevel (𝟙 P) n
    rw [h, id_comp, comp_id]
  naturality n := (comp_id _).trans (id_comp _).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
