module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermChart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtaleNormal

/-!
# Finite étale base change with a prescribed point
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)

open TensorProduct

section Tensor

variable {R S B Ω V : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing Ω] [CommRing V]

private theorem tensor_point (b : R →+* B) (hb : b.Finite) (het : b.Etale) (i : R →+* S)
    (x : S →+* Ω) (y : B →+* Ω) (h : y.comp b = x.comp i) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T),
      Module.Finite S T ∧ Algebra.Etale S T ∧ ∃ (j : B →+* T) (z : T →+* Ω),
        j.comp b = (algebraMap S T).comp i ∧ z.comp (algebraMap S T) = x ∧ z.comp j = y := by
  let algB : Algebra R B := b.toAlgebra
  let algS : Algebra R S := i.toAlgebra
  let algΩ : Algebra R Ω := (x.comp i).toAlgebra
  have : Module.Finite R B := hb
  have : Algebra.Etale R B := het
  let f : S →ₐ[R] Ω := { x with commutes' := fun _ ↦ rfl }
  let g : B →ₐ[R] Ω := { y with commutes' := RingHom.congr_fun h }
  let z := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  let j : B →ₐ[R] S ⊗[R] B := Algebra.TensorProduct.includeRight
  refine ⟨S ⊗[R] B, inferInstance, inferInstance, inferInstance, inferInstance,
    j.toRingHom, z.toRingHom, ?_, ?_, ?_⟩
  · exact Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft f g
      (fun _ _ ↦ Commute.all _ _))
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' f g
      (fun _ _ ↦ Commute.all _ _))

end Tensor

variable {W D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [TauCeti.IsCell p W] [TauCeti.IsCell p D] {X Y Z : PadicFormalTarget P}
variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation:max "loc" R:arg => Localization.Away (p : R)
local notation:max "ιp" R:arg => algebraMap R (loc R)

theorem finite_comp {f : A ⟶ B} {g : B ⟶ C}
    (hf : FiniteEtaleChart (P := P) f) (hg : FiniteEtaleChart (P := P) g) :
    FiniteEtaleChart (P := P) (f ≫ g) := by
  refine ⟨hg.1, RingHom.IsIntegral.trans _ _ hf.2.1 hg.2.1, invertMap p (f ≫ g).hom.toRingHom, invert_alg _, ?_⟩
  change (invertMap p (g.hom.toRingHom.comp f.hom.toRingHom)).Finite ∧
    (invertMap p (g.hom.toRingHom.comp f.hom.toRingHom)).Etale
  rw [invert_comp]
  exact ⟨(finite_generic hg).1.comp (finite_generic hf).1,
    RingHom.Etale.stableUnderComposition _ _ (finite_generic hf).2 (finite_generic hg).2⟩

theorem integral_chart {f : A ⟶ B} (hf : FiniteEtaleChart (P := P) f)
    (x : A ⟶ C) (hc : PlusRing p C) (b : loc B →+* loc C)
    (hb : b.comp (invertMap p f.hom.toRingHom) = invertMap p x.hom.toRingHom) :
    ∃ y : B ⟶ C, f ≫ y = x ∧ invertMap p y.hom.toRingHom = b := by
  obtain ⟨z, hz, he⟩ := integral_lift _ hf.2.1 x.hom.toRingHom hc.2.2 b hb
  obtain ⟨y, hy, e⟩ := factor_hom f x z hz
  exact ⟨y, e, by rw [hy, he]⟩

theorem finite_change {f : A ⟶ B} (hf : FiniteEtaleChart (P := P) f)
    (hc : PlusRing p C) (i : A ⟶ C) (x : C ⟶ W) (y : B ⟶ W) (h : f ≫ y = i ≫ x) :
    ∃ (E : CommAlgCat.{u} k) (g : C ⟶ E) (j : B ⟶ E) (z : E ⟶ W),
      FiniteEtaleChart (P := P) g ∧ f ≫ j = i ≫ g ∧ g ≫ z = x ∧ j ≫ z = y := by
  obtain ⟨h1, h2⟩ := finite_generic hf
  have he : (invertMap p y.hom.toRingHom).comp (invertMap p f.hom.toRingHom) =
      (invertMap p x.hom.toRingHom).comp (invertMap p i.hom.toRingHom) := by
    rw [← invert_comp, ← invert_comp]
    exact congrArg (fun t => invertMap p t.hom.toRingHom) h
  obtain ⟨R, c, a, fin, et, l, t, hl, ht, hy⟩ := tensor_point _ h1 h2 _ _ _ he
  obtain ⟨E, g, e, hg, he⟩ := exists_finiteEtaleChart (P := P) hc R
  have ej : (e.symm.toRingHom.comp l).comp (invertMap p f.hom.toRingHom) =
      invertMap p (i ≫ g).hom.toRingHom := by
    rw [RingHom.comp_assoc, hl, ← he, ← RingHom.comp_assoc,
      ← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.id_comp]
    exact (invert_comp p g.hom.toRingHom i.hom.toRingHom).symm
  obtain ⟨j, hj, hj1⟩ := integral_chart hf (i ≫ g) hg.1 _ ej
  obtain ⟨z, hz, hz1⟩ := integral_chart hg x (cell_plus p W) (t.comp e.toRingHom)
    (by rw [RingHom.comp_assoc, he, ht])
  refine ⟨E, g, j, z, hg, hj, hz, CommAlgCat.hom_ext (AlgHom.ext
    (RingHom.congr_fun (invert_ext (cell_plus p W).2.1 ?_)))⟩
  change invertMap p (z.hom.toRingHom.comp j.hom.toRingHom) = _
  rw [invert_comp, hz1, hj1, RingHom.comp_assoc, ← RingHom.comp_assoc l,
    RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.id_comp, hy]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
