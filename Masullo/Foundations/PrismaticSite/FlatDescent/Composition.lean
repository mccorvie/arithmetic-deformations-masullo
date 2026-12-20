module

public import Masullo.Foundations.PrismaticSite.Basic
import Masullo.Foundations.PrismaticSite.FlatDescent.Composition_Imports

/-!
# Composition and identities of faithfully flat maps of bounded prisms

Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Lemma 3.5 and Corollary 3.12.

Faithfully flat morphisms of bounded prisms (as defined in `Masullo.Foundations.PrismaticSite.Basic`)
contain all identities and are closed under composition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory

universe u

section Composition

open RingTheory.TorIndependence

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- When `J = IB`, complete faithful flatness amounts to Tor independence of `B` and `A/I`
and faithful flatness of the induced map `A/I → B/J`. -/
private theorem completelyFaithfullyFlat_iff (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map f = J) :
    IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) ↔
      (letI := f.toAlgebra; TorIndependent A B (A ⧸ I)) ∧
        (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)).FaithfullyFlat := by
  subst J
  let := f.toAlgebra
  change IsCompletelyFaithfullyFlatModule A I (ModuleCat.of A B) ↔
    TorIndependent A B (A ⧸ I) ∧
      (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B))).FaithfullyFlat
  rw [torIndependent_iff_isZero_tor, RingHom.faithfullyFlat_algebraMap_iff]
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  constructor
  · rintro ⟨⟨ht, _⟩, hf⟩
    exact ⟨ht, Module.FaithfullyFlat.of_linearEquiv _ _ e⟩
  · rintro ⟨ht, hf⟩
    have hff := Module.FaithfullyFlat.of_linearEquiv _ _ e.symm
    exact ⟨⟨ht, hff.toFlat⟩, hff⟩

/-- Complete faithful flatness composes when the second ideal is extended from the first. -/
private theorem completelyFaithfullyFlat_comp (f : A →+* B) (g : B →+* C)
    {I : Ideal A} {J : Ideal B} (h : I.map f = J)
    (hf : IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)))
    (hg : IsCompletelyFaithfullyFlatModule B J
      ((ModuleCat.restrictScalars g).obj (ModuleCat.of C C))) :
    IsCompletelyFaithfullyFlatModule A I
      ((ModuleCat.restrictScalars (g.comp f)).obj (ModuleCat.of C C)) := by
  subst J
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨htf, hff⟩ := (completelyFaithfullyFlat_iff f rfl).mp hf
  obtain ⟨htg, hfg⟩ := (completelyFaithfullyFlat_iff g (Ideal.map_map (I := I) f g)).mp hg
  apply (completelyFaithfullyFlat_iff (g.comp f) rfl).mpr
  constructor
  · -- Identify the base change B ⊗[A] (A ⧸ I) with B ⧸ IB in the Tor comparison.
    refine torIndependent_of_torIndependent_tensorProduct htf ?_
    rw [torIndependent_iff_isZero_tor] at htg ⊢
    intro n hn
    let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.toModuleIso
    exact (htg n hn).of_iso (((Tor (ModuleCat B) n).obj (ModuleCat.of B C)).mapIso e.symm)
  · convert RingHom.FaithfullyFlat.stableUnderComposition _ _ hff hfg using 1
    ext x
    rfl

end Composition

variable {p : ℕ} [Fact p.Prime]

/-- Paper: BS Corollary 3.12, p. 33. The identity morphism of a bounded prism is faithfully flat. -/
theorem isFaithfullyFlat_id (A : BP.{u} p) :
    IsFaithfullyFlat (𝟙 A : A ⟶ A).hom := by
  unfold IsFaithfullyFlat
  erw [TauCeti.PrismCat.id_toRingHom A.obj]
  exact isCompletelyFaithfullyFlatModule_of_faithfullyFlat (ModuleCat.of A.obj A.obj)

/-- Paper: BS Corollary 3.12, p. 33 (using Lemma 3.5, p. 29). The composite of two faithfully flat
morphisms of bounded prisms is faithfully flat. -/
theorem isFaithfullyFlat_comp {A B C : BP.{u} p} (a : A ⟶ B) (b : B ⟶ C)
    (ha : IsFaithfullyFlat a.hom) (hb : IsFaithfullyFlat b.hom) :
    IsFaithfullyFlat (a ≫ b).hom := by
  unfold IsFaithfullyFlat
  erw [TauCeti.PrismCat.comp_toRingHom a.hom b.hom]
  refine completelyFaithfullyFlat_comp a.hom.toRingHom b.hom.toRingHom ?_ ha hb
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, a.hom.map_ideal_eq]

end Masullo.Foundations.PrismaticSite

end
end
