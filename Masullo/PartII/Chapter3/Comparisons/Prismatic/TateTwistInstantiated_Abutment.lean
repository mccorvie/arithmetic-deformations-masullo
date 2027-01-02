module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Sequence

/-!
# One spectral sequence with several forms of the abutment

Complete, Proposition II.3.8.3.2, p. 210. The abutment of the twisted Hodge–Tate spectral sequence is
written in several ways. We record that an isomorphism of abutments carries the filtration of one to a
filtration of the other, with the same spectral sequence.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.ADIV.PrimeComparison.HodgeTateChart

attribute [local instance] HasDerivedCategory.standard

universe s t

section Module

variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- A linear equivalence carries the subquotients of a filtration to those of its image. -/
private def gradedMap (g : M ≃ₗ[R] M') (P P' : Submodule R M) :
    (P ⧸ P'.comap P.subtype) ≃ₗ[R]
      (P.map g.toLinearMap ⧸ (P'.map g.toLinearMap).comap (P.map g.toLinearMap).subtype) :=
  Submodule.Quotient.equiv _ _ (g.submoduleMap P) (by
    ext ⟨y, x, hx, rfl⟩
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, hz, congrArg Subtype.val e⟩
    · rintro ⟨z, hz, e⟩
      have : z = x := g.injective e
      subst this
      exact ⟨⟨z, hx⟩, hz, rfl⟩)

end Module

variable {R : Type t} [CommRing R]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The spectral sequence `E` converges to the cohomology
of `T` with the decreasing filtrations `F d` on `H^d(T)`: the filtration is finite, and its graded pieces
are the terms of total degree `d` on every page from `d + 2` on. -/
@[expose] def AbutsWith (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{s} R))
    (T : DerivedCategory (ModuleCat.{s} R))
    (F : ∀ d : ℕ, ℕ → Submodule R ((homologyFunctor (ModuleCat.{s} R) d).obj T)) : Prop :=
  ∀ d : ℕ, Antitone (F d) ∧ F d 0 = ⊤ ∧ F d (d + 1) = ⊥ ∧
    ∀ i j : ℕ, i + j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
      Nonempty ((E.page r (by omega)).X (i, j) ≅
        ModuleCat.of R (F d i ⧸ (F d (i + 1)).comap (F d i).subtype))

/-- The image of a filtration of the cohomology of `T` under an isomorphism `T ≅ T'`. -/
@[expose] def mapFiltration {T T' : DerivedCategory (ModuleCat.{s} R)} (e : T ≅ T')
    (F : ∀ d : ℕ, ℕ → Submodule R ((homologyFunctor (ModuleCat.{s} R) d).obj T)) (d i : ℕ) :
    Submodule R ((homologyFunctor (ModuleCat.{s} R) d).obj T') :=
  (F d i).map ((homologyFunctor (ModuleCat.{s} R) d).mapIso e).toLinearEquiv.toLinearMap

/-- An isomorphism of abutments carries one convergence to the other. -/
theorem AbutsWith.map {E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{s} R)}
    {T T' : DerivedCategory (ModuleCat.{s} R)}
    {F : ∀ d : ℕ, ℕ → Submodule R ((homologyFunctor (ModuleCat.{s} R) d).obj T)}
    (h : AbutsWith E T F) (e : T ≅ T') : AbutsWith E T' (mapFiltration e F) := by
  intro d
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h d
  let g := ((homologyFunctor (ModuleCat.{s} R) d).mapIso e).toLinearEquiv
  refine ⟨fun i j hij => Submodule.map_mono (h₁ hij), ?_, ?_, fun i j hij r hr => ?_⟩
  · exact (congrArg (Submodule.map g.toLinearMap) h₂).trans
      ((Submodule.map_top _).trans (LinearEquiv.range g))
  · exact (congrArg (Submodule.map g.toLinearMap) h₃).trans (Submodule.map_bot _)
  · obtain ⟨t⟩ := h₄ i j hij r hr
    exact ⟨t ≪≫ (gradedMap g (F d i) (F d (i + 1))).toModuleIso⟩

variable {A : Type*} [Category* A] [Abelian A]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. A Hodge–Tate spectral sequence, with its filtration of
the abutment named. -/
theorem exists_abutsWith {P : DerivedCategory A ⥤ DerivedCategory (ModuleCat.{s} R)} {W : ℕ → A}
    {T : DerivedCategory (ModuleCat.{s} R)} (h : HasHodgeTateSequence P W T) :
    ∃ (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{s} R))
      (F : ∀ d : ℕ, ℕ → Submodule R ((homologyFunctor (ModuleCat.{s} R) d).obj T)),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅
        (homologyFunctor _ i).obj (P.obj ((singleFunctor A 0).obj (W j))))) ∧ AbutsWith E T F := by
  obtain ⟨E, h₁, h₂⟩ := h
  choose F hF using h₂
  exact ⟨E, F, h₁, hF⟩

end Masullo.ADIV.TateTwist
