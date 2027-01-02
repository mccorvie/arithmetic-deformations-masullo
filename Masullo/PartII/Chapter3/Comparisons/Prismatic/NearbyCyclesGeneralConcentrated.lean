module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSoluble
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCover

/-!
# The common cover for the two calculations on perfect tests
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic LiftConstants ArcTopology

attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "F" => perfectResidue p R
local notation "D" => Coherent.coefficients p R e
local notation "φ" => Coherent.operation p R e



open HomologicalComplex

private theorem single_zero (U : AddCommGrpCat.{u}) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((cohom n).obj ((single _ (.up ℤ) 0).obj U)) :=
  (isZero_single_obj_homology (.up ℤ) 0 U n hn).of_iso
    ((DerivedCategory.homologyFunctorFactors _ _).app _)

private theorem single_mono (U : AddCommGrpCat.{u}) (m : ℕ)
    (hm : Mono (m • 𝟙 U)) (n : ℤ) :
    Mono ((cohom n).map (m • 𝟙 ((single _ (.up ℤ) 0).obj U))) := by
  by_cases hn : n = 0
  · subst n
    have h : Mono (((CochainComplex.singleFunctor _ 0) ⋙ cohom 0).map (m • 𝟙 U) ≫
        zeroIso.hom.app U) := by
      rw [zeroIso.hom.naturality]
      exact mono_comp _ (m • 𝟙 U)
    have e := mono_of_mono (((CochainComplex.singleFunctor _ 0) ⋙ cohom 0).map (m • 𝟙 U))
      (zeroIso.hom.app U)
    rw [Functor.comp_map, Functor.map_nsmul, CategoryTheory.Functor.map_id] at e
    exact e
  · exact ⟨fun _ _ _ => (single_zero U n hn).eq_of_tgt _ _⟩

theorem reduced_zero (U : AddCommGrpCat.{u}) (m : ℕ)
    (hm : Mono (m • 𝟙 U)) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((cohom n).obj ((red m).obj U)) := by
  let f := m • 𝟙 ((single _ (.up ℤ) 0).obj U)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have h₁ : Mono ((DerivedCategory.homologyFunctor _ (n + 1)).map (DerivedCategory.Q.map f)) :=
    single_mono U m hm (n + 1)
  let g := (cohom n).map (CochainComplex.mappingCone.inr f)
  have hg : Epi g := by
    apply (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ ht n (n + 1)).mpr
    exact (cancel_mono (DerivedCategory.Q.map f |> (DerivedCategory.homologyFunctor _ (n + 1)).map)).mp
      ((DerivedCategory.HomologySequence.δ_comp _ ht n (n + 1)).trans zero_comp.symm)
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi g).mp ((single_zero U n hn).eq_of_src _ _)

/-- A single marked arc cover gives both exactness of the residue
sequence and absolute integral closedness of the punctured ring.
For empty punctured spectrum the identity cover suffices. -/
theorem common_cover (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫) :
    ∃ (Y : 𝒫) (f : X ⟶ Y), IsArcAt p.val ((F).map f).hom ∧
      (residueSequence p (laurentRing e Y)).ShortExact ∧
      _root_.IsAbsolutelyIntegrallyClosed ((Big.punctured p.val).obj ((F).obj Y)) := by
  suffices h : ∃ (Y : 𝒫) (f : X ⟶ Y), IsArcAt p.val ((F).map f).hom ∧
      (residueSequence p (laurentRing e Y)).ShortExact ∧
      _root_.IsAbsolutelyIntegrallyClosed (Localization.Away (p.val : (F).obj Y)) by
    obtain ⟨Y, f, hf, hy, hY⟩ := h
    have : IsAdicComplete (Ideal.span {(p.val : (F).obj Y)}) ((F).obj Y) := (Sharp.test he Y).complete
    obtain ⟨w, _⟩ := Big.punctured_complete p.val ((F).obj Y)
    exact ⟨Y, f, hf, hy, isAbsolutelyIntegrallyClosed_of_surjective w.toRingHom w.surjective hY⟩
  cases subsingleton_or_nontrivial (Localization.Away (p.val : (F).obj X)) with
  | inl h =>
    have := empty_tilt P he X
    refine ⟨X, 𝟙 X, ?_, (residue_shortExact_iff _ _).mpr (fun _ => ⟨0, Subsingleton.elim _ _⟩),
      isAbsolutelyIntegrallyClosed_of_exists_root (fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩)⟩
    rw [CategoryTheory.Functor.map_id]
    exact IsArcAt.equiv p.val (RingEquiv.refl ((F).obj X))
  | inr h =>
    obtain ⟨Y, f, hf, hY, _⟩ := LiftConstants.refine_test P he hp X
    exact ⟨Y, f, hf, exact_of_closed he Y hY, Acyclic.away_aic hY _⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
