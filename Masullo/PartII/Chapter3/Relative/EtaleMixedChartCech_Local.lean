module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Coinduction
public import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.RingTheory.LocalProperties.Exactness
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-!
# Locality of acyclicity over a finite diagram

Higher limits vanish if they do so after localization at every maximal
ideal. Coinduction gives one embedding suited to all localizations. Exactness
of the ordinary limits of a short exact sequence can then be checked locally.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {R : Type u} [CommRing R] {J : Type u} [SmallCategory J] [FinCategory J]

local notation "loc(" P ")" => ModuleCat.localizedModuleFunctor (Ideal.primeCompl P)
local notation "sections(" S ")" => (lim : (J ⥤ ModuleCat S) ⥤ ModuleCat S)

private theorem epi_local {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (h : ∀ (P : Ideal R) [P.IsMaximal], Epi ((loc(P)).map f)) : Epi f := by
  refine (ModuleCat.epi_iff_surjective f).mpr (surjective_of_isLocalized_maximal _
    (fun P _ ↦ M.localizedModuleMkLinearMap P.primeCompl) _
    (fun P _ ↦ N.localizedModuleMkLinearMap P.primeCompl) f.hom ?_)
  exact fun P _ ↦ (ModuleCat.epi_iff_surjective ((loc(P)).map f)).mp (h P)

/-- The ordinary augmentation is invertible if it is so at all closed points. -/
theorem iso_local {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (h : ∀ (P : Ideal R) [P.IsMaximal], IsIso ((loc(P)).map f)) : IsIso f := by
  refine (ConcreteCategory.isIso_iff_bijective f).mpr (bijective_of_isLocalized_maximal _
    (fun P _ ↦ M.localizedModuleMkLinearMap P.primeCompl) _
    (fun P _ ↦ N.localizedModuleMkLinearMap P.primeCompl) f.hom ?_)
  exact fun P _ ↦ (ConcreteCategory.isIso_iff_bijective _).mp (h P)

section Change

variable {S : Type u} [CommRing S]
  (U : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private theorem change_exact (T : ShortComplex (J ⥤ ModuleCat.{u} R)) (hT : T.ShortExact)
    (h₁ : (sections(S)).rightAcyclic (T.X₁ ⋙ U))
    (h₂ : (sections(S)).rightAcyclic (T.X₂ ⋙ U)) :
    (sections(S)).rightAcyclic (T.X₃ ⋙ U) ∧ Epi (U.map (lim.map T.g)) := by
  let V := (Functor.whiskeringRight J _ _).obj U
  have : PreservesFiniteLimits V :=
    ⟨fun _ _ _ ↦ whiskeringRight_preservesLimitsOfShape U⟩
  have : PreservesFiniteColimits V :=
    ⟨fun _ _ _ ↦ whiskeringRight_preservesColimitsOfShape U⟩
  obtain ⟨h₃, h⟩ := ((sections(S)).rightAcyclic_and_shortExact_map_of_shortExact (T.map V)
    (hT.map_of_exact V)).2.1 h₁ h₂
  exact ⟨h₃, (ShortComplex.shortExact_of_iso
    (T.mapNatIso (preservesLimitNatIso U).symm) h).epi_g⟩

/-- The factorization through the ordinary limit commutes with change of coefficients. -/
theorem lift_map {E : J ⥤ ModuleCat.{u} R} (c : Cone E) :
    U.map (limit.lift E c) ≫ (preservesLimitIso U E).hom =
      limit.lift (E ⋙ U) (U.mapCone c) := by
  refine limit.hom_ext fun j ↦ ?_
  rw [Category.assoc, preservesLimitIso_hom_π, ← U.map_comp, limit.lift_π, limit.lift_π]
  rfl

end Change

/-- Acyclicity of a finite diagram can be checked at the maximal ideals. -/
theorem acyclic_local (E : J ⥤ ModuleCat.{u} R)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      (sections(Localization P.primeCompl)).rightAcyclic (E ⋙ loc(P))) :
    (sections(R)).rightAcyclic E := by
  let T := (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R)
  refine T.le_rightAcyclic (fun M ↦ ∀ (P : Ideal R) [P.IsMaximal],
    (sections(Localization P.primeCompl)).rightAcyclic (M ⋙ loc(P))) ?_ ?_ E h
  · intro M
    obtain ⟨I, i, hi, hI⟩ := exists_embedding M
    exact ⟨I, fun P _ ↦ hI _ (loc(P)), i, hi⟩
  · intro L hL h₁ h₂
    have e (P : Ideal R) [P.IsMaximal] := change_exact (loc(P)) L hL (h₁ P) (h₂ P)
    obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono T).mp
      inferInstance L hL
    exact ⟨fun P _ ↦ (e P).1, { exact := he, mono_f := hm, epi_g := epi_local (T.map L.g) (fun P _ ↦ (e P).2) }⟩

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
