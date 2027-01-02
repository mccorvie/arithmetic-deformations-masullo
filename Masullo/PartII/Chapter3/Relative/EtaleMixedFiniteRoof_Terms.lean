module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Total

/-!
# The coinduced terms and change of coefficients
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

variable (X : J ⥤ ModuleCat.{u} R)

/-- A term represented by a coinduced diagram on flat modules. -/
@[expose] def ProductTerm : Prop :=
  ∃ M : J → ModuleCat.{u} R, (∀ i, Module.Flat R (M i)) ∧ Nonempty (X ≅ gather M)

theorem productTerm_zero (hz : IsZero X) : ProductTerm X := by
  have e := (cofree J R).map_isZero hz
  refine ⟨X.obj, fun i ↦ ?_, ⟨hz.iso e⟩⟩
  have := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff X).mp hz i)
  exact Module.Flat.of_retract (0 : X.obj i →ₗ[R] R) 0 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

variable {X} [Finite J]

theorem ProductTerm.flat (h : ProductTerm X) (i : J) : Module.Flat R (X.obj i) := by
  obtain ⟨M, hf, ⟨e⟩⟩ := h
  exact flat_iso (e.app i) (gather_flat M hf i)

theorem ProductTerm.flat_limit (h : ProductTerm X) :
    Module.Flat R (limit X : ModuleCat.{u} R) := by
  obtain ⟨M, hf, ⟨e⟩⟩ := h
  exact flat_iso (lim.mapIso e) (limit_flat M hf)

theorem ProductTerm.acyclic (h : ProductTerm X) :
    (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic X := by
  obtain ⟨M, _, ⟨e⟩⟩ := h
  exact (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic.prop_of_iso e.symm
    (gather_acyclic M)

variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive]

theorem ProductTerm.map_acyclic (h : ProductTerm X) :
    (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic (X ⋙ F) := by
  obtain ⟨M, _, ⟨e⟩⟩ := h
  exact (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic.prop_of_iso
    (((Functor.whiskeringRight _ _ _).obj F).mapIso e.symm) (gather_map_acyclic M F)

theorem ProductTerm.preserved (h : ProductTerm X) : PreservesLimit X F := by
  obtain ⟨M, _, ⟨e⟩⟩ := h
  have := preserves_gather M F
  exact preservesLimit_of_iso_diagram F e.symm

attribute [local instance] AffineCris.cochainSigns

/-- Each term of the resolution is coinduced from flat modules. -/
theorem total_productTerm (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)
    (h : ∀ n i, Module.Flat R ((K.X n).obj i)) (n : ℕ) :
    ProductTerm (((double K).total (.up ℕ)).X n) :=
  ⟨(∐ factors K n : J ⥤ ModuleCat.{u} R).obj, factors_flat K h n, ⟨totalIso K n⟩⟩

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
