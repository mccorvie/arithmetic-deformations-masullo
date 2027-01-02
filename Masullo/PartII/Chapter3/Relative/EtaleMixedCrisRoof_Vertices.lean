module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Edges
public import Masullo.GeneralBases.Sec3Presentation

/-!
# The two crystalline resolution edges are quasi-isomorphisms on each window
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}
variable {J : Type u} [PartialOrder J]

attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "upN" => ComplexShape.up ℕ

local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable (I : InjectiveResolution (structureSheaf g U))

variable (W : Window g U)

private theorem edge_congr {P : Idx ⥤ (ModuleCat.{u+1} A)} {Q : CochainComplex (Idx ⥤ (ModuleCat.{u+1} A)) ℕ}
    {a b : P ⟶ Q.X 0} (h : a = b) {ha : a ≫ Q.d 0 1 = 0} {hb : b ≫ Q.d 0 1 = 0} :
    coefficientEdge P Q a ha = coefficientEdge P Q b hb := by subst b; rfl

theorem coefficient_local (T : Idx ⥤ (AffineCris W.base)ᵒᵖ) :
    (coefficient I).app (T ⋙ W.embed.op) = ordinaryEdge T (W.resolution I) := by
  unfold ordinaryEdge
  refine edge_congr ?_ (ha := coefficient_zero I _)
  exact congrArg (evaluate T).map (W.resolution_zero I).symm

namespace Atlas

variable (D : Atlas g U J) (j : J)

theorem restriction_local (T : Idx ⥤ (AffineCris (D.atOpen j).base)ᵒᵖ)
    (h : ∀ i, j ≤ D.label.obj ((T ⋙ (D.atOpen j).embed.op).obj i)) :
    D.restrictTo I j _ h = ((Functor.const Idx).mapHomologicalComplex upN).map
      (D.chartIso I j).hom ≫ restriction T ((D.atOpen j).resolution I) := by
  apply HomologicalComplex.hom_ext
  intro p
  apply NatTrans.ext
  funext i
  have a := (exists_restriction T ((D.atOpen j).resolution I)).choose_spec p i
  exact (D.atIso_π (I.cocomplex.X p) j (T.obj i)).symm.trans
    (congrArg ((D.atIso (I.cocomplex.X p) j).hom ≫ ·) a.symm)

theorem sections_local (T : Idx ⥤ (AffineCris (D.atOpen j).base)ᵒᵖ)
    (h : ∀ i, j ≤ D.label.obj ((T ⋙ (D.atOpen j).embed.op).obj i)) :
    sectionEdge _ _ (D.restrictTo I j _ h) =
      (D.chartIso I j).hom ≫ sectionEdge _ _ (restriction T ((D.atOpen j).resolution I)) := by
  have e := sectionEdge_natural (D.restrictTo I j _ h) (restriction T ((D.atOpen j).resolution I))
    (D.chartIso I j).hom (𝟙 _) ((Category.comp_id _).trans (D.restriction_local I j T h))
  erw [(totalAlexander (ModuleCat.{u+1} A)).map_id, Category.comp_id] at e
  exact e

/-- A diagram of affine thickenings is a presentation nerve over this window. -/
@[expose] def Presented (T : Idx ⥤ (Object g U)ᵒᵖ) : Prop :=
  ∃ (_ : Algebra.FiniteType A (D.atOpen j).base.R)
    (P : CrystalPresentation (D.atOpen j).base),
    T = nerve _ P.π P.surjective ⋙ (D.atOpen j).embed.op

/-- Paper: GB Proposition 5.2.1, p. 28. The composite through a common
sheaf resolution computes the sections on each intersection. -/
theorem both_edges (T : Idx ⥤ (Object g U)ᵒᵖ)
    (h : ∀ i, j ≤ D.label.obj (T.obj i)) (ht : D.Presented j T) :
    QuasiIso ((coefficient I).app T) ∧ QuasiIso (sectionEdge _ _ (D.restrictTo I j T h)) := by
  obtain ⟨hft, P, rfl⟩ := ht
  let F := structureModule (D.atOpen j).base
  let L := (D.atOpen j).resolution I
  have hF := structure_isCrystal (D.atOpen j).base
  rw [coefficient_local, sections_local]
  have hc := ordinary_quasiIso P.π P.surjective F (fun _ _ t _ ↦ hF t)
    (crystal_vanishingLimOne _ _ _ hF) L
  have hs := restriction_quasiIso P.π P.surjective F (fun _ _ t _ ↦ hF t) L
  refine ⟨hc, ?_⟩
  exact quasiIso_comp _ _ (hφ' := hs)

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
