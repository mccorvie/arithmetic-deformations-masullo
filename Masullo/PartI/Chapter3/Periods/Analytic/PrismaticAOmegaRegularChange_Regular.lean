module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRegularChange_Extension
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods

/-!
# Regular lifts for enlarged frames

Paper: Complete I.3.5.3.1–2, pp. 102–104. The lifted algebra and its reduction stay fixed. Only the polynomial presentation and the equations change.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped Classical

open CategoryTheory Masullo.Complete.EInfinity.BEPeriods

variable {E : smoothZ.FullSubcategory}
    (F G : VerySmallFrame E.obj)

local notation "S" => Polynomial ℤ

theorem regular_enlargement (L : FrameLiftData F) (hFG : F.units ⊆ G.units) :
    Nonempty (FrameLiftData G) := by
  let i : Fin F.units.card → Fin G.units.card :=
    fun j => G.units.equivFin ⟨_, hFG (F.units.equivFin.symm j).property⟩
  have hi (j : Fin F.units.card) :
      (G.units.equivFin.symm (i j)).val = (F.units.equivFin.symm j).val :=
    congrArg Subtype.val (G.units.equivFin.symm_apply_apply _)
  have hinj : Function.Injective i := by
    intro x y h
    apply F.units.equivFin.symm.injective
    apply Subtype.ext
    rw [← hi, ← hi, h]
  let σ : L.lift → E.obj := fun z =>
    L.fibre (Ideal.Quotient.mk (Ideal.span {algebraMap S L.lift Masullo.ADII.h}) z)
  have hs : Function.Surjective σ := L.fibre.surjective.comp Ideal.Quotient.mk_surjective
  let v (j : Fin G.units.card) : E.obj := (G.units.equivFin.symm j).val.val
  have he (j : Fin F.units.card) : σ (L.presentation.ε (MvPolynomial.X j)) = v (i j) := by
    unfold v
    rw [hi]
    exact L.labels j
  obtain ⟨W,⟨q⟩,hw⟩ := extend_regular_presentation L.equations σ hs i hinj v he
  exact ⟨⟨L.lift, W, q, L.fibre, hw⟩⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
