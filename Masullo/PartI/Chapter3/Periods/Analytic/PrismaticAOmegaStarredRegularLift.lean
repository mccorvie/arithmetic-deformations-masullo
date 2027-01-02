module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredStabilization
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison.Lifts
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.LocalPeriodComparison

/-!
# A regular toric lift retaining the original very small chart

Paper: Complete, I.3.5.3.1, p. 102. Relabel the original generators
in the stabilized chart. The map on Taylor complexes commutes with
the actual maps to the filtered colimit, even before localization.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open Masullo.ADII.Scholze.ToricNerve Masullo.ADII.Hab.TaylorNatural
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "S" => Polynomial ℤ
local notation "r" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "R" => S ⊗[ℤ] E.obj

/-- A regular presentation with all original labels and finitely many
additional labels mapping to one. -/
structure Stabilized where
  e : ℕ
  T : ToricPresentation ((r)+e) R
  q : Equations T
  left : ∀ i : Fin (r), T.ε (X (Fin.castAdd e i)) = (presentation F).ε (X i)
  right : ∀ j : Fin e, T.ε (X (Fin.natAdd (r) j)) = 1

theorem stabilized_nonempty : Nonempty (Stabilized F) := by
  obtain ⟨e, T, ⟨q⟩, hl, hr⟩ := exists_stabilized F
  exact ⟨⟨e, T, q, hl, hr⟩⟩

/-- Choose an actual regular presentation extending the frame. -/
def stabilize : Stabilized F := Classical.choice (stabilized_nonempty F)

namespace Stabilized
variable {F} (D : Stabilized F)

/-- The regular frame as an object of the period basis. -/
@[expose] def basis : PeriodBasis :=
  ⟨E, _, _, D.T, D.q, JacksonLog.fibre E⟩

theorem special (i : Fin (r)) :
    ((JacksonLog.fibre E).symm.toRingHom.comp
      ((RingHom.id E.obj).comp (JacksonLog.fibre E).toRingHom))
      (Ideal.Quotient.mk _ ((presentation F).ε (X i))) =
    Ideal.Quotient.mk _ (D.T.ε (X (Fin.castAdd D.e i))) := by
  rw [D.left]
  exact (JacksonLog.fibre E).symm_apply_apply _

/-- The honest map of finite Taylor algebras induced by including
the labels. It is defined without regularity of the original chart. -/
@[expose] def inclusion :=
  Affine.substitution (presentation F) D.T _ (Fin.castAdd D.e) D.special

theorem inclusion_lift :
    liftMap (presentation F) E (JacksonLog.fibre E) ≫ Affine.commonMap (𝟙 E) =
    D.inclusion ≫ liftMap D.T E (JacksonLog.fibre E) :=
  liftMap_naturality (𝟙 E) (presentation F) D.T (JacksonLog.fibre E)
    (JacksonLog.fibre E) (Fin.castAdd D.e) D.special

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

/-- Transport from common Taylor cochains factors through the chosen frame. -/
theorem inv_factor :
    (liftIso D.T E (JacksonLog.fibre E)).inv =
      (liftIso (presentation F) E (JacksonLog.fibre E)).inv ≫
        (Qh).map (normalizeMap D.inclusion) := by
  have hh := liftIso_inv_naturality (𝟙 E) (presentation F) D.T (JacksonLog.fibre E)
    (JacksonLog.fibre E) (Fin.castAdd D.e) D.special
  calc
    _ = (cochains ⋙ Qh).map (𝟙 E) ≫ (liftIso D.T E (JacksonLog.fibre E)).inv :=
      (Category.id_comp _).symm.trans
        (congrArg (· ≫ (liftIso D.T E (JacksonLog.fibre E)).inv)
          ((cochains ⋙ Qh).map_id E).symm)
    _ = _ := hh

end Stabilized
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
