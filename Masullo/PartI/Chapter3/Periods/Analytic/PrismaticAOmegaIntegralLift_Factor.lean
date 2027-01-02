module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Differential

/-!
# The integral map to décalage

Paper: Complete I.3.5.3.1, p. 102 and A.7.6.11, p. 595. The target is the actual η complex. The
first coordinate multiplied by c^i recovers the given map in each nonnegative degree.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Masullo.ADI.Scholze
variable {R : Type} [CommRing R] {c : R}

variable {X K : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Read off the underlying coordinate in an η complex. -/
@[expose] def first (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    (etaObj c K).X i ⟶ K.X i :=
  ModuleCat.ofHom ((LinearMap.fst R _ _).comp (etaTerm c K i).subtype)

theorem first_injective (h : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    Function.Injective (first c K i).hom := by
  intro x y e
  change (x : etaTerm c K i).val.1 = (y : etaTerm c K i).val.1 at e
  have hx := (x : etaTerm c K i).property.1
  have hy := (y : etaTerm c K i).property.1
  exact Subtype.ext (Prod.ext e (h (i+1) (hx.symm.trans
    ((congrArg (K.d i (i+1)).hom e).trans hy))))

/-- The relation remembering the original map before dividing. -/
@[expose] def Realizes (c : R) (g : X ⟶ etaObj c K) (f : X ⟶ K) : Prop :=
  ∀ i : ℤ, ∀ x : X.X i, c ^ i.toNat • (first c K i).hom ((g.f i).hom x) = (f.f i).hom x

namespace Data
variable {f : X ⟶ K}

/-- The integral lift, written as a pair consisting of the divided image
and the divided image of the differential. -/
@[expose] def component (h : Data c f) (i : ℤ) : X.X i ⟶ (etaObj c K).X i :=
  ModuleCat.ofHom
    (((h.quotient i).hom.prod
       ((h.quotient (i+1)).hom.comp (X.d i (i+1)).hom)).codRestrict (etaTerm c K i)
       (fun x => ⟨h.differential i x, h.cycle i x⟩))

@[expose] def lift (h : Data c f) : X ⟶ etaObj c K where
  f := h.component
  comm' := by
    rintro i _ rfl
    rw [etaObj_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply first_injective h.regular
    rfl

theorem realizes (h : Data c f) : Realizes c h.lift f :=
  fun i x => h.quotient_eq i x

end Data

theorem unique {f : X ⟶ K} (hr : ∀ i, IsSMulRegular (K.X i) c)
    {g g' : X ⟶ etaObj c K} (h : Realizes c g f) (h' : Realizes c g' f) :
    g = g' := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact first_injective hr i (((hr i).pow i.toNat) ((h i x).trans (h' i x).symm))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
