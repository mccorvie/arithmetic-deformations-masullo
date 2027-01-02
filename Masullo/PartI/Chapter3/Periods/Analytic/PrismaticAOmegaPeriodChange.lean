module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodDensity

/-!
# Change of scalars on complete cochains

Paper: Complete, I.3.5.3.1, p. 102. The comparison out of a complete
complex can be constructed and checked on the original elements.
-/

public section
noncomputable section

namespace Masullo.ADII.ToricPresentation.PeriodChange

open CategoryTheory ModuleCat
open scoped Pointwise

local notation "S" => Polynomial ℤ
local notation "I" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion I S
local notation "ι" => algebraMap S Sh
local notation "HC" => ToricPresentation.hCompletion

variable {B : Type} [CommRing B] (β : Sh →+* B)
local notation "E" => extendScalars β
local notation "a" => extendRestrictScalarsAdj β
local notation "K" => Functor.mapHomologicalComplex (HC) (ComplexShape.up ℕ)
local notation "L" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℕ)

variable {M M' : ModuleCat.{0} S} {Y : ModuleCat.{0} B}

/-- The original element in the module after completion and extension. -/
@[expose] def element (M : ModuleCat.{0} S) (x : M) :
    (E).obj ((HC).obj M) :=
  ((a).unit.app ((HC).obj M)).hom (AdicCompletion.of I M x)

theorem element_natural (u : M ⟶ M') (x : M) :
    ((E).map ((HC).map u)).hom (element β M x) = element β M' (u.hom x) := by
  have e := ConcreteCategory.congr_hom ((a).unit.naturality ((HC).map u))
    (AdicCompletion.of I M x)
  exact e.symm.trans (congrArg ((a).unit.app ((HC).obj M')).hom
    (AdicCompletion.map_of I u.hom x))

theorem element_ext (hM : Function.Surjective (AdicCompletion.of I M))
    (f g : (E).obj ((HC).obj M) ⟶ Y)
    (he : ∀ x : M, f.hom (element β M x) = g.hom (element β M x)) :
    f = g := by
  apply ((a).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, hx⟩ := hM z
  rw [← hx]
  exact he x

variable (α : S →+* B)

def extend (hβα : β.comp ι = α) (hY : Separated α Y)
    (hM : Function.Bijective (AdicCompletion.of I M))
    (f : M ⟶ (restrictScalars α).obj Y) : (E).obj ((HC).obj M) ⟶ Y :=
  ((a).homEquiv _ _).symm (linear β α hβα hY hM f)

theorem extend_element (hβα : β.comp ι = α) (hY : Separated α Y)
    (hM : Function.Bijective (AdicCompletion.of I M))
    (f : M ⟶ (restrictScalars α).obj Y) (x : M) :
    (extend β α hβα hY hM f).hom (element β M x) = (show Y from f.hom x) := by
  have e := ((a).homEquiv _ _).apply_symm_apply (linear β α hβα hY hM f)
  exact (ConcreteCategory.congr_hom e (AdicCompletion.of I M x)).trans (linear_of β α hβα hY hM f x)

local notation "H" => Functor.mapHomologicalComplex (restrictScalars α) (ComplexShape.up ℕ)
variable {C C' : CochainComplex (ModuleCat.{0} S) ℕ} {T : CochainComplex (ModuleCat.{0} B) ℕ}

def change (hβα : β.comp ι = α) (hT : ∀ n, Separated α (T.X n))
    (hC : ∀ n, Function.Bijective (AdicCompletion.of I (C.X n)))
    (f : C ⟶ (H).obj T) :
    (L).obj ((K).obj C) ⟶ T :=
  CochainComplex.ofHom (fun n => extend β α hβα (hT n) (hC n) (f.f n)) (by
    intro i
    apply element_ext β (hC i).surjective
    intro x
    refine (congrArg (extend β α hβα (hT (i+1)) (hC (i+1)) (f.f (i+1))).hom
      (element_natural β (C.d i (i+1)) x)).trans ?_
    refine (extend_element β α hβα (hT (i+1)) (hC (i+1)) (f.f (i+1)) _).trans ?_
    exact (ConcreteCategory.congr_hom (f.comm i (i+1)) x).symm.trans
      (congrArg (T.d i (i+1)).hom (extend_element β α hβα (hT i) (hC i) (f.f i) x)).symm)

theorem change_element (hβα : β.comp ι = α) (hT : ∀ n, Separated α (T.X n))
    (hC : ∀ n, Function.Bijective (AdicCompletion.of I (C.X n)))
    (f : C ⟶ (H).obj T) (i : ℕ) (x : C.X i) :
    ((change β α hβα hT hC f).f i).hom (element β (C.X i) x) =
      (show T.X i from (f.f i).hom x) :=
  extend_element β α hβα (hT i) (hC i) (f.f i) x

end Masullo.ADII.ToricPresentation.PeriodChange
