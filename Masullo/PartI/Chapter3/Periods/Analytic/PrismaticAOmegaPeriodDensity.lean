module

public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations

/-!
# Extension from the original coefficients to the completed polynomial base

Paper: Complete, I.3.5.3.1, p. 102. A scalar-linear map between the
original cochains and a separated target respects the completed scalars.
In particular, its extension after flat base change is uniquely determined
by the images of the original cochains.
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

private theorem density (r : Sh) (n : ℕ) :
    ∃ (s : S) (t : Sh), r = ι s + ι (h ^ n) * t := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I S n r)
  have fg : (I).FG := Submodule.fg_span_singleton _
  have hker : r - AdicCompletion.of I S s ∈ I ^ n • (⊤ : Submodule S Sh) := by
    erw [AdicCompletion.pow_smul_top_eq_ker_eval fg,
      LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ← hs]
    exact sub_self _
  erw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hker
  obtain ⟨t, _, ht⟩ := hker
  exact ⟨s,t, sub_eq_iff_eq_add'.mp ((ht.symm).trans (Algebra.smul_def (h ^ n) t))⟩

variable {B : Type} [CommRing B] (β : Sh →+* B) (α : S →+* B)
  {M : ModuleCat.{0} S} {Y : ModuleCat.{0} B}

/-- Separation for the image of the parameter. -/
@[expose] def Separated (α : S →+* B) (Y : ModuleCat.{0} B) : Prop :=
  ∀ y : Y, (∀ n : ℕ, ∃ z : Y, y = α (h ^ n) • z) → y = 0

private theorem smul_completed (hβα : β.comp ι = α) (hY : Separated α Y)
    (f : AdicCompletion I M →ₗ[S] ((restrictScalars α).obj Y))
    (r : Sh) (x : AdicCompletion I M) :
    (show Y from f (r • x)) = β r • (show Y from f x) := by
  let g : AdicCompletion I M → Y := fun z => f z
  have add : ∀ x y, g (x+y) = g x + g y := fun x y => map_add f x y
  have scalar (a : S) (y) : g (ι a • y) = α a • g y :=
    (congrArg g (algebraMap_smul Sh a y)).trans (map_smul f a y)
  have b (s : S) : β (ι s) = α s := RingHom.congr_fun hβα s
  change g (r • x) = β r • g x
  apply sub_eq_zero.mp
  apply hY
  intro n
  obtain ⟨s,t,rfl⟩ := density r n
  refine ⟨g (t • x) - β t • g x, ?_⟩
  rw [add_smul, mul_smul, add, scalar, scalar, map_add, map_mul, b, b, add_smul,
    mul_smul, add_sub_add_left_eq_sub, smul_sub]

/-- Extension to the h-adic polynomial ring followed by restriction from the target. -/
def linear (hβα : β.comp ι = α) (hY : Separated α Y)
    (hM : Function.Bijective (AdicCompletion.of I M))
    (f : M ⟶ (restrictScalars α).obj Y) : (HC).obj M ⟶ (restrictScalars β).obj Y :=
  let g := f.hom.comp (LinearEquiv.ofBijective _ hM).symm.toLinearMap
  ModuleCat.ofHom (R := Sh) («X» := (HC).obj M) («Y» := (restrictScalars β).obj Y)
    (show (HC).obj M →ₗ[Sh] (restrictScalars β).obj Y from
    { toFun := fun x => g x
      map_add' := fun x y => map_add g x y
      map_smul' := fun r x => smul_completed β α hβα hY g r x })

theorem linear_of (hβα : β.comp ι = α) (hY : Separated α Y)
    (hM : Function.Bijective (AdicCompletion.of I M))
    (f : M ⟶ (restrictScalars α).obj Y) (x : M) :
    (show Y from (linear β α hβα hY hM f).hom (AdicCompletion.of I M x)) = f.hom x :=
  congrArg f.hom ((LinearEquiv.ofBijective _ hM).symm_apply_apply x)

end Masullo.ADII.ToricPresentation.PeriodChange
