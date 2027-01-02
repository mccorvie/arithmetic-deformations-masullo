module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The first Witt coordinate as a linear quotient of sheaves

The module structure on the tilted sheaf is obtained by composing the
given Witt scalar map with the first coordinate. The sequence is exact
even before sheafification, including on objects with zero section ring.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow
open scoped nonZeroDivisors

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  (p : ℕ) [hp : Fact p.Prime] (F : Sheaf J CommRingCat.{1})
  {R : Type 1} [CommRing R]
  (b : (Functor.const Cᵒᵖ).obj (CommRingCat.of R) ⟶ (wittSheaf p F).obj)

/-- Reduction of the scalar structure modulo p. -/
@[expose] def coeffBase :
    (Functor.const Cᵒᵖ).obj (CommRingCat.of R) ⟶ F.obj :=
  b ≫ { app := fun _ => CommRingCat.ofHom WittVector.constantCoeff
        naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
          WittVector.map_coeff (F.obj.map f).hom x 0 }

/-- The coefficient map with values in the original sheaf as a module. -/
@[expose] def wittCoeff : scalarModule b ⟶ scalarModule (coeffBase p F b) where
  hom :=
    { app := fun V => overMap (b.app V).hom _ WittVector.constantCoeff rfl
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
        WittVector.map_coeff (F.obj.map f).hom x 0 }

private theorem witt_exact {B : Type 1} [CommRing B] [PerfectRing B p] (hz : (p : B) = 0) :
    Function.Injective (fun x : WittVector p B => p • x) ∧
    ∀ x : WittVector p B, WittVector.constantCoeff x = 0 ↔ ∃ y, p • y = x := by
  rcases subsingleton_or_nontrivial B with h|h
  · have hw : Subsingleton (WittVector p B) := ⟨fun _ _ => WittVector.ext fun _ => h.elim _ _⟩
    exact ⟨fun _ _ _ => hw.elim _ _, fun x => iff_of_true (h.elim _ _) ⟨0,hw.elim _ _⟩⟩
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  constructor
  · intro x y e
    simp only [nsmul_eq_mul] at e
    exact (mul_cancel_left_mem_nonZeroDivisors WittVector.p_mem_nonZeroDivisors).mp e
  · intro x
    rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul]
    exact exists_congr fun _ => eq_comm

local notation "M" => scalarModule b
local notation "g" => wittCoeff p F b

private theorem times_apply (V : Cᵒᵖ) (x : WittVector p (F.obj.obj V)) :
    ((p • 𝟙 M).hom.app V).hom x = p • x := by
  let U := (sheafSections J (ModuleCat.{1} R)).obj V
  change (U.map (p • 𝟙 M)).hom x = _
  rw [Functor.map_nsmul, U.map_id, ModuleCat.hom_nsmul]
  rfl

/-- The quotient map is surjective on every section ring. -/
theorem wittCoeff_epi (V : Cᵒᵖ) : Epi ((g).hom.app V) :=
  (ModuleCat.epi_iff_surjective _).mpr (WittVector.constantCoeff_surjective (R := F.obj.obj V) p)

/-- The linear Witt sequence, with its actual maps on sections. -/
theorem wittCoeff_shortExact (h : ∀ V, PerfectRing (F.obj.obj V) p)
    (hz : ∀ V, (p : F.obj.obj V) = 0) :
    ∃ w : (p • 𝟙 M) ≫ g = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : (p • 𝟙 M) ≫ g = 0 := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro x
    exact ((witt_exact p (hz V)).2 _).mpr ⟨x, (times_apply p F b V x).symm⟩
  let S := ShortComplex.mk _ _ w
  have hs : (S.map (sheafToPresheaf J _)).ShortExact := by
    refine ShortComplex.shortExact_of_app _ fun V => ?_
    refine ShortComplex.ShortExact.mk' ?_ ?_ (wittCoeff_epi p F b V)
    · apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      obtain ⟨y,hy⟩ := ((witt_exact p (hz V)).2 x).mp hx
      exact ⟨y, (times_apply p F b V y).trans hy⟩
    · apply (ModuleCat.mono_iff_injective _).mpr
      intro x y e
      apply (witt_exact p (hz V)).1
      exact (times_apply p F b V x).symm.trans (e.trans (times_apply p F b V y))
  let e := asIso (sheafificationAdjunction J (ModuleCat.{1} R)).counit
  exact ⟨w, (ShortComplex.shortExact_iff_of_iso (S.mapNatIso e)).mp
    (hs.map_of_exact (presheafToSheaf J _))⟩
