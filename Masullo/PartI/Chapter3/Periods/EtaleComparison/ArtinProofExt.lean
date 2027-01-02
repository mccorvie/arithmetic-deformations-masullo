module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Comparison on extensions via dimension shifting

Only the left adjoint needs to be exact. The short exact sequences used
on the right are checked individually, using local lifting on the site.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian

universe w

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w} D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (X : C)

/-- Apply the exact functor and then push out the coefficient endpoint. -/
@[expose] def transfer {Y : C} {B : D} (u : L.obj Y ⟶ B) (n : ℕ) :
    Ext.{w} X Y n →+ Ext.{w} (L.obj X) B n :=
  (Ext.mk₀ u).postcomp _ (add_zero n) |>.comp (L.mapExtAddHom X Y n)

/-- In degree zero this is the ordinary map on morphisms. -/
theorem transfer_zero {Y : C} {B : D} (u : L.obj Y ⟶ B)
    (h : Function.Bijective (fun f : X ⟶ Y => L.map f ≫ u)) :
    Function.Bijective (transfer.{w} L X u 0) := by
  have e : transfer.{w} L X u 0 ∘ Ext.mk₀ = Ext.mk₀ ∘ (fun f : X ⟶ Y => L.map f ≫ u) := by
    funext f
    change (Ext.mk₀ f |>.mapExactFunctor L).comp (Ext.mk₀ u) (zero_add 0) = _
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    rfl
  rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective.{w} X Y), e]
  exact (Ext.mk₀_bijective _ _).comp h

variable {S : ShortComplex C} {T : ShortComplex D} (φ : S.map L ⟶ T)

private theorem transfer_map (n : ℕ) :
    ((Ext.mk₀ T.g).postcomp _ (add_zero n)).comp (transfer.{w} L X φ.τ₂ n) =
    (transfer.{w} L X φ.τ₃ n).comp ((Ext.mk₀ S.g).postcomp _ (add_zero n)) := by
  apply AddMonoidHom.ext
  intro x
  change ((x.mapExactFunctor L).comp (Ext.mk₀ φ.τ₂) (add_zero n)).comp (Ext.mk₀ T.g)
      (add_zero n) = ((x.comp (Ext.mk₀ S.g) (add_zero n)).mapExactFunctor L).comp
        (Ext.mk₀ φ.τ₃) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, φ.comm₂₃]
  rfl

private theorem transfer_delta (h : S.ShortExact) (k : T.ShortExact) (n : ℕ) :
    (k.extClass.postcomp _ (show n + 1 = n + 1 from rfl)).comp (transfer.{w} L X φ.τ₃ n) =
    (transfer.{w} L X φ.τ₁ (n+1)).comp (h.extClass.postcomp _ (show n + 1 = n + 1 from rfl)) := by
  apply AddMonoidHom.ext
  intro x
  change ((x.mapExactFunctor L).comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp k.extClass rfl =
    ((x.comp h.extClass rfl).mapExactFunctor L).comp (Ext.mk₀ φ.τ₁) (add_zero (n+1))
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    (h.map_of_exact L).extClass_naturality k φ]

/-- A morphism between two dimension shifting sequences propagates
bijectivity to the next degree for the original coefficient. -/
theorem transfer_succ (h : S.ShortExact) (k : T.ShortExact)
    [Injective S.X₂] [Injective T.X₂] (n : ℕ)
    (hi : Function.Surjective (transfer.{w} L X φ.τ₂ n))
    (hq : Function.Bijective (transfer.{w} L X φ.τ₃ n)) :
    Function.Bijective (transfer.{w} L X φ.τ₁ (n+1)) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
    _ _ _ (transfer_map L X φ n) (transfer_delta L X φ h k n)
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' X h n (n + 1) rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' (L.obj X) k n (n + 1) rfl))
    hi hq
    (fun x => Ext.covariant_sequence_exact₁ _ h x (Ext.eq_zero_of_injective _) rfl)
    (fun y => Ext.covariant_sequence_exact₁ _ k y (Ext.eq_zero_of_injective _) rfl)

end

section
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
  {U V : C} (f : U ⟶ V) [IsIso f] (X : C) (n : ℕ)

/-- Transporting the source endpoint is bijective in every degree. -/
theorem precomp_bijective :
    Function.Bijective ((Ext.mk₀.{w} f).precomp X (zero_add n)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨(Ext.mk₀ (inv f)).precomp _ (zero_add n), ?_, ?_⟩
  · intro x
    change (Ext.mk₀ (inv f)).comp ((Ext.mk₀ f).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp]
  · intro x
    change (Ext.mk₀ f).comp ((Ext.mk₀ (inv f)).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]

/-- Transporting the coefficient endpoint is bijective in every degree. -/
theorem postcomp_bijective :
    Function.Bijective ((Ext.mk₀.{w} f).postcomp X (add_zero n)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨(Ext.mk₀ (inv f)).postcomp _ (add_zero n), ?_, ?_⟩
  · intro x
    change (x.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ (inv f)) (add_zero n) = x
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  · intro x
    change (x.comp (Ext.mk₀ (inv f)) (add_zero n)).comp (Ext.mk₀ f) (add_zero n) = x
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.comp_mk₀_id]

end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w} D]
  {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {R : D ⥤ C} (a : L ⊣ R) (X Y : C) {B : D}

/-- Remove the counit from the comparison when both the coefficient
identification and its adjoint transpose are invertible. -/
theorem mapExt_of_transfer (e : L.obj Y ≅ B) [IsIso (a.homEquiv Y B e.hom)] (n : ℕ)
    (h : Function.Bijective (transfer.{w} L X (a.counit.app B) n)) :
    Function.Bijective (L.mapExtAddHom.{w,w} X Y n) := by
  let i := a.homEquiv Y B e.hom
  have hi : L.map i ≫ a.counit.app B = e.hom := (a.homEquiv Y B).symm_apply_apply _
  have eq : ((Ext.mk₀.{w} e.hom).postcomp _ (add_zero n)) ∘ L.mapExtAddHom.{w,w} X Y n =
      transfer.{w} L X (a.counit.app B) n ∘ ((Ext.mk₀ i).postcomp _ (add_zero n)) := by
    funext x
    change (x.mapExactFunctor L).comp (Ext.mk₀ e.hom) (add_zero n) =
      ((x.comp (Ext.mk₀ i) (add_zero n)).mapExactFunctor L).comp
        (Ext.mk₀ (a.counit.app B)) (add_zero n)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hi]
  rw [← Function.Bijective.of_comp_iff' (postcomp_bijective.{w} e.hom (L.obj X) n), eq]
  exact h.comp (postcomp_bijective i X n)

end
end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
