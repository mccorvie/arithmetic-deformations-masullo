module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Single
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Ordinary completion at a regular element

Paper: Complete Theorem II.3.6.4.1, p. 197. For a module with no torsion at x, completion is a derived equivalence at x.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]
variable (M : Type u) [AddCommGroup M] [Module A M]

private theorem kernel (x : A) (hx : IsSMulRegular M x) :
    let u := AdicCompletion.of (Ideal.span {x}) M
    Function.Bijective (fun z : u.ker => x • z) := by
  let u := AdicCompletion.of (Ideal.span {x}) M
  have mem (m : M) : m ∈ u.ker ↔ ∀ n : ℕ, ∃ a : M, x ^ n • a = m := by
    dsimp only [u]
    rw [AdicCompletion.ker_of_span_singleton]
    simp only [Submodule.mem_iInf, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
      true_and]
  refine ⟨fun a b h => Subtype.ext (hx (congrArg Subtype.val h)), ?_⟩
  intro z
  obtain ⟨m,hm⟩ := (mem z.val).mp z.property 1
  rw [pow_one] at hm
  refine ⟨⟨m,(mem m).mpr fun n => ?_⟩,Subtype.ext hm⟩
  obtain ⟨b,hb⟩ := (mem z.val).mp z.property (n+1)
  exact ⟨b,hx (by dsimp only; rw [← mul_smul, ← pow_succ', hb, hm])⟩

private theorem cokernel (x : A) (hx : IsSMulRegular M x) :
    let I := Ideal.span {x}
    let u := AdicCompletion.of I M
    Function.Bijective (fun z : AdicCompletion I M ⧸ u.range => x • z) := by
  let I := Ideal.span {x}
  let C := AdicCompletion I M
  let u := AdicCompletion.of I M
  have hI : I.FG := Submodule.fg_span_singleton x
  have hc : IsSMulRegular C x := hx.adicCompletion
  constructor
  · apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap A (C ⧸ u.range) x)).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := u.range.mkQ_surjective y
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show Submodule.Quotient.mk (x • z) = (0 : C ⧸ u.range) from hy)
    have h : a ∈ I • (⊤ : Submodule A M) := AdicCompletion.comap_of_smul_top_le hI M
      (show u a ∈ I • (⊤ : Submodule A C) from
        ha ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)
    rw [Submodule.ideal_span_singleton_smul] at h
    obtain ⟨b,_,hb⟩ := h
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨b,hc ((u.map_smul x b).symm.trans ((congrArg u hb).trans ha))⟩
  · intro y
    obtain ⟨z,rfl⟩ := u.range.mkQ_surjective y
    have h : z ∈ u.range ⊔ I • (⊤ : Submodule A C) := by
      rw [AdicCompletion.range_of_sup_smul_top_eq_top hI M]
      exact Submodule.mem_top
    obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    rw [Submodule.ideal_span_singleton_smul] at hb
    obtain ⟨c,_,rfl⟩ := hb
    have ha : u.range.mkQ (u a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
    exact ⟨u.range.mkQ c, by rw [map_add, ha, zero_add]; exact (u.range.mkQ.map_smul x c).symm⟩

/-- The ordinary map into a principal completion has the reflection property against
all complexes derived complete at the regular element. -/
theorem principal (x : A) (hx : IsSMulRegular M x) (Y : DerivedCategory (ModuleCat.{u} A))
    (hy : IsDerivedCompleteAt Y x) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let I := Ideal.span {x}
    Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion I M)) ⟶ Y =>
      S.map (ModuleCat.ofHom (AdicCompletion.of I M)) ≫ g) :=
  precompose_single _ (kernel M x hx) (cokernel M x hx) Y hy

end Masullo.ADIV.AllOrders.AdamsCompletion
