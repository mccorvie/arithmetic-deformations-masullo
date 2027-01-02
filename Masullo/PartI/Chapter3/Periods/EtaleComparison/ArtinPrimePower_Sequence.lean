module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The Artin comparison is closed under extensions of coefficients

Paper: Complete I.3.5.3.2, p. 103, proof using SGA 4, Exposé XVI, Theorem 4.1.
We work directly with the map on extensions induced by inverse image. This
allows passage from a single prime to all prime powers with the actual maps.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal


section
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J Ab₁] [HasExt.{2} (Sheaf J Ab₁)]
  {S : ShortComplex (Sheaf J Ab₁)}

private theorem zero_inj (h : S.ShortExact) : Function.Injective (Sheaf.H.map.{2} S.f 0) := by
  let Z := (constantSheaf J Ab₁).obj (AddCommGrpCat.of (ULift.{1} ℤ))
  have := h.mono_f
  intro x y e
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective.{2} Z S.X₁).2 x
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective.{2} Z S.X₁).2 y
  erw [Sheaf.H.map_apply, Sheaf.H.map_apply, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at e
  exact congrArg Ext.mk₀ ((cancel_mono S.f).mp ((Ext.mk₀_bijective.{2} Z S.X₂).1 e))

end

variable {X : Scheme.{0}} (s : X ⟶ pt) {S : ShortComplex Et(X)}

/-- Inverse image gives a bijection in the middle of a coefficient extension if
it gives a bijection at the two ends in every degree. -/
theorem imageClass_extension (h : S.ShortExact)
    (a : ∀ n, Function.Bijective (imageClass s S.X₁ n))
    (b : ∀ n, Function.Bijective (imageClass s S.X₃ n)) (n : ℕ) :
    Function.Bijective (imageClass s S.X₂ n) := by
  let t := h.map_of_exact (inverseImage s)
  have ex n := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂'.{2} h n)
  have ey n := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂'.{2} t n)
  have ef n : (Sheaf.H.map.{2} ((inverseImage s).map S.f) n).comp (imageClass s S.X₁ n) =
      (imageClass s S.X₂ n).comp (Sheaf.H.map.{2} S.f n) :=
    AddMonoidHom.ext (fun x => (imageClass_map s S.f n x).symm)
  have eg n : (Sheaf.H.map.{2} ((inverseImage s).map S.g) n).comp (imageClass s S.X₂ n) =
      (imageClass s S.X₃ n).comp (Sheaf.H.map.{2} S.g n) :=
    AddMonoidHom.ext (fun x => (imageClass_map s S.g n x).symm)
  have ed n : (Sheaf.H.δ.{2} t n (n+1) rfl).comp (imageClass s S.X₃ n) =
      (imageClass s S.X₁ (n+1)).comp (Sheaf.H.δ.{2} h n (n+1) rfl) :=
    AddMonoidHom.ext (fun x => (imageClass_delta s h n x).symm)
  constructor
  · cases n with
    | zero =>
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y, rfl⟩ := Sheaf.H.longSequence_exact₂.{2} h x ((map_eq_zero_iff _
        (b 0).injective).mp ((imageClass_map s S.g 0 x).trans (by rw [hx, map_zero])))
      have hy := (imageClass_map s S.f 0 y).symm.trans hx
      have hy' : imageClass s S.X₁ 0 y = 0 :=
        (zero_inj t) (hy.trans (map_zero _).symm)
      have hz := (map_eq_zero_iff _ (a 0).injective).mp hy'
      rw [hz, map_zero]
    | succ n =>
      exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
        (Sheaf.H.δ.{2} h n (n+1) rfl) (Sheaf.H.map.{2} S.f (n+1)) (Sheaf.H.map.{2} S.g (n+1))
        (Sheaf.H.δ.{2} t n (n+1) rfl) (Sheaf.H.map.{2} ((inverseImage s).map S.f) (n+1))
        (Sheaf.H.map.{2} ((inverseImage s).map S.g) (n+1))
        (imageClass s S.X₃ n) (imageClass s S.X₁ (n+1)) _ (imageClass s S.X₃ (n+1))
        (ed n) (ef _) (eg _)
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁'.{2} h _ _ rfl))
        (ex _)
        ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁'.{2} t _ _ rfl))
        (b n).2 (a _).1 (b _).1
  · exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      (Sheaf.H.map.{2} S.f n) (Sheaf.H.map.{2} S.g n) (Sheaf.H.δ.{2} h n (n+1) rfl)
      (Sheaf.H.map.{2} ((inverseImage s).map S.f) n)
      (Sheaf.H.map.{2} ((inverseImage s).map S.g) n) (Sheaf.H.δ.{2} t n (n+1) rfl)
      (imageClass s S.X₁ n) _ (imageClass s S.X₃ n) (imageClass s S.X₁ (n+1))
      (ef n) (eg n) (ed n)
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃'.{2} h _ _ rfl))
      (ey n)
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃'.{2} t _ _ rfl))
      (a n).2 (b n).2 (a _).1

end Masullo.Complete.BettiLattices.EtaleComparison
