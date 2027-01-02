module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticPrimePowers_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinPrimePower_Constants
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# From coefficients `ℤ/p` to coefficients `ℤ/p^k`

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `T n` be maps from the cohomology of one site to
that of another, natural in the constant coefficients and compatible with the connecting maps of short exact sequences of
coefficient groups.

* `isIso_extension`: if `T` is an isomorphism in every degree for the two ends of a short exact sequence of
  coefficients, it is an isomorphism in every degree for the middle term. Injectivity in degree zero is separate, as
  there is no connecting map into degree zero.
* `primePowerSequence`: the sequence `0 ⟶ ℤ/p ⟶ ℤ/p^(k+1) ⟶ ℤ/p^k ⟶ 0` with the reduction map as its second map.
* `isIso_primePowers`: if `T` is an isomorphism in every degree for `ℤ/p`, it is one for all `ℤ/p^k`, `k ≥ 0`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticPrimePowers
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Masullo.Complete.BettiLattices.ProperBeta IntegralEtale
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Sequence
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {S : ShortComplex Ab₁}

/-- In degree zero the map on cohomology induced by an injective map of coefficients is injective. -/
theorem siteH_zero_injective (h : S.ShortExact) : Function.Injective ((siteH J 0).map S.f) := by
  let Z := (constantSheaf J AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))
  have := (constant_shortExact J h).mono_f
  intro x y e
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective.{2} Z _).2 x
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective.{2} Z _).2 y
  have e' : Ext.mk₀.{2} (u ≫ (S.map (constantSheaf J AddCommGrpCat.{1})).f) =
      Ext.mk₀.{2} (v ≫ (S.map (constantSheaf J AddCommGrpCat.{1})).f) :=
    (Ext.mk₀_comp_mk₀ _ _).symm.trans (Eq.trans e (Ext.mk₀_comp_mk₀ _ _))
  exact congrArg Ext.mk₀ ((cancel_mono _).mp ((Ext.mk₀_bijective.{2} Z _).1 e'))

/-- Exactness at the middle coefficient group. -/
theorem siteH_exact_middle (h : S.ShortExact) (n : ℕ) :
    Function.Exact ((siteH J n).map S.f) ((siteH J n).map S.g) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₂'.{2} (constant_shortExact J h) n)

/-- Exactness at the quotient group, before the connecting map. -/
theorem siteH_exact_right (h : S.ShortExact) (n : ℕ) :
    Function.Exact ((siteH J n).map S.g) (constantDelta.{2} J h n) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃'.{2} (constant_shortExact J h) n (n + 1) rfl)

/-- Exactness at the subgroup, after the connecting map. -/
theorem siteH_exact_left (h : S.ShortExact) (n : ℕ) :
    Function.Exact (constantDelta.{2} J h n) ((siteH J (n + 1)).map S.f) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₁'.{2} (constant_shortExact J h) n (n + 1) rfl)

end Sequence

section Devissage
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (T : ∀ n, siteH K n ⟶ siteH J n)

/-- Compatibility of maps on cohomology with the connecting maps of all short exact sequences of coefficient groups. -/
@[expose] def DeltaCompatible : Prop :=
  ∀ ⦃S : ShortComplex Ab₁⦄ (h : S.ShortExact) (n : ℕ) (x : (siteH K n).obj S.X₃),
    (T (n + 1)).app S.X₁ (constantDelta.{2} K h n x) = constantDelta.{2} J h n ((T n).app S.X₃ x)

variable {T}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. **Extensions of coefficients.** If maps on cohomology which commute with
connecting maps are isomorphisms in every degree for the two ends of a short exact sequence of coefficient groups, they
are isomorphisms in every degree for the middle term. -/
theorem isIso_extension (hT : DeltaCompatible T) {S : ShortComplex Ab₁} (h : S.ShortExact)
    (a : ∀ n, IsIso ((T n).app S.X₁)) (b : ∀ n, IsIso ((T n).app S.X₃)) (n : ℕ) : IsIso ((T n).app S.X₂) := by
  have ha n := (ConcreteCategory.isIso_iff_bijective _).mp (a n)
  have hb n := (ConcreteCategory.isIso_iff_bijective _).mp (b n)
  have ef n : ((siteH J n).map S.f).hom.comp ((T n).app S.X₁).hom =
      ((T n).app S.X₂).hom.comp ((siteH K n).map S.f).hom :=
    congrArg AddCommGrpCat.Hom.hom ((T n).naturality S.f).symm
  have eg n : ((siteH J n).map S.g).hom.comp ((T n).app S.X₂).hom =
      ((T n).app S.X₃).hom.comp ((siteH K n).map S.g).hom :=
    congrArg AddCommGrpCat.Hom.hom ((T n).naturality S.g).symm
  have ed n : (constantDelta.{2} J h n).comp ((T n).app S.X₃).hom =
      ((T (n + 1)).app S.X₁).hom.comp (constantDelta.{2} K h n) :=
    AddMonoidHom.ext fun x ↦ (hT h n x).symm
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · cases n with
    | zero =>
      refine (injective_iff_map_eq_zero ((T 0).app S.X₂).hom).mpr fun x hx ↦ ?_
      have hg : ((siteH K 0).map S.g).hom x = 0 := (hb 0).1 (by
        refine (DFunLike.congr_fun (eg 0) x).symm.trans ?_
        exact (congrArg ((siteH J 0).map S.g).hom hx).trans ((map_zero _).trans (map_zero _).symm))
      obtain ⟨y, rfl⟩ := (siteH_exact_middle K h 0 x).mp hg
      have hy : ((T 0).app S.X₁).hom y = 0 := siteH_zero_injective J h
        ((DFunLike.congr_fun (ef 0) y).trans (hx.trans (map_zero ((siteH J 0).map S.f).hom).symm))
      have hz : y = 0 := (ha 0).1 (hy.trans (map_zero ((T 0).app S.X₁).hom).symm)
      exact hz ▸ map_zero ((siteH K 0).map S.f).hom
    | succ n =>
      exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
        (constantDelta.{2} K h n) ((siteH K (n + 1)).map S.f).hom ((siteH K (n + 1)).map S.g).hom
        (constantDelta.{2} J h n) ((siteH J (n + 1)).map S.f).hom ((siteH J (n + 1)).map S.g).hom
        ((T n).app S.X₃).hom ((T (n + 1)).app S.X₁).hom _ ((T (n + 1)).app S.X₃).hom
        (ed n) (ef (n + 1)) (eg (n + 1)) (siteH_exact_left K h n) (siteH_exact_middle K h (n + 1))
        (siteH_exact_left J h n) (hb n).2 (ha (n + 1)).1 (hb (n + 1)).1
  · exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      ((siteH K n).map S.f).hom ((siteH K n).map S.g).hom (constantDelta.{2} K h n)
      ((siteH J n).map S.f).hom ((siteH J n).map S.g).hom (constantDelta.{2} J h n)
      ((T n).app S.X₁).hom _ ((T n).app S.X₃).hom ((T (n + 1)).app S.X₁).hom
      (ef n) (eg n) (ed n) (siteH_exact_right K h n) (siteH_exact_middle J h n) (siteH_exact_right J h n)
      (ha n).2 (hb n).2 (ha (n + 1)).1

/-- For the zero coefficient group every map on cohomology is an isomorphism. -/
theorem isIso_of_isZero {A : Ab₁} (hA : IsZero A) (n : ℕ) : IsIso ((T n).app A) :=
  have hz {E : Type 1} [Category.{0} E] (L : GrothendieckTopology E) : IsZero ((siteH L n).obj A) :=
    (Sheaf.functorH.{2, 1} L n).map_isZero ((constantSheaf L AddCommGrpCat.{1}).map_isZero hA)
  isIso_of_source_target_iso_zero _ (hz K).isoZero (hz J).isoZero

end Devissage

section Coefficients
variable (p : Nat.Primes)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The sequence `ℤ/p ⟶ ℤ/p^(k+1) ⟶ ℤ/p^k`. The first map is multiplication by
`p^k` and the second map is the reduction of coefficients. -/
@[expose] def primePowerSequence (k : ℕ) : ShortComplex Ab₁ :=
  ShortComplex.mk (X₁ := coefficients p 1) (X₂ := coefficients p (k + 1)) (X₃ := coefficients p k)
    (EtaleComparison.PrimePowerArtin.includePrime p k) (reduce p k)
    (EtaleComparison.PrimePowerArtin.include_reduce p k)

/-- The coefficient sequence is short exact for every `k`, including `k = 0`. -/
theorem primePowerSequence_shortExact (k : ℕ) : (primePowerSequence p k).ShortExact :=
  EtaleComparison.PrimePowerArtin.shortExact p k

/-- At level zero the coefficient group is zero. -/
theorem coefficients_zero_isZero : IsZero (coefficients p 0) := by
  have : Subsingleton (coefficients p 0) := by
    change Subsingleton (ULift.{1} (ZMod (p.val ^ 0)))
    rw [pow_zero]
    infer_instance
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- At level one the coefficient group is `ℤ/p`. -/
theorem coefficients_one : coefficients p 1 = AddCommGrpCat.of (ULift.{1} (ZMod p.val)) := by
  rw [coefficients, pow_one]

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {T : ∀ n, siteH K n ⟶ siteH J n}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. **From `ℤ/p` to `ℤ/p^k`.** If maps on cohomology which commute with
connecting maps are isomorphisms in every degree for the coefficients `ℤ/p`, they are isomorphisms in every degree for
the coefficients `ℤ/p^k`, for every `k`. For `k = 0` both groups are zero. -/
theorem isIso_primePowers (hT : DeltaCompatible T) (h : ∀ n, IsIso ((T n).app (coefficients p 1))) (k n : ℕ) :
    IsIso ((T n).app (coefficients p k)) := by
  induction k generalizing n with
  | zero => exact isIso_of_isZero (coefficients_zero_isZero p) n
  | succ k ih => exact isIso_extension hT (primePowerSequence_shortExact p k) h ih n

end Coefficients

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticPrimePowers
