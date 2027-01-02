module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrism
public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrismCyclotomic_Point
public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrismCyclotomic_Target
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Circle
import Masullo.PartII.Chapter1.Factorial.ToricFiltration
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# The étale comparison at the geometric cyclotomic point

Paper: Complete Theorem II.3.8.4.1 and Example II.3.8.4.2, p. 211. Let `C` be a complete
algebraically closed extension of `ℚ_p` with a compatible system of `p`-power roots of unity.
Fontaine's prism `W(𝒪_C^♭)` with `q ↦ [ε^(1/p)]` is a perfect target of the cyclotomic base at every
prime `p`. Its residue ring is `𝒪_C`. We apply the affine étale comparison to this target. For the
point `X = Spec(A/I)` the scheme `Spec(T[1/p])` is `Spec C`. The field `C = ℂ_p` gives a
specialization with no hypotheses.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti
open Prismatic Masullo.ADII.Scholze Masullo.Foundations.PrismaticSite
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open SemilinearBaseChange ElementInversion
open Masullo.PartII.Chapter2 (CyclotomicData exists_cyclotomicData)
open Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier (complexCyclo)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] periodDeltaRing
  Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance cyclotomicFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local instance cyclotomicNonunit {p : Nat.Primes} (c : Cyclo p) :
    Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance cyclotomicComplete {p : Nat.Primes} (c : Cyclo p) :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

section Integral

local notation "Zq" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : Zq)

/-- Paper: Complete Example II.3.8.4.2, p. 211. There is a global prism on `ℤ⟦q - 1⟧` with `I = (q -
1)`, `d_p = [p]_q` and `φ_p(q) = q ^ p`, which has a perfect target at every prime `p`, for every
complete algebraically closed extension `C` of `ℚ_p` with a compatible system `ε` of roots of unity.
The target is Fontaine's prism, the map sends `q` to `[ε^(1/p)]`, and the image of `[p]_q` generates
the kernel of `θ`. The residue ring is `𝒪_C`, which is a nonzero ring of characteristic zero in
which `p` is not invertible. -/
theorem exists_perfectTarget : ∃ (G : GlobalPrism Zq) (N : Normalization G),
    G.I = Ideal.span {h} ∧ (∀ p, N.d p = QCrys.qInteger (1 + h) p.val ∧
      ∀ a : Zq, G.phi p a = PowerSeries.subst ((1 + h) ^ p.val - 1) a) ∧
    ∀ (p : Nat.Primes) (c : Cyclo p),
      ∃ (a : Prism.Hom (completedBP p N).obj.prism (fontainePrism c))
        (T : PerfectTarget p N (changeTarget a)),
        a (toCompletedBase G p (1 + h)) = WittVector.teichmuller p.val (rootTilt c) ∧
        IsPrimitiveRoot (PreTilt.untilt (rootTilt c)) p.val ∧
        T.e = a (toCompletedBase G p (N.d p)) ∧
        RingHom.ker (WittVector.fontaineTheta (valuationRing c.C) p.val) =
          Ideal.span {a (toCompletedBase G p (N.d p))} ∧
        let C₁ := (changeTarget a : Type) ⧸ (@Prism.ideal p.val _ _ _ T.delta T.prism)
        Nonempty (C₁ ≃+* valuationRing c.C) ∧ Nontrivial C₁ ∧ CharZero C₁ ∧
          ¬ IsUnit (p.val : C₁) := by
  obtain ⟨G, N, hI, hN, _⟩ := cyclotomic_factorial_witness
  refine ⟨G, N, hI, hN, fun p c => ?_⟩
  let S : SeriesMap N p := integralSeries hI (hN p).2 (hN p).1
  exact ⟨cyclotomicHom S c, cyclotomicTarget S c,
    cyclotomicHom_q S c _ (integralSeries_q hI (hN p).2 (hN p).1), rootTilt_primitive c, rfl,
    ker_theta_eq S c, ⟨targetResidueEquiv S c⟩, targetResidue_nontrivial S c,
    targetResidue_charZero S c, targetResidue_prime_not_isUnit S c⟩

end Integral

section Etale

variable {G : AllOrders.Prism (Polynomial ℤ)} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (k : AllOrders.Choice) {p : Nat.Primes} (c : Cyclo p)

/-- Paper: Complete Example II.3.8.4.2, p. 211. The map of prisms `q ↦ [ε^(1/p)]` on the completed
base in the affine étale comparison. -/
@[expose] def pointHom (hG : CyclotomicData G) :
    Prism.Hom (completedBP p J.normalization).obj.prism (fontainePrism c) :=
  cyclotomicHom (polynomialSeries J p hG) c

/-- The image of `q`. -/
theorem pointHom_q (hG : CyclotomicData G) :
    pointHom J c hG (toCompletedBase J.prism p
        (algebraMap (Polynomial ℤ) (AdicCompletion G.I (Polynomial ℤ)) Polynomial.X)) =
      WittVector.teichmuller p.val (rootTilt c) :=
  cyclotomicHom_q _ c _ (polynomialSeries_q J p hG)

/-- Paper: Complete Example II.3.8.4.2, p. 211. The perfect target over the prism of all orders on
`ℤ[q]`. -/
@[expose] def pointTarget (hG : CyclotomicData G) :
    PerfectTarget p J.normalization (changeTarget (pointHom J c hG)) :=
  perfectTarget (pointHom J c hG) (fontainePrism_perfect c) _ (image_generates (pointHom J c hG))

/-- Paper: Complete Theorem II.3.8.4.1, Equation (II.3.8.4.4), p. 211, for the perfect target of
Example II.3.8.4.2. Let `X` be smooth over `A/I`, where `A = ℤ[q]` and `I = (q - 1)`, and let `Spec
R` be an affine open of `X`. For every `r ≥ 1` the derived étale sections of `ℤ/p ^ r` on
`Spec(T[1/p])` are the fibre of `1 - φ` on the completed base change of `K_p` to `W(𝒪_C^♭)`, reduced
modulo `p ^ r` and localized at `e`. -/
theorem cyclotomic_etale (hG : CyclotomicData G) {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))
    {R : Type} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X) [Smooth f] [IsOpenImmersion j]
    (r : ℕ+) :
    let T := pointTarget J c hG
    ∃ (s : EtaleCoefficients.value (affineGenericFibre J (j ≫ f) T) (p.val ^ r.val) ⟶
        (liftedGroups (changeTarget (pointHom J c hG))).obj
          (etaleCoefficients k J (j ≫ f) T r.val))
      (t : (liftedGroups (changeTarget (pointHom J c hG))).obj
          (etaleCoefficients k J (j ≫ f) T r.val) ⟶
        (EtaleCoefficients.value (affineGenericFibre J (j ≫ f) T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
      Triangle.mk s (𝟙 _ - etaleFrobenius k J (j ≫ f) T r.val) t ∈ distTriang _ :=
  kpSmall_etale_perfect f k J j (pointHom J c hG) (fontainePrism_perfect c) _
    (image_generates (pointHom J c hG)) r

/-- The field `C` is the localization of its valuation ring at `p`. -/
private theorem integers_localization : IsLocalization.Away (p.val : valuationRing c.C) c.C := by
  have hp : (p.val : valuationRing c.C) ≠ 0 := by
    have := integers_charZero c
    exact Nat.cast_ne_zero.mpr p.property.ne_zero
  have : PreValuationRing (valuationRing c.C) := inferInstanceAs (PreValuationRing 𝒪[c.C])
  have : IsFractionRing (valuationRing c.C) c.C := inferInstanceAs (IsFractionRing 𝒪[c.C] c.C)
  exact PreValuationRing.isLocalization_away_of_isFractionRing hp c.C

/-- Paper: Complete Example II.3.8.4.2, p. 211. For the point `X = Spec(A/I)` the scheme
`Spec(T[1/p])` in the étale comparison is `Spec C`. -/
theorem point_genericFibre (hG : CyclotomicData G) {R : Type} [CommRing R]
    (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I))) [IsIso g] :
    Nonempty (affineGenericFibre J g (pointTarget J c hG) ≅ Spec (CommRingCat.of c.C)) := by
  have := integers_localization c
  exact affineGenericFibre_point J g (pointTarget J c hG) (O := valuationRing c.C) c.adic
    (targetResidueEquiv (polynomialSeries J p hG) c)

end Etale

section Complex

/-- Paper: Complete Example II.3.8.4.2 and Theorem II.3.8.4.1, p. 211. The étale comparison at the
geometric cyclotomic point over `ℂ_p`, with no remaining hypotheses. Here `X = Spec(A/I)` with `A =
ℤ[q]` and `I = (q - 1)`. At every prime `p` Fontaine's prism for `ℂ_p` is a perfect target whose
residue ring is `𝒪_(ℂ_p)`, the scheme `Spec(T[1/p])` is `Spec ℂ_p`, and for every `r ≥ 1` its
derived étale sections with coefficients `ℤ/p ^ r` are the fibre of `1 - φ`. -/
theorem complex_point_etale :
    ∃ (G : AllOrders.Prism (Polynomial ℤ)) (N : AllOrders.Normalized G) (J : JointCompletion N)
      (hG : CyclotomicData G), ∀ (p : Nat.Primes) (k : AllOrders.Choice),
      let T := pointTarget J (complexCyclo p) hG
      let C₁ := (changeTarget (pointHom J (complexCyclo p) hG) : Type) ⧸
        (@Prism.ideal p.val _ _ _ T.delta T.prism)
      let g := 𝟙 (Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))
      Nonempty (C₁ ≃+* valuationRing (complexCyclo p).C) ∧ Nontrivial C₁ ∧ CharZero C₁ ∧
      Nonempty (affineGenericFibre J g T ≅ Spec (CommRingCat.of ℂ_[p.val])) ∧
      ∀ r : ℕ+,
        ∃ (s : EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val) ⟶
            (liftedGroups (changeTarget (pointHom J (complexCyclo p) hG))).obj
              (etaleCoefficients k J g T r.val))
          (t : (liftedGroups (changeTarget (pointHom J (complexCyclo p) hG))).obj
              (etaleCoefficients k J g T r.val) ⟶
            (EtaleCoefficients.value (affineGenericFibre J g T) (p.val ^ r.val))⟦(1 : ℤ)⟧),
          Triangle.mk s (𝟙 ((liftedGroups (changeTarget (pointHom J (complexCyclo p) hG))).obj
              (etaleCoefficients k J g T r.val)) - etaleFrobenius k J g T r.val) t ∈
            distTriang (DerivedCategory AddCommGrpCat.{1}) := by
  obtain ⟨G, N, hG⟩ := exists_cyclotomicData
  obtain ⟨J⟩ := exists_jointCompletion N
  refine ⟨G, N, J, hG, fun p k => ?_⟩
  let S := polynomialSeries J p hG
  refine ⟨⟨targetResidueEquiv S (complexCyclo p)⟩, targetResidue_nontrivial S (complexCyclo p),
    targetResidue_charZero S (complexCyclo p), point_genericFibre J (complexCyclo p) hG (𝟙 _),
    fun r => ?_⟩
  exact kpSmall_etale k J (𝟙 _) (pointTarget J (complexCyclo p) hG) r

end Complex

end Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic
