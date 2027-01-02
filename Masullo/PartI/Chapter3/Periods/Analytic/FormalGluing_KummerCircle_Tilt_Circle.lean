module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Tilt_Cohomology
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# Algebraic tilting for the completed Kummer torus

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3; BS §9, Theorem 9.1. Let `B∞⁺` be the
`p`-adic completion of the torus over `𝒪_C` with all `p`-power roots of the coordinates, and let
`B∞ = B∞⁺[1/p]`. The circle is the case of one coordinate. We choose `p♭` in the tilt of `B∞⁺`
with sharp equal to `p`. The étale cohomology of `Spec B∞` with coefficients `ℤ/p` is computed by
`1 - F` on `B∞♭ = (B∞⁺)♭[1/p♭]`, and vanishes in all degrees at least two.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.Perfectoid
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ArtinSchreier
open Masullo.ADIV.PrimeComparison.EtaleCoefficients
open Masullo.Foundations.PrismaticSite
open scoped KummerTorus NormedField Valued
open KummerTorus (lattice)
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard KummerTorus.nonunit
  KummerTorus.cycloPerfectoid

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (d : ℕ)

local notation "O" => 𝒪[Cyclo.C c]
local notation "B" => Torus((p : ℕ), O, lattice (p : ℕ) d)

private theorem exists_flat : ∃ ϖ : PreTilt (B) p.val, ϖ.untilt = (p.val : B) := by
  have : TauCeti.IsAbsolutelyIntegrallyClosed (O) := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨r, hr⟩ := PreTilt.untilt_surjective (A := O) (p := p.val) (fun a ↦
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a p.property.pos) (p.val : O)
  exact ⟨PreTilt.map p.val (algebraMap (O) (B)) r,
    (PreTilt.untilt_natural _ r).trans ((congrArg _ hr).trans (map_natCast _ _))⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An element `p♭` of the tilt of the completed Kummer
torus, given by compatible `p`-power roots of `p`. -/
public def flatPrime : PreTilt (B) p.val := (exists_flat c d).choose

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The sharp of `p♭` is `p`. -/
public theorem flatPrime_untilt : (flatPrime c d).untilt = (p.val : B) :=
  (exists_flat c d).choose_spec

private theorem associated : Associated (flatPrime c d).untilt (p.val : B) :=
  .of_eq (flatPrime_untilt c d)

variable (X : Type) [CommRing X] [Algebra Torus((p : ℕ), 𝒪[c.C], lattice (p : ℕ) d) X]
  [IsLocalization.Away (p.val : Torus((p : ℕ), 𝒪[c.C], lattice (p : ℕ) d)) X]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The derived étale
sections of `Spec B∞` with coefficients `ℤ/p` are the fibre of `1 - F` on `B∞♭`. The ring `X` is
any model of `B∞ = B∞⁺[1/p]`. -/
public theorem circle_artinSchreier :
    Nonempty (value (Spec (CommRingCat.of X)) p.val ≅
      FiniteFixed.lift.{0}.obj (tiltFibre (flatPrime c d))) :=
  artinSchreier_tilt X (flatPrime c d) (associated c d)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The étale
cohomology of `Spec B∞` and of `Spec B∞♭` with coefficients `ℤ/p` agree in every degree. -/
public theorem circle_tilting (q : ℕ) : Nonempty ((affineEtale p.val q).obj (CommRingCat.of X) ≃+
    (affineEtale p.val q).obj (CommRingCat.of (Localization.Away (flatPrime c d)))) :=
  affineEtale_tilting X (flatPrime c d) (associated c d) q

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The group
`H⁰(Spec B∞, ℤ/p)` is the kernel of `1 - F` on `B∞♭`. -/
public theorem circle_zero : Nonempty ((affineEtale p.val 0).obj (CommRingCat.of X) ≃+
    (oneSubFrobenius (Localization.Away (flatPrime c d)) p.property
      (tilt_natCast (flatPrime c d))).hom.ker) :=
  affineEtale_perfectoid_zero X (flatPrime c d) (associated c d)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The group
`H¹(Spec B∞, ℤ/p)` is the cokernel of `1 - F` on `B∞♭`. -/
public theorem circle_one : Nonempty ((affineEtale p.val 1).obj (CommRingCat.of X) ≃+
    Localization.Away (flatPrime c d) ⧸
      (oneSubFrobenius (Localization.Away (flatPrime c d)) p.property
      (tilt_natCast (flatPrime c d))).hom.range) :=
  affineEtale_perfectoid_one X (flatPrime c d) (associated c d)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The groups
`H^q(Spec B∞, ℤ/p)` vanish for all `q ≥ 2`. -/
public theorem circle_isZero (c : Cyclo p) (d : ℕ) (X : Type) [CommRing X]
    [Algebra Torus((p : ℕ), 𝒪[c.C], lattice (p : ℕ) d) X]
    [IsLocalization.Away (p.val : Torus((p : ℕ), 𝒪[c.C], lattice (p : ℕ) d)) X]
    (q : ℕ) (hq : 2 ≤ q) :
    IsZero ((affineEtale p.val q).obj (CommRingCat.of X)) := by
  obtain ⟨a⟩ := circle_tilting c d X q
  exact (affineEtale_characteristic_isZero (Localization.Away (flatPrime c d)) p.property
    (tilt_natCast (flatPrime c d)) q hq).of_iso a.toAddCommGrpIso

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; BS §9, Theorem 9.1, second proof. The vanishing in
degrees at least two on the generic ring used for the adic space of the circle. -/
public theorem genericRing_isZero (q : ℕ) (hq : 2 ≤ q) :
    IsZero ((affineEtale p.val q).obj (CommRingCat.of (GenericRing p.val (B)))) :=
  circle_isZero c d (GenericRing p.val (B)) q hq

end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
