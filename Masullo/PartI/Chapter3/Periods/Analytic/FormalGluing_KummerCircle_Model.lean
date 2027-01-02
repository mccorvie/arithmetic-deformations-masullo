module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Levels
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# The Kummer tower of the circle

Paper: Complete Theorem I.3.5.3.2, p. 103. The completed scalar extension of the Laurent polynomial
ring is the level zero of the integral Kummer tower in one coordinate. After inverting `p` the
levels `Bₘ = C⟨T^{±1/pᵐ}⟩` are finite étale over the ring of the circle, and domains.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open scoped KummerTorus NormedField Valued TensorProduct nonZeroDivisors
open KummerTorus (stage lattice transition localMap localMap_apply)
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Completion
variable (p : ℕ) {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

/-- An isomorphism of algebras extends to the completions. -/
private def extendEquiv (e : S ≃ₐ[R] T) : PComp(p, S) ≃+* PComp(p, T) :=
  RingEquiv.ofRingHom (KummerTorus.extend p e.toAlgHom).toRingHom
    (KummerTorus.extend p e.symm.toAlgHom).toRingHom
    (RingHom.ext fun x ↦ (KummerTorus.extend_comp p _ _ x).trans (by
      rw [show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R T from
        AlgHom.ext e.apply_symm_apply]
      exact KummerTorus.extend_id p x))
    (RingHom.ext fun x ↦ (KummerTorus.extend_comp p _ _ x).trans (by
      rw [show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R S from
        AlgHom.ext e.symm_apply_apply]
      exact KummerTorus.extend_id p x))

private theorem extendEquiv_of (e : S ≃ₐ[R] T) (x : S) :
    extendEquiv p e (algebraMap S _ x) = algebraMap T _ (e x) :=
  KummerTorus.extend_of p e.toAlgHom x

end Completion

section Circle
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => (p : ℕ)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) circleRing)
local notation "A" n:max => Torus(q, O, stage q 1 n)

/-- The exponents of level zero in one coordinate. -/
private def exponents (p : ℕ) [Fact p.Prime] : ℤ ≃+ stage p 1 0 :=
  (AddEquiv.funUnique (Fin 1) ℤ).symm.trans (KummerTorus.numerators p 1 0)

private def polynomialEquiv : O ⊗[ℤ] LaurentPolynomial ℤ ≃ₐ[O] AddMonoidAlgebra O (stage q 1 0) :=
  (AddMonoidAlgebra.scalarTensorEquiv ℤ O).trans
    (AddMonoidAlgebra.domCongr O O (exponents q))

private def completionEquiv : PComp(q, O ⊗[ℤ] LaurentPolynomial ℤ) ≃+* A 0 :=
  extendEquiv q (polynomialEquiv c)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The integral model `𝒪⟨T^{±1}⟩` of the circle is the
level zero of the integral Kummer tower in one coordinate. -/
def circleModel : Model ≃+* A 0 := completionEquiv c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The identification of the model of the circle with the
level zero takes the monomials `a Tᵏ` to the monomials `a Tᵏ`. -/
theorem circleModel_single (a : O) (k : ℤ) :
    circleModel c (algebraMap (O ⊗[ℤ] LaurentPolynomial ℤ) PComp(q, O ⊗[ℤ] LaurentPolynomial ℤ)
        (a ⊗ₜ[ℤ] AddMonoidAlgebra.single k 1)) =
      algebraMap (AddMonoidAlgebra O (stage q 1 0)) _
        (AddMonoidAlgebra.single (KummerTorus.numerators q 1 0 fun _ ↦ k) a) := by
  refine (extendEquiv_of q (polynomialEquiv c) _).trans (congrArg _ ?_)
  rw [← AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := ℤ) k a]
  refine (congrArg (AddMonoidAlgebra.domCongr O O (exponents q))
    ((AddMonoidAlgebra.scalarTensorEquiv ℤ O).apply_symm_apply _)).trans ?_
  exact AddMonoidAlgebra.mapDomain_single

private theorem prime_regular (n : ℕ) : (q : A n) ∈ (A n)⁰ :=
  KummerTorus.regular _ (KummerTorus.prime_norm c).1

private theorem loc_eq_localMap {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) :
    loc q f = localMap q (GenericRing q S) (GenericRing q T) f :=
  IsLocalization.ringHom_ext (Submonoid.powers (q : S)) (RingHom.ext fun x ↦
    (loc_eq q f x).trans (localMap_apply q (GenericRing q S) (GenericRing q T) f x).symm)

/-- The rings `Bₘ` of the Kummer tower of the circle. -/
@[expose] def circleRings : ℕ ⥤ CommRingCat.{0} := tower q 1 O ⋙ away q

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The ring of the circle is the level zero of the generic
Kummer tower. -/
def circleBase : (fibreTest c circleRing).R ≃+* (circleRings c).obj 0 :=
  ((away q).mapIso (RingEquiv.toCommRingCatIso (circleModel c))).commRingCatIsoToRingEquiv

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The levels `Bₘ` are finite étale over `B₀`. -/
theorem circleRings_finiteEtale (n : ℕ) :
    ((circleRings c).map (homOfLE n.zero_le)).hom.Finite ∧
      ((circleRings c).map (homOfLE n.zero_le)).hom.Etale := by
  let f : A 0 →+* A n := (transition q 1 O n.zero_le).toRingHom
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let := KummerTorus.awayAlgebra q (GenericRing q (A 0)) (GenericRing q (A n)) f
  let := KummerTorus.awayAction q (GenericRing q (A n)) (KummerTorus.finiteAction (d := 1) (R := O) q n)
  have := KummerTorus.awayComm q (GenericRing q (A 0)) (GenericRing q (A n)) f
    (KummerTorus.finiteAction q n) (KummerTorus.fixes_base q 1 n)
  have h : TauCeti.Algebra.IsFiniteEtaleTorsor (Fin 1 → rootsOfUnity (q ^ n) O)
    (GenericRing q (A 0)) (GenericRing q (A n)) := KummerTorus.cycloTorsor c 1 n
  have e : ((circleRings c).map (homOfLE n.zero_le)).hom =
      algebraMap (GenericRing q (A 0)) (GenericRing q (A n)) := loc_eq_localMap f
  have h₁ : Module.Finite (GenericRing q (A 0)) (GenericRing q (A n)) :=
    Algebra.IsFiniteEtaleTorsor.finite (G := Fin 1 → rootsOfUnity (q ^ n) O)
  have h₂ : Algebra.Etale (GenericRing q (A 0)) (GenericRing q (A n)) :=
    Algebra.IsFiniteEtaleTorsor.etale (G := Fin 1 → rootsOfUnity (q ^ n) O)
  have h₃ : (algebraMap (GenericRing q (A 0)) (GenericRing q (A n))).Finite ∧
      (algebraMap (GenericRing q (A 0)) (GenericRing q (A n))).Etale :=
    ⟨RingHom.finite_algebraMap.mpr h₁, RingHom.etale_algebraMap.mpr h₂⟩
  rw [e]
  exact h₃

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The levels `Bₘ` are domains, by their Gauss norms. -/
theorem circleRings_isDomain (n : ℕ) : IsDomain ((circleRings c).obj n) := by
  obtain ⟨w, -⟩ := (KummerTorus.cycloGauss c 1 (stage q 1 n)).1
  have hn : Nontrivial (A n) :=
    ⟨q, 1, fun e ↦ (KummerTorus.nonunit (R := O) (p := q) (stage q 1 n)).out (e.symm ▸ isUnit_one)⟩
  have : Nontrivial (GenericRing q (A n)) :=
    (KummerTorus.away_injective (GenericRing q (A n)) (prime_regular c n)).nontrivial
  have : NoZeroDivisors (GenericRing q (A n)) := ⟨fun {x y} h ↦ by
    have h' : w x * w y = 0 := (map_mul w x y).symm.trans ((congrArg w h).trans (map_zero w))
    exact (mul_eq_zero.mp h').imp w.eq_zero.mp w.eq_zero.mp⟩
  exact (NoZeroDivisors.to_isDomain (GenericRing q (A n)) :)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The rings `Bₘ = C⟨T^{±1/pᵐ}⟩`, as finite étale algebras
over the ring of the circle. -/
@[expose] def circleTower : RingTower (fibreTest c circleRing) where
  ring := circleRings c
  base := (circleBase c).toRingHom
  finite n := (circleRings_finiteEtale c n).1.comp (circleBase c).finite
  etale n := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (circleBase c).bijective) (circleRings_finiteEtale c n).2
  domain n := circleRings_isDomain c n

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
