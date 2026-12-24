module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
public import TauCeti.RingTheory.Etale.Torsor.GaloisMap

/-!
# The Čech rings at finite Kummer level

Paper: Complete I.3.5.3.1, p. 102, via BS Theorem 17.2 and BMS §9.
These are generic-fibre tensor products. Normalization, completion and
passage to continuous cochains are separate operations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct NormedField Valued
open PiTensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Finite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ) (n : ℕ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "K" => Kn(q, c, b, U, n)
local notation "B" => GenericRing q A
local notation "G" => (Fin d → rootsOfUnity (q ^ n) O)

local instance nonzeroPower : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
local instance stageAlgebra : Algebra B K := awayAlgebra q B K (base c b U n)
local instance stageAction : MulSemiringAction G K := awayAction q K (finiteTwist c b U n)
local instance stageComm : SMulCommClass G B K :=
  awayComm q B K (base c b U n) (finiteTwist c b U n) (finiteTwist_base c b U n)
local instance stageTorsor : TauCeti.Algebra.IsFiniteEtaleTorsor G B K :=
  EnlargedKummer.torsor c b U n

/-- Each Čech ring of the finite generic Kummer cover in vertex coordinates. -/
def finiteCech (k : ℕ) : (⨂[B] _ : Fin (k+1), K) ≃ₐ[B] ((Fin k → G) → K) :=
  TauCeti.Algebra.IsFiniteEtaleTorsor.iterGaloisMap G B K k

theorem finiteCech_apply {k : ℕ} (a : Fin (k+1) → K) (g : Fin k → G) :
    finiteCech c b U n k (tprod B a) g = a 0 * ∏ i, g i • a i.succ :=
  TauCeti.Algebra.IsFiniteEtaleTorsor.iterGaloisMap_tprod a g

/-- Under the torsor equivalence the first Čech differential becomes
the group cochain differential, with the convention γx − x. -/
theorem finiteCech_boundary (x : K) (g : G) :
    TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G B K
      ((1 : K) ⊗ₜ[B] x - x ⊗ₜ[B] (1 : K)) g = g • x - x := by
  rw [map_sub, Pi.sub_apply, TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap_tmul,
    TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap_tmul, one_mul, smul_one, mul_one]

end Finite

end Masullo.Foundations.PrismaticSite.AOmega
