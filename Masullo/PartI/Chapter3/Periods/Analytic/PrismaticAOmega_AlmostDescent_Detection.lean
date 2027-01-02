module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Reflection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Quotient

/-!
# Almost descent for Amitsur cohomology

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Almost faithful flatness detects the class in the quotient by boundaries in each degree.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open PiTensorProduct TensorProduct
open scoped TensorProduct

universe u v w

variable (R : Type u) (S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "PowT" => fun n : ℕ => ⨂[R] _ : Fin n, S

open TauCeti.Almost

theorem exact_of_faithful (J : BasicSetup R)
    (hf : TauCeti.Almost.Module.FaithfullyFlat
      ((TauCeti.Almost.Module.toAlmost J).obj (ModuleCat.of R S)))
    (a : R) (ha : a ∈ J.ideal)
    (n : ℕ) (x : (PowT) (n+1)) (hx : boundary R S (n+1) x = 0) :
    ∃ y : (PowT) n, boundary R S n y = a • x := by
  have hz := element_detect R S J hf _
    (quotient_tmul R S (boundary R S n) x _ (unit_tmul_boundary R S n x hx)) a ha
  rw [← map_smul] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mp hz


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
