module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_Tensor
public import TauCeti.RingTheory.Almost.Flat

/-!
# Small values of linear functionals

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Almost faithful flatness detects the obstruction module. This avoids dividing by the degree of a covering.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open TensorProduct TauCeti.Almost

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- A finite projective, faithfully flat algebra in the almost sense
admits scaled linear retractions for every element of the almost ideal. -/
theorem functional_of_almost_faithful (J : BasicSetup R)
    (hp : J.IsAlmostFiniteProjective S)
    (hf : TauCeti.Almost.Module.FaithfullyFlat
      ((TauCeti.Almost.Module.toAlmost J).obj (ModuleCat.of R S)))
    (a : R) (ha : a ∈ J.ideal) : ∃ f : S →ₗ[R] R, f 1 = a := by
  apply functional_of_detection R S J hp _ a ha
  exact (TauCeti.Almost.Module.faithfullyFlat_toAlmost_obj_iff _ |>.mp hf).2
    (ModuleCat.of R (R ⧸ values R S))

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
