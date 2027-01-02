module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_Faithful

/-!
# Base change of an almost setup along the coefficient map

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. A scalar in the original ideal gives a scaled functional on the actual algebra over the changed base.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open TensorProduct TauCeti.Almost

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

variable {V : Type*} [CommRing V] (J : BasicSetup V) (φ : V →+* R)

/-- Use the image ideal in the ring of sections. -/
@[expose] def sectionSetup : BasicSetup R :=
  letI := φ.toAlgebra
  J.baseChange R

theorem sectionSetup_mem (x : V) (hx : x ∈ J.ideal) :
    φ x ∈ (sectionSetup R J φ).ideal := by
  let := φ.toAlgebra
  rw [sectionSetup, BasicSetup.baseChange_ideal]
  exact Ideal.mem_map_of_mem φ hx

/-- Almost finite projectivity and faithful flatness at the new base. -/
@[expose] def finiteFaithful : Prop :=
  (sectionSetup R J φ).IsAlmostFiniteProjective S ∧
    TauCeti.Almost.Module.FaithfullyFlat
      ((TauCeti.Almost.Module.toAlmost (sectionSetup R J φ)).obj (ModuleCat.of R S))

theorem functional_at_base (h : finiteFaithful R S J φ) (x : V) (hx : x ∈ J.ideal) :
    ∃ f : S →ₗ[R] R, f 1 = φ x :=
  functional_of_almost_faithful R S (sectionSetup R J φ) h.1 h.2 _
    (sectionSetup_mem R J φ x hx)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
