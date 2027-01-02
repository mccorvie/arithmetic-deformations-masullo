module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Rings
public import StacksFrontier.AlgebraicGeometry.Crystalline.SpecSchemeThickening

/-!
# Comparison with the envelope of the special fibre at a finite precision

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `Eᵃ` be the tensor-power PD envelope of the special fibre of a chart over `(S, pS, γ)`. The
divided power ring `Dᵃ/pⁿ⁺¹` is isomorphic to `Eᵃ/pⁿ⁺¹` with its quotient divided powers.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (C : DiagonalChart f) (a n : ℕ)

local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C a)
local notation "E" => DividedPowerEnvelope.object (fibreEnvelope p N C a)

/-- The envelope of the special fibre modulo `pⁿ⁺¹`, with its quotient divided powers. -/
@[expose] def specialLevelRing : DividedPowerRing.{u} :=
  pAdicLevelRing (E).ideal (E).dividedPowers p.val (fibre_level p N C a n)

/-- The comparison map on `Dᵃ/pⁿ⁺¹`. -/
@[expose] def specialLevelHom : levelRing p N C a n ⟶ specialLevelRing p N C a n :=
  DividedPowers.DPMorphism.mk' (levelPowers_fibre p N C a n)

/-- On representatives it is the map to the envelope of the special fibre. -/
theorem specialLevelHom_class (x : D) :
    (specialLevelHom p N C a n).toRingHom (levelClass p N C a n x) =
      Ideal.Quotient.mk (pI E ^ (n+1)) (toFibre p N C a x) := rfl

theorem specialLevelHom_bijective :
    Function.Bijective (specialLevelHom p N C a n).toRingHom := toFibre_bijective p N C a (n+1)

/-- The divided power ideals correspond to each other. -/
theorem specialLevelHom_ideal : (specialLevelRing p N C a n).ideal ≤
    (levelRing p N C a n).ideal.map (specialLevelHom p N C a n).toRingHom := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
  obtain ⟨z, hz⟩ := (specialLevelHom_bijective p N C a n).2 (Ideal.Quotient.mk _ j)
  obtain ⟨d, rfl⟩ := levelClass_surjective p N C a n z
  have hd : toFibre p N C a d - j ∈ pI E ^ (n+1) := Ideal.Quotient.eq.mp hz
  have hd' : toFibre p N C a d ∈ (E).ideal := by
    have := (E).ideal.add_mem ((fibre_level p N C a n).1 hd) hj
    rwa [sub_add_cancel] at this
  exact hz ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (comap_toFibre p N C a hd'))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At precision `n+1` the ordinary PD envelope and
the tensor-power envelope of the special fibre agree as divided power rings. The divided powers
are on the full kernels to the functions modulo `p`. -/
def specialLevelIso : levelRing p N C a n ≅ specialLevelRing p N C a n :=
  let e := RingEquiv.ofBijective (specialLevelHom p N C a n).toRingHom
    (specialLevelHom_bijective p N C a n)
  { hom := specialLevelHom p N C a n
    inv := DividedPowers.DPMorphism.mk' (f := e.symm.toRingHom)
      (DividedPowers.isDPMorphism_of_inverse (specialLevelHom p N C a n).toRingHom _
        e.symm_apply_apply e.apply_symm_apply (specialLevelHom_ideal p N C a n)
        (specialLevelHom p N C a n).isDPMorphism)
    hom_inv_id := DividedPowers.DPMorphism.ext (funext e.symm_apply_apply)
    inv_hom_id := DividedPowers.DPMorphism.ext (funext e.apply_symm_apply) }

private theorem specialLevelIso_aux :
    (specialLevelIso p N C a n).hom = specialLevelHom p N C a n := rfl

theorem specialLevelIso_hom : (specialLevelIso p N C a n).hom = specialLevelHom p N C a n :=
  specialLevelIso_aux p N C a n

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
