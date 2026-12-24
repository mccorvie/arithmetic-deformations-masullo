module

public import Masullo.PartIV.Chapter2.FixedDiscRings
public import Masullo.PartIV.Chapter2.ModuliParameterChange
import Mathlib.CategoryTheory.Whiskering
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import Masullo.PartIV.Chapter2.ElementaryDivisors

/-! Complete Part IV, Chapter 2, §IV.2.2.4 ("Families with the arithmetic discs fixed",
`sht:fixedfamily`, pp. 415–416), moduli functor and comparison theorems:
* The moduli groupoid `Sht^{fix}_{G,r}` (`FixedShtuka`), its zero-order lattice-identification
  condition, functorial pullback along `R → R'`, and scalar-extension natural transformation
  `Sht^{fix}_{G,r} → Sht_{G,r}`.
* Equalizer exactness and faithfully flat descent for `Sht^{fix}_{G,r}` (p. 415).
* Coincidence with `Sht_{G,r}` at `R = A`, retention of `P^+_{w,j,A}` and the division fields
  `E_{w,j}` at `R = F`, and commutation with finite field extensions `K / F` (pp. 415–416). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

section FixedModuli

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.2.4, p. 415. The two-leg moduli diagram for `Sht^{fix}_{G,r}(R)` using
the fixed-arithmetic-disc rings (IV.2.2.4.1). -/
@[expose] def fixedShtukaDiagram (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    ModuliDiagram (FixedGlobalDisc F H R) (PunctureIndex F H)
      (fun x => FixedPuncturedDisc G x.v x.w R (x.level + 1)) where
  iMap x := fixedGlobalToPuncturedDisc G x.v x.w R (x.level + 1)
  sMap x :=
    (fixedPuncturedDiscFrob G x.v x.w R (canonicalLocalGround g x.liesOver) x.level).comp
      (fixedGlobalToPuncturedDisc G x.v x.w R x.level)

/-- Paper: Complete IV.2.2.4, p. 415. The moduli groupoid `Sht^{fix}_{G,r}(R)` defined by
(IV.2.2.1.1) with the fixed-arithmetic-disc rings (IV.2.2.4.1). -/
@[expose] def FixedShtuka (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) : Type _ :=
  (fixedShtukaDiagram G R).toGroupoid r

instance instGroupoidFixedShtuka (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) : Groupoid (FixedShtuka G R r) :=
  inferInstanceAs (Groupoid ((fixedShtukaDiagram G R).toGroupoid r))

/-- Paper: Complete IV.2.2.4, p. 415. The zero-local-order (lattice-identification) condition on
an object `X` of `Sht^{fix}_{G,r}(R)` at a puncture `x = (v, w, hw, j)`: the comparison
`X.iso.eval x` arises by scalar extension along `P^+_{w,j+1}(R) → P_{w,j+1}(R)` from an
isomorphism between the two lattices `f_{j+1}^* M^+_j` and `M^+_{j+1}`. -/
@[expose] def FixedShtuka.IdentifiesLattices {G : IntegralModel c} {R : Type*} [CommRing R]
    [Algebra (𝓞 F) R] {r : ℕ} (X : FixedShtuka G R r) (x : PunctureIndex F H) : Prop :=
  let ι := algebraMap (FixedDivisionDisc G x.v x.w R (x.level + 1))
    (FixedPuncturedDisc G x.v x.w R (x.level + 1))
  let sPlus := (fixedDivisionDiscFrob G x.v x.w R (canonicalLocalGround g x.liesOver) x.level).comp
    (fixedGlobalToDivisionDisc G x.v x.w R x.level)
  let iPlus := fixedGlobalToDivisionDisc G x.v x.w R (x.level + 1)
  ∃ (e : PullbackModule sPlus X.obj.carrier ≃ₗ[FixedDivisionDisc G x.v x.w R (x.level + 1)]
      PullbackModule iPlus X.obj.carrier)
    (hs : ι.comp sPlus = (fixedShtukaDiagram G R).sMap x)
    (hi : ι.comp iPlus = (fixedShtukaDiagram G R).iMap x),
    ((PullbackModule.congr hs X.obj.carrier).symm.trans
      ((PullbackModule.compEquiv sPlus ι X.obj.carrier).symm.trans
        ((PullbackModule.mapEquiv ι e).trans
          ((PullbackModule.compEquiv iPlus ι X.obj.carrier).trans
            (PullbackModule.congr hi X.obj.carrier))))) =
      X.iso.eval x

section

private theorem tensorRingHom_ext {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra A B] [Algebra A C]
    {f g : B ⊗[A] C →+* D} (h : ∀ b c, f (b ⊗ₜ[A] c) = g (b ⊗ₜ[A] c)) : f = g := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b c => exact h b c
  | add z t hz ht => rw [map_add, map_add, hz, ht]

private theorem fixedGlobal_baseChange_tmul {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (s : PowerSeries (𝓞 H)) (a : R) :
    FixedGlobalDisc.baseChange F H f (s ⊗ₜ[𝓞 F] a) = s ⊗ₜ[𝓞 F] f a :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem fixedRestriction_baseChange (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (FixedPuncturedDisc.baseChange G v w R j f).comp (fixedGlobalToPuncturedDisc G v w R j) =
      (fixedGlobalToPuncturedDisc G v w R' j).comp (FixedGlobalDisc.baseChange F H f) := by
  refine tensorRingHom_ext (A := 𝓞 F) ?_
  intro s a
  change FixedPuncturedDisc.baseChange G v w R j f
        (algebraMap _ _ (fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] a))) =
      algebraMap _ _ (fixedGlobalToDivisionDisc G v w R' j
        (FixedGlobalDisc.baseChange F H f (s ⊗ₜ[𝓞 F] a)))
  rw [FixedPuncturedDisc.baseChange_algebraMap, fixedGlobal_baseChange_tmul]
  apply congrArg (algebraMap (FixedDivisionDisc G v w R' j) (FixedPuncturedDisc G v w R' j))
  apply (FixedDivisionDisc.isRingTowerLimit G v w R' j).ext
  intro m
  simp only [FixedDivisionDisc.π_baseChange, π_fixedGlobalToDivisionDisc_tmul,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

private theorem fixedRestriction_tmul (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (s : PowerSeries (𝓞 H)) (a : R) :
    fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] a) =
      FixedDivisionDisc.fromBase G v w R j
        (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)) *
      FixedDivisionDisc.fromParam G v w R j a := by
  apply (FixedDivisionDisc.isRingTowerLimit G v w R j).ext
  intro m
  simp only [π_fixedGlobalToDivisionDisc_tmul, map_mul, FixedDivisionDisc.π_fromBase,
    FixedDivisionDisc.π_fromParam, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem fixedDivision_baseChange_generators (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (b : DivisionDisc G v w (𝓞 F) j) (a : R) :
    FixedDivisionDisc.baseChange G v w R j f (FixedDivisionDisc.fromBase G v w R j b) =
        FixedDivisionDisc.fromBase G v w R' j b ∧
      FixedDivisionDisc.baseChange G v w R j f (FixedDivisionDisc.fromParam G v w R j a) =
        FixedDivisionDisc.fromParam G v w R' j (f a) := by
  constructor <;> apply (FixedDivisionDisc.isRingTowerLimit G v w R' j).ext <;> intro m
  · simp only [FixedDivisionDisc.π_baseChange, FixedDivisionDisc.π_fromBase,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  · simp only [FixedDivisionDisc.π_baseChange, FixedDivisionDisc.π_fromParam,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end

theorem fixedPuncturedDisc_baseChange_comm_i (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : PunctureIndex F H) :
    (FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) f).comp
        ((fixedShtukaDiagram G R).iMap x) =
      ((fixedShtukaDiagram G R').iMap x).comp (FixedGlobalDisc.baseChange F H f) := by
  dsimp only [fixedShtukaDiagram]
  exact fixedRestriction_baseChange G x.v x.w (x.level + 1) f

theorem fixedPuncturedDisc_baseChange_comm_s (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : PunctureIndex F H) :
    (FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) f).comp
        ((fixedShtukaDiagram G R).sMap x) =
      ((fixedShtukaDiagram G R').sMap x).comp (FixedGlobalDisc.baseChange F H f) := by
  let v := x.v
  let w := x.w
  let j := x.level
  let L := canonicalLocalGround g x.liesOver
  refine tensorRingHom_ext (A := 𝓞 F) ?_
  intro s a
  change FixedPuncturedDisc.baseChange G v w R (j + 1) f
      (fixedPuncturedDiscFrob G v w R L j
        (algebraMap _ _ (fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] a)))) =
    fixedPuncturedDiscFrob G v w R' L j
      (algebraMap _ _ (fixedGlobalToDivisionDisc G v w R' j
        (FixedGlobalDisc.baseChange F H f (s ⊗ₜ[𝓞 F] a))))
  let b := globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)
  simp only [fixedGlobal_baseChange_tmul, fixedPuncturedDiscFrob_algebraMap,
    FixedPuncturedDisc.baseChange_algebraMap, fixedRestriction_tmul, map_mul]
  rw [(fixedDivisionDiscFrob_characterize G v w R L j b a).1,
    (fixedDivisionDiscFrob_characterize G v w R L j b a).2,
    (fixedDivision_baseChange_generators G v w (j + 1) f
      (divisionDiscFrob G (𝓞 F) L j b) a).1,
    (fixedDivision_baseChange_generators G v w (j + 1) f
      (divisionDiscFrob G (𝓞 F) L j b) a).2,
    (fixedDivisionDiscFrob_characterize G v w R' L j b (f a)).1,
    (fixedDivisionDiscFrob_characterize G v w R' L j b (f a)).2]

/-- Paper: Complete IV.2.2.4, p. 415. Functorial pullback
`Sht^{fix}_{G,r}(R) ⥤ Sht^{fix}_{G,r}(R')` along `f : R →ₐ[A] R'`. -/
@[expose] def FixedShtuka.pullback (G : IntegralModel c) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (r : ℕ) :
    FixedShtuka G R r ⥤ FixedShtuka G R' r :=
  ModuliDiagram.pushforward (D₁ := fixedShtukaDiagram G R) (D₂ := fixedShtukaDiagram G R')
    (FixedGlobalDisc.baseChange F H f)
    (fun x => FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) f)
    (fixedPuncturedDisc_baseChange_comm_i G f)
    (fixedPuncturedDisc_baseChange_comm_s G f) r

section

private theorem localRestriction_base (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (s : PowerSeries (𝓞 H)) :
    localFamilyDiscMap F H w R (GlobalDisc.fromBase F H R s) =
      LocalDisc.fromBase F H w R (PowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) s) := by
  change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w R)
      (PowerSeries.map Algebra.TensorProduct.includeLeftRingHom s) =
    PowerSeries.map (LocalCoeffRing.fromInt F H w R)
      (PowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) s)
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map]
  rw [show Algebra.TensorProduct.includeLeftRingHom (R := 𝓞 F) (B := R)
      (PowerSeries.coeff n s) = PowerSeries.coeff n s ⊗ₜ[𝓞 F] (1 : R) from rfl,
    LocalCoeffRing.fromBaseTensor_tmul, map_one, mul_one]

private theorem localRestriction_param (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (a : R) :
    localFamilyDiscMap F H w R (GlobalDisc.fromParam F H R a) =
      PowerSeries.C (LocalCoeffRing.fromParam F H w R a) := by
  change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w R)
    (PowerSeries.C ((1 : 𝓞 H) ⊗ₜ[𝓞 F] a)) = _
  rw [PowerSeries.map_C, LocalCoeffRing.fromBaseTensor_tmul, map_one, map_one, one_mul]

private theorem localBaseChange_fromBase (w : HeightOneSpectrum (𝓞 H))
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (s : PowerSeries (w.adicCompletionIntegers H)) :
    LocalDisc.baseChange F H w (Algebra.ofId (𝓞 F) R) (LocalDisc.fromBase F H w (𝓞 F) s) =
      LocalDisc.fromBase F H w R s := by
  apply PowerSeries.ext
  intro n
  simp only [LocalDisc.baseChange, LocalDisc.fromBase]
  exact RingHom.congr_fun (LocalCoeffRing.baseChange_comp_fromInt F H w
    (Algebra.ofId (𝓞 F) R)) _

private theorem fixedRestriction_compare (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    (fixedToPuncturedDisc G v w R j).comp (fixedGlobalToPuncturedDisc G v w R j) =
      (globalToPuncturedDisc G v w R j).comp (fixedToGlobalDisc F H R) := by
  refine tensorRingHom_ext (A := 𝓞 F) ?_
  intro s a
  change fixedToPuncturedDisc G v w R j
      (algebraMap _ _ (fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] a))) =
    algebraMap _ _ (toDivisionDisc G v w R j
      (localFamilyDiscMap F H w R (fixedToGlobalDisc F H R (s ⊗ₜ[𝓞 F] a))))
  rw [fixedToPuncturedDisc_algebraMap]
  apply congrArg (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j))
  rw [fixedRestriction_tmul, fixedToGlobalDisc_tmul, map_mul, map_mul, map_mul,
    (fixedToDivisionDisc_characterize G v w R j
      (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)) a).1,
    (fixedToDivisionDisc_characterize G v w R j
      (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)) a).2,
    localRestriction_param]
  have hb := RingHom.congr_fun
    (DivisionDisc.baseChange_comp_toDivisionDisc G v w j (Algebra.ofId (𝓞 F) R))
    (localFamilyDiscMap F H w (𝓞 F) (GlobalDisc.fromBase F H (𝓞 F) s))
  simp only [RingHom.comp_apply] at hb
  rw [globalToDivisionDisc, RingHom.comp_apply, hb, localRestriction_base,
    localRestriction_base, localBaseChange_fromBase]

end

theorem fixedToPuncturedDisc_comm_i (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : PunctureIndex F H) :
    (fixedToPuncturedDisc G x.v x.w R (x.level + 1)).comp ((fixedShtukaDiagram G R).iMap x) =
      ((shtukaDiagram G R).iMap x).comp (fixedToGlobalDisc F H R) := by
  exact fixedRestriction_compare G x.v x.w (x.level + 1) R

theorem fixedToPuncturedDisc_comm_s (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (x : PunctureIndex F H) :
    (fixedToPuncturedDisc G x.v x.w R (x.level + 1)).comp ((fixedShtukaDiagram G R).sMap x) =
      ((shtukaDiagram G R).sMap x).comp (fixedToGlobalDisc F H R) := by
  let v := x.v
  let w := x.w
  let j := x.level
  let L := canonicalLocalGround g x.liesOver
  refine tensorRingHom_ext (A := 𝓞 F) ?_
  intro s a
  change fixedToPuncturedDisc G v w R (j + 1)
      (fixedPuncturedDiscFrob G v w R L j
        (algebraMap _ _ (fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] a)))) =
    puncturedDiscFrob G R L j (algebraMap _ _
      (globalToDivisionDisc G v w R j (fixedToGlobalDisc F H R (s ⊗ₜ[𝓞 F] a))))
  rw [fixedPuncturedDiscFrob_algebraMap, fixedToPuncturedDisc_algebraMap,
    ← RingHom.comp_apply (puncturedDiscFrob G R L j), puncturedDiscFrob_comp_algebraMap,
    RingHom.comp_apply]
  apply congrArg (algebraMap (DivisionDisc G v w R (j + 1))
    (PuncturedDivisionDisc G v w R (j + 1)))
  let b := globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)
  rw [fixedRestriction_tmul, map_mul,
    (fixedDivisionDiscFrob_characterize G v w R L j b a).1,
    (fixedDivisionDiscFrob_characterize G v w R L j b a).2, map_mul,
    (fixedToDivisionDisc_characterize G v w R (j + 1) (divisionDiscFrob G (𝓞 F) L j b) a).1,
    (fixedToDivisionDisc_characterize G v w R (j + 1) (divisionDiscFrob G (𝓞 F) L j b) a).2,
    fixedToGlobalDisc_tmul, map_mul, map_mul]
  have hFrobBase (z : LocalDisc F H w (𝓞 F)) :=
    RingHom.congr_fun (divisionDiscFrob_comp_toDivisionDisc G (𝓞 F) L j) z
  have hFrobFamily (z : LocalDisc F H w R) :=
    RingHom.congr_fun (divisionDiscFrob_comp_toDivisionDisc G R L j) z
  have hBase (z : PowerSeries (w.adicCompletionIntegers H)) :=
    RingHom.congr_fun (familyLocalFrobenius_fromBase G L (𝓞 F)) z
  have hFamily (z : PowerSeries (w.adicCompletionIntegers H)) :=
    RingHom.congr_fun (familyLocalFrobenius_fromBase G L R) z
  have hChange (z : LocalDisc F H w (𝓞 F)) :=
    RingHom.congr_fun
      (DivisionDisc.baseChange_comp_toDivisionDisc G v w (j + 1) (Algebra.ofId (𝓞 F) R)) z
  simp only [RingHom.comp_apply] at hFrobBase hFrobFamily hBase hFamily hChange
  dsimp only [b, globalToDivisionDisc, RingHom.comp_apply]
  dsimp only [v, w, j] at hFrobBase hFrobFamily hBase hFamily hChange ⊢
  apply congrArg₂ (· * ·)
  · rw [hFrobBase, hFrobFamily, localRestriction_base, localRestriction_base,
      hBase, hFamily, hChange, localBaseChange_fromBase]
  · rw [hFrobFamily, localRestriction_param, familyLocalFrobenius_fromParam]

/-- Paper: Complete IV.2.2.4, p. 415. The natural transformation
`Sht^{fix}_{G,r}(R) ⥤ Sht_{G,r}(R)` induced by scalar extension from (IV.2.2.4.1) to
(IV.2.1.1.2) and (IV.2.1.1.5). -/
@[expose] def FixedShtuka.toShtuka (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (r : ℕ) :
    FixedShtuka G R r ⥤ (shtukaDiagram G R).toGroupoid r :=
  ModuliDiagram.pushforward (D₁ := fixedShtukaDiagram G R) (D₂ := shtukaDiagram G R)
    (fixedToGlobalDisc F H R)
    (fun x => fixedToPuncturedDisc G x.v x.w R (x.level + 1))
    (fixedToPuncturedDisc_comm_i G R)
    (fixedToPuncturedDisc_comm_s G R) r

/-! ### Faithfully flat descent for `Sht^{fix}_{G,r}` (p. 415) -/

section FixedDescent

variable {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
variable [Algebra R R'] [IsScalarTower (𝓞 F) R R']

section

open Algebra.TensorProduct (includeLeft includeRight)

-- The tensor, tower and localization arguments follow the corresponding
-- private equalizer lemmas in ModuliDescent.
private theorem tensorUnit_equalizer {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]
    (x : S ⊗[R] M) :
    (includeLeft (R := R) (S := R)).toLinearMap.rTensor M x =
      (includeRight (R := R)).toLinearMap.rTensor M x ↔
      ∃ y : M, (1 : S) ⊗ₜ[R] y = x := by
  let i : M →ₗ[R] S ⊗[R] M := TensorProduct.mk R S M 1
  let Q := (S ⊗[R] M) ⧸ LinearMap.range i
  let q : S ⊗[R] M →ₗ[R] Q := (LinearMap.range i).mkQ
  let a := (TensorProduct.assoc R S S M).toLinearMap
  let l : S →ₗ[R] S ⊗[R] S := (includeLeft (R := R) (S := R)).toLinearMap
  let r : S →ₗ[R] S ⊗[R] S := (includeRight (R := R)).toLinearMap
  have hl : (q.lTensor S).comp (a.comp (l.rTensor M)) = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      l, a, Algebra.TensorProduct.includeLeft_apply, AlgHom.toLinearMap_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.zero_apply]
    have hq : q (1 ⊗ₜ[R] m) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self i m)
    rw [hq, TensorProduct.tmul_zero]
  have hr : (q.lTensor S).comp (a.comp (r.rTensor M)) = (TensorProduct.mk R S Q 1).comp q := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s m
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      r, a, Algebra.TensorProduct.includeRight_apply, AlgHom.toLinearMap_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.mk_apply]
  constructor
  · intro h
    have h' : (1 : S) ⊗ₜ[R] q x = 0 := by
      have hlx := LinearMap.congr_fun hl x
      have hrx := LinearMap.congr_fun hr x
      exact hrx.symm.trans ((congrArg (fun z => q.lTensor S (a z)) h.symm).trans hlx)
    exact (Submodule.Quotient.mk_eq_zero _).mp
      ((Module.FaithfullyFlat.one_tmul_eq_zero_iff R Q (A := S) (q x)).mp h')
  · rintro ⟨y, rfl⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    simp only [AlgHom.toLinearMap_apply, map_one]

private def tensorReassoc (A R S K : Type*) [CommRing A] [CommRing R] [CommRing S]
    [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A K] : (S ⊗[R] (R ⊗[A] K)) ≃+* (K ⊗[A] S) :=
  (Algebra.TensorProduct.cancelBaseChange A R R S K).toRingEquiv.trans
    (Algebra.TensorProduct.comm A S K).toRingEquiv

private theorem tensorReassoc_tmul {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A K] (s : S) (r : R) (k : K) :
    tensorReassoc A R S K (s ⊗ₜ[R] (r ⊗ₜ[A] k)) = k ⊗ₜ[A] (r • s) :=
  rfl

private theorem tensorReassoc_natural {A R S T K : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing T] [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A T] [Algebra R T] [IsScalarTower A R T] [Algebra A K] (f : S →ₐ[R] T)
    (x : S ⊗[R] (R ⊗[A] K)) :
    (Algebra.TensorProduct.map (AlgHom.id A K) (f.restrictScalars A))
        (tensorReassoc A R S K x) =
      tensorReassoc A R T K (f.toLinearMap.rTensor (R ⊗[A] K) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul r k =>
      rw [tensorReassoc_tmul, Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        tensorReassoc_tmul]
      exact congrArg (fun u => k ⊗ₜ[A] u) (f.toLinearMap.map_smul r s)

private theorem tensorRing_equalizer {A R S K : Type*} [CommRing A] [CommRing R] [CommRing S]
    [CommRing K] [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra A K] [Module.FaithfullyFlat R S] :
    IsEqualizerRingSeq
      (Algebra.TensorProduct.map (AlgHom.id A K) (IsScalarTower.toAlgHom A R S)).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id A K)
        ((includeLeft (R := R) (S := R) (A := S) (B := S)).restrictScalars A)).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id A K)
        ((includeRight (R := R) (A := S) (B := S)).restrictScalars A)).toRingHom := by
  let m := Algebra.TensorProduct.map (AlgHom.id A K) (IsScalarTower.toAlgHom A R S)
  let p₁ := includeLeft (R := R) (S := R) (A := S) (B := S)
  let p₂ := includeRight (R := R) (A := S) (B := S)
  let e := tensorReassoc A R S K
  let a := Algebra.TensorProduct.comm A K R
  have hm (x : K ⊗[A] R) : m x = e (1 ⊗ₜ[R] a x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul k r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, tensorReassoc_tmul]
      exact congrArg (fun u => k ⊗ₜ[A] u) (Algebra.algebraMap_eq_smul_one _)
  have hinj : Function.Injective (TensorProduct.mk R S (R ⊗[A] K) 1) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R (R ⊗[A] K) (A := S) (x - y)).mp
    exact ((TensorProduct.mk R S (R ⊗[A] K) 1).map_sub x y).trans (sub_eq_zero.mpr hxy)
  refine ⟨fun x y h => a.injective (hinj (e.injective
    ((hm x).symm.trans (h.trans (hm y))))), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective x
  change (Algebra.TensorProduct.map (AlgHom.id A K) (p₁.restrictScalars A)) (e z) =
    (Algebra.TensorProduct.map (AlgHom.id A K) (p₂.restrictScalars A)) (e z) ↔ ∃ y, m y = e z
  rw [tensorReassoc_natural, tensorReassoc_natural,
    (tensorReassoc A R (S ⊗[R] S) K).injective.eq_iff, tensorUnit_equalizer]
  simp only [hm, e.injective.eq_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨a.symm y, by rw [a.apply_symm_apply, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨a y, hy⟩

private theorem ringTower_equalizer {A₀ A₁ A₂ : ℕ → Type*}
    [∀ n, CommRing (A₀ n)] [∀ n, CommRing (A₁ n)] [∀ n, CommRing (A₂ n)]
    {L₀ L₁ L₂ : Type*} [CommRing L₀] [CommRing L₁] [CommRing L₂]
    {t₀ : ∀ n, A₀ (n + 1) →+* A₀ n} {t₁ : ∀ n, A₁ (n + 1) →+* A₁ n}
    {t₂ : ∀ n, A₂ (n + 1) →+* A₂ n}
    {π₀ : ∀ n, L₀ →+* A₀ n} {π₁ : ∀ n, L₁ →+* A₁ n} {π₂ : ∀ n, L₂ →+* A₂ n}
    (l₀ : TauCeti.IsRingTowerLimit t₀ π₀) (l₁ : TauCeti.IsRingTowerLimit t₁ π₁)
    (l₂ : TauCeti.IsRingTowerLimit t₂ π₂)
    {f : L₀ →+* L₁} {g h : L₁ →+* L₂}
    {fₙ : ∀ n, A₀ n →+* A₁ n} {gₙ hₙ : ∀ n, A₁ n →+* A₂ n}
    (hf : ∀ n x, π₁ n (f x) = fₙ n (π₀ n x))
    (hg : ∀ n x, π₂ n (g x) = gₙ n (π₁ n x))
    (hh : ∀ n x, π₂ n (h x) = hₙ n (π₁ n x))
    (ht : ∀ n x, fₙ n (t₀ n x) = t₁ n (fₙ (n + 1) x))
    (he : ∀ n, IsEqualizerRingSeq (fₙ n) (gₙ n) (hₙ n)) :
    IsEqualizerRingSeq f g h := by
  classical
  refine ⟨fun x y hxy => l₀.ext fun n => (he n).1 ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [← hf, ← hf, hxy]
  · intro hx
    have hex n := (he n).2 (π₁ n x) |>.mp (by rw [← hg, ← hh, hx])
    choose y hy using hex
    have hty n : t₀ n (y (n + 1)) = y n :=
      (he n).1 (by rw [ht, hy, l₁.τ_π, hy])
    refine ⟨l₀.lift y hty, l₁.ext fun n => ?_⟩
    rw [hf, l₀.π_lift, hy]
  · rintro ⟨y, rfl⟩
    exact l₂.ext fun n => by rw [hg, hh]; exact ((he n).2 _).mpr ⟨_, (hf n y).symm⟩

private theorem away_equalizer {A B C A' B' C' : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing A'] [CommRing B'] [CommRing C']
    [Algebra A A'] [Algebra B B'] [Algebra C C']
    {s : A} {t : B} {u : C} [IsLocalization.Away s A'] [IsLocalization.Away t B']
    [IsLocalization.Away u C']
    {f : A →+* B} {g h : B →+* C} {f' : A' →+* B'} {g' h' : B' →+* C'}
    (hf : f s = t) (hg : g t = u) (hh : h t = u)
    (hf' : ∀ a, f' (algebraMap A A' a) = algebraMap B B' (f a))
    (hg' : ∀ b, g' (algebraMap B B' b) = algebraMap C C' (g b))
    (hh' : ∀ b, h' (algebraMap B B' b) = algebraMap C C' (h b))
    (heq : IsEqualizerRingSeq f g h) : IsEqualizerRingSeq f' g' h' := by
  have hfp (n : ℕ) : f' (algebraMap A A' s ^ n) = algebraMap B B' t ^ n := by
    rw [map_pow, hf', hf]
  have hgp (n : ℕ) : g' (algebraMap B B' t ^ n) = algebraMap C C' u ^ n := by
    rw [map_pow, hg', hg]
  have hhp (n : ℕ) : h' (algebraMap B B' t ^ n) = algebraMap C C' u ^ n := by
    rw [map_pow, hh', hh]
  have hinj (x : A') (hx : f' x = 0) : x = 0 := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s x
    have hfa : algebraMap B B' (f a) = algebraMap B B' 0 := by
      rw [← hf', ← ha, map_mul, hx, zero_mul, map_zero]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq t hfa
    have hsa : s ^ k * a = 0 := heq.1 (by rw [map_mul, map_pow, hf, hk, mul_zero, map_zero])
    have hz : x * algebraMap A A' s ^ (n + k) = 0 := by
      rw [pow_add, ← mul_assoc, ha, ← map_pow, ← map_mul, mul_comm a, hsa, map_zero]
    exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + k)).mul_left_inj).mp
      (hz.trans (zero_mul _).symm)
  refine ⟨fun x y hxy => sub_eq_zero.mp (hinj (x - y) (by rw [map_sub, hxy, sub_self])),
    fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj t x
    have hbc : algebraMap C C' (g b) = algebraMap C C' (h b) := by
      rw [← hg', ← hh', ← hb, map_mul, map_mul, hx, hgp, hhp]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq u hbc
    have hgb : g (t ^ k * b) = h (t ^ k * b) := by
      rw [map_mul, map_mul, map_pow, map_pow, hg, hh, hk]
    obtain ⟨a, ha⟩ := (heq.2 _).mp hgb
    let b' := (IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + k)).unit
    let y := algebraMap A A' a * ↑b'⁻¹
    have hy : y * algebraMap A A' s ^ (n + k) = algebraMap A A' a := by
      have hb' : (b' : A') = algebraMap A A' s ^ (n + k) :=
        (IsLocalization.Away.algebraMap_pow_isUnit (S := A') s (n + k)).unit_spec
      rw [← hb']
      exact Units.inv_mul_cancel_right _ _
    refine ⟨y, ((IsLocalization.Away.algebraMap_pow_isUnit (S := B') t (n + k)).mul_left_inj).mp ?_⟩
    have hm := congrArg f' hy
    have hmy : f' y * algebraMap B B' t ^ (n + k) = algebraMap B B' (t ^ k * b) := by
      simpa only [map_mul, hfp, hf', ha] using hm
    exact hmy.trans (by rw [map_mul, map_pow, pow_add, ← mul_assoc, hb, mul_comm])
  · rintro ⟨y, rfl⟩
    have hcomp : g'.comp f' = h'.comp f' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, hf', hg', hh', (heq.2 (f a)).mpr ⟨a, rfl⟩]
    exact RingHom.congr_fun hcomp y

private theorem descentTensorEqualizer (K : Type*) [CommRing K] [Algebra (𝓞 F) K]
    (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentMap F R R')).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP1 F R R')).toRingHom
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP2 F R R')).toRingHom := by
  let e : (R' ⊗[R] R') ≃ₐ[𝓞 F] DescentPair R R' :=
    { RingEquiv.refl _ with
      map_smul' := fun a x => by
        simp only [Algebra.smul_def]
        rfl }
  let E := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[𝓞 F] K) e
  let p₁ := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')).restrictScalars (𝓞 F)
  let p₂ := (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')).restrictScalars (𝓞 F)
  have bridge (p : R' →ₐ[𝓞 F] R' ⊗[R] R') (q : R' →ₐ[𝓞 F] DescentPair R R')
      (hq : ∀ x, e (p x) = q x) (x : K ⊗[𝓞 F] R') :
      E (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) p x) =
        Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) q x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      change k ⊗ₜ[𝓞 F] e (p r) = k ⊗ₜ[𝓞 F] q r
      rw [hq]
  have h₁ := bridge p₁ (descentP1 F R R') (fun _ => rfl)
  have h₂ := bridge p₂ (descentP2 F R R') (fun _ => rfl)
  have h := tensorRing_equalizer (A := 𝓞 F) (K := K) (R := R) (S := R')
  refine ⟨h.1, fun x => ?_⟩
  change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP1 F R R') x =
    Algebra.TensorProduct.map (AlgHom.id (𝓞 F) K) (descentP2 F R R') x ↔ _
  rw [← h₁, ← h₂, E.injective.eq_iff]
  exact h.2 x

end

/-- Paper: Complete IV.2.2.4, p. 415. Exactness of the equalizer sequence (IV.2.2.2.2) for
`S(R)`, `P^+_{w,j}(R)`, and `P_{w,j}(R)` (applied first modulo `z_j^m`). -/
theorem fixedDisc_equalizer (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (hff : Module.FaithfullyFlat R R') :
    IsEqualizerRingSeq (FixedGlobalDisc.baseChange F H (descentMap F R R'))
        (FixedGlobalDisc.baseChange F H (descentP1 F R R'))
        (FixedGlobalDisc.baseChange F H (descentP2 F R R')) ∧
    IsEqualizerRingSeq (FixedDivisionDisc.baseChange G v w R j (descentMap F R R'))
        (FixedDivisionDisc.baseChange G v w R' j (descentP1 F R R'))
        (FixedDivisionDisc.baseChange G v w R' j (descentP2 F R R')) ∧
    IsEqualizerRingSeq (FixedPuncturedDisc.baseChange G v w R j (descentMap F R R'))
        (FixedPuncturedDisc.baseChange G v w R' j (descentP1 F R R'))
        (FixedPuncturedDisc.baseChange G v w R' j (descentP2 F R R')) := by
  have hglobal := descentTensorEqualizer (F := F) (PowerSeries (𝓞 H)) hff
  have hdiv : IsEqualizerRingSeq (FixedDivisionDisc.baseChange G v w R j (descentMap F R R'))
      (FixedDivisionDisc.baseChange G v w R' j (descentP1 F R R'))
      (FixedDivisionDisc.baseChange G v w R' j (descentP2 F R R')) := by
    refine ringTower_equalizer (FixedDivisionDisc.isRingTowerLimit G v w R j)
      (FixedDivisionDisc.isRingTowerLimit G v w R' j)
      (FixedDivisionDisc.isRingTowerLimit G v w (DescentPair R R') j)
      (FixedDivisionDisc.π_baseChange G v w R j _) (FixedDivisionDisc.π_baseChange G v w R' j _)
      (FixedDivisionDisc.π_baseChange G v w R' j _) ?_
      (fun m => descentTensorEqualizer (FixedDivisionQuot G v w j m) hff)
    intro m z
    induction z using TensorProduct.inductionOn with
    | tmul b a => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine ⟨hglobal, hdiv, ?_⟩
  exact away_equalizer (s := fixedDivisionFactor G v w R j)
    (t := fixedDivisionFactor G v w R' j) (u := fixedDivisionFactor G v w (DescentPair R R') j)
    ((fixedDivision_baseChange_generators G v w j (descentMap F R R') _ 0).1)
    ((fixedDivision_baseChange_generators G v w j (descentP1 F R R') _ 0).1)
    ((fixedDivision_baseChange_generators G v w j (descentP2 F R R') _ 0).1)
    (FixedPuncturedDisc.baseChange_algebraMap G v w R j _)
    (FixedPuncturedDisc.baseChange_algebraMap G v w R' j _)
    (FixedPuncturedDisc.baseChange_algebraMap G v w R' j _) hdiv

/-- Canonical `S(R' ⊗_R R')`-linear coherence isomorphism `p₁^* (f^* M) ≃ₗ p₂^* (f^* M)`. -/
@[expose] def fixedCanonicalPairEquiv (M : Type*) [AddCommGroup M]
    [Module (FixedGlobalDisc F H R) M] :
    PullbackModule (FixedGlobalDisc.baseChange F H (descentP1 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentMap F R R')) M)
      ≃ₗ[FixedGlobalDisc F H (DescentPair R R')]
      PullbackModule (FixedGlobalDisc.baseChange F H (descentP2 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentMap F R R')) M) :=
  let h : (FixedGlobalDisc.baseChange F H (descentP1 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentMap F R R')) =
      (FixedGlobalDisc.baseChange F H (descentP2 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentMap F R R')) := by
    rw [← FixedGlobalDisc.baseChange_comp, ← FixedGlobalDisc.baseChange_comp,
      descentP1_comp_descentMap]
  ((PullbackModule.compEquiv _ _ M).trans (PullbackModule.congr h M)).trans
    (PullbackModule.compEquiv _ _ M).symm

/-- Canonical coherence isomorphism `p₁₂^* p₁^* M' ≃ₗ p₁₃^* p₁^* M'` for `FixedGlobalDisc`. -/
@[expose] def fixedTripleCoh1 (M' : Type*) [AddCommGroup M'] [Module (FixedGlobalDisc F H R') M'] :
    PullbackModule (FixedGlobalDisc.baseChange F H (descentP12 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentP1 F R R')) M')
      ≃ₗ[FixedGlobalDisc F H (DescentTriple R R')]
      PullbackModule (FixedGlobalDisc.baseChange F H (descentP13 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentP1 F R R')) M') :=
  let h : (FixedGlobalDisc.baseChange F H (descentP12 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentP1 F R R')) =
      (FixedGlobalDisc.baseChange F H (descentP13 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentP1 F R R')) := by
    rw [← FixedGlobalDisc.baseChange_comp, ← FixedGlobalDisc.baseChange_comp,
      descentP12_comp_descentP1]
  ((PullbackModule.compEquiv _ _ M').trans (PullbackModule.congr h M')).trans
    (PullbackModule.compEquiv _ _ M').symm

/-- Canonical coherence isomorphism `p₁₂^* p₂^* M' ≃ₗ p₂₃^* p₁^* M'` for `FixedGlobalDisc`. -/
@[expose] def fixedTripleCoh2 (M' : Type*) [AddCommGroup M'] [Module (FixedGlobalDisc F H R') M'] :
    PullbackModule (FixedGlobalDisc.baseChange F H (descentP12 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentP2 F R R')) M')
      ≃ₗ[FixedGlobalDisc F H (DescentTriple R R')]
      PullbackModule (FixedGlobalDisc.baseChange F H (descentP23 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentP1 F R R')) M') :=
  let h : (FixedGlobalDisc.baseChange F H (descentP12 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentP2 F R R')) =
      (FixedGlobalDisc.baseChange F H (descentP23 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentP1 F R R')) := by
    rw [← FixedGlobalDisc.baseChange_comp, ← FixedGlobalDisc.baseChange_comp,
      descentP12_comp_descentP2]
  ((PullbackModule.compEquiv _ _ M').trans (PullbackModule.congr h M')).trans
    (PullbackModule.compEquiv _ _ M').symm

/-- Canonical coherence isomorphism `p₁₃^* p₂^* M' ≃ₗ p₂₃^* p₂^* M'` for `FixedGlobalDisc`. -/
@[expose] def fixedTripleCoh3 (M' : Type*) [AddCommGroup M'] [Module (FixedGlobalDisc F H R') M'] :
    PullbackModule (FixedGlobalDisc.baseChange F H (descentP13 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentP2 F R R')) M')
      ≃ₗ[FixedGlobalDisc F H (DescentTriple R R')]
      PullbackModule (FixedGlobalDisc.baseChange F H (descentP23 F R R'))
        (PullbackModule (FixedGlobalDisc.baseChange F H (descentP2 F R R')) M') :=
  let h : (FixedGlobalDisc.baseChange F H (descentP13 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentP2 F R R')) =
      (FixedGlobalDisc.baseChange F H (descentP23 F R R')).comp
        (FixedGlobalDisc.baseChange F H (descentP2 F R R')) := by
    rw [← FixedGlobalDisc.baseChange_comp, ← FixedGlobalDisc.baseChange_comp,
      descentP13_comp_descentP2]
  ((PullbackModule.compEquiv _ _ M').trans (PullbackModule.congr h M')).trans
    (PullbackModule.compEquiv _ _ M').symm

/-- Paper: Complete IV.2.2.4, p. 415. A descent datum for `Sht^{fix}_{G,r}` along `R → R'`. -/
structure FixedShtukaDescentDatum.{uF, uH, uR, uR', uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) (R' : Type uR') [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    [Algebra R R'] [IsScalarTower (𝓞 F) R R'] (r : ℕ) where
  obj : FixedShtuka.{uF, uH, uR', uM} G R' r
  descentIso :
    ((FixedShtuka.pullback G (descentP1 F R R') r).obj obj) ⟶
      ((FixedShtuka.pullback G (descentP2 F R R') r).obj obj)
  cocycle :
    ((PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP12 F R R'))
        descentIso.hom).trans
        (fixedTripleCoh2 (F := F) (H := H) (R := R) (R' := R') obj.obj.carrier)).trans
      (PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP23 F R R'))
        descentIso.hom) =
    ((fixedTripleCoh1 (F := F) (H := H) (R := R) (R' := R') obj.obj.carrier).trans
      (PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP13 F R R'))
        descentIso.hom)).trans
      (fixedTripleCoh3 (F := F) (H := H) (R := R) (R' := R') obj.obj.carrier)

/-- Paper: Complete IV.2.2.4, p. 415. Faithfully flat descent for `Sht^{fix}_{G,r}`: pullback
is faithful, descends compatible morphisms, and every descent datum is effective. -/
theorem fixedShtuka_descent.{uF, uH, uR, uS, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g}
    {R : Type uR} {R' : Type uS} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [Algebra R R'] [IsScalarTower (𝓞 F) R R']
    (G : IntegralModel c) (r : ℕ) (hff : Module.FaithfullyFlat R R') :
    (∀ (X Y : FixedShtuka.{uF, uH, uR, max uH uR uS uM} G R r) (e₁ e₂ : X ⟶ Y),
      (FixedShtuka.pullback G (descentMap F R R') r).map e₁ =
        (FixedShtuka.pullback G (descentMap F R R') r).map e₂ → e₁ = e₂) ∧
    (∀ (X Y : FixedShtuka.{uF, uH, uR, max uH uR uS uM} G R r)
      (e' : (FixedShtuka.pullback G (descentMap F R R') r).obj X ⟶
            (FixedShtuka.pullback G (descentMap F R R') r).obj Y),
      (PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP1 F R R')) e'.hom).trans
          (fixedCanonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') Y.obj.carrier) =
        (fixedCanonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.obj.carrier).trans
          (PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP2 F R R')) e'.hom) →
      ∃ e : X ⟶ Y, (FixedShtuka.pullback G (descentMap F R R') r).map e = e') ∧
    (∀ D : FixedShtukaDescentDatum.{uF, uH, uR, uS, max uH uR uS uM} G R R' r,
      ∃ (X : FixedShtuka.{uF, uH, uR, max uH uR uS uM} G R r)
        (iso : (FixedShtuka.pullback G (descentMap F R R') r).obj X ⟶ D.obj),
        (PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP1 F R R')) iso.hom).trans
            D.descentIso.hom =
          (fixedCanonicalPairEquiv (F := F) (H := H) (R := R) (R' := R') X.obj.carrier).trans
            (PullbackModule.mapEquiv (FixedGlobalDisc.baseChange F H (descentP2 F R R')) iso.hom)) := by
  sorry

end FixedDescent

/-! ### Comparison at `R = A`, retention of `E_{w,j}` at `R = F`, and finite extensions `K / F` -/

section

private theorem localDisc_baseParameter_eq (w : HeightOneSpectrum (𝓞 H)) (a : 𝓞 F) :
    LocalDisc.fromBase F H w (𝓞 F)
        (PowerSeries.C (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
          (algebraMap (𝓞 F) (𝓞 H) a))) =
      algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a := by
  change PowerSeries.map (LocalCoeffRing.fromInt F H w (𝓞 F)) (PowerSeries.C _) =
    algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w (𝓞 F))) a
  rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]
  congr 1
  apply (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F)).ext
  intro m
  change LocalCoeffRing.π F H w (𝓞 F) m (LocalCoeffRing.fromInt F H w (𝓞 F)
      (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a))) =
    LocalCoeffRing.π F H w (𝓞 F) m (LocalCoeffRing.fromParam F H w (𝓞 F) a)
  rw [LocalCoeffRing.π_fromInt, LocalCoeffRing.π_fromParam]
  change (algebraMap (𝓞 F) (LocalCoeffQuot H w m) a) ⊗ₜ[𝓞 F] (1 : 𝓞 F) =
    (1 : LocalCoeffQuot H w m) ⊗ₜ[𝓞 F] a
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

end

/-- Paper: Complete IV.2.2.4, p. 415. Every nonzero element of `A = 𝓞 F` maps to a unit in
`D_{w,A}[1/ϖ]` (since `ϖ` generates the maximal ideal of `V_w`), so `P^+_{w,j,A}` is naturally
an `F`-algebra. -/
theorem algebraMap_localDiscInv_base_isUnit {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (a : 𝓞 F) (ha : a ≠ 0) :
    IsUnit (algebraMap (LocalDisc F H w (𝓞 F)) (LocalDiscInv F H v w (𝓞 F))
      (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a)) := by
  let V := w.adicCompletionIntegers H
  let e := algebraMap (𝓞 H) V
  let b := canonicalGlobalUniformizer v
  let t := e (algebraMap (𝓞 F) (𝓞 H) b)
  let k := (LocalDisc.fromBase F H w (𝓞 F)).comp (PowerSeries.C : V →+* _)
  let i := algebraMap (LocalDisc F H w (𝓞 F)) (LocalDiscInv F H v w (𝓞 F))
  have hk : k (e (algebraMap (𝓞 F) (𝓞 H) a)) =
      algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a := localDisc_baseParameter_eq w a
  have hinj : Function.Injective (e.comp (algebraMap (𝓞 F) (𝓞 H))) :=
    (FaithfulSMul.algebraMap_injective (𝓞 H) V).comp
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H))
  have hb : b ≠ 0 := fun h => (canonicalLocalUniformizer_irreducible v).ne_zero
    (by
      rw [canonicalLocalUniformizer_eq]
      change algebraMap (𝓞 F) (v.adicCompletionIntegers F) b = 0
      rw [h, map_zero])
  have ht : t ≠ 0 := fun h => hb (hinj (h.trans (map_zero _).symm))
  have hbw : algebraMap (𝓞 F) (𝓞 H) b ∈ w.asIdeal := hw.over.le
    ((v.intValuation_lt_one_iff_mem b).mp (by
      rw [canonicalGlobalUniformizer_intValuation, WithZero.exp_lt_one_iff]
      exact neg_one_lt_zero))
  have htu : ¬ IsUnit t := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval : Valued.v (t : w.adicCompletion H) =
        w.intValuation (algebraMap (𝓞 F) (𝓞 H) b) := by
      dsimp only [t, e, V]
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
    rw [hval]
    exact ((w.intValuation_lt_one_iff_mem _).mpr hbw).ne
  let : IsDiscreteValuationRing V := inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers H))
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hp
  have hn : n ≠ 0 := fun h => htu (by rw [hu, h, pow_zero, mul_one]; exact u.isUnit)
  have hunit : IsUnit (i (k t)) :=
    IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w (𝓞 F))
  rw [hu, map_mul, map_pow, map_mul, map_pow] at hunit
  have hp' := (isUnit_pow_iff hn).mp (IsUnit.mul_iff.mp hunit).2
  have ha' : e (algebraMap (𝓞 F) (𝓞 H) a) ≠ 0 :=
    fun h => ha (hinj (h.trans (map_zero _).symm))
  obtain ⟨m, y, hy⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hp
  change IsUnit (i (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a))
  rw [← hk, hy, map_mul, map_pow, map_mul, map_pow]
  exact ((y.isUnit.map k).map i).mul (hp'.pow m)

/-- Paper: Complete IV.2.2.4, p. 415. Canonical `F`-algebra structure homomorphism
`F →+* P^+_{w,j,A}` extending `A → P^+_{w,j,A}`. -/
def divisionDiscBaseFieldMap (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    F →+* DivisionDisc G v w (𝓞 F) j :=
  (algebraMap (LocalDiscInv F H v w (𝓞 F)) (DivisionDisc G v w (𝓞 F) j)).comp
    (IsLocalization.lift (M := nonZeroDivisors (𝓞 F))
      (g := (algebraMap (LocalDisc F H w (𝓞 F)) (LocalDiscInv F H v w (𝓞 F))).comp
        (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F))))
      (fun y => algebraMap_localDiscInv_base_isUnit hw y.1 (nonZeroDivisors.ne_zero y.2)))

/-- Characterizing equation: `divisionDiscBaseFieldMap` extends `A → P^+_{w,j,A}`. -/
@[simp] theorem divisionDiscBaseFieldMap_algebraMap (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (a : 𝓞 F) :
    divisionDiscBaseFieldMap G hw j (algebraMap (𝓞 F) F a) =
      toDivisionDisc G v w (𝓞 F) j (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a) := by
  rw [divisionDiscBaseFieldMap, RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

/-- Compatibility of `FixedDivisionDisc.fromBase` with the `F`-algebra structure for any
`F`-algebra `K`. -/
theorem fixedDivisionDisc_fromBase_comp_fieldMap (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (K : Type*) [Field K] [Algebra F K]
    [Algebra (𝓞 F) K] [IsScalarTower (𝓞 F) F K] :
    (FixedDivisionDisc.fromBase G v w K j).comp (divisionDiscBaseFieldMap G hw j) =
      (FixedDivisionDisc.fromParam G v w K j).comp (algebraMap F K) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F))
  apply RingHom.ext
  intro a
  change FixedDivisionDisc.fromBase G v w K j
      (divisionDiscBaseFieldMap G hw j (algebraMap (𝓞 F) F a)) =
    FixedDivisionDisc.fromParam G v w K j (algebraMap F K (algebraMap (𝓞 F) F a))
  rw [divisionDiscBaseFieldMap_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) F K]
  apply (FixedDivisionDisc.isRingTowerLimit G v w K j).ext
  intro m
  rw [FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromParam]
  change (algebraMap (𝓞 F) (FixedDivisionQuot G v w j m) a) ⊗ₜ[𝓞 F] (1 : K) =
    (1 : FixedDivisionQuot G v w j m) ⊗ₜ[𝓞 F] algebraMap (𝓞 F) K a
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  exact congrArg (fun b : K => (1 : FixedDivisionQuot G v w j m) ⊗ₜ[𝓞 F] b)
    (Algebra.algebraMap_eq_smul_one _).symm

section

private theorem adicTower_bijective {S L : Type*} [CommRing S] [CommRing L]
    (I : Ideal S) [IsAdicComplete I S] {A : ℕ → Type*} [∀ n, CommRing (A n)]
    {τ : ∀ n, A (n + 1) →+* A n} {π : ∀ n, L →+* A n}
    (limit : TauCeti.IsRingTowerLimit τ π) (f : S →+* L)
    (e : ∀ n, (S ⧸ I ^ n) ≃+* A n)
    (hf : ∀ n s, π n (f s) = e n (Ideal.Quotient.mk (I ^ n) s)) :
    Function.Bijective f := by
  constructor
  · intro a b hab
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    have h : Ideal.Quotient.mk (I ^ n) a = Ideal.Quotient.mk (I ^ n) b :=
      (e n).injective (by rw [← hf, ← hf, hab])
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp h
  · intro x
    choose s hs using fun n => Ideal.Quotient.mk_surjective ((e n).symm (π n x))
    have hπ n : π n (f (s n)) = π n x := by
      rw [hf, hs, RingEquiv.apply_symm_apply]
    have hc : AdicCompletion.IsAdicCauchy I S s := by
      apply (AdicCompletion.isAdicCauchy_iff I S s).mpr
      intro n
      have he : π n (f (s n)) = π n (f (s (n + 1))) := by
        rw [hπ, ← limit.τ_π n (f (s (n + 1))), hπ, limit.τ_π]
      rw [hf, hf] at he
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
        Ideal.Quotient.eq.mp ((e n).injective he)
    obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := I) (f := s) inferInstance (fun h => hc h)
    refine ⟨y, limit.ext fun n => ?_⟩
    rw [hf, ← hπ n, hf]
    apply congrArg (e n)
    exact Ideal.Quotient.eq.mpr (by
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using (hy n).symm)

private theorem adicCompletion_span_complete {B : Type*} [CommRing B] (p : B) :
    IsAdicComplete (Ideal.span {algebraMap B (AdicCompletion (Ideal.span {p}) B) p})
      (AdicCompletion (Ideal.span {p}) B) := by
  simpa only [Ideal.map_span, Set.image_singleton] using
    AdicCompletion.isAdicComplete_self (Ideal.span {p}) (Submodule.fg_span_singleton p)

private theorem divisionDisc_adicComplete (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    IsAdicComplete (Ideal.span {divisionFactorDisc G v w (𝓞 F) j})
      (DivisionDisc G v w (𝓞 F) j) :=
  adicCompletion_span_complete (divisionFactorInv G v w (𝓞 F) j)

private def fixedDivisionFieldLevel (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j m : ℕ) :
    FixedDivisionQuot G v w j m ≃ₐ[FixedDivisionQuot G v w j m]
      FixedDivisionQuot G v w j m ⊗[𝓞 F] F := by
  refine IsLocalization.atUnits _ (Algebra.algebraMapSubmonoid _ (nonZeroDivisors (𝓞 F))) ?_
  rintro _ ⟨a, ha, rfl⟩
  change IsUnit (FixedDivisionQuot.mk G v w j m
    (toDivisionDisc G v w (𝓞 F) j (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a)))
  exact ((algebraMap_localDiscInv_base_isUnit hw a (nonZeroDivisors.ne_zero ha)).map
    (algebraMap _ (DivisionDisc G v w (𝓞 F) j))).map (FixedDivisionQuot.mk G v w j m)

end

/-- Paper: Complete IV.2.2.4, p. 415. Retention of the division fields `E_{w,j}` at `R = F`:
because `P^+_{w,j,A} / z_j^m` is already an `F`-algebra, `P^+_{w,j,A} → P^+_{w,j}(F)` is a ring
isomorphism carrying the division parameter to the fixed-disc parameter. The quotient
`P^+_{w,j}(F) / (z_j)` is a field. -/
theorem fixedDivisionDisc_field_bijective {F H : Type*} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Function.Bijective (FixedDivisionDisc.fromBase G v w F j) ∧
    FixedDivisionDisc.fromBase G v w F j (divisionFactorDisc G v w (𝓞 F) j) =
      fixedDivisionFactor G v w F j ∧
    IsField (FixedDivisionDisc G v w F j ⧸ Ideal.span {fixedDivisionFactor G v w F j}) := by
  let I := Ideal.span {divisionFactorDisc G v w (𝓞 F) j}
  have hcomplete : IsAdicComplete I (DivisionDisc G v w (𝓞 F) j) :=
    divisionDisc_adicComplete G v w j
  have hb := adicTower_bijective I (FixedDivisionDisc.isRingTowerLimit G v w F j)
    (FixedDivisionDisc.fromBase G v w F j) (fun m => (fixedDivisionFieldLevel G hw j m).toRingEquiv)
    (FixedDivisionDisc.π_fromBase G v w F j)
  refine ⟨hb, rfl, ?_⟩
  let e := RingEquiv.ofBijective (FixedDivisionDisc.fromBase G v w F j) hb
  have hmap : I.map e.toRingHom = Ideal.span {fixedDivisionFactor G v w F j} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : IsDomain (DivisionDisc G v w (𝓞 F) j) := divisionDisc_isDomain G hw j
  have : IsDiscreteValuationRing (DivisionDisc G v w (𝓞 F) j) :=
    divisionDisc_isDiscreteValuationRing G hw j
  have hI : I.IsMaximal := by
    change (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}).IsMaximal
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (divisionFactorDisc_irreducible G hw j)]
    infer_instance
  have : (I.map e.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv e
  rw [hmap] at this
  exact (Ideal.Quotient.field (Ideal.span {fixedDivisionFactor G v w F j})).toIsField

section

open Algebra.TensorProduct

-- Over the fraction field the two scalar actions agree by uniqueness of localization.
private theorem fractionTensorEquiv (K : Type*) [Field K] [Algebra F K]
    [Algebra (𝓞 F) K] [IsScalarTower (𝓞 F) F K] :
    ∃ e : K ≃ₐ[F] F ⊗[𝓞 F] K, ∀ k, e k = 1 ⊗ₜ[𝓞 F] k := by
  let e : K ≃ₐ[K] K ⊗[𝓞 F] F :=
    IsLocalization.atUnits K (Algebra.algebraMapSubmonoid K (nonZeroDivisors (𝓞 F))) (by
      rintro _ ⟨a, ha, rfl⟩
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F K]
      exact (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha)).map
        (algebraMap F K))
  let t := e.toRingEquiv.trans (Algebra.TensorProduct.comm (𝓞 F) K F).toRingEquiv
  have ht (k : K) : t k = 1 ⊗ₜ[𝓞 F] k := rfl
  have h : t.toRingHom.comp (algebraMap F K) = algebraMap F (F ⊗[𝓞 F] K) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F))
    apply RingHom.ext
    intro a
    change t (algebraMap F K (algebraMap (𝓞 F) F a)) = (algebraMap (𝓞 F) F a) ⊗ₜ[𝓞 F] (1 : K)
    rw [ht, ← IsScalarTower.algebraMap_apply (𝓞 F) F K, tmul_one_eq_one_tmul]
  exact ⟨AlgEquiv.ofCommutes t (RingHom.congr_fun h), ht⟩

private theorem tensorLevelEquiv (P : Type*) [CommRing P] [Algebra (𝓞 F) P]
    [Algebra F P] [IsScalarTower (𝓞 F) F P] (K : Type*) [Field K] [Algebra F K]
    [Algebra (𝓞 F) K] [IsScalarTower (𝓞 F) F K] (I : Ideal P) (n : ℕ)
    {Q : Type*} [CommRing Q] [Algebra (𝓞 F) Q] [Algebra F Q] [IsScalarTower (𝓞 F) F Q]
    (u : (P ⧸ I ^ n) ≃ₐ[F] Q) :
    ∃ e : ((P ⊗[F] K) ⧸ (I.map (algebraMap P (P ⊗[F] K))) ^ n) ≃+*
        Q ⊗[𝓞 F] K, ∀ p k,
      e (Ideal.Quotient.mk _ (p ⊗ₜ[F] k)) = u (Ideal.Quotient.mk (I ^ n) p) ⊗ₜ[𝓞 F] k := by
  obtain ⟨e, he⟩ := fractionTensorEquiv (F := F) K
  let t := Algebra.TensorProduct.congr u e
  let b := Algebra.TensorProduct.cancelBaseChange (𝓞 F) F F Q K
  let q := Algebra.TensorProduct.quotientTensorEquiv (R := F) F K P (I ^ n)
  let i := Ideal.quotEquivOfEq (Ideal.map_pow (algebraMap P (P ⊗[F] K)) I n).symm
  refine ⟨((i.trans q.symm.toRingEquiv).trans t.toRingEquiv).trans b.toRingEquiv, fun p k => ?_⟩
  change b (u (Ideal.Quotient.mk (I ^ n) p) ⊗ₜ[F] e k) = _
  rw [he, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

private theorem finiteTensorTower_bijective {P L : Type*} [CommRing P] [Algebra (𝓞 F) P]
    [Algebra F P] [IsScalarTower (𝓞 F) F P] [CommRing L] (K : Type*) [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra (𝓞 F) K] [IsScalarTower (𝓞 F) F K]
    (I : Ideal P) [IsAdicComplete I P]
    {Q : ℕ → Type*} [∀ n, CommRing (Q n)] [∀ n, Algebra (𝓞 F) (Q n)]
    [∀ n, Algebra F (Q n)] [∀ n, IsScalarTower (𝓞 F) F (Q n)]
    (u : ∀ n, (P ⧸ I ^ n) ≃ₐ[F] Q n)
    {τ : ∀ n : ℕ, Q (n + 1) ⊗[𝓞 F] K →+* Q n ⊗[𝓞 F] K}
    {π : ∀ n : ℕ, L →+* Q n ⊗[𝓞 F] K}
    (limit : TauCeti.IsRingTowerLimit (A := fun n => Q n ⊗[𝓞 F] K) τ π)
    (f : P ⊗[F] K →+* L)
    (hf : ∀ n p k, π n (f (p ⊗ₜ[F] k)) = u n (Ideal.Quotient.mk (I ^ n) p) ⊗ₜ[𝓞 F] k) :
    Function.Bijective f := by
  have := IsAdicComplete.tensorProduct_of_finite_projective (A := F) I K
  choose e he using fun n => tensorLevelEquiv (F := F) P K I n (u n)
  refine adicTower_bijective (I.map (algebraMap P (P ⊗[F] K)))
    (A := fun n => Q n ⊗[𝓞 F] K) limit f e ?_
  intro n x
  induction x using TensorProduct.inductionOn with
  | tmul p k => rw [hf, he]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end

/-- Paper: Complete IV.2.2.4, p. 416. Commutation with finite extensions `K / F`: for any finite
field extension `K` of `F`, tensoring `P^+_{w,j,A}` over `F` with `K` commutes with the inverse
limit in (IV.2.2.4.1), giving a ring isomorphism `P^+_{w,j,A} ⊗_F K ≃+* P^+_{w,j}(K)`. -/
theorem fixedDivisionDisc_finiteExt_bijective (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (K : Type*) [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra (𝓞 F) K]
    [IsScalarTower (𝓞 F) F K] :
    letI : Algebra F (DivisionDisc G v w (𝓞 F) j) := (divisionDiscBaseFieldMap G hw j).toAlgebra
    letI : Algebra F (FixedDivisionDisc G v w K j) :=
      ((FixedDivisionDisc.fromParam G v w K j).comp (algebraMap F K)).toAlgebra
    let fromP : DivisionDisc G v w (𝓞 F) j →ₐ[F] FixedDivisionDisc G v w K j :=
      { toRingHom := FixedDivisionDisc.fromBase G v w K j
        commutes' := fun a =>
          RingHom.congr_fun (fixedDivisionDisc_fromBase_comp_fieldMap G hw j K) a }
    let fromK : K →ₐ[F] FixedDivisionDisc G v w K j :=
      { toRingHom := FixedDivisionDisc.fromParam G v w K j
        commutes' := fun _ => rfl }
    Function.Bijective (Algebra.TensorProduct.lift fromP fromK (fun _ _ => mul_comm _ _)) := by
  let : Algebra F (DivisionDisc G v w (𝓞 F) j) := (divisionDiscBaseFieldMap G hw j).toAlgebra
  let : Algebra F (FixedDivisionDisc G v w K j) :=
    ((FixedDivisionDisc.fromParam G v w K j).comp (algebraMap F K)).toAlgebra
  intro fromP fromK
  let : Algebra (𝓞 F) (DivisionDisc G v w (𝓞 F) j) :=
    ((toDivisionDisc G v w (𝓞 F) j).comp (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)))).toAlgebra
  let : IsScalarTower (𝓞 F) F (DivisionDisc G v w (𝓞 F) j) :=
    IsScalarTower.of_algebraMap_eq fun a => (divisionDiscBaseFieldMap_algebraMap G hw j a).symm
  let : ∀ n, Algebra F (FixedDivisionQuot G v w j n) := fun n =>
    ((FixedDivisionQuot.mk G v w j n).comp (divisionDiscBaseFieldMap G hw j)).toAlgebra
  let : ∀ n, IsScalarTower (𝓞 F) F (FixedDivisionQuot G v w j n) := fun n =>
    IsScalarTower.of_algebraMap_eq fun a => congrArg (FixedDivisionQuot.mk G v w j n)
      (divisionDiscBaseFieldMap_algebraMap G hw j a).symm
  have := divisionDisc_adicComplete G v w j
  let t := Algebra.TensorProduct.lift fromP fromK (fun _ _ => mul_comm _ _)
  refine finiteTensorTower_bijective (F := F) K (Ideal.span {divisionFactorDisc G v w (𝓞 F) j})
    (Q := FixedDivisionQuot G v w j)
    (fun _ => AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ => rfl))
    (L := FixedDivisionDisc G v w K j) (τ := fixedDivisionTowerStep G v w K j)
    (π := FixedDivisionDisc.π G v w K j) (FixedDivisionDisc.isRingTowerLimit G v w K j)
    t.toRingHom ?_
  intro n p k
  change FixedDivisionDisc.π G v w K j n
      (FixedDivisionDisc.fromBase G v w K j p * FixedDivisionDisc.fromParam G v w K j k) =
    FixedDivisionQuot.mk G v w j n p ⊗ₜ[𝓞 F] k
  rw [map_mul, FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromParam,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

-- The following tensor arguments are shared with descent. They follow the
-- private pullback and product comparison lemmas of ModuliDescent.
-- A comparison has two legs from the global ring to a local ring. Transport along
-- the base change squares for both legs works for products and for descent.
section ProductComparison

variable {A A' L L' : Type*} [CommRing A] [CommRing A'] [CommRing L] [CommRing L']
variable {a : A →+* A'} {b : L →+* L'} {l : A →+* L} {l' : A' →+* L'}
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private def productLeg (h : l'.comp a = b.comp l) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule l' (PullbackModule a M) ≃ₗ[L'] PullbackModule b (PullbackModule l M) :=
  ((PullbackModule.compEquiv a l' M).trans (PullbackModule.congr h M)).trans
    (PullbackModule.compEquiv l b M).symm

private theorem productLeg_tmul (h : l'.comp a = b.comp l) (t : L') (s : A') (m : M) :
    productLeg h M (PullbackModule.tmul l' t (PullbackModule.tmul a s m)) =
      PullbackModule.tmul b (t * l' s) (PullbackModule.tmul l 1 m) := by
  simp only [productLeg, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem productLeg_natural (h : l'.comp a = b.comp l) (e : M ≃ₗ[A] N) :
    (PullbackModule.mapEquiv l' (PullbackModule.mapEquiv a e)).trans (productLeg h N) =
      (productLeg h M).trans (PullbackModule.mapEquiv b (PullbackModule.mapEquiv l e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul s m =>
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      productLeg_tmul]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem productMap_trans (b : L →+* L') {U V W : Type*}
    [AddCommGroup U] [Module L U] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (x : U ≃ₗ[L] V) (y : V ≃ₗ[L] W) :
    PullbackModule.mapEquiv b (x.trans y) =
      (PullbackModule.mapEquiv b x).trans (PullbackModule.mapEquiv b y) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul]

variable {s : A →+* L} {s' : A' →+* L'}

private def productPull (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule l M) :
    PullbackModule s' (PullbackModule a M) ≃ₗ[L'] PullbackModule l' (PullbackModule a M) :=
  ((productLeg hs M).trans (PullbackModule.mapEquiv b α)).trans (productLeg hi M).symm

private theorem product_reflect (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : M ≃ₗ[A] N) (α : PullbackModule s M ≃ₗ[L] PullbackModule l M)
    (β : PullbackModule s N ≃ₗ[L] PullbackModule l N)
    (hc : (PullbackModule.mapEquiv s' (PullbackModule.mapEquiv a e)).trans
      (productPull hs hi β) =
      (productPull hs hi α).trans (PullbackModule.mapEquiv l' (PullbackModule.mapEquiv a e))) :
    PullbackModule.mapEquiv b ((PullbackModule.mapEquiv s e).trans β) =
      PullbackModule.mapEquiv b (α.trans (PullbackModule.mapEquiv l e)) := by
  rw [productMap_trans, productMap_trans]
  apply LinearEquiv.ext
  intro z
  let x := (productLeg hs M).symm z
  have hl := DFunLike.congr_fun (productLeg_natural hs e) x
  have hr := DFunLike.congr_fun (productLeg_natural hi e)
    ((productLeg hi M).symm (PullbackModule.mapEquiv b α z))
  have hh := congrArg (fun k => productLeg hi N (k x)) hc
  simp only [productPull, LinearEquiv.trans_apply, x, LinearEquiv.apply_symm_apply] at hl hr hh
  rw [hl, hr] at hh
  exact hh

variable {P : Type*} [AddCommGroup P] [Module A' P]

private def productTarget (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : PullbackModule a M ≃ₗ[A'] P) (β : PullbackModule s' P ≃ₗ[L'] PullbackModule l' P) :
    PullbackModule b (PullbackModule s M) ≃ₗ[L'] PullbackModule b (PullbackModule l M) :=
  (((productLeg hs M).symm.trans (PullbackModule.mapEquiv s' e)).trans β).trans
    ((PullbackModule.mapEquiv l' e).symm.trans (productLeg hi M))

private theorem product_glue_comm (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : PullbackModule a M ≃ₗ[A'] P) (β : PullbackModule s' P ≃ₗ[L'] PullbackModule l' P)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule l M)
    (he : PullbackModule.mapEquiv b α = productTarget hs hi e β) :
    (PullbackModule.mapEquiv s' e).trans β =
      (productPull hs hi α).trans (PullbackModule.mapEquiv l' e) := by
  apply LinearEquiv.ext
  intro x
  simp only [productPull, he, productTarget, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end ProductComparison
section PullbackFaithfulness

private theorem pullback_toBase_injective {A B N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] [Module.Flat A N] (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (PullbackModule.toBase f N) := by
  let l : A →ₗ[A] ScalarTarget f := Algebra.linearMap A (ScalarTarget f)
  have hl : Function.Injective l := hf
  have ht := Module.Flat.rTensor_preserves_injective_linearMap (M := N) l hl
  intro x y hxy
  apply (TensorProduct.lid A N).symm.injective
  apply ht
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show l 1 = 1 from f.map_one]
  rw [PullbackModule.toBase_apply, PullbackModule.toBase_apply] at hxy
  change (ScalarTarget.ringEquiv f).symm (1 : B) ⊗ₜ[A] x =
    (ScalarTarget.ringEquiv f).symm (1 : B) ⊗ₜ[A] y at hxy
  rw [map_one] at hxy
  exact hxy

private theorem pullback_linearMap_injective {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Flat A N]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (fun l : M →ₗ[A] N => PullbackModule.map f l) := by
  intro l₁ l₂ h
  exact LinearMap.ext fun x => pullback_toBase_injective f hf (by
    simpa only [PullbackModule.toBase_apply, PullbackModule.map_tmul] using
      LinearMap.congr_fun h (PullbackModule.tmul f 1 x))

private theorem pullback_linearEquiv_injective {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Flat A N]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (fun e : M ≃ₗ[A] N => PullbackModule.mapEquiv f e) := by
  intro e₁ e₂ h
  apply LinearEquiv.toLinearMap_injective
  apply pullback_linearMap_injective f hf
  simpa only [PullbackModule.mapEquiv_toLinearMap] using congrArg LinearEquiv.toLinearMap h

end PullbackFaithfulness

section PullbackFullness

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

private def pairMap (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule f M →ₛₗ[p] PullbackModule k M :=
  PullbackModule.liftSemi f p (hk.symm ▸ PullbackModule.toBase k M)

private theorem pairMap_tmul (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    {M : Type*} [AddCommGroup M] [Module A M] (b : B) (m : M) :
    pairMap f p hk M (PullbackModule.tmul f b m) = PullbackModule.tmul k (p b) m := by
  subst k
  rw [pairMap, PullbackModule.liftSemi_tmul, PullbackModule.toBase_apply,
    PullbackModule.smul_tmul, mul_one]

private theorem pairMap_natural (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (l : M →ₗ[A] N) (z : PullbackModule f M) :
    pairMap f p hk N (PullbackModule.map f l z) =
      PullbackModule.map k l (pairMap f p hk M z) := by
  induction z using PullbackModule.inductionOn with
  | tmul b m => rw [PullbackModule.map_tmul, pairMap_tmul, pairMap_tmul, PullbackModule.map_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem pairMap_coordinates (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    (n : ℕ) (z : PullbackModule f (Fin n → A)) (i : Fin n) :
    PullbackModule.piEquiv k n (pairMap f p hk (Fin n → A) z) i =
      p (PullbackModule.piEquiv f n z i) := by
  subst k
  induction z using PullbackModule.inductionOn with
  | tmul b m => simp only [pairMap_tmul, PullbackModule.piEquiv_tmul, map_mul, RingHom.comp_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem pullback_element_descends {f : A →+* B} {p q : B →+* C}
    (he : IsEqualizerRingSeq f p q) (hcomp : p.comp f = q.comp f) {N : Type*}
    [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Projective A N]
    (z : PullbackModule f N)
    (hz : pairMap f p hcomp N z = pairMap f q rfl N z) :
    ∃ a : N, PullbackModule.toBase f N a = z := by
  obtain ⟨n, σ, hσ⟩ := Module.Finite.exists_fin' A N
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property σ LinearMap.id hσ
  let w := PullbackModule.map f ι z
  have hw : pairMap f p hcomp (Fin n → A) w = pairMap f q rfl (Fin n → A) w :=
    (pairMap_natural f p hcomp ι z).trans
      ((congrArg (PullbackModule.map (q.comp f) ι) hz).trans
        (pairMap_natural f q rfl ι z).symm)
  have hc (j : Fin n) : ∃ a : A, f a = PullbackModule.piEquiv f n w j :=
    (he.2 _).mp (by
      simpa only [pairMap_coordinates] using congrArg
        (fun u => PullbackModule.piEquiv (q.comp f) n u j) hw)
  choose a ha using hc
  have ha' : PullbackModule.tmul f 1 a = w := by
    apply (PullbackModule.piEquiv f n).injective
    funext j
    simp only [PullbackModule.piEquiv_tmul, one_mul, ha]
  refine ⟨σ a, ?_⟩
  rw [PullbackModule.toBase_apply, ← PullbackModule.map_tmul, ha']
  change PullbackModule.map f σ (PullbackModule.map f ι z) = _
  rw [← LinearMap.comp_apply, ← PullbackModule.map_comp, hι, PullbackModule.map_id, LinearMap.id_apply]

private theorem pullback_linearMap_descends {f : A →+* B} {p q : B →+* C}
    (he : IsEqualizerRingSeq f p q) (hcomp : p.comp f = q.comp f) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] [Module.Projective A N]
    (l : PullbackModule f M →ₗ[B] PullbackModule f N)
    (hl : ∀ a : M, pairMap f p hcomp N (l (PullbackModule.toBase f M a)) =
      pairMap f q rfl N (l (PullbackModule.toBase f M a))) :
    ∃ k : M →ₗ[A] N, PullbackModule.map f k = l := by
  classical
  choose k hk using fun a => pullback_element_descends he hcomp _ (hl a)
  let k' : M →ₗ[A] N :=
    { toFun := k
      map_add' := fun x y => pullback_toBase_injective f he.1 (by
        rw [map_add, hk, hk, hk, map_add, map_add])
      map_smul' := fun r x => pullback_toBase_injective f he.1 (by
        rw [(PullbackModule.toBase f N).map_smulₛₗ, RingHom.id_apply, hk, hk,
          (PullbackModule.toBase f M).map_smulₛₗ, map_smul]) }
  refine ⟨k', PullbackModule.semilinear_ext fun a => ?_⟩
  rw [PullbackModule.map_tmul]
  change PullbackModule.tmul f 1 (k a) = l (PullbackModule.tmul f 1 a)
  simpa only [PullbackModule.toBase_apply] using hk a

private theorem pairMap_compEquiv (f : A →+* B) (p : B →+* C) {k : A →+* C} (hk : p.comp f = k)
    {M : Type*} [AddCommGroup M] [Module A M] (z : PullbackModule f M) :
    PullbackModule.congr hk M (PullbackModule.compEquiv f p M (PullbackModule.tmul p 1 z)) =
      pairMap f p hk M z := by
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    simp only [PullbackModule.compEquiv_tmul, one_mul, PullbackModule.congr_tmul, pairMap_tmul]
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem pairMap_self (f : A →+* B) (q : B →+* C)
    {M : Type*} [AddCommGroup M] [Module A M] (z : PullbackModule f M) :
    pairMap f q rfl M z = PullbackModule.compEquiv f q M (PullbackModule.tmul q 1 z) := by
  induction z using PullbackModule.inductionOn with
  | tmul b m => simp only [pairMap_tmul, PullbackModule.compEquiv_tmul, one_mul]
  | add x y hx hy => simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem pullback_equiv_descends {f : A →+* B} {p q : B →+* C}
    (he : IsEqualizerRingSeq f p q) (hcomp : p.comp f = q.comp f) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A N] [Module.Projective A N]
    (e : PullbackModule f M ≃ₗ[B] PullbackModule f N)
    (h : (PullbackModule.mapEquiv p e).trans
      (((PullbackModule.compEquiv f p N).trans (PullbackModule.congr hcomp N)).trans
        (PullbackModule.compEquiv f q N).symm) =
      (((PullbackModule.compEquiv f p M).trans (PullbackModule.congr hcomp M)).trans
        (PullbackModule.compEquiv f q M).symm).trans (PullbackModule.mapEquiv q e)) :
    ∃ k : M ≃ₗ[A] N, PullbackModule.mapEquiv f k = e := by
  have hpoint (z : PullbackModule f M) :
      pairMap f p hcomp N (e z) = pairMap f q rfl N (e z) ↔
        pairMap f p hcomp M z = pairMap f q rfl M z := by
    have hh := congrArg (fun k => PullbackModule.compEquiv f q N
      (k (PullbackModule.tmul p 1 z))) h
    simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      LinearEquiv.apply_symm_apply, pairMap_compEquiv] at hh
    have hrefl : pairMap f q rfl N (e z) =
        PullbackModule.compEquiv f q N (PullbackModule.mapEquiv q e
          ((PullbackModule.compEquiv f q M).symm (pairMap f q rfl M z))) := by
      rw [pairMap_self, pairMap_self, LinearEquiv.symm_apply_apply, PullbackModule.mapEquiv_tmul]
    rw [hh, hrefl, (PullbackModule.compEquiv f q N).injective.eq_iff,
      (PullbackModule.mapEquiv q e).injective.eq_iff, (PullbackModule.compEquiv f q M).symm.injective.eq_iff]
  obtain ⟨u, hu⟩ := pullback_linearMap_descends he hcomp e.toLinearMap
    (fun x => (hpoint _).mpr (by simp only [PullbackModule.toBase_apply, pairMap_tmul, map_one]))
  obtain ⟨v, hv⟩ := pullback_linearMap_descends he hcomp e.symm.toLinearMap
    (fun y => (hpoint (e.symm (PullbackModule.toBase f N y))).mp (by
      rw [LinearEquiv.apply_symm_apply]
      simp only [PullbackModule.toBase_apply, pairMap_tmul, map_one]))
  have hvu : v.comp u = LinearMap.id := by
    apply pullback_linearMap_injective f he.1
    change PullbackModule.map f (v.comp u) = PullbackModule.map f LinearMap.id
    rw [PullbackModule.map_comp, PullbackModule.map_id, hu, hv]
    exact LinearMap.ext fun x => e.symm_apply_apply x
  have huv : u.comp v = LinearMap.id := by
    apply pullback_linearMap_injective f he.1
    change PullbackModule.map f (u.comp v) = PullbackModule.map f LinearMap.id
    rw [PullbackModule.map_comp, PullbackModule.map_id, hu, hv]
    exact LinearMap.ext fun x => e.apply_symm_apply x
  refine ⟨LinearEquiv.ofLinearMap u v huv hvu, LinearEquiv.toLinearMap_injective ?_⟩
  rw [PullbackModule.mapEquiv_toLinearMap]
  exact hu

end PullbackFullness

section

private theorem pushforwardComp_product {A A' L L' : Type*} [CommRing A] [CommRing A']
    [CommRing L] [CommRing L'] {a : A →+* A'} {b : L →+* L'} {s i : A →+* L}
    {s' i' : A' →+* L'} {M : Type*} [AddCommGroup M] [Module A M]
    (hi : b.comp i = i'.comp a) (hs : b.comp s = s'.comp a)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule i M) :
    pushforwardComp a b hi hs α = productPull hs.symm hi.symm α := by
  apply LinearEquiv.ext
  intro m
  simp only [productPull, productLeg, pushforwardComp, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, PullbackModule.congr_symm]

private theorem pullbackPair_id {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (P : Type*) [AddCommGroup P] [Module A P] :
      ((PullbackModule.compEquiv f (RingHom.id B) P).trans
        (PullbackModule.congr rfl P)).trans (PullbackModule.compEquiv f (RingHom.id B) P).symm =
      LinearEquiv.refl B _ := by
    have hc : PullbackModule.congr (f₁ := (RingHom.id B).comp f) rfl P =
        LinearEquiv.refl B _ := by
      apply LinearEquiv.toLinearMap_injective
      apply PullbackModule.semilinear_ext
      intro m
      exact PullbackModule.congr_tmul rfl 1 m
    rw [hc]
    exact LinearEquiv.self_trans_symm _

private theorem pullbackEquiv_surjective {A B M N : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Bijective f)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A N] [Module.Projective A N]
    (e : PullbackModule f M ≃ₗ[B] PullbackModule f N) :
    ∃ k : M ≃ₗ[A] N, PullbackModule.mapEquiv f k = e := by
  have he : IsEqualizerRingSeq f (RingHom.id B) (RingHom.id B) :=
    ⟨hf.1, fun y => ⟨fun _ => hf.2 y, fun _ => rfl⟩⟩
  apply pullback_equiv_descends he rfl e
  rw [pullbackPair_id f N, pullbackPair_id f M]
  rfl

private theorem diagramReflect {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] {f : A →+* B} {k : C →+* D}
    {s i : A →+* C} {s' i' : B →+* D}
    (hi : k.comp i = i'.comp f) (hs : k.comp s = s'.comp f) (hk : Function.Injective k)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Projective A N] (e : M ≃ₗ[A] N)
    (α : PullbackModule s M ≃ₗ[C] PullbackModule i M)
    (β : PullbackModule s N ≃ₗ[C] PullbackModule i N)
    (hc : (PullbackModule.mapEquiv s' (PullbackModule.mapEquiv f e)).trans
        (pushforwardComp f k hi hs β) = (pushforwardComp f k hi hs α).trans
          (PullbackModule.mapEquiv i' (PullbackModule.mapEquiv f e))) :
    (PullbackModule.mapEquiv s e).trans β = α.trans (PullbackModule.mapEquiv i e) := by
  have : Module.Projective C (PullbackModule i N) :=
    inferInstanceAs (Module.Projective (ScalarTarget i) (ScalarTarget i ⊗[A] N))
  rw [pushforwardComp_product, pushforwardComp_product] at hc
  exact pullback_linearEquiv_injective k hk (product_reflect hs.symm hi.symm e α β hc)

private theorem diagramLift {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] {f : A →+* B} {k : C →+* D}
    {s i : A →+* C} {s' i' : B →+* D}
    (hi : k.comp i = i'.comp f) (hs : k.comp s = s'.comp f) (hk : Function.Bijective k)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    [Module.Finite A M] [Module.Projective A M] (e : PullbackModule f M ≃ₗ[B] N)
    (β : PullbackModule s' N ≃ₗ[D] PullbackModule i' N) :
    ∃ α : PullbackModule s M ≃ₗ[C] PullbackModule i M,
      (PullbackModule.mapEquiv s' e).trans β =
        (pushforwardComp f k hi hs α).trans (PullbackModule.mapEquiv i' e) := by
  have : Module.Finite C (PullbackModule s M) :=
    inferInstanceAs (Module.Finite (ScalarTarget s) (ScalarTarget s ⊗[A] M))
  have : Module.Projective C (PullbackModule s M) :=
    inferInstanceAs (Module.Projective (ScalarTarget s) (ScalarTarget s ⊗[A] M))
  have : Module.Finite C (PullbackModule i M) :=
    inferInstanceAs (Module.Finite (ScalarTarget i) (ScalarTarget i ⊗[A] M))
  have : Module.Projective C (PullbackModule i M) :=
    inferInstanceAs (Module.Projective (ScalarTarget i) (ScalarTarget i ⊗[A] M))
  obtain ⟨α, hα⟩ := pullbackEquiv_surjective hk (productTarget hs.symm hi.symm e β)
  refine ⟨α, ?_⟩
  rw [pushforwardComp_product]
  exact product_glue_comm hs.symm hi.symm e β α hα

end

section

universe v

private theorem vectLift {A B : Type*} [CommRing A] [CommRing B] [Small.{v} A]
    {f : A →+* B} (hf : Function.Bijective f) {r : ℕ} (Y : Vect B r) :
    ∃ X : Vect.{_, v} A r, Nonempty (PullbackModule f X.carrier ≃ₗ[B] Y.carrier) := by
  let g := (RingEquiv.ofBijective f hf).symm.toRingHom
  have h : f.comp g = RingHom.id B :=
    RingHom.ext fun b => (RingEquiv.ofBijective f hf).apply_symm_apply b
  let Z := (Vect.pullback g r).obj Y
  have : Small.{v} Z.carrier := Module.Finite.small A Z.carrier
  let e := Shrink.linearEquiv.{v} A Z.carrier
  have : Module.Projective A (Shrink.{v} Z.carrier) := Module.Projective.of_equiv' e.symm
  let X : Vect.{_, v} A r :=
    ⟨Shrink.{v} Z.carrier, fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans
      (Z.rank_eq p)⟩
  let u : PullbackModule (RingHom.id B) Y.carrier ≃ₗ[B] Y.carrier := TensorProduct.lid B _
  exact ⟨X, ⟨(PullbackModule.mapEquiv f e).trans ((PullbackModule.compEquiv g f Y.carrier).trans
    ((PullbackModule.congr h Y.carrier).trans u))⟩⟩

private theorem fixedBaseSmall : Small.{v} (FixedGlobalDisc F H (𝓞 F)) := by
  have : Small.{0} (𝓞 H) := Module.Finite.small ℤ (𝓞 H)
  have : Small.{v} (𝓞 H) := small_map (equivShrink.{0} (𝓞 H))
  have : Small.{v} (PowerSeries (𝓞 H)) := small_of_injective
    (f := fun p : PowerSeries (𝓞 H) => fun n => PowerSeries.coeff n p)
    (fun _ _ h => PowerSeries.ext (congrFun h))
  exact small_of_surjective (Algebra.TensorProduct.rid (𝓞 F) (𝓞 F) (PowerSeries (𝓞 H))).symm.surjective

private theorem baseGlobalBijective :
    Function.Bijective (fixedToGlobalDisc F H (𝓞 F)) := by
  let t := (Algebra.TensorProduct.rid (𝓞 F) (𝓞 F) (PowerSeries (𝓞 H))).symm
  apply (Function.Bijective.of_comp_iff _ t.bijective).mp
  have h : (fixedToGlobalDisc F H (𝓞 F)) ∘ t = GlobalDisc.fromBase F H (𝓞 F) := by
    funext x
    change fixedToGlobalDisc F H (𝓞 F) (x ⊗ₜ[𝓞 F] (1 : 𝓞 F)) = _
    rw [fixedToGlobalDisc_tmul, map_one, mul_one]
  exact (congrArg Function.Bijective h).mpr (GlobalDisc.fromBase_bijective F H)

private theorem basePuncturedBijective (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    Function.Bijective (fixedToPuncturedDisc G v w (𝓞 F) j) := by
  let z := divisionFactorDisc G v w (𝓞 F) j
  let l := FixedDivisionDisc.fromBase G v w (𝓞 F) j
  have := divisionDisc_adicComplete G v w j
  have hl : Function.Bijective l :=
    adicTower_bijective (Ideal.span {z}) (FixedDivisionDisc.isRingTowerLimit G v w (𝓞 F) j)
      l (fun n => (Algebra.TensorProduct.rid (𝓞 F) (𝓞 F)
        (FixedDivisionQuot G v w j n)).symm.toRingEquiv) (FixedDivisionDisc.π_fromBase G v w (𝓞 F) j)
  let e := RingEquiv.ofBijective l hl
  have hz : (Submonoid.powers z).map e.toMonoidHom =
      Submonoid.powers (fixedDivisionFactor G v w (𝓞 F) j) := Submonoid.map_powers _ _
  let d := IsLocalization.ringEquivOfRingEquiv (PuncturedDivisionDisc G v w (𝓞 F) j)
    (FixedPuncturedDisc G v w (𝓞 F) j) e hz
  let k := fixedToPuncturedDisc G v w (𝓞 F) j
  have h : k.comp d.toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers z)
    apply RingHom.ext
    intro x
    change k (d (algebraMap _ _ x)) = algebraMap _ _ x
    rw [IsLocalization.ringEquivOfRingEquiv_eq, fixedToPuncturedDisc_algebraMap]
    apply congrArg (algebraMap (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j))
    exact (fixedToDivisionDisc_characterize G v w (𝓞 F) j x 0).1.trans
      (RingHom.congr_fun (DivisionDisc.baseChange_id G v w j (𝓞 F)) x)
  apply (Function.Bijective.of_comp_iff k d.bijective).mp
  exact (show Function.Bijective (k.comp d.toRingHom) by rw [h]; exact Function.bijective_id)

end

section

variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} {C D : ι → Type*}
    [∀ x, CommRing (C x)] [∀ x, CommRing (D x)]

private theorem diagramMapBijective (X : ModuliDiagram A ι C) (Y : ModuliDiagram B ι D)
    {f : A →+* B} {k : ∀ x, C x →+* D x}
    (hi : ∀ x, (k x).comp (X.iMap x) = (Y.iMap x).comp f)
    (hs : ∀ x, (k x).comp (X.sMap x) = (Y.sMap x).comp f)
    (hf : Function.Bijective f) (hk : ∀ x, Function.Injective (k x))
    (r : ℕ) (U V : X.toGroupoid r) :
    Function.Bijective (fun e : U ⟶ V =>
      (ModuliDiagram.pushforward (D₁ := X) (D₂ := Y) f k hi hs r).map e) := by
  constructor
  · intro a b h
    apply HomotopyEqualizer.Hom.ext
    exact pullback_linearEquiv_injective (M := U.obj.carrier) (N := V.obj.carrier) f hf.1
      (congrArg (fun e : HomotopyEqualizer.Hom _ _ => e.hom) h)
  · intro e
    obtain ⟨φ, hφ⟩ := pullbackEquiv_surjective (M := U.obj.carrier) (N := V.obj.carrier) hf e.hom
    refine ⟨⟨φ, PiGroupoid.Hom.ext fun x => ?_⟩, HomotopyEqualizer.Hom.ext hφ⟩
    apply diagramReflect (hi x) (hs x) (hk x) φ (U.iso.eval x) (V.iso.eval x)
    rw [hφ]
    exact congrArg (fun h : PiGroupoid.Hom _ _ => h.eval x) e.comm

universe v

private theorem diagramEssSurj (X : ModuliDiagram A ι C) (Y : ModuliDiagram B ι D)
    {f : A →+* B} {k : ∀ x, C x →+* D x}
    (hi : ∀ x, (k x).comp (X.iMap x) = (Y.iMap x).comp f)
    (hs : ∀ x, (k x).comp (X.sMap x) = (Y.sMap x).comp f)
    (hf : Function.Bijective f) (hk : ∀ x, Function.Bijective (k x)) (hsmall : Small.{v} A)
    (r : ℕ) (V : Y.toGroupoid r) :
    ∃ U : ModuliDiagram.toGroupoid.{_, _, _, v} X r,
      Nonempty ((ModuliDiagram.pushforward (D₁ := X) (D₂ := Y) f k hi hs r).obj U ⟶ V) := by
  obtain ⟨Z, ⟨e⟩⟩ := vectLift.{v} hf V.obj
  choose α hα using fun x => diagramLift (hi x) (hs x) (hk x) e (V.iso.eval x)
  exact ⟨⟨Z, ⟨α⟩⟩, ⟨⟨e, PiGroupoid.Hom.ext hα⟩⟩⟩

end

/-- Paper: Complete IV.2.2.4, p. 415. "Both conventions give the very same groupoid at `R = A`":
at `R = A = 𝓞 F`, the comparison maps `S(A) → S_A` and `P_{w,j}(A) → P_{w,j,A}` are ring
isomorphisms, and `FixedShtuka.toShtuka G (𝓞 F) r` is an equivalence of groupoids (fully
faithful and essentially surjective). -/
theorem fixedShtuka_base_equiv (G : IntegralModel c) (r : ℕ) :
    Function.Bijective (fixedToGlobalDisc F H (𝓞 F)) ∧
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ),
      Function.Bijective (fixedToPuncturedDisc G v w (𝓞 F) j)) ∧
    (∀ X Y : FixedShtuka G (𝓞 F) r,
      Function.Bijective (fun e : X ⟶ Y => (FixedShtuka.toShtuka G (𝓞 F) r).map e)) ∧
    (∀ Y : (shtukaDiagram G (𝓞 F)).toGroupoid r,
      ∃ X : FixedShtuka G (𝓞 F) r,
        Nonempty ((FixedShtuka.toShtuka G (𝓞 F) r).obj X ⟶ Y)) := by
  have hf := baseGlobalBijective (F := F) (H := H)
  have hk := basePuncturedBijective G
  refine ⟨hf, hk, ?_, ?_⟩
  · exact diagramMapBijective (fixedShtukaDiagram G (𝓞 F)) (shtukaDiagram G (𝓞 F))
      (fixedToPuncturedDisc_comm_i G (𝓞 F)) (fixedToPuncturedDisc_comm_s G (𝓞 F))
      hf (fun x => (hk x.v x.w (x.level + 1)).1) r
  · exact diagramEssSurj (fixedShtukaDiagram G (𝓞 F)) (shtukaDiagram G (𝓞 F))
      (fixedToPuncturedDisc_comm_i G (𝓞 F)) (fixedToPuncturedDisc_comm_s G (𝓞 F))
      hf (fun x => hk x.v x.w (x.level + 1)) fixedBaseSmall r

end FixedModuli

section ParameterCoherence

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {R R' R'' : Type u} [CommRing R] [Algebra (𝓞 F) R]
  [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']

section

private def tensorOnGenerators {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    {f : A →+* B} {k : B →+* C} (p : PullbackModule f M →ₛₗ[k] N) :
    M →ₛₗ[k.comp f] N :=
  have : RingHomCompTriple f k (k.comp f) := ⟨rfl⟩
  p.comp (PullbackModule.toBase f M)

private theorem tensorOnGenerators_apply {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    {f : A →+* B} {k : B →+* C} (p : PullbackModule f M →ₛₗ[k] N) (m : M) :
    tensorOnGenerators p m = p (PullbackModule.tmul f 1 m) :=
  PullbackModule.toBase_apply f m ▸ rfl

private theorem tensor_ext_step {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    {f : A →+* B} {k : B →+* C} {p q : PullbackModule f M →ₛₗ[k] N}
    (h : tensorOnGenerators p = tensorOnGenerators q) : p = q := by
  apply PullbackModule.semilinear_ext
  intro m
  simpa only [tensorOnGenerators_apply] using LinearMap.congr_fun h m

private def transportLeg {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {f : A →+* B} {k : C →+* D} {i : A →+* C} {i' : B →+* D}
    (h : k.comp i = i'.comp f) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule i M →ₛₗ[k] PullbackModule i' (PullbackModule f M) :=
  (((PullbackModule.compEquiv f i' M).symm.toLinearMap.comp
    (PullbackModule.congr h M).toLinearMap).comp
      (PullbackModule.compEquiv i k M).toLinearMap).comp (PullbackModule.toBase k _)

private theorem transportLeg_tmul {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] {f : A →+* B} {k : C →+* D} {i : A →+* C} {i' : B →+* D}
    (h : k.comp i = i'.comp f) {M : Type*} [AddCommGroup M] [Module A M] (c : C) (m : M) :
    transportLeg h M (PullbackModule.tmul i c m) =
      PullbackModule.tmul i' (k c) (PullbackModule.tmul f 1 m) := by
  simp only [transportLeg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PullbackModule.toBase_apply, PullbackModule.compEquiv_tmul, one_mul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem pushforwardComp_onGenerators {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] {f : A →+* B} {k : C →+* D}
    {i s : A →+* C} {i' s' : B →+* D}
    (hi : k.comp i = i'.comp f) (hs : k.comp s = s'.comp f)
    {M : Type*} [AddCommGroup M] [Module A M]
    (α : PullbackModule s M ≃ₗ[C] PullbackModule i M) (m : M) :
    pushforwardComp f k hi hs α (PullbackModule.tmul s' 1 (PullbackModule.tmul f 1 m)) =
      transportLeg hi M (α (PullbackModule.tmul s 1 m)) := by
  simp only [pushforwardComp, transportLeg, LinearEquiv.trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul,
    map_one, mul_one]

private def pullbackUnit {A : Type*} [CommRing A] {f : A →+* A} (hf : f = RingHom.id A)
    (M : Type*) [AddCommGroup M] [Module A M] : PullbackModule f M ≃ₗ[A] M :=
  (PullbackModule.congr hf M).trans
    (show PullbackModule (RingHom.id A) M ≃ₗ[A] M from TensorProduct.lid A M)

private theorem pullbackUnit_tmul {A : Type*} [CommRing A] {f : A →+* A} (hf : f = RingHom.id A)
    {M : Type*} [AddCommGroup M] [Module A M] (a : A) (m : M) :
    pullbackUnit hf M (PullbackModule.tmul f a m) = a • m := by
  rw [pullbackUnit, LinearEquiv.trans_apply, PullbackModule.congr_tmul]
  exact TensorProduct.lid_tmul m a

private theorem transportLeg_unit {A C : Type*} [CommRing A] [CommRing C]
    {f : A →+* A} {k : C →+* C} {i : A →+* C}
    (hi : k.comp i = i.comp f) (hf : f = RingHom.id A) (hk : k = RingHom.id C)
    {M : Type*} [AddCommGroup M] [Module A M] (z : PullbackModule i M) :
    PullbackModule.mapEquiv i (pullbackUnit hf M) (transportLeg hi M z) = z := by
  induction z using PullbackModule.inductionOn with
  | tmul c m =>
    simp only [transportLeg_tmul, PullbackModule.mapEquiv_tmul,
      pullbackUnit_tmul, one_smul, hk, RingHom.id_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem pushforwardComp_unit {A C : Type*} [CommRing A] [CommRing C]
    {f : A →+* A} {k : C →+* C} {i s : A →+* C}
    (hi : k.comp i = i.comp f) (hs : k.comp s = s.comp f)
    (hf : f = RingHom.id A) (hk : k = RingHom.id C)
    {M : Type*} [AddCommGroup M] [Module A M]
    (α : PullbackModule s M ≃ₗ[C] PullbackModule i M) :
    (PullbackModule.mapEquiv s (pullbackUnit hf M)).trans α =
      (pushforwardComp f k hi hs α).trans (PullbackModule.mapEquiv i (pullbackUnit hf M)) := by
  apply LinearEquiv.toLinearMap_injective
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  simp only [tensorOnGenerators_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    PullbackModule.mapEquiv_tmul, pullbackUnit_tmul, one_smul, pushforwardComp_onGenerators,
    transportLeg_unit hi hf hk]

private def pushforwardUnitIso {A : Type u} [CommRing A] {Idx : Type*}
    {C : Idx → Type u} [∀ x, CommRing (C x)] (D : ModuliDiagram A Idx C)
    {f : A →+* A} {k : ∀ x, C x →+* C x}
    (hi : ∀ x, (k x).comp (D.iMap x) = (D.iMap x).comp f)
    (hs : ∀ x, (k x).comp (D.sMap x) = (D.sMap x).comp f)
    (hf : f = RingHom.id A) (hk : ∀ x, k x = RingHom.id (C x)) (r : ℕ) :
    ModuliDiagram.pushforward (D₁ := D) (D₂ := D) f k hi hs r ≅ 𝟭 (D.toGroupoid r) :=
  NatIso.ofComponents (fun X => asIso
    { hom := pullbackUnit hf X.obj.carrier
      comm := PiGroupoid.Hom.ext fun x => pushforwardComp_unit (hi x) (hs x) hf (hk x)
        (X.iso.eval x) }) (by
    intro X Y e
    apply HomotopyEqualizer.Hom.ext
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    intro m
    let φ : X.obj.carrier ≃ₗ[A] Y.obj.carrier := e.hom
    change pullbackUnit hf Y.obj.carrier
        (PullbackModule.mapEquiv f φ (PullbackModule.tmul f 1 m)) =
      φ (pullbackUnit hf X.obj.carrier (PullbackModule.tmul f 1 m))
    simp only [PullbackModule.mapEquiv_tmul, pullbackUnit_tmul, one_smul])

end

section

private theorem fixedGlobal_baseChange_id :
    FixedGlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R) = RingHom.id (FixedGlobalDisc F H R) := by
  exact tensorRingHom_ext (A := 𝓞 F) (fixedGlobal_baseChange_tmul (AlgHom.id (𝓞 F) R))

private theorem fixedPunctured_baseChange_id
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    FixedPuncturedDisc.baseChange G v w R j (AlgHom.id (𝓞 F) R) =
      RingHom.id (FixedPuncturedDisc G v w R j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fixedDivisionFactor G v w R j))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, FixedPuncturedDisc.baseChange_algebraMap, RingHom.id_apply]
  apply congrArg (algebraMap (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j))
  apply (FixedDivisionDisc.isRingTowerLimit G v w R j).ext
  intro m
  rw [FixedDivisionDisc.π_baseChange, Algebra.TensorProduct.map_id, AlgHom.id_apply]

end

/-- Paper: Complete IV.2.2.4, p. 415. The identity pullback has the canonical unit component. -/
theorem FixedShtuka.idIso (r : ℕ) :
    ∃ e : FixedShtuka.pullback.{u, u, u, u, u} G (AlgHom.id (𝓞 F) R) r ≅ 𝟭 _,
      ∀ (X : FixedShtuka.{u, u, u, u} G R r) (m : X.obj.carrier),
        (LinearEquiv.toLinearMap (e.hom.app X).hom)
          (PullbackModule.tmul (FixedGlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R)) 1 m) = m := by
  let f := AlgHom.id (𝓞 F) R
  let e := pushforwardUnitIso (fixedShtukaDiagram G R)
    (fixedPuncturedDisc_baseChange_comm_i G f) (fixedPuncturedDisc_baseChange_comm_s G f)
    fixedGlobal_baseChange_id (fun x => fixedPunctured_baseChange_id G x.v x.w (x.level + 1)) r
  refine ⟨e, fun X m => ?_⟩
  change pullbackUnit fixedGlobal_baseChange_id X.obj.carrier
    (PullbackModule.tmul (FixedGlobalDisc.baseChange F H f) 1 m) = m
  rw [pullbackUnit_tmul, one_smul]

section

variable {A B C D E T : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [CommRing E] [CommRing T] {M : Type*} [AddCommGroup M] [Module A M]

private def pullbackComp {f : A →+* B} {k : B →+* C} {fk : A →+* C} (h : k.comp f = fk)
    (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule k (PullbackModule f M) ≃ₗ[C] PullbackModule fk M :=
  (PullbackModule.compEquiv f k M).trans (PullbackModule.congr h M)

private theorem pullbackComp_generator {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    (h : k.comp f = fk) (m : M) :
    pullbackComp h M (PullbackModule.tmul k 1 (PullbackModule.tmul f 1 m)) =
      PullbackModule.tmul fk 1 m := by
  simp only [pullbackComp, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, map_one, mul_one]

private theorem pullbackComp_natural {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    (h : k.comp f = fk) {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    (pullbackComp h N).toLinearMap.comp
        (PullbackModule.mapEquiv k (PullbackModule.mapEquiv f e)).toLinearMap =
      (PullbackModule.mapEquiv fk e).toLinearMap.comp (pullbackComp h M).toLinearMap := by
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  simp only [tensorOnGenerators_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PullbackModule.mapEquiv_tmul, pullbackComp_generator]

private theorem transportLeg_comp {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    {a : D →+* E} {b : E →+* T} {ab : D →+* T} {i : A →+* D} {i' : B →+* E} {i'' : C →+* T}
    (h₁ : a.comp i = i'.comp f) (h₂ : b.comp i' = i''.comp k)
    (h₃ : ab.comp i = i''.comp fk) (hf : k.comp f = fk) (ha : b.comp a = ab)
    (z : PullbackModule i M) :
    PullbackModule.mapEquiv i'' (pullbackComp hf M)
      (transportLeg h₂ (PullbackModule f M) (transportLeg h₁ M z)) =
      transportLeg h₃ M z := by
  induction z using PullbackModule.inductionOn with
  | tmul d m =>
    simp only [transportLeg_tmul, PullbackModule.mapEquiv_tmul,
      pullbackComp_generator, ← ha, RingHom.comp_apply]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

private theorem pushforwardComp_trans {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    {a : D →+* E} {b : E →+* T} {ab : D →+* T}
    {i s : A →+* D} {i' s' : B →+* E} {i'' s'' : C →+* T}
    (hi : a.comp i = i'.comp f) (hs : a.comp s = s'.comp f)
    (hi' : b.comp i' = i''.comp k) (hs' : b.comp s' = s''.comp k)
    (hi'' : ab.comp i = i''.comp fk) (hs'' : ab.comp s = s''.comp fk)
    (hf : k.comp f = fk) (ha : b.comp a = ab)
    (α : PullbackModule s M ≃ₗ[D] PullbackModule i M) :
    (PullbackModule.mapEquiv s'' (pullbackComp hf M)).trans (pushforwardComp fk ab hi'' hs'' α) =
      (pushforwardComp k b hi' hs' (pushforwardComp f a hi hs α)).trans
        (PullbackModule.mapEquiv i'' (pullbackComp hf M)) := by
  apply LinearEquiv.toLinearMap_injective
  apply tensor_ext_step
  apply tensor_ext_step
  apply PullbackModule.semilinear_ext
  intro m
  simp only [tensorOnGenerators_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    PullbackModule.mapEquiv_tmul, pullbackComp_generator, pushforwardComp_onGenerators]
  exact (transportLeg_comp hi hi' hi'' hf ha _).symm

end

section

private def diagramIso {A : Type*} [CommRing A] {ι : Type*} {D : ι → Type*}
    [∀ x, CommRing (D x)] (X : ModuliDiagram A ι D) {r : ℕ}
    (U V : Vect A r)
    (α : ∀ x, PullbackModule (X.sMap x) U.carrier ≃ₗ[D x] PullbackModule (X.iMap x) U.carrier)
    (β : ∀ x, PullbackModule (X.sMap x) V.carrier ≃ₗ[D x] PullbackModule (X.iMap x) V.carrier)
    (e : U.carrier ≃ₗ[A] V.carrier)
    (h : ∀ x, (PullbackModule.mapEquiv (X.sMap x) e).trans (β x) =
      (α x).trans (PullbackModule.mapEquiv (X.iMap x) e)) :
    (⟨U, ⟨α⟩⟩ : X.toGroupoid r) ≅ (⟨V, ⟨β⟩⟩ : X.toGroupoid r) :=
  (Groupoid.isoEquivHom _ _).symm ⟨e, PiGroupoid.Hom.ext h⟩

private def pushforwardTransIso {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {ι : Type*} {D E T : ι → Type u} [∀ x, CommRing (D x)] [∀ x, CommRing (E x)]
    [∀ x, CommRing (T x)] (X : ModuliDiagram A ι D) (Y : ModuliDiagram B ι E)
    (Z : ModuliDiagram C ι T) {f : A →+* B} {k : B →+* C} {fk : A →+* C}
    {a : ∀ x, D x →+* E x} {b : ∀ x, E x →+* T x} {ab : ∀ x, D x →+* T x}
    (hi : ∀ x, (a x).comp (X.iMap x) = (Y.iMap x).comp f)
    (hs : ∀ x, (a x).comp (X.sMap x) = (Y.sMap x).comp f)
    (hi' : ∀ x, (b x).comp (Y.iMap x) = (Z.iMap x).comp k)
    (hs' : ∀ x, (b x).comp (Y.sMap x) = (Z.sMap x).comp k)
    (hi'' : ∀ x, (ab x).comp (X.iMap x) = (Z.iMap x).comp fk)
    (hs'' : ∀ x, (ab x).comp (X.sMap x) = (Z.sMap x).comp fk)
    (hf : k.comp f = fk) (ha : ∀ x, (b x).comp (a x) = ab x) (r : ℕ) :
    (ModuliDiagram.pushforward (D₁ := X) (D₂ := Y) f a hi hs r ⋙
      ModuliDiagram.pushforward (D₁ := Y) (D₂ := Z) k b hi' hs' r) ≅
      ModuliDiagram.pushforward (D₁ := X) (D₂ := Z) fk ab hi'' hs'' r :=
  NatIso.ofComponents (fun U => diagramIso Z
    ((Vect.pullback k r).obj ((Vect.pullback f r).obj U.obj)) ((Vect.pullback fk r).obj U.obj)
    (fun x => pushforwardComp k (b x) (hi' x) (hs' x)
      (pushforwardComp f (a x) (hi x) (hs x) (M := U.obj.carrier) (U.iso.eval x)))
    (fun x => pushforwardComp fk (ab x) (hi'' x) (hs'' x) (M := U.obj.carrier) (U.iso.eval x))
    (pullbackComp hf U.obj.carrier)
    (fun x => pushforwardComp_trans (M := U.obj.carrier) (hi x) (hs x) (hi' x) (hs' x)
      (hi'' x) (hs'' x) hf (ha x) (U.iso.eval x))) (by
    intro U V e
    apply HomotopyEqualizer.Hom.ext
    apply LinearEquiv.toLinearMap_injective
    exact pullbackComp_natural (M := U.obj.carrier) (N := V.obj.carrier) hf e.hom)

private theorem fixedPunctured_baseChange_comp
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'') :
    (FixedPuncturedDisc.baseChange G v w R' j k).comp (FixedPuncturedDisc.baseChange G v w R j f) =
      FixedPuncturedDisc.baseChange G v w R j (k.comp f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fixedDivisionFactor G v w R j))
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply, FixedPuncturedDisc.baseChange_algebraMap]
  apply congrArg (algebraMap (FixedDivisionDisc G v w R'' j) (FixedPuncturedDisc G v w R'' j))
  apply (FixedDivisionDisc.isRingTowerLimit G v w R'' j).ext
  intro m
  rw [FixedDivisionDisc.π_baseChange, FixedDivisionDisc.π_baseChange,
    FixedDivisionDisc.π_baseChange]
  induction FixedDivisionDisc.π G v w R j m z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end

/-- Paper: Complete IV.2.2.4, p. 415. The composition isomorphism is tensor reassociation
on the global modules. -/
theorem FixedShtuka.compIso (f : R →ₐ[𝓞 F] R') (k : R' →ₐ[𝓞 F] R'') (r : ℕ) :
    ∃ e : (FixedShtuka.pullback.{u, u, u, u, u} G f r ⋙ FixedShtuka.pullback G k r) ≅
        FixedShtuka.pullback G (k.comp f) r,
      ∀ (X : FixedShtuka.{u, u, u, u} G R r) (m : X.obj.carrier),
        (LinearEquiv.toLinearMap (e.hom.app X).hom)
          (PullbackModule.tmul (FixedGlobalDisc.baseChange F H k) 1
          (PullbackModule.tmul (FixedGlobalDisc.baseChange F H f) 1 m)) =
          PullbackModule.tmul (FixedGlobalDisc.baseChange F H (k.comp f)) 1 m := by
  let e := pushforwardTransIso (fixedShtukaDiagram G R) (fixedShtukaDiagram G R')
    (fixedShtukaDiagram G R'')
    (fixedPuncturedDisc_baseChange_comm_i G f) (fixedPuncturedDisc_baseChange_comm_s G f)
    (fixedPuncturedDisc_baseChange_comm_i G k) (fixedPuncturedDisc_baseChange_comm_s G k)
    (fixedPuncturedDisc_baseChange_comm_i G (k.comp f))
    (fixedPuncturedDisc_baseChange_comm_s G (k.comp f))
    (FixedGlobalDisc.baseChange_comp F H k f).symm
    (fun x => fixedPunctured_baseChange_comp G x.v x.w (x.level + 1) f k) r
  exact ⟨e, fun _ m => pullbackComp_generator (FixedGlobalDisc.baseChange_comp F H k f).symm m⟩

section

-- The completion of the algebraic tensor product surjects onto the given tower.
private theorem towerCompletionCover {S L : Type*} [CommRing S] [CommRing L]
    (I : Ideal S) (fg : I.FG) {A : ℕ → Type*} [∀ n, CommRing (A n)]
    {τ : ∀ n, A (n + 1) →+* A n} {π : ∀ n, L →+* A n}
    (limit : TauCeti.IsRingTowerLimit τ π) (e : ∀ n, (S ⧸ I ^ n) ≃+* A n)
    (he : ∀ n s, τ n (e (n + 1) (Ideal.Quotient.mk _ s)) = e n (Ideal.Quotient.mk _ s)) :
    ∃ d : AdicCompletion I S →+* L, Function.Surjective d ∧
      ∀ n s, π n (d (algebraMap S _ s)) = e n (Ideal.Quotient.mk _ s) := by
  let p (n : ℕ) := (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom
  have hp (n : ℕ) : (τ n).comp (p (n + 1)) = p n := by
    apply RingHom.ext
    intro x
    change τ n (e (n + 1) (AdicCompletion.evalₐ I (n + 1) x)) =
      e n (AdicCompletion.evalₐ I n x)
    rw [← AdicCompletion.factor_evalₐTC (Nat.le_succ n) x]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
    rw [← hs, Ideal.Quotient.factor_mk, he]
  let d := limit.liftRingHom p hp
  have hd n x : π n (d x) = e n (AdicCompletion.evalₐ I n x) :=
    limit.π_liftRingHom p hp n x
  refine ⟨d, ?_, fun n s => (hd n _).trans (congrArg (e n) (AdicCompletion.evalₐ_of I n s))⟩
  have := AdicCompletion.isAdicComplete_self I fg
  let q n := Ideal.quotEquivOfEq (Ideal.map_pow (algebraMap S (AdicCompletion I S)) I n).symm
  refine (adicTower_bijective (I.map (algebraMap S (AdicCompletion I S))) limit d
    (fun n => ((q n).trans (AdicCompletion.quotientMapPowAlgEquiv fg n).toRingEquiv).trans
      (e n)) ?_).surjective
  intro n x
  rw [hd]
  exact congrArg (e n) (AdicCompletion.quotientMapPowAlgEquiv_mk fg n x).symm

private theorem tensorTower_ext {A P B L T : Type*} [CommRing A] [CommRing P] [CommRing B]
    [CommRing L] [CommRing T] [Algebra A P] [Algebra A B] (z : P)
    {Q : ℕ → Type*} [∀ n, CommRing (Q n)] [∀ n, Algebra A (Q n)]
    (u : ∀ n : ℕ, (P ⧸ (Ideal.span {z}) ^ n) ≃ₐ[A] Q n)
    {τ : ∀ n, Q (n + 1) ⊗[A] B →+* Q n ⊗[A] B} {π : ∀ n, L →+* Q n ⊗[A] B}
    (limit : TauCeti.IsRingTowerLimit (A := fun n => Q n ⊗[A] B) τ π)
    (l : P →+* L) (r : B →+* L)
    (hl : ∀ n p, π n (l p) = u n (Ideal.Quotient.mk _ p) ⊗ₜ[A] (1 : B))
    (hr : ∀ n b, π n (r b) = (1 : Q n) ⊗ₜ[A] b) (g h : L →+* T)
    (hg : ∀ p, g (l p) = h (l p)) (hh : ∀ b, g (r b) = h (r b))
    (sep : IsHausdorff (Ideal.span {g (l z)}) T) : g = h := by
  let I := Ideal.span {z}
  let i := algebraMap P (P ⊗[A] B)
  let J := I.map i
  have fg : J.FG := Ideal.FG.map (Submodule.fg_span_singleton z) i
  let e (n : ℕ) : ((P ⊗[A] B) ⧸ J ^ n) ≃+* Q n ⊗[A] B :=
    ((Ideal.quotEquivOfEq (Ideal.map_pow i I n).symm).trans
      (Algebra.TensorProduct.quotientTensorEquiv (R := A) A B P (I ^ n)).symm.toRingEquiv).trans
      (Algebra.TensorProduct.congr (u n) (AlgEquiv.refl : B ≃ₐ[A] B)).toRingEquiv
  have he (n : ℕ) (p : P) (b : B) :
      e n (Ideal.Quotient.mk _ (p ⊗ₜ[A] b)) = π n (l p * r b) := by
    rw [map_mul, hl, hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  have ht (n : ℕ) (s : P ⊗[A] B) :
      τ n (e (n + 1) (Ideal.Quotient.mk _ s)) = e n (Ideal.Quotient.mk _ s) := by
    induction s using TensorProduct.inductionOn with
    | tmul p b => rw [he, he, limit.τ_π]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  obtain ⟨d, surj, hd⟩ := towerCompletionCover J fg limit e ht
  let a := algebraMap (P ⊗[A] B) (AdicCompletion J (P ⊗[A] B))
  have hd' (p : P) (b : B) : d (a (p ⊗ₜ[A] b)) = l p * r b :=
    limit.ext fun n => (hd n _).trans (he n p b)
  have H : (g.comp d).comp a = (h.comp d).comp a := by
    apply tensorRingHom_ext (A := A)
    intro p b
    simp only [RingHom.comp_apply, hd', map_mul, hg, hh]
  have hz : d (a (i z)) = l z := by
    exact (hd' z 1).trans (by rw [map_one, mul_one])
  have HJ : J.map a ≤ (Ideal.span {g (l z)}).comap (g.comp d) := by
    dsimp only [J, I]
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, hz]
    exact Ideal.subset_span (Set.mem_singleton _)
  have HJ' : J.map a ≤ (Ideal.span {g (l z)}).comap (h.comp d) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap] at HJ ⊢
    rwa [← H]
  have eq := AdicCompletion.ringHom_ext fg HJ HJ' H
  exact RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := surj x
    exact RingHom.congr_fun eq y

end

section

private theorem global_compare_square (f : R →ₐ[𝓞 F] R') :
    (GlobalDisc.baseChange F H f).comp (fixedToGlobalDisc F H R) =
      (fixedToGlobalDisc F H R').comp (FixedGlobalDisc.baseChange F H f) := by
  refine tensorRingHom_ext (A := 𝓞 F) ?_
  intro s a
  change GlobalDisc.baseChange F H f (fixedToGlobalDisc F H R (s ⊗ₜ[𝓞 F] a)) =
    fixedToGlobalDisc F H R' (FixedGlobalDisc.baseChange F H f (s ⊗ₜ[𝓞 F] a))
  have hb := RingHom.congr_fun (GlobalDisc.baseChange_comp_fromBase F H f) s
  have hp : GlobalDisc.baseChange F H f (GlobalDisc.fromParam F H R a) =
      GlobalDisc.fromParam F H R' (f a) := by
    change PowerSeries.map (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom
      (PowerSeries.C ((1 : 𝓞 H) ⊗ₜ[𝓞 F] a)) = PowerSeries.C ((1 : 𝓞 H) ⊗ₜ[𝓞 F] f a)
    rw [PowerSeries.map_C]
    rfl
  rw [RingHom.comp_apply] at hb
  rw [fixedGlobal_baseChange_tmul, fixedToGlobalDisc_tmul, fixedToGlobalDisc_tmul, map_mul, hb, hp]

private theorem division_compare_square (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (f : R →ₐ[𝓞 F] R') :
    (fixedToDivisionDisc G v w R' j).comp (FixedDivisionDisc.baseChange G v w R j f) =
      (DivisionDisc.baseChange G v w j f).comp (fixedToDivisionDisc G v w R j) := by
  let : Algebra (𝓞 F) (DivisionDisc G v w (𝓞 F) j) :=
    ((toDivisionDisc G v w (𝓞 F) j).comp (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)))).toAlgebra
  refine tensorTower_ext (A := 𝓞 F) (B := R) (Q := FixedDivisionQuot G v w j)
    (z := divisionFactorDisc G v w (𝓞 F) j)
    (fun _ => AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ => rfl))
    (τ := fixedDivisionTowerStep G v w R j) (π := FixedDivisionDisc.π G v w R j)
    (FixedDivisionDisc.isRingTowerLimit G v w R j) (FixedDivisionDisc.fromBase G v w R j)
    (FixedDivisionDisc.fromParam G v w R j) (FixedDivisionDisc.π_fromBase G v w R j)
    (FixedDivisionDisc.π_fromParam G v w R j) _ _ ?_ ?_ ?_
  · intro p
    simp only [RingHom.comp_apply]
    rw [(fixedDivision_baseChange_generators G v w j f p 0).1,
      (fixedToDivisionDisc_characterize G v w R' j p 0).1,
      (fixedToDivisionDisc_characterize G v w R j p 0).1,
      ← RingHom.comp_apply, ← DivisionDisc.baseChange_comp]
    have h : f.comp (Algebra.ofId (𝓞 F) R) = Algebra.ofId (𝓞 F) R' :=
      AlgHom.ext f.commutes
    rw [h]
  · intro a
    simp only [RingHom.comp_apply]
    rw [(fixedDivision_baseChange_generators G v w j f 0 a).2,
      (fixedToDivisionDisc_characterize G v w R' j 0 (f a)).2,
      (fixedToDivisionDisc_characterize G v w R j 0 a).2]
    have hc : LocalCoeffRing.baseChange F H w f (LocalCoeffRing.fromParam F H w R a) =
        LocalCoeffRing.fromParam F H w R' (f a) := by
      apply (LocalCoeffRing.isRingTowerLimit F H w R').ext
      intro m
      rw [LocalCoeffRing.π_baseChange, LocalCoeffRing.π_fromParam, LocalCoeffRing.π_fromParam]
      rfl
    have hd : LocalDisc.baseChange F H w f (PowerSeries.C (LocalCoeffRing.fromParam F H w R a)) =
        PowerSeries.C (LocalCoeffRing.fromParam F H w R' (f a)) := by
      change PowerSeries.map (LocalCoeffRing.baseChange F H w f)
        (PowerSeries.C (LocalCoeffRing.fromParam F H w R a)) = _
      rw [PowerSeries.map_C, hc]
    exact ((RingHom.congr_fun (DivisionDisc.baseChange_comp_toDivisionDisc G v w j f)
      (PowerSeries.C (LocalCoeffRing.fromParam F H w R a))).trans
      (congrArg (toDivisionDisc G v w R' j) hd)).symm
  · let p := divisionFactorDisc G v w (𝓞 F) j
    simp only [RingHom.comp_apply]
    rw [(fixedDivision_baseChange_generators G v w j f p 0).1,
      (fixedToDivisionDisc_characterize G v w R' j p 0).1]
    have hz : DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R') p =
        divisionFactorDisc G v w R' j := by
      change DivisionDisc.baseChange G v w j _ (toDivisionDisc G v w (𝓞 F) j
        (LocalDisc.fromBase F H w (𝓞 F) (G.localDivisionFactor v w j))) = _
      rw [← RingHom.comp_apply, DivisionDisc.baseChange_comp_toDivisionDisc,
        RingHom.comp_apply, localBaseChange_fromBase]
      rfl
    rw [hz]
    exact (adicCompletion_span_complete (divisionFactorInv G v w R' j)).toIsHausdorff

private theorem punctured_compare_square (f : R →ₐ[𝓞 F] R') (x : PunctureIndex F H) :
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f).comp
        (fixedToPuncturedDisc G x.v x.w R (x.level + 1)) =
      (fixedToPuncturedDisc G x.v x.w R' (x.level + 1)).comp
        (FixedPuncturedDisc.baseChange G x.v x.w R (x.level + 1) f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fixedDivisionFactor G x.v x.w R (x.level + 1)))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, FixedPuncturedDisc.baseChange_algebraMap,
    fixedToPuncturedDisc_algebraMap, PuncturedDivisionDisc.baseChange_algebraMap]
  exact congrArg (algebraMap _ (PuncturedDivisionDisc G x.v x.w R' (x.level + 1)))
    (RingHom.congr_fun (division_compare_square G x.v x.w (x.level + 1) f).symm p)

end

section

private theorem moving_i (f : R →ₐ[𝓞 F] R') (x : PunctureIndex F H) :
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f).comp ((shtukaDiagram G R).iMap x) =
      ((shtukaDiagram G R').iMap x).comp (GlobalDisc.baseChange F H f) :=
  PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G x.v x.w (x.level + 1) f

private theorem moving_s (f : R →ₐ[𝓞 F] R') (x : PunctureIndex F H) :
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f).comp ((shtukaDiagram G R).sMap x) =
      ((shtukaDiagram G R').sMap x).comp (GlobalDisc.baseChange F H f) := by
  dsimp only [shtukaDiagram]
  rw [← RingHom.comp_assoc, PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob,
    RingHom.comp_assoc, PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc,
    RingHom.comp_assoc]

private theorem cancelEquiv {A M N P : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (e : M ≃ₗ[A] N) (α : N ≃ₗ[A] P) : e.symm.trans (e.trans α) = α :=
  LinearEquiv.ext fun m => congrArg α (e.apply_symm_apply m)

private theorem movingComp_eq (f : R →ₐ[𝓞 F] R') (x : PunctureIndex F H) {M : Type u}
    [AddCommGroup M] [Module (GlobalDisc F H R) M]
    (α : PullbackModule ((shtukaDiagram G R).sMap x) M ≃ₗ[PuncturedDivisionDisc G x.v x.w R
      (x.level + 1)] PullbackModule ((shtukaDiagram G R).iMap x) M) :
    pushforwardComp (GlobalDisc.baseChange F H f)
      (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f)
      (moving_i G f x) (moving_s G f x) α =
    (PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R' x.level)
      (puncturedDiscFrob G R' (canonicalLocalGround g x.liesOver) x.level)
      (PullbackModule (GlobalDisc.baseChange F H f) M)).symm.trans
        (Shtuka.pullbackEdge G f x.liesOver x.level
          ((PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R x.level)
            (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level) M).trans α)) := by
  let d := PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R x.level)
    (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level) M
  let d' := PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R' x.level)
    (puncturedDiscFrob G R' (canonicalLocalGround g x.liesOver) x.level)
    (PullbackModule (GlobalDisc.baseChange F H f) M)
  let p := pushforwardComp (M := M) (GlobalDisc.baseChange F H f)
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f) (moving_i G f x) (moving_s G f x)
  exact (congrArg p (cancelEquiv d α).symm).trans
    (cancelEquiv d' (p (d.symm.trans (d.trans α)))).symm

private def sameDiagramIso {A : Type*} [CommRing A] {ι : Type*} {D : ι → Type*}
    [∀ x, CommRing (D x)] (X : ModuliDiagram A ι D) {r : ℕ} (U : Vect A r)
    (α β : ∀ x, PullbackModule (X.sMap x) U.carrier ≃ₗ[D x] PullbackModule (X.iMap x) U.carrier)
    (h : ∀ x, α x = β x) :
    (⟨U, ⟨α⟩⟩ : X.toGroupoid r) ≅ (⟨U, ⟨β⟩⟩ : X.toGroupoid r) :=
  diagramIso X U U α β (LinearEquiv.refl A U.carrier) (by
    intro x
    rw [h x]
    have hmap (i : A →+* D x) :
        PullbackModule.mapEquiv i (LinearEquiv.refl A U.carrier) =
          LinearEquiv.refl (D x) (PullbackModule i U.carrier) := by
      apply LinearEquiv.toLinearMap_injective
      rw [PullbackModule.mapEquiv_toLinearMap]
      exact PullbackModule.map_id i U.carrier
    rw [hmap, hmap]
    rfl)

private def movingPushIso (f : R →ₐ[𝓞 F] R') (r : ℕ) :
    ModuliDiagram.pushforward (D₁ := shtukaDiagram G R) (D₂ := shtukaDiagram G R')
      (GlobalDisc.baseChange F H f) (fun x => PuncturedDivisionDisc.baseChange G x.v x.w
        (x.level + 1) f) (moving_i G f) (moving_s G f) r ≅
    ((shtukaEquivModuli.{u, u, u, u} G R r).inverse ⋙
      Shtuka.pullback G f r ⋙ (shtukaEquivModuli G R' r).functor) :=
  NatIso.ofComponents (fun X => sameDiagramIso (shtukaDiagram G R')
    ((Vect.pullback (GlobalDisc.baseChange F H f) r).obj X.obj) _ _
    (fun x => movingComp_eq G f x (M := X.obj.carrier) (X.iso.eval x)))
    (by intro X Y e; apply HomotopyEqualizer.Hom.ext; rfl)

private theorem doubleLeg {A B C D E T : Type*} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [CommRing E] [CommRing T] {f : A →+* B} {k : B →+* C}
    {a : D →+* E} {b : E →+* T} {i : A →+* D} {i' : B →+* E} {i'' : C →+* T}
    (h₁ : a.comp i = i'.comp f) (h₂ : b.comp i' = i''.comp k) :
    (b.comp a).comp i = i''.comp (k.comp f) := by
  rw [RingHom.comp_assoc, h₁, ← RingHom.comp_assoc, h₂, RingHom.comp_assoc]

end

/-- Paper: Complete IV.2.2.4, p. 415. Parameter pullback commutes with fixed-to-moving
comparison, with the canonical identification on the two iterated tensor products. -/
theorem FixedShtuka.compare_natural (f : R →ₐ[𝓞 F] R') (r : ℕ) :
    ∃ e : (FixedShtuka.pullback.{u, u, u, u, u} G f r ⋙ FixedShtuka.toShtuka G R' r) ≅
        (FixedShtuka.toShtuka G R r ⋙ (shtukaEquivModuli G R r).inverse ⋙
          Shtuka.pullback G f r ⋙ (shtukaEquivModuli G R' r).functor),
      ∀ (X : FixedShtuka.{u, u, u, u} G R r) (m : X.obj.carrier),
        (show PullbackModule (fixedToGlobalDisc F H R')
            (PullbackModule (FixedGlobalDisc.baseChange F H f) X.obj.carrier) ≃ₗ[GlobalDisc F H R']
            PullbackModule (GlobalDisc.baseChange F H f)
              (PullbackModule (fixedToGlobalDisc F H R) X.obj.carrier) from (e.hom.app X).hom)
          (PullbackModule.tmul (fixedToGlobalDisc F H R') 1
            (PullbackModule.tmul (FixedGlobalDisc.baseChange F H f) 1 m)) =
          PullbackModule.tmul (GlobalDisc.baseChange F H f) 1
            (PullbackModule.tmul (fixedToGlobalDisc F H R) 1 m) := by
  let X := fixedShtukaDiagram G R
  let Y := fixedShtukaDiagram G R'
  let Z := shtukaDiagram G R'
  let hi := fun x => doubleLeg (fixedPuncturedDisc_baseChange_comm_i G f x)
    (fixedToPuncturedDisc_comm_i G R' x)
  let hs := fun x => doubleLeg (fixedPuncturedDisc_baseChange_comm_s G f x)
    (fixedToPuncturedDisc_comm_s G R' x)
  let l := pushforwardTransIso X Y Z
    (fixedPuncturedDisc_baseChange_comm_i G f) (fixedPuncturedDisc_baseChange_comm_s G f)
    (fixedToPuncturedDisc_comm_i G R') (fixedToPuncturedDisc_comm_s G R')
    hi hs rfl (fun _ => rfl) r
  let t := pushforwardTransIso X (shtukaDiagram G R) Z
    (fixedToPuncturedDisc_comm_i G R) (fixedToPuncturedDisc_comm_s G R)
    (moving_i G f) (moving_s G f)
    hi hs (global_compare_square f) (punctured_compare_square G f) r
  let e := (l ≪≫ t.symm) ≪≫ Functor.isoWhiskerLeft (FixedShtuka.toShtuka G R r) (movingPushIso G f r)
  refine ⟨e, fun U m => ?_⟩
  let a := FixedGlobalDisc.baseChange F H f
  let b := fixedToGlobalDisc F H R'
  have h := (pullbackComp_generator (show b.comp a = b.comp a from rfl) m).trans
    (pullbackComp_generator (global_compare_square (H := H) f) m).symm
  exact (LinearEquiv.symm_apply_eq (pullbackComp (global_compare_square (H := H) f)
    U.obj.carrier)).mpr h

end ParameterCoherence


end Masullo.PartIV.Shtukas
