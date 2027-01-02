module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SharpResidue_Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Frobenius
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Perfectoid.Integral.Completion

/-!
# A perfectoid extension detecting divisibility by powers of p

Paper: Complete I.3.5.3.1, pp. 102–103. For the injectivity step in Sch1,
Lemma 4.5(i), p. 33, use an integral extension inside a product of fields.
Only reflection of divisibility is needed from the extension.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentDetection

open TauCeti Huber Perfectoid SharpResidue KummerTorus EtaleKummerTower
open scoped nonZeroDivisors

section Embedding

variable {p : ℕ} {A : Type} [CommRing A]

local notation "G" => GenericRing p A

/-- Every multiple of a nilpotent is integral. In particular this applies
after dividing by any power of p on the generic fibre. -/
private theorem nil_mem [IsIntegrallyClosedIn A G] {z : G} (hz : IsNilpotent z) (y : G) :
    ∃ a : A, algebraMap A G a = y * z := by
  obtain ⟨n, hn⟩ := hz
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  apply IsIntegral.of_pow (Nat.succ_pos n)
  rw [mul_pow, pow_succ z, hn, zero_mul, mul_zero]
  exact isIntegral_zero

private theorem generic_reduced [IsAdicComplete (Ideal.span {(p : A)}) A]
    [IsIntegrallyClosedIn A G] (hr : (p : A) ∈ A⁰) : IsReduced G := by
  constructor
  intro z hz
  obtain ⟨a, ha⟩ := nil_mem hz 1
  rw [one_mul] at ha
  suffices a = 0 by rw [← ha, this, map_zero]
  apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : A)
  intro n
  obtain ⟨y, hy⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := G) (p : A)).pow n).exists_right_inv
  obtain ⟨b, hb⟩ := nil_mem hz y
  refine ⟨b, away_injective G hr ?_⟩
  rw [map_mul, map_pow, ha, hb, ← mul_assoc, hy, one_mul]

/-- The family of all prime residue fields detects zero. Algebraic closures
supply roots independently in each coordinate, even for an empty family. -/
private theorem with_roots (R : Type) [CommRing R] [IsReduced R] (hp : 0 < p) :
    ∃ (H : Type) (_ : CommRing H) (f : R →+* H),
      Function.Injective f ∧ Function.Surjective (fun z : H => z ^ p) := by
  let K (P : PrimeSpectrum R) := P.asIdeal.ResidueField
  let L (P : PrimeSpectrum R) := AlgebraicClosure (K P)
  let f (P : PrimeSpectrum R) := (algebraMap (K P) (L P)).comp (algebraMap R (K P))
  refine ⟨∀ P, L P, inferInstance, RingHom.pi f, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply IsReduced.eq_zero
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    have : I.IsPrime := hI
    let P : PrimeSpectrum R := ⟨I, hI⟩
    have he : algebraMap (K P) (L P) (algebraMap R (K P) z) = 0 := congrFun hz P
    rw [← map_zero (algebraMap (K P) (L P)), (algebraMap (K P) (L P)).injective.eq_iff] at he
    exact Ideal.algebraMap_residueField_eq_zero.mp he
  · intro x
    choose y hy using fun P => IsAlgClosed.exists_pow_nat_eq (x P) hp
    exact ⟨y, funext hy⟩

end Embedding

section Closure

variable {p : ℕ} {A H : Type} [CommRing A] [CommRing H] [Algebra A H]

local notation "G" => GenericRing p A
local notation "C₀" => integralClosure A H

/-- A quotient by pⁿ in the integral closure already belongs to A when
its numerator is in A. Test integrality of the quotient in the generic fibre. -/
private theorem reflect_closure [IsIntegrallyClosedIn A G]
    (f : G →ₐ[A] H) (hf : Function.Injective f) (n : ℕ) (x : A)
    (h : (p : C₀) ^ n ∣ algebraMap A C₀ x) : (p : A) ^ n ∣ x := by
  obtain ⟨y, hy⟩ := h
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := G) (p : A)).pow n
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  let z := v * algebraMap A G x
  have hz : algebraMap A G (p : A) ^ n * z = algebraMap A G x := by
    dsimp only [z]
    rw [← mul_assoc, hv, one_mul]
  have he : f z = y.val := by
    apply (hu.map f).mul_left_cancel
    rw [← map_mul, hz, f.commutes, map_pow, f.commutes, map_natCast]
    have e := congrArg (algebraMap C₀ H) hy
    rw [map_mul, map_pow, map_natCast] at e
    exact e
  have hi : IsIntegral A (f z) := he.symm ▸ y.property
  obtain ⟨b, hb⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp ((isIntegral_algHom_iff f hf).mp hi)
  refine ⟨b, IsIntegralClosure.algebraMap_injective A A G ?_⟩
  rw [map_mul, map_pow, hb, hz]

private theorem closure_roots (hp : 0 < p) (roots : Function.Surjective (fun z : H => z ^ p)) :
    Function.Surjective (fun z : ModP C₀ p => z ^ p) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, hz⟩ := roots a.val
  change z ^ p = a.val at hz
  have hi : IsIntegral A (z ^ p) := by rw [hz]; exact a.property
  let b : C₀ := ⟨z, IsIntegral.of_pow hp hi⟩
  have he : b ^ p = a := Subtype.ext hz
  exact ⟨Ideal.Quotient.mk _ b, (map_pow _ b p).symm.trans (congrArg _ he)⟩

end Closure

section Localization

variable {p : ℕ} {S H : Type} [CommRing S] [CommRing H] [Algebra S H]

/-- The embedding into H extends injectively after inverting p. -/
private theorem closed_generic [IsIntegrallyClosedIn S H] (hu : IsUnit (algebraMap S H p)) :
    IsIntegrallyClosedIn S (GenericRing p S) := by
  let f : GenericRing p S →ₐ[S] H := IsLocalization.Away.liftAlgHom (p : S)
    (f := Algebra.ofId S H) hu
  refine f.isIntegrallyClosedIn ?_ inferInstance
  change Function.Injective f.toRingHom
  apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers (p : S)) f.toRingHom).mpr
  intro x y
  refine ⟨fun h => congrArg f h, fun h => ?_⟩
  change f (algebraMap S _ x) = f (algebraMap S _ y) at h
  rw [f.commutes, f.commutes] at h
  exact congrArg _ (IsIntegralClosure.algebraMap_injective S S H h)

end Localization

/-- A complete integral perfectoid ring receiving A and reflecting divisibility
by every power of p. Its specified root makes the generic fibre perfectoid,
and integral closedness identifies its plus ring. -/
structure Detector (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] where
  carrier : Type
  [ring : CommRing carrier]
  [complete : IsAdicComplete (Ideal.span {(p : carrier)}) carrier]
  [perfectoid : IsIntegralPerfectoid p carrier]
  [closed : IsIntegrallyClosedIn carrier (GenericRing p carrier)]
  regular : (p : carrier) ∈ carrier⁰
  root : carrier
  root_pow : root ^ p = p
  map : A →+* carrier
  reflects : ∀ (n : ℕ) (x : A), (p : carrier) ^ n ∣ map x → (p : A) ^ n ∣ x

attribute [instance] Detector.ring Detector.complete Detector.perfectoid Detector.closed

section Construction

variable {p : ℕ} [hp : Fact p.Prime] {A H : Type} [CommRing A] [CommRing H]

private theorem of_closure [Algebra A H] [IsIntegrallyClosedIn A (GenericRing p A)]
    (π : A) (hπ : π ^ p = p)
    (f : GenericRing p A →ₐ[A] H) (hf : Function.Injective f)
    (roots : Function.Surjective (fun z : H => z ^ p)) : Nonempty (Detector p A) := by
  let S := ↥(integralClosure A H)
  have hc : IsIntegrallyClosedIn S H :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A H) H)
  have hu : IsUnit (algebraMap S H p) := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := GenericRing p A) (p : A)).map f
    rw [map_natCast, map_natCast] at h
    rw [map_natCast]
    exact h
  have hr : (p : S) ∈ S⁰ :=
    mem_nonZeroDivisors_of_injective (IsIntegralClosure.algebraMap_injective S S H)
      hu.mem_nonZeroDivisors
  have hS := closed_generic hu
  have he : algebraMap A S π ^ p = p := by rw [← map_pow, hπ, map_natCast]
  have ht : IsIntegralPerfectoid p PComp(p, S) :=
    isIntegralPerfectoid_adicCompletion_natCast_of_isIntegrallyClosedIn hu
      (dvd_of_eq he) (dvd_of_eq he.symm) (closure_roots hp.out.pos roots)
  let e := (algebraMap S PComp(p, S)).comp (algebraMap A S)
  refine ⟨{ carrier := PComp(p, S)
            complete := KummerTorus.complete p S
            perfectoid := ht
            closed := LocalizedTower.closed_completion p hr
            regular := completion_regular hr
            root := e π
            root_pow := by rw [← map_pow, hπ, map_natCast]
            map := e
            reflects := ?_ }⟩
  intro n x hx
  exact reflect_closure f hf n x ((KummerTorus.dvd_iff p n (algebraMap A S x)).mp hx)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Construct a detecting extension by
completing the integral closure in a product of algebraically closed fields.
This includes the zero ring. -/
theorem exists_detector [IsAdicComplete (Ideal.span {(p : A)}) A]
    [IsIntegrallyClosedIn A (GenericRing p A)] (hr : (p : A) ∈ A⁰)
    (π : A) (hπ : π ^ p = p) : Nonempty (Detector p A) := by
  have := generic_reduced hr
  obtain ⟨H, _, f, hf, roots⟩ := with_roots (GenericRing p A) hp.out.pos
  let := (f.comp (algebraMap A (GenericRing p A))).toAlgebra
  let g : GenericRing p A →ₐ[A] H := { f with commutes' := fun _ => rfl }
  exact of_closure π hπ g hf roots

end Construction

namespace Detector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (E : Detector p A)

local notation "T" => GenericRing p E.carrier

/-- The mixed pair of the detector, with the p-adic generic fibre topology. -/
@[expose] def mixed : MixedPair.{0} p where
  carrier := T
  complete := completeSpace_of_hasBasis (GenericRing.basis p E.carrier) E.regular
  hausdorff := t2Space_of_hasBasis (GenericRing.basis p E.carrier) E.regular
  perfectoid := generic_perfectoid E.regular E.root E.root_pow
  pair := GenericRing.pair p E.carrier
  unit := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := T) (p : E.carrier)
    rwa [map_natCast] at h

/-- Integral closedness identifies the detector with the specified plus
ring of its generic pair. -/
def plusEquiv : E.carrier ≃+* E.mixed.pair.plus := by
  let g := (algebraMap E.carrier T).codRestrict (GenericRing.pair p E.carrier).plus
    (GenericRing.map_mem p E.carrier)
  refine RingEquiv.ofBijective g ⟨fun _ _ h => away_injective T E.regular
    (congrArg Subtype.val h), ?_⟩
  intro x
  have hx : x.val ∈ (GenericRing.pair p E.carrier).plus := x.property
  rw [LocalizedTower.pair_plus_eq p] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩

theorem plusEquiv_apply (x : E.carrier) :
    (E.plusEquiv x : E.mixed.carrier) = algebraMap E.carrier T x := by rfl

theorem plusEquiv_symm_apply (x : E.mixed.pair.plus) :
    algebraMap E.carrier T (E.plusEquiv.symm x) = (x : E.mixed.carrier) := by
  rw [← E.plusEquiv_apply, RingEquiv.apply_symm_apply]

/-- The map into the plus ring in the mixed pair interface. -/
@[expose] def toPlus : A →+* E.mixed.pair.plus := E.plusEquiv.toRingHom.comp E.map

theorem toPlus_apply (x : A) :
    (E.toPlus x : E.mixed.carrier) = algebraMap E.carrier T (E.map x) :=
  E.plusEquiv_apply _

theorem toPlus_dvd_iff (n : ℕ) (x : A) :
    (p : E.mixed.pair.plus) ^ n ∣ E.toPlus x ↔ (p : A) ^ n ∣ x := by
  constructor
  · intro h
    have hd := map_dvd E.plusEquiv.symm h
    change E.plusEquiv.symm _ ∣ E.plusEquiv.symm (E.plusEquiv (E.map x)) at hd
    rw [RingEquiv.symm_apply_apply, map_pow, map_natCast] at hd
    exact E.reflects n x hd
  · intro h
    simpa only [map_pow, map_natCast] using map_dvd E.toPlus h

end Detector

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentDetection
