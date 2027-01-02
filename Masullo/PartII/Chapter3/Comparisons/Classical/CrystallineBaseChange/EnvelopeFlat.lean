module

public import StacksFrontier.AlgebraicGeometry.Crystalline.Cosimplicial.Envelope
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Regular.Flat

/-! Complete II.3.8.2.5, p. 208. Divided power envelopes of smooth
presentations are flat over the divided power base, without a nilpotence
hypothesis on p. The local coordinate argument is that of
PrimewiseComparisonStructure_Flat, where it is private. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineChange

open Crystalline DividedPowers
open scoped Pointwise nonZeroDivisors

universe u

private theorem hom_ext_pd {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) {T : DividedPowerRing.{u}}
    (f g : DPMorphism Q.object.dividedPowers T.dividedPowers)
    (h : f.toRingHom.comp Q.algebraMap.toRingHom = g.toRingHom.comp Q.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext Q T f g _ h
  apply DPMorphism.ext
  funext x
  change f.toRingHom (Q.structureMap.toRingHom x) = g.toRingHom (Q.structureMap.toRingHom x)
  rw [← Q.algebraMap_comp]
  exact RingHom.congr_fun h (i x)

/-- When the presentation ideal is the unit ideal, its PD envelope inverts all positive integers. -/
private theorem flat_pd_top {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) (h : J = ⊤) :
    Q.algebraMap.toRingHom.Flat := by
  classical
  have hone : (1 : Q.object) ∈ Q.object.ideal := by
    rw [← Q.algebraMap.toRingHom.map_one]
    exact Q.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem Q.algebraMap.toRingHom (h ▸ (Submodule.mem_top : (1 : B) ∈ ⊤)))
  have hfac (n : ℕ) : IsUnit (n.factorial : Q.object) :=
    isUnit_iff_exists_inv.mpr ⟨_, ((Q.object.dividedPowers.factorial_mul_dpow_eq_pow hone).trans (one_pow n))⟩
  let M := (nonZeroDivisors ℤ).map (algebraMap ℤ B)
  let T := Localization M
  let k := algebraMap B T
  let z : ℚ →+* T := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := algebraMap ℤ T) fun s => by
    rw [IsScalarTower.algebraMap_apply ℤ B T]
    exact IsLocalization.map_units (M := M) T ⟨_, ⟨s.val, s.property, rfl⟩⟩
  let := z.toAlgebra
  let Tpd := DividedPowerRing.of T ⊤ (RatAlgebra.dividedPowers ⊤)
  let j := k.comp i
  let base : DPMorphism K.dividedPowers Tpd.dividedPowers := .mk'
    (isDPMorphism_of_isSMulRegular_factorial _ _ (f := j) le_top
      (fun n => (IsUnit.natCast_factorial_of_algebra ℚ n).isRegular.left))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := Tpd.ideal) k le_top
  let v := (Q.homEquiv Tpd base).symm
    ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = k := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply Tpd base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv Tpd base).apply_symm_apply _)))
  let g : T →+* Q.object := IsLocalization.lift (M := M) (g := Q.algebraMap.toRingHom) fun s => by
    obtain ⟨n, hn, he⟩ := s.property
    rw [← he]
    change IsUnit (Q.algebraMap.toRingHom (n : B))
    rw [map_intCast]
    have hpos := Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero ⟨n, hn⟩)
    have hu : IsUnit (n.natAbs : Q.object) := isUnit_of_dvd_unit
      (Nat.cast_dvd_cast (Nat.dvd_factorial hpos le_rfl)) (hfac n.natAbs)
    exact isUnit_of_dvd_unit (map_dvd (algebraMap ℤ Q.object) (Int.associated_natAbs n).dvd)
      (by simpa only [map_natCast] using hu)
  have hg : g.comp k = Q.algebraMap.toRingHom := RingHom.ext (IsLocalization.lift_eq _)
  have h₁ : v.val.toRingHom.comp g = RingHom.id T := by
    apply IsLocalization.ringHom_ext M
    rw [RingHom.comp_assoc, hg, hv, RingHom.id_comp]
  let gd : DPMorphism Tpd.dividedPowers Q.object.dividedPowers := .mk'
    (isDPMorphism_of_isSMulRegular_factorial _ _ (f := g)
      (le_top.trans ((Ideal.eq_top_iff_one _).mpr hone).ge) (fun n => (hfac n).isRegular.left))
  have h₂ : gd.comp v.val = DPMorphism.id _ := by
    apply hom_ext_pd Q
    change g.comp (v.val.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hv, hg]
  have hbij : Function.Bijective g := ⟨Function.LeftInverse.injective (g := v.val.toRingHom) (RingHom.congr_fun h₁),
    Function.RightInverse.surjective (g := v.val.toRingHom) (RingHom.congr_fun (congrArg DPMorphism.toRingHom h₂))⟩
  rw [← hg]
  exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B T)).comp
    (RingHom.Flat.of_bijective hbij)

/-- The ordinary PD envelope is flat over the base on a flat-coordinate cover. -/
theorem flat_pd_coordinates {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] [Algebra K B]
    [Module.Flat K B] {J : Ideal B} {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hJ)
    (hc : HasLocalFlatCoordinates (A := K) J) : Q.structureMap.toRingHom.Flat := by
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
    RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso Q.structureMap.toRingHom
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top]) ?_
  rintro ⟨_, b, hb, rfl⟩
  let B' := Localization.Away b
  let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
    (map_algebraMap_localization_le hJ b)
  let : Algebra Q.object Q'.object := (envelopeMapOfAlgebra le_rfl Q Q').toRingHom.toAlgebra
  refine ⟨Q'.object, inferInstance, inferInstance, isLocalization_away_envelopeMapOfAlgebra b rfl Q Q', ?_⟩
  have he : (algebraMap Q.object Q'.object).comp Q.structureMap.toRingHom = Q'.structureMap.toRingHom :=
    RingHom.ext (envelopeAlgebraMapHom_structureMap Q Q' _ le_rfl)
  rw [he]
  rcases hb with ⟨c, x, hx, hJ'⟩ | hb
  · obtain ⟨hf, hr⟩ := exists_ulift_coordinates x hx
    exact flat_structureMap_of_coordinates (x ∘ ULift.down) hf (by rwa [hr]) Q'
  · have hu := IsLocalization.Away.algebraMap_isUnit b (S := B')
    have ht := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap B B') hb) hu
    rw [← Q'.algebraMap_comp]
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K B')).comp (flat_pd_top Q' ht)



/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The PD envelopes of all
tensor powers of a finite polynomial presentation of a smooth algebra are
flat over the divided power base. -/
theorem tensorPowerEnvelope_flat (s : AffineCrystallineSituation.{u,u}) {ι : Type u} [Finite ι]
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C) (hf : Function.Surjective f) (n : ℕ)
    (hs : (Ideal.Quotient.lift s.A.ideal (algebraMap s.A s.C) (fun _ h =>
      Ideal.mem_bot.mp (s.ideal_map_eq_bot.le (Ideal.mem_map_of_mem _ h)))).Smooth) :
    (tensorPowerEnvelope s f n).structureMap.toRingHom.Flat := by
  let q := Ideal.Quotient.lift s.A.ideal (algebraMap s.A s.C) (fun _ h =>
      Ideal.mem_bot.mp (s.ideal_map_eq_bot.le (Ideal.mem_map_of_mem _ h)))
  let := q.toAlgebra
  have : IsScalarTower s.A (s.A ⧸ s.A.ideal) s.C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (s.A ⧸ s.A.ideal) s.C := hs
  have h : Function.Surjective (tensorPowerPresentation s f n) := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨MvPolynomial.rename (fun i => ((0 : Fin (n+1)), i)) x, ?_⟩
    change f (MvPolynomial.rename Prod.snd _) = _
    rw [MvPolynomial.rename_rename]
    exact congrArg f (MvPolynomial.rename_id_apply x)
  exact flat_pd_coordinates (K := s.A) (B := MvPolynomial (Fin (n+1) × ι) s.A)
    (tensorPowerEnvelope s f n)
    (hasLocalFlatCoordinates_ker_of_smooth (A := s.A) (tensorPowerPresentation s f n) h)

/-- The p-completed envelopes have no p-torsion if the base has none. -/
theorem completedEnvelope_regular (s : AffineCrystallineSituation.{u,u}) {ι : Type u} [Finite ι]
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C) (hf : Function.Surjective f) (n : ℕ)
    (hs : (Ideal.Quotient.lift s.A.ideal (algebraMap s.A s.C) (fun _ h =>
      Ideal.mem_bot.mp (s.ideal_map_eq_bot.le (Ideal.mem_map_of_mem _ h)))).Smooth)
    (hr : IsRegular (s.p : s.A)) : IsLeftRegular (s.p : pAdicCompletedTensorPowerEnvelope s f hf n) := by
  let E := tensorPowerEnvelope s f n
  let := E.structureMap.toRingHom.toAlgebra
  have : Module.Flat s.A E.object := tensorPowerEnvelope_flat s f hf n hs
  have h : IsSMulRegular E.object (algebraMap s.A E.object (s.p : s.A)) :=
    (isSMulRegular_algebraMap_iff E.object).mpr (Module.Flat.isSMulRegular_of_isRegular hr)
  rw [map_natCast] at h
  have hl : IsLeftRegular (s.p : E.object) := h
  have h' := (isLeftRegular_iff_isRegular.mp hl).adicCompletion (r := (s.p : E.object))
  rw [map_natCast] at h'
  exact h'.left

end Masullo.ADIV.PrimeComparison.CrystallineChange
