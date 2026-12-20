module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ReductionDefs
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import Mathlib.RingTheory.Flat.TorsionFree
import Masullo.ForMathlib.RingTheory.DividedPowers.PrimePowerEnvelope
import Masullo.GeneralBases.PDPoly
import TauCeti.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.DividedPowers.RatAlgebra

/-! # Local coordinates and the ordinary divided power envelope

Complete Lemma II.1.3.3.1, pp. 145–146. Adapted from the private calculations in
Adams/DiagonalFibre.lean for the uncompleted all-orders prism.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders.PrimeReduction

open TauCeti Crystalline DividedPowers
open scoped TensorProduct

universe u v w

private theorem pred301_hom_ext_pd {K : DividedPowerRing.{u}} {B : Type v} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) {T : DividedPowerRing.{max u v}}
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
private theorem pred301_flat_pd_top {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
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
    apply pred301_hom_ext_pd Q
    change g.comp (v.val.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hv, hg]
  have hbij : Function.Bijective g := ⟨Function.LeftInverse.injective (g := v.val.toRingHom) (RingHom.congr_fun h₁),
    Function.RightInverse.surjective (g := v.val.toRingHom) (RingHom.congr_fun (congrArg DPMorphism.toRingHom h₂))⟩
  rw [← hg]
  exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B T)).comp
    (RingHom.Flat.of_bijective hbij)

/-- The ordinary PD envelope is flat over the base on a flat-coordinate cover. -/
private theorem pred301_flat_pd_coordinates {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] [Algebra K B]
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
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K B')).comp (pred301_flat_pd_top Q' ht)

/-- Over a trivial PD base a map carrying the equations into a PD ideal extends. -/
theorem pd_lift_bot {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type v} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) (T : DividedPowerRing.{max u v})
    (j : B →+* T) (hj : J.map j ≤ T.ideal) :
    ∃ v : DPMorphism Q.object.dividedPowers T.dividedPowers,
      v.toRingHom.comp Q.algebraMap.toRingHom = j := by
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := j.comp i) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) j hj
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  exact ⟨v.val, congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
    (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))⟩

/-- Generation by divided powers, allowing a smaller universe for the base. -/
theorem pd_range_top {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type (max u w)} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) (hfg : J.FG) (S : Subring Q.object)
    (hc : ∀ b, Q.algebraMap.toRingHom b ∈ S)
    (hd : ∀ b ∈ J, ∀ n, Q.object.dividedPowers.dpow n (Q.algebraMap.toRingHom b) ∈ S) :
    ∀ y, y ∈ S := by
  let T := dividedPowerEnvelope (botDPRing B) (RingHom.id B) J
    ((Ideal.map_bot (f := RingHom.id B)).le.trans bot_le)
  obtain ⟨g, hg⟩ := pd_lift_bot hK Q T.object T.algebraMap.toRingHom T.algebraMap.ideal_comp
  obtain ⟨v, hv⟩ := pd_lift_bot rfl T Q.object Q.algebraMap.toRingHom Q.algebraMap.ideal_comp
  have he : v.comp g = DPMorphism.id _ := by
    apply pred301_hom_ext_pd Q
    change v.toRingHom.comp (g.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hg, hv]
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have hx' : J = (botDPRing B).ideal ⊔ Ideal.span (Set.range x) := by
    change J = ⊥ ⊔ Ideal.span (Set.range x)
    rw [bot_sup_eq]
    exact hx.symm
  have h := PrimePowerEnvelope.envelope_generated (botDPRing B) T x hx' (S.comap v.toRingHom)
    (fun b => by
      change (v.toRingHom.comp T.algebraMap.toRingHom) b ∈ S
      rw [hv]
      exact hc b) (fun j n => by
      have hj : x j ∈ J := hx ▸ Ideal.subset_span (Set.mem_range_self j)
      show v.toRingHom (T.object.dividedPowers.dpow n (T.algebraMap.toRingHom (x j))) ∈ S
      rw [← v.dpow_comp _ (T.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hj))]
      change Q.object.dividedPowers.dpow n ((v.toRingHom.comp T.algebraMap.toRingHom) _) ∈ S
      rw [hv]
      exact hd (x j) hj n)
  intro y
  have hy : v.toRingHom (g.toRingHom y) ∈ S := h _
  have he' : v.toRingHom (g.toRingHom y) = y := RingHom.congr_fun (congrArg DPMorphism.toRingHom he) y
  exact he' ▸ hy

private theorem pred301_flat_transfer {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type (max u w)} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle)
    (L : DividedPowerRing.{max u w}) (hL : L.ideal = ⊥) [Algebra L B] [Module.Flat L B]
    [Module.Flat ℤ L] (hc : HasLocalFlatCoordinates (A := L) J) : Module.Flat ℤ Q.object := by
  let T := dividedPowerEnvelope L (algebraMap L B) J (by rw [hL, Ideal.map_bot]; exact bot_le)
  obtain ⟨g, hg⟩ := pd_lift_bot hK Q T.object T.algebraMap.toRingHom T.algebraMap.ideal_comp
  obtain ⟨v, hv⟩ := pd_lift_bot hL T Q.object Q.algebraMap.toRingHom Q.algebraMap.ideal_comp
  have he : v.comp g = DPMorphism.id _ := by
    apply pred301_hom_ext_pd Q
    change v.toRingHom.comp (g.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hg, hv]
  have hi : Function.Injective g.toRingHom :=
    Function.LeftInverse.injective (g := v.toRingHom)
      (RingHom.congr_fun (congrArg DPMorphism.toRingHom he))
  let := T.structureMap.toRingHom.toAlgebra
  have : Module.Flat L T.object := RingHom.flat_algebraMap_iff.mp (pred301_flat_pd_coordinates T hc)
  have := Module.Flat.trans ℤ L T.object
  have : HasUniqueDiv T.object := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have : HasUniqueDiv Q.object := ⟨fun {n} hn x y h =>
    hi (nsmul_right_injective hn (by dsimp only; rw [← map_nsmul, ← map_nsmul]; exact congrArg g.toRingHom h))⟩
  infer_instance

private theorem pred301_smooth_coordinates {L : DividedPowerRing.{u}} (hL : L.ideal = ⊥)
    {B : Type u} [CommRing B] [Algebra L B] [Algebra.Smooth L B]
    {R : Type v} [CommRing R] (f : B →+* R) (hf : Function.Surjective f)
    (hs : (f.comp (algebraMap L B)).Smooth) :
    HasLocalFlatCoordinates (A := L) (RingHom.ker f) := by
  let J := RingHom.ker f
  let q := Ideal.Quotient.mk J
  let e := RingHom.quotientKerEquivOfSurjective hf
  have hq : (algebraMap L (B ⧸ J)).Smooth := by
    have h := hs.comp (RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
    have he : e.symm.toRingHom.comp (f.comp (algebraMap L B)) = algebraMap L (B ⧸ J) :=
      RingHom.ext fun x => e.symm_apply_apply (q (algebraMap L B x))
    rwa [he] at h
  let d := (Ideal.quotEquivOfEq hL).trans (RingEquiv.quotientBot L)
  let := ((algebraMap L (B ⧸ J)).comp d.toRingHom).toAlgebra
  let : IsScalarTower L (L ⧸ L.ideal) (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (L ⧸ L.ideal) (B ⧸ J) :=
    (RingHom.Smooth.of_bijective d.bijective).comp hq
  let π : B →ₐ[L] B ⧸ J := Ideal.Quotient.mkₐ L J
  have hc := hasLocalFlatCoordinates_ker_of_smooth (A := L) π Ideal.Quotient.mk_surjective
  rw [show RingHom.ker π.toRingHom = J from Ideal.mk_ker] at hc
  exact hc

/-- Lift only the coefficient ring to the universe of the polynomial ring. The smooth
quotient in that universe may be taken to be the quotient by the kernel of evaluation. -/
theorem presentation_flat {A : Type u} [CommRing A] {G : Prism A}
    {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w}
    (U : Presentation G R σ) (N : Normalized G) :
    Module.Flat ℤ U.pdEnvelope.object ∧
    ∃ L : DividedPowerRing.{max u w}, L.ideal = ⊥ ∧ Module.Flat ℤ L ∧
      ∃ _ : Algebra L (MvPolynomial σ (A ⧸ G.I)), HasLocalFlatCoordinates (A := L) U.baseKernel := by
  let B := MvPolynomial σ (A ⧸ G.I)
  let L := botDPRing (ULift.{w} (A ⧸ G.I))
  let d : L ≃+* (A ⧸ G.I) := ULift.ringEquiv
  let c := (algebraMap (A ⧸ G.I) B).comp d.toRingHom
  let cAlg : Algebra L B := c.toAlgebra
  have := U.finite
  have hs : d.toRingHom.Smooth := RingHom.Smooth.of_bijective d.bijective
  have : Algebra.Smooth L B :=
    RingHom.smooth_algebraMap.mp (hs.comp (RingHom.smooth_algebraMap.mpr inferInstance))
  have hB : Module.Flat L B := RingHom.flat_algebraMap_iff.mp
    ((RingHom.Flat.of_bijective d.bijective).comp (RingHom.flat_algebraMap_iff.mpr inferInstance))
  have hL : Module.Flat ℤ L := by
    apply RingHom.flat_algebraMap_iff.mp
    rw [show algebraMap ℤ L = d.symm.toRingHom.comp (algebraMap ℤ (A ⧸ G.I)) from Subsingleton.elim _ _]
    exact (RingHom.flat_algebraMap_iff.mpr N.flat).comp (RingHom.Flat.of_bijective d.symm.bijective)
  have hsur : Function.Surjective U.baseEval := by
    intro y
    obtain ⟨z, hz⟩ := U.eval_surjective y
    exact ⟨MvPolynomial.map (Ideal.Quotient.mk G.I) z, (MvPolynomial.eval₂Hom_map_hom _ _ _ _).trans hz⟩
  have he : U.baseEval.comp c = (algebraMap (A ⧸ G.I) R).comp d.toRingHom :=
    RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ (d x)
  have hc := pred301_smooth_coordinates (L := L) rfl U.baseEval hsur
    (he.symm ▸ hs.comp (RingHom.smooth_algebraMap.mpr U.smooth))
  exact ⟨@pred301_flat_transfer.{u,w} (botDPRing (A ⧸ G.I)) rfl B inferInstance
    MvPolynomial.C U.baseKernel U.bot_map_le_baseKernel U.pdEnvelope L rfl cAlg hB hL hc,
    L, rfl, hL, cAlg, hc⟩

end Masullo.ADIV.AllOrders.PrimeReduction
