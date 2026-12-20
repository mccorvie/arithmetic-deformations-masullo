module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.AffineLine
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Flat_Imports

/-!
# Flatness of the joint completion of an Adams algebra

Complete, Theorem II.3.7.1.2, p. 202. Use the flat special fibre and regularity of
the generator of I before completion. This works for both choices of fractions.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti Crystalline DividedPowers
open scoped Pointwise nonZeroDivisors

universe u

section

-- The local coordinate argument from UncompletedFibre is private there.
-- Here we need flatness over the entire special fibre, before restricting to ℤ.
private theorem pcs_hom_ext_pd {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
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
private theorem pcs_flat_pd_top {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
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
    apply pcs_hom_ext_pd Q
    change g.comp (v.val.toRingHom.comp Q.algebraMap.toRingHom) = Q.algebraMap.toRingHom
    rw [hv, hg]
  have hbij : Function.Bijective g := ⟨Function.LeftInverse.injective (g := v.val.toRingHom) (RingHom.congr_fun h₁),
    Function.RightInverse.surjective (g := v.val.toRingHom) (RingHom.congr_fun (congrArg DPMorphism.toRingHom h₂))⟩
  rw [← hg]
  exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B T)).comp
    (RingHom.Flat.of_bijective hbij)

/-- The ordinary PD envelope is flat over the base on a flat-coordinate cover. -/
private theorem pcs_flat_pd_coordinates {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] [Algebra K B]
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
    exact (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat K B')).comp (pcs_flat_pd_top Q' ht)


private theorem pcs_polynomial_local_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)

namespace Presentation

private theorem pcs_baseEval_surjective : Function.Surjective U.baseEval := by
  intro y
  obtain ⟨z, hz⟩ := U.eval_surjective y
  exact ⟨MvPolynomial.map (Ideal.Quotient.mk G.I) z, (U.baseEval_map z).trans hz⟩

private theorem pcs_flat_coordinates :
    HasLocalFlatCoordinates (A := botDPRing (A ⧸ G.I))
      (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.baseKernel := by
  have hk : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  have := U.finite
  exact pcs_polynomial_local_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hk U.gen (pcs_baseEval_surjective U)

private theorem pcs_structureMap_flat : U.pdEnvelope.structureMap.toRingHom.Flat :=
  pcs_flat_pd_coordinates U.pdEnvelope (pcs_flat_coordinates U)

private theorem pcs_flat_transfer {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
    [Algebra B C] [Algebra B D] (e : C ≃ₐ[B] D) (h : (algebraMap B D).Flat) :
    (algebraMap B C).Flat := by
  rw [show algebraMap B C = e.symm.toRingHom.comp (algebraMap B D) from
    RingHom.ext fun x => (e.symm.commutes x).symm]
  exact h.comp (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective)

private theorem pcs_fibre_flat (N : Normalized G) (k : Choice) :
    let F := adams N σ k U.K
    (Ideal.quotientMap (G.I.map (algebraMap A F)) (algebraMap A F) Ideal.le_comap_map).Flat := by
  intro F
  let : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  obtain ⟨ρ⟩ := U.exists_reduction N k
  let e : (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object := ρ.fibreEquiv N k
  exact pcs_flat_transfer e (pcs_structureMap_flat U)

end Presentation
end

section

open scoped Pointwise in
private theorem flat_quotSMulTop_of_flat_quotient {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : S)
    [Module.Flat (S ⧸ Ideal.span {h}) (T ⧸ (Ideal.span {h}).map (algebraMap S T))] :
    Module.Flat (S ⧸ Ideal.span {h}) (QuotSMulTop h T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {h}).map (algebraMap S T))
  apply LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ Ideal.span {h})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {h}).map (algebraMap S T)
  have he : h • (⊤ : Submodule S T) = J.restrictScalars S :=
    (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv S J)

variable {A S : Type u} [CommRing A] [CommRing S]

private theorem pcs_flat_lift [IsNoetherianRing A] (I : Ideal A) (c : A →+* S)
    (hc : IsAdicComplete (I.map c) S)
    (hf : (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).Flat)
    (hr : I = ⊥ ∨ ∃ x, IsLeftRegular (c x) ∧ I = Ideal.span {x}) : c.Flat := by
  rcases hr with rfl | ⟨x,hx,rfl⟩
  · let e := (Ideal.quotEquivOfEq (Ideal.map_bot (f := c))).trans (RingEquiv.quotientBot S)
    exact ((RingHom.Flat.of_bijective (f := (RingEquiv.quotientBot A).symm.toRingHom)
      (RingEquiv.quotientBot A).symm.bijective).comp hf).comp
      (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)
  · let := c.toAlgebra
    let I := Ideal.span {x}
    have : IsAdicComplete I S := (IsAdicComplete.map_algebraMap_iff _ _).mp hc
    have : Module.Flat (A ⧸ I) (S ⧸ I.map (algebraMap A S)) := RingHom.flat_algebraMap_iff.mp hf
    have : Module.Flat (A ⧸ I) (QuotSMulTop x S) := flat_quotSMulTop_of_flat_quotient x
    exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete (show IsSMulRegular S x from hx)

local notation "i(" I "," A ")" => algebraMap A (AdicCompletion I A)

private theorem pcs_square {B T : Type u} [CommRing B] [CommRing T]
    (I : Ideal A) (f : A →+* S) (a : A →+* B) (b : S →+* T) (c : B →+* T)
    (h : c.comp a = b.comp f)
    (hf : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat)
    (ha : Function.Bijective (Ideal.quotientMap (I.map a) a Ideal.le_comap_map))
    (hb : Function.Bijective (Ideal.quotientMap ((I.map f).map b) b Ideal.le_comap_map)) :
    (Ideal.quotientMap ((I.map a).map c) c Ideal.le_comap_map).Flat := by
  let e := Ideal.quotEquivOfEq (show (I.map f).map b = (I.map a).map c by
    rw [Ideal.map_map, ← h, ← Ideal.map_map])
  apply (RingHom.Flat.comp_iff_of_bijective_right ha).mp
  have hd : (Ideal.quotientMap ((I.map a).map c) c Ideal.le_comap_map).comp
      (Ideal.quotientMap (I.map a) a Ideal.le_comap_map) = e.toRingHom.comp
        ((Ideal.quotientMap ((I.map f).map b) b Ideal.le_comap_map).comp
          (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) := by
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun h x)
  rw [hd]
  exact (hf.comp (RingHom.Flat.of_bijective hb)).comp
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)

private theorem pcs_self (I : Ideal S) (hi : I.FG) :
    IsAdicComplete (I.map i(I,S)) (AdicCompletion I S) :=
  (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hi)

private theorem pcs_flat_adic [IsNoetherianRing A] (I : Ideal A) (f : A →+* S)
    (hf : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Flat)
    (hr : I = ⊥ ∨ ∃ x, IsLeftRegular (f x) ∧ I = Ideal.span {x}) :
    ∃ c : AdicCompletion I A →+* AdicCompletion (I.map f) S,
      c.comp i(I,A) = (i(I.map f,S)).comp f ∧ c.Flat := by
  have hi := I.fg_of_isNoetherianRing
  have := pcs_self (I.map f) (hi.map f)
  let b := i(I.map f,S)
  have h : I.map (b.comp f) ≤ (I.map f).map b := (Ideal.map_map _ _).symm.le
  let c := AdicCompletion.liftOfComplete _ h
  have he : c.comp i(I,A) = b.comp f := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap _ h)
  refine ⟨c, he, pcs_flat_lift _ c ?_ (pcs_square I f _ b c he hf
    (AdicCompletion.quotientMap_algebraMap_bijective_one hi)
    (AdicCompletion.quotientMap_algebraMap_bijective_one (hi.map f))) ?_⟩
  · rw [Ideal.map_map, he, ← Ideal.map_map]
    exact pcs_self _ (hi.map f)
  · rcases hr with rfl | ⟨x,hx,rfl⟩
    · exact Or.inl Ideal.map_bot
    refine Or.inr ⟨_, ?_, by rw [Ideal.map_span, Set.image_singleton]⟩
    rw [← RingHom.comp_apply, he, RingHom.comp_apply]
    change IsLeftRegular (algebraMap S (AdicCompletion ((Ideal.span {x}).map f) S) (f x))
    rw [Ideal.map_span, Set.image_singleton]
    exact (isLeftRegular_iff_isRegular.mp hx).adicCompletion.left

private theorem pcs_ext {T : Type u} [CommRing T] {J : Ideal T} [IsHausdorff J T]
    (I : Ideal S) (hi : I.FG) {c d : AdicCompletion I S →+* T}
    {f : S →+* T} (hc : c.comp i(I,S) = f) (hd : d.comp i(I,S) = f)
    (hf : I.map f ≤ J) : c = d := by
  apply AdicCompletion.ringHom_ext (J := J) hi _ _ (hc.trans hd.symm)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hc]
    exact hf
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hd]
    exact hf

private theorem pcs_retract {T : Type u} [CommRing T]
    (g : A →+* S) (c : A →+* T) (i : S →+* T) (r : T →+* S)
    (hc : c.Flat) (hi : i.comp g = c) (hr : r.comp i = RingHom.id S) : g.Flat := by
  let := g.toAlgebra
  let := c.toAlgebra
  have : Module.Flat A T := hc
  let a : S →ₐ[A] T := { i with commutes' := RingHom.congr_fun hi }
  have eq : r.comp c = g := by rw [← hi, ← RingHom.comp_assoc, hr, RingHom.id_comp]
  let b : T →ₐ[A] S := { r with commutes' := RingHom.congr_fun eq }
  exact Module.Flat.of_retract a.toLinearMap b.toLinearMap (LinearMap.ext (RingHom.congr_fun hr))

private theorem pcs_flat_complete [IsNoetherianRing A] (I : Ideal A) (f : A →+* S) (hf : f.Flat) :
    ((i(I.map f,S)).comp f).Flat := by
  let := f.toAlgebra
  have h := PrimeComparison.adicCompletion_flat_of_flatAt (U := S) I fun q _ _ =>
    hf.comp (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat S (Localization.AtPrime q)))
  rw [← RingHom.flat_algebraMap_iff, IsScalarTower.algebraMap_eq A S _] at h
  exact h

private theorem pcs_second [IsNoetherianRing A] (I H : Ideal A) (hIH : I ≤ H)
    (f : A →+* S) (c : AdicCompletion I A →+* AdicCompletion (I.map f) S)
    (hc : c.comp i(I,A) = (i(I.map f,S)).comp f) (hflat : c.Flat)
    (g : AdicCompletion I A →+* AdicCompletion (H.map f) S)
    (hg : g.comp i(I,A) = (i(H.map f,S)).comp f) : g.Flat := by
  let j := i(I.map f,S)
  let k := i(H.map f,S)
  let K := (H.map i(I,A)).map c
  let l := i(K,AdicCompletion (I.map f) S)
  have hK : (H.map f).map j = K := by rw [Ideal.map_map, ← hc, ← Ideal.map_map]
  have hfg := H.fg_of_isNoetherianRing
  have hKfg := (hfg.map i(I,A)).map c
  have := pcs_self K hKfg
  have := pcs_self (H.map f) (hfg.map f)
  have h₁ : (H.map f).map (l.comp j) ≤ K.map l := by rw [← Ideal.map_map, hK]
  let a := AdicCompletion.liftOfComplete _ h₁
  have ha : a.comp k = l.comp j := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap _ h₁)
  have h₂ : (I.map f).map k ≤ (H.map f).map k := Ideal.map_mono (Ideal.map_mono hIH)
  let b := AdicCompletion.liftOfComplete _ h₂
  have hb : b.comp j = k := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap _ h₂)
  have h₃ : K.map b ≤ (H.map f).map k := by rw [← hK, Ideal.map_map, hb]
  let r := AdicCompletion.liftOfComplete _ h₃
  have hr : r.comp l = b := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap _ h₃)
  refine pcs_retract g (l.comp c) a r (pcs_flat_complete _ _ hflat) ?_ ?_
  · refine pcs_ext (J := K.map l) I I.fg_of_isNoetherianRing
      (f := (l.comp j).comp f) ?_ ?_ ?_
    · rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, ha]
    · rw [RingHom.comp_assoc, hc, ← RingHom.comp_assoc]
    · rw [← Ideal.map_map]
      exact (Ideal.map_mono (Ideal.map_mono hIH)).trans h₁
  · refine pcs_ext (J := (H.map f).map k) _ (hfg.map f) (f := k) ?_ (RingHom.id_comp _) le_rfl
    rw [RingHom.comp_assoc, ha, ← RingHom.comp_assoc, hr, hb]

end

section
variable {A : Type u} [CommRing A] {G : Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)
  (N : Normalized G) (k : Choice)

local notation "F" => adams N σ k U.K
local notation "P" => MvPolynomial σ A

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The joint completion of either
Adams algebra of a smooth presentation is flat over the I-completed base. -/
theorem Presentation.jointAdams_flat (H : Ideal A) (hH : G.I ≤ H)
    (c : AdicCompletion G.I A →+* AdicCompletion (H.map (algebraMap A F)) F)
    (hc : c.comp (algebraMap A (AdicCompletion G.I A)) =
      (algebraMap F (AdicCompletion (H.map (algebraMap A F)) F)).comp (algebraMap A F)) :
    c.Flat := by
  have := N.noetherian
  have hr : G.I = ⊥ ∨ ∃ h, IsLeftRegular (algebraMap A F h) ∧ G.I = Ideal.span {h} := by
    rcases N.principal with h | ⟨x, hx, h⟩
    · exact Or.inl h
    refine Or.inr ⟨x, ?_, h⟩
    have hs := Module.Flat.isSMulRegular_of_isRegular
      (M := Localization (Algebra.algebraMapSubmonoid P N.denoms))
      (isLeftRegular_iff_isRegular.mp hx)
    intro a b he
    apply Subtype.ext
    apply hs
    change x • a.val = x • b.val
    rw [Algebra.smul_def, Algebra.smul_def]
    exact congrArg Subtype.val he
  obtain ⟨b,hb,ht⟩ := pcs_flat_adic G.I (algebraMap A F) (U.pcs_fibre_flat N k) hr
  exact pcs_second G.I H hH _ b hb ht c hc

end
end Masullo.ADIV.AllOrders
