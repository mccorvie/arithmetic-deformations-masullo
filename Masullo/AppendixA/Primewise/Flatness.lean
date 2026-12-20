module

public import Masullo.AppendixA.Primewise.Envelope
public import Masullo.Bridges.Stacks.Envelope
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.AppendixA.Primewise.Flatness_Imports

/-! Complete, Appendix A.

ADI v1, §4.1 and §4.1.1, p. 41: Lemmas 4.1.5 and 4.1.6.

Independence of the generators of the coefficient envelope and the maps induced by polynomial
factor inclusions; flatness of the envelope of a polynomial graph over `A_p`, its reductions,
and its special fibre, the ordinary `p`-completed divided power envelope. -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open Masullo.ADII (h qInt)
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ

local instance instPrimeFactSec4c (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Shared helpers for Lemma 4.1.5 -/

section Sec4cHelpers

/-- An `S`-algebra adjoined by a generating set closed under `δ` (modulo the adjoined algebra)
is `δ`-stable, for the localized `δ`-structure of an ambient. -/
private theorem sec4c_delta_mem_adjoin {P : Type} [CommRing P] [Algebra S P]
    (L : ADII.Ambient P) (p : Nat.Primes) (G : Set (Localization (L.denoms p)))
    (hG : ∀ z ∈ G, (L.localizationDelta p).delta z ∈ Algebra.adjoin P G)
    (x : Localization (L.denoms p)) (hx : x ∈ Algebra.adjoin P G) :
    (L.localizationDelta p).delta x ∈ Algebra.adjoin P G := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let A := Algebra.adjoin P G
  refine Algebra.adjoin_induction (p := fun z _ => DeltaRing.delta p.val z ∈ A)
    ?_ ?_ ?_ ?_ hx
  · intro z hz
    exact hG z hz
  · intro r
    rw [← (L.localizationCoeff_isDeltaMap p).map_delta r]
    exact A.algebraMap_mem _
  · intro y z hy hz hdy hdz
    have hcor : DeltaRing.addCorrection p.val y z ∈ A := by
      have he : A.val (DeltaRing.addCorrection p.val ⟨y, hy⟩ ⟨z, hz⟩) =
          DeltaRing.addCorrection p.val y z :=
        DeltaRing.map_addCorrection (p := p.val) A.val _ _
      rw [← he]
      exact Subtype.property _
    rw [DeltaRing.delta_add]
    exact A.add_mem (A.add_mem hdy hdz) hcor
  · intro y z hy hz hdy hdz
    rw [DeltaRing.delta_mul]
    exact A.add_mem (A.add_mem (A.mul_mem (A.pow_mem hy _) hdz)
      (A.mul_mem (A.pow_mem hz _) hdy)) (A.mul_mem (A.mul_mem (A.natCast_mem _) hdy) hdz)

private theorem sec4c_qInt_mem_denoms {P : Type} [CommRing P] [Algebra S P]
    (L : ADII.Ambient P) (p : Nat.Primes) :
    algebraMap S P (qInt p.val) ∈ L.denoms p := by
  apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
  exact Submonoid.subset_closure ⟨0, rfl⟩

/-- The defining equation `[p]_q · (φ(x)/[p]_q) = φ(x)` of the actual fraction. -/
private theorem sec4c_mul_fraction {P : Type} [CommRing P] [Algebra S P]
    (L : ADII.Ambient P) (p : Nat.Primes) (x : P) :
    algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) * L.fraction p x =
      algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val x) := by
  let d : L.denoms p := ⟨_, sec4c_qInt_mem_denoms L p⟩
  exact (congrArg (algebraMap P (Localization (L.denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
      (IsLocalization.mk'_spec' _ _ d)

/-- The fraction of an element of `span s` lies in any subalgebra containing the fractions of
the elements of `s`. -/
private theorem sec4c_fraction_mem_span {P : Type} [CommRing P] [Algebra S P]
    (L : ADII.Ambient P) (p : Nat.Primes)
    (A : Subalgebra P (Localization (L.denoms p))) {s : Set P}
    (hs : ∀ x ∈ s, L.fraction p x ∈ A) {x : P} (hx : x ∈ Ideal.span s) :
    L.fraction p x ∈ A := by
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  let inc := algebraMap P (Localization (L.denoms p))
  have hadams (a : P) : L.lambda.adams p.val a = φ a :=
    (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a).symm
  have hunit := IsLocalization.map_units (Localization (L.denoms p))
    (⟨_, sec4c_qInt_mem_denoms L p⟩ : L.denoms p)
  have hmul (a) : inc (algebraMap S P (qInt p.val)) * L.fraction p a = inc (φ a) :=
    (sec4c_mul_fraction L p a).trans (congrArg inc (hadams a))
  induction hx using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero =>
    have hz : L.fraction p 0 = 0 :=
      hunit.mul_left_cancel (by rw [hmul, map_zero, map_zero, mul_zero])
    rw [hz]
    exact A.zero_mem
  | add a b _ _ ha hb =>
    have hab : L.fraction p (a + b) = L.fraction p a + L.fraction p b :=
      hunit.mul_left_cancel (by rw [hmul, mul_add, hmul, hmul, map_add, map_add])
    rw [hab]
    exact A.add_mem ha hb
  | smul a b _ hb =>
    have hab : L.fraction p (a * b) = inc (φ a) * L.fraction p b :=
      hunit.mul_left_cancel (by rw [hmul, mul_left_comm, hmul, map_mul, map_mul])
    rw [smul_eq_mul, hab]
    exact A.mul_mem (A.algebraMap_mem _) hb

end Sec4cHelpers

section Sec4cRenameHelpers

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

private theorem sec4c_rename_algebraMap {e e' : ℕ} (ι : Fin e → Fin e') (s : S) :
    MvPolynomial.rename ι (algebraMap S Pₚ[e] s) = algebraMap S Pₚ[e'] s := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, MvPolynomial.rename_C]

/-- A polynomial factor inclusion commutes with the `p`th Adams operations of the toric
structures, since both are ring maps agreeing on the variables and on `S_(p)`. -/
private theorem sec4c_rename_adams {e e' : ℕ} (ι : Fin e → Fin e') (x : Pₚ[e]) :
    MvPolynomial.rename ι ((toricAmbient p e).lambda.adams p.val x) =
      (toricAmbient p e').lambda.adams p.val (MvPolynomial.rename ι x) := by
  have hp : p.val ≠ 0 := p.property.ne_zero
  have hq (n : ℕ) : (MvPolynomial.C (algebraMap S (Sp p) Polynomial.X) : Pₚ[n]) =
      algebraMap S Pₚ[n] Polynomial.X := (MvPolynomial.algebraMap_apply _).symm
  have key : (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']).toRingHom.comp
      ((toricAmbient p e).special.adamsRingHom hp) =
      ((toricAmbient p e').special.adamsRingHom hp).comp
        (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      refine RingHom.congr_fun (f := ((MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']).toRingHom.comp
        ((toricAmbient p e).special.adamsRingHom hp)).comp MvPolynomial.C)
        (g := (((toricAmbient p e').special.adamsRingHom hp).comp
          (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']).toRingHom).comp MvPolynomial.C)
        (IsLocalization.ringHom_ext (primeToDenoms p) ?_) r
      apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · simp only [RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hq]
        rw [(toricAmbient p e).adams_q _ hp, map_pow, sec4c_rename_algebraMap,
          (toricAmbient p e').adams_q _ hp]
    · intro i
      simp only [RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [(toricAmbient_isLine p e i).adams_eq_pow hp, map_pow, MvPolynomial.rename_X,
        (toricAmbient_isLine p e' (ι i)).adams_eq_pow hp]
  have hx := RingHom.congr_fun key x
  simp only [RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx
  exact hx

private theorem sec4c_rename_adams_iterate {e e' : ℕ} (ι : Fin e → Fin e') (s : S) (j : ℕ) :
    MvPolynomial.rename ι (((toricAmbient p e).lambda.adams p.val)^[j] (algebraMap S Pₚ[e] s)) =
      ((toricAmbient p e').lambda.adams p.val)^[j] (algebraMap S Pₚ[e'] s) := by
  induction j with
  | zero => exact sec4c_rename_algebraMap p ι s
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sec4c_rename_adams, ih]

end Sec4cRenameHelpers

/-! ### Lemma 4.1.5: independence of the generators and maps on faces -/

section Independence

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)
local notation "Ploc[" e "]" => Localization (ADII.Ambient.denoms (toricAmbient p e) p)

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Lemma A.4.1.5, p. 507. The algebra (A.4.1.6) can be formed with any generating set of `I`. -/
theorem envelopeAlg_of_span (s : Set Pₚ[e]) (hs : Ideal.span s = I) :
    Algebra.adjoin Pₚ[e] {z | ∃ x ∈ s, ∃ j, ((toricAmbient p e).localizationDelta p).delta^[j]
      ((toricAmbient p e).fraction p x) = z} = envelopeAlg p I := by
  let L := toricAmbient p e
  let G : Set Ploc[e] := {z | ∃ x ∈ s, ∃ j, (L.localizationDelta p).delta^[j] (L.fraction p x) = z}
  have hstab : ∀ y ∈ Algebra.adjoin Pₚ[e] G,
      (L.localizationDelta p).delta y ∈ Algebra.adjoin Pₚ[e] G := by
    refine sec4c_delta_mem_adjoin L p G ?_
    rintro _ ⟨x, hx, j, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨x, hx, j + 1, Function.iterate_succ_apply' _ _ _⟩
  apply le_antisymm
  · rw [envelopeAlg_eq_adjoin]
    apply Algebra.adjoin_mono
    rintro z ⟨x, hx, j, rfl⟩
    exact ⟨x, hs ▸ Ideal.subset_span hx, j, rfl⟩
  · rw [envelopeAlg_eq_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, j, rfl⟩
    have hm : L.fraction p x ∈ Algebra.adjoin Pₚ[e] G := by
      refine sec4c_fraction_mem_span L p _ (fun y hy => ?_) (hs.symm ▸ hx)
      exact Algebra.subset_adjoin ⟨y, hy, 0, rfl⟩
    induction j with
    | zero => exact hm
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hstab _ ih

/-- Paper: Complete Lemma A.4.1.5, p. 507. Adding `h` to the list gives the same algebra. -/
theorem envelopeAlg_sup_h :
    envelopeAlg p (I ⊔ Ideal.span {algebraMap S Pₚ[e] h}) = envelopeAlg p I :=
  ADII.fractional_add_h (toricAmbient p e) I p

variable {e' : ℕ} (ι : Fin e ↪ Fin e') (I' : Ideal (MvPolynomial (Fin e') (Sp p)))

/-- Paper: Complete Lemma A.4.1.5, p. 507. A polynomial factor inclusion carries the denominators of
`P_loc` into those of `P'_loc`, as it commutes with the toric Frobenius. -/
theorem denoms_le_comap_rename :
    (toricAmbient p e).denoms p ≤
      ((toricAmbient p e').denoms p).comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']) := by
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    rw [Submonoid.mem_comap]
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom Pₚ[e']).toMonoidHom ≤ _)
    refine ⟨n, hn, ?_⟩
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast, map_intCast]
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_comap]
    dsimp only
    rw [sec4c_rename_adams_iterate]
    apply (le_sup_right : Submonoid.closure _ ≤ (toricAmbient p e').denoms p)
    exact Submonoid.subset_closure ⟨j, rfl⟩

/-- Paper: Complete Lemma A.4.1.5, p. 507. The polynomial factor inclusion on the ambient rings `P_loc`. -/
@[expose] def locRename : Ploc[e] →+* Ploc[e'] :=
  IsLocalization.map (M := (toricAmbient p e).denoms p) (T := (toricAmbient p e').denoms p) _
    (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']).toRingHom (denoms_le_comap_rename p ι)

private theorem sec4c_locRename_algebraMap (x : Pₚ[e]) :
    locRename p ι (algebraMap Pₚ[e] Ploc[e] x) =
      algebraMap Pₚ[e'] Ploc[e'] (MvPolynomial.rename ι x) :=
  IsLocalization.map_eq _ _

private theorem sec4c_localizationFrobenius_algebraMap (n : ℕ) (x : Pₚ[n]) :
    (toricAmbient p n).localizationFrobenius p (algebraMap Pₚ[n] Ploc[n] x) =
      algebraMap Pₚ[n] Ploc[n] ((toricAmbient p n).lambda.adams p.val x) := by
  let := (toricAmbient p n).deltaRing p
  exact (IsLocalization.map_eq _ _).trans
    (congrArg _ ((toricAmbient p n).frobenius_deltaRing p x))

private theorem sec4c_isRegular_p_Ploc (n : ℕ) : IsRegular (p.val : Ploc[n]) := by
  have hp : (p.val : Pₚ[n]) ∈ (toricAmbient p n).denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom Pₚ[n]).toMonoidHom ≤ _)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩
  have hu : IsUnit (p.val : Ploc[n]) := by
    simpa only [map_natCast] using IsLocalization.map_units Ploc[n]
      (⟨(p.val : Pₚ[n]), hp⟩ : (toricAmbient p n).denoms p)
  exact hu.isRegular

/-- The factor inclusion on `P_loc` is a `δ`-map. -/
private theorem sec4c_locRename_isDeltaMap :
    letI := (toricAmbient p e).localizationDelta p
    letI := (toricAmbient p e').localizationDelta p
    DeltaRing.IsDeltaMap p.val (locRename p ι) := by
  let := (toricAmbient p e).localizationDelta p
  let := (toricAmbient p e').localizationDelta p
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius (sec4c_isRegular_p_Ploc p e')]
  rw [show DeltaRing.frobenius p.val Ploc[e] = (toricAmbient p e).localizationFrobenius p from
    DeltaRing.frobenius_ofFrobeniusLift _ _ _,
    show DeltaRing.frobenius p.val Ploc[e'] = (toricAmbient p e').localizationFrobenius p from
    DeltaRing.frobenius_ofFrobeniusLift _ _ _]
  apply IsLocalization.ringHom_ext ((toricAmbient p e).denoms p)
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply]
  rw [sec4c_localizationFrobenius_algebraMap, sec4c_locRename_algebraMap,
    sec4c_locRename_algebraMap, sec4c_localizationFrobenius_algebraMap, sec4c_rename_adams]

private theorem sec4c_locRename_delta (y : Ploc[e]) :
    locRename p ι (((toricAmbient p e).localizationDelta p).delta y) =
      ((toricAmbient p e').localizationDelta p).delta (locRename p ι y) := by
  let := (toricAmbient p e).localizationDelta p
  let := (toricAmbient p e').localizationDelta p
  exact (sec4c_locRename_isDeltaMap p ι).map_delta y

private theorem sec4c_locRename_delta_iterate (y : Ploc[e]) (j : ℕ) :
    locRename p ι (((toricAmbient p e).localizationDelta p).delta^[j] y) =
      ((toricAmbient p e').localizationDelta p).delta^[j] (locRename p ι y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sec4c_locRename_delta, ih]

private theorem sec4c_locRename_fraction (x : Pₚ[e]) :
    locRename p ι ((toricAmbient p e).fraction p x) =
      (toricAmbient p e').fraction p (MvPolynomial.rename ι x) := by
  have hunit := IsLocalization.map_units Ploc[e']
    (⟨_, sec4c_qInt_mem_denoms (toricAmbient p e') p⟩ : (toricAmbient p e').denoms p)
  refine hunit.mul_left_cancel ?_
  change algebraMap Pₚ[e'] Ploc[e'] (algebraMap S Pₚ[e'] (qInt p.val)) * _ =
    algebraMap Pₚ[e'] Ploc[e'] (algebraMap S Pₚ[e'] (qInt p.val)) * _
  rw [sec4c_mul_fraction, ← sec4c_rename_algebraMap p ι, ← sec4c_locRename_algebraMap,
    ← map_mul, sec4c_mul_fraction, sec4c_locRename_algebraMap, sec4c_rename_adams]

/-- Paper: Complete Lemma A.4.1.5, p. 507. A polynomial factor inclusion carrying `I` into `I'` carries
`E^alg(P, I)` into `E^alg(P', I')`. -/
theorem locRename_mem (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e']))
    (x : Ploc[e]) (hx : x ∈ envelopeAlg p I) : locRename p ι x ∈ envelopeAlg p I' := by
  rw [envelopeAlg_eq_adjoin] at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨y, hy, j, rfl⟩ := hz
    rw [sec4c_locRename_delta_iterate, sec4c_locRename_fraction]
    exact Algebra.subset_adjoin ⟨_, hI hy, j, rfl⟩
  | algebraMap r =>
    rw [sec4c_locRename_algebraMap]
    exact (envelopeAlg p I').algebraMap_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact (envelopeAlg p I').add_mem hy hz
  | mul y z _ _ hy hz =>
    rw [map_mul]
    exact (envelopeAlg p I').mul_mem hy hz

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map `E^alg(P, I) → E^alg(P', I')`. -/
@[expose] def envelopeAlgMap (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    envelopeAlg p I →+* envelopeAlg p I' :=
  ((locRename p ι).restrict (envelopeAlg p I).toSubring (envelopeAlg p I').toSubring
    (locRename_mem p I ι I' hI))

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map extends the factor inclusion on `P`. -/
theorem envelopeAlgMap_algebraMap (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (x : Pₚ[e]) :
    envelopeAlgMap p I ι I' hI (algebraMap Pₚ[e] (envelopeAlg p I) x) =
      algebraMap Pₚ[e'] (envelopeAlg p I') (MvPolynomial.rename ι x) :=
  Subtype.ext (sec4c_locRename_algebraMap p ι x)

private theorem sec4c_envelopeAlgMap_algebraMap_S
    (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (s : S) :
    envelopeAlgMap p I ι I' hI (algebraMap S (envelopeAlg p I) s) =
      algebraMap S (envelopeAlg p I') s :=
  Subtype.ext ((sec4c_locRename_algebraMap p ι _).trans
    (congrArg _ (sec4c_rename_algebraMap p ι s)))

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map preserves the parameter `h`, hence the
rectangular ideals. -/
theorem envelopeAlgMap_h (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) :
    envelopeAlgMap p I ι I' hI (algebraMap S (envelopeAlg p I) h) =
      algebraMap S (envelopeAlg p I') h :=
  sec4c_envelopeAlgMap_algebraMap_S p I ι I' hI h

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map commutes with `δ`. -/
theorem envelopeAlgMap_delta (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (x : envelopeAlg p I) :
    ((envelopeAlgMap p I ι I' hI x : envelopeAlg p I') : Ploc[e']) =
        locRename p ι (x : Ploc[e]) ∧
      locRename p ι (((toricAmbient p e).localizationDelta p).delta x) =
        ((toricAmbient p e').localizationDelta p).delta (locRename p ι x) :=
  ⟨rfl, sec4c_locRename_delta p ι x⟩

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map on rectangular quotients `E^{a,m}`. -/
@[expose] def envelopeRectMap (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (a m : ℕ) : (envelopeAlg p I) ⧸ rectIdeal p (envelopeAlg p I) a m →+* (envelopeAlg p I') ⧸ rectIdeal p (envelopeAlg p I') a m :=
  Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI)
    (rectIdeal_le_comap p _ _ (envelopeAlgMap_h p I ι I' hI) a m)

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map on `E_{p,m}`. -/
@[expose] def envelopeHPrecMap (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (m : ℕ) : envelopeHPrec p I m →+* envelopeHPrec p I' m :=
  (rectSystem p _ m).map (rectSystem p _ m) (envelopeAlgMap p I ι I' hI) id monotone_id
    fun a ↦ rectIdeal_le_comap p _ _ (envelopeAlgMap_h p I ι I' hI) a m

/-- Paper: Complete Lemma A.4.1.5, p. 507. The induced map on `E_p`. -/
@[expose] def envelopeCompleteMap (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) : envelopeComplete p I →+* envelopeComplete p I' :=
  (diagSystem p _).map (diagSystem p _) (envelopeAlgMap p I ι I' hI) id monotone_id
    fun n ↦ rectIdeal_le_comap p _ _ (envelopeAlgMap_h p I ι I' hI) n n

/-- Paper: Complete Lemma A.4.1.5, p. 507. The maps on `E^alg` and `E^{a,m}` are compatible with reduction. -/
theorem envelopeRectMap_reduce (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (a m : ℕ) (x : envelopeAlg p I) :
    envelopeRectMap p I ι I' hI a m (toEnvelopeRect p I a m x) =
      toEnvelopeRect p I' a m (envelopeAlgMap p I ι I' hI x) :=
  Ideal.quotientMap_mk

/-- Paper: Complete Lemma A.4.1.5, p. 507. The maps on `E_{p,m}` and `E^{a,m}` are compatible with the
projections. -/
theorem envelopeHPrecMap_proj (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (m a : ℕ) (x : envelopeHPrec p I m) :
    hPrecToRect p I' m a (envelopeHPrecMap p I ι I' hI m x) =
      envelopeRectMap p I ι I' hI a m (hPrecToRect p I m a x) := rfl

/-- Paper: Complete Lemma A.4.1.5, p. 507. The maps on `E_p` and `E_{p,m}` are compatible with the
projections. -/
theorem envelopeCompleteMap_proj (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (m : ℕ) (x : envelopeComplete p I) :
    completeToHPrec p I' m (envelopeCompleteMap p I ι I' hI x) =
      envelopeHPrecMap p I ι I' hI m (completeToHPrec p I m x) := by
  apply Subtype.ext
  funext a
  change Ideal.quotientMap _ (RingHom.id _) _
      (Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _ (x.val (a + m))) =
    Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _
      (Ideal.quotientMap _ (RingHom.id _) _ (x.val (a + m)))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (a + m))
  rw [← hy]
  rfl

/-- Paper: Complete Lemma A.4.1.5, p. 507. The maps are compatible with the action of `A_p`. -/
theorem envelopeCompleteMap_ap (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) (c : (diagSystem p S).limit) :
    envelopeCompleteMap p I ι I' hI (apToEnvelope p I c) = apToEnvelope p I' c := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ (envelopeAlgMap p I ι I' hI) _
      (Ideal.quotientMap _ (algebraMap S (envelopeAlg p I)) _ (c.val n)) =
    Ideal.quotientMap _ (algebraMap S (envelopeAlg p I')) _ (c.val n)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (c.val n)
  rw [← hy]
  exact congrArg (Ideal.Quotient.mk _) (sec4c_envelopeAlgMap_algebraMap_S p I ι I' hI y)

/-- Paper: Complete Lemma A.4.1.5, p. 507. Compositions of the induced maps are induced by the
compositions of the factor inclusions. -/
theorem envelopeAlgMap_comp (hI : I ≤ I'.comap (MvPolynomial.rename ι : Pₚ[e] →ₐ[Sp p] Pₚ[e'])) {e'' : ℕ} (κ : Fin e' ↪ Fin e'') (I'' : Ideal Pₚ[e''])
    (hI' : I' ≤ I''.comap (MvPolynomial.rename κ : Pₚ[e'] →ₐ[Sp p] Pₚ[e'']))
    (hII : I ≤ I''.comap (MvPolynomial.rename (ι.trans κ) : Pₚ[e] →ₐ[Sp p] Pₚ[e''])) :
    envelopeAlgMap p I (ι.trans κ) I'' hII =
      (envelopeAlgMap p I' κ I'' hI').comp (envelopeAlgMap p I ι I' hI) := by
  have hloc : locRename p (ι.trans κ) = (locRename p κ).comp (locRename p ι) := by
    apply IsLocalization.ringHom_ext ((toricAmbient p e).denoms p)
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply]
    rw [sec4c_locRename_algebraMap, sec4c_locRename_algebraMap, sec4c_locRename_algebraMap,
      MvPolynomial.rename_rename, Function.Embedding.coe_trans]
  exact RingHom.ext fun x => Subtype.ext (RingHom.congr_fun hloc (x : Ploc[e]))

-- The face maps of strings are instances of `envelopeAlgMap`: the containment of the graph ideal
-- of a face in the new graph ideal is `idealAt_face`, and the induced map of primewise complexes
-- is `faceHPrecStr`, both in `Masullo.AppendixA.AffineDiagram.StringGraphs` (Definition 4.2.3).

/-- The `p`th Adams operation acts on the coefficients from `S` by `q ↦ qᵖ`. -/
private theorem sec4c_adams_algebraMap (n : ℕ) (s : S) :
    (toricAmbient p n).lambda.adams p.val (algebraMap S Pₚ[n] s) =
      algebraMap S Pₚ[n] (Polynomial.expand ℤ p.val s) := by
  have hp : p.val ≠ 0 := p.property.ne_zero
  have key : ((toricAmbient p n).special.adamsRingHom hp).comp (algebraMap S Pₚ[n]) =
      (algebraMap S Pₚ[n]).comp (Polynomial.expand ℤ p.val).toRingHom := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · simp only [RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.expand_X, map_pow]
      exact (toricAmbient p n).adams_q _ hp
  have hs := RingHom.congr_fun key s
  simp only [RingHom.comp_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
  exact hs

private theorem sec4c_adams_iterate_algebraMap (n : ℕ) (s : S) (j : ℕ) :
    ((toricAmbient p n).lambda.adams p.val)^[j] (algebraMap S Pₚ[n] s) =
      algebraMap S Pₚ[n] ((Polynomial.expand ℤ p.val)^[j] s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sec4c_adams_algebraMap]

/-- Evaluation `S_(p) → ℚ` at `q = 1`. -/
private def sec4c_evalSp : Sp p →+* ℚ :=
  IsLocalization.lift (M := primeToDenoms p)
    (g := (Polynomial.aeval (R := ℤ) (1 : ℚ)).toRingHom) (by
      rintro ⟨_, n, hn, rfl⟩
      have hn0 : n ≠ 0 := by
        have hle : Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n} ≤ nonZeroDivisors ℤ := by
          refine Submonoid.closure_le.mpr fun k hk => mem_nonZeroDivisors_of_ne_zero ?_
          rintro rfl
          exact hk (dvd_zero _)
        exact nonZeroDivisors.ne_zero (hle hn)
      simp only [AlgHom.toRingHom_eq_coe, eq_intCast, map_intCast]
      exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn0))

private theorem sec4c_evalSp_algebraMap (s : S) :
    sec4c_evalSp p (algebraMap S (Sp p) s) = Polynomial.aeval (1 : ℚ) s :=
  IsLocalization.lift_eq _ _

/-- Evaluation `S_(p)[x₀, x₁] → ℚ` at `q = 1`, `x = v`. -/
private def sec4c_ev (v : Fin 2 → ℚ) : Pₚ[2] →+* ℚ := MvPolynomial.eval₂Hom (sec4c_evalSp p) v

private theorem sec4c_ev_algebraMap (v : Fin 2 → ℚ) (s : S) :
    sec4c_ev p v (algebraMap S Pₚ[2] s) = Polynomial.aeval (1 : ℚ) s := by
  rw [sec4c_ev, MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, sec4c_evalSp_algebraMap]

private theorem sec4c_ev_isUnit (v : Fin 2 → ℚ) (y : (toricAmbient p 2).denoms p) :
    IsUnit (sec4c_ev p v y) := by
  suffices h : (toricAmbient p 2).denoms p ≤ (IsUnit.submonoid ℚ).comap (sec4c_ev p v) from h y.2
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, eq_intCast, map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    rw [sec4c_adams_iterate_algebraMap, sec4c_ev_algebraMap]
    have he : ∀ k, Polynomial.aeval (1 : ℚ) ((Polynomial.expand ℤ p.val)^[k] (qInt p.val)) =
        Polynomial.aeval (1 : ℚ) (qInt p.val) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Polynomial.expand_aeval, one_pow, ih]
    rw [he, ADII.qInt_eq_sum, map_sum]
    simp only [map_pow, Polynomial.aeval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)

/-- Evaluation `P_loc → ℚ` at `q = 1`, `x = v`. -/
private def sec4c_evLoc (v : Fin 2 → ℚ) : Ploc[2] →+* ℚ :=
  IsLocalization.lift (M := (toricAmbient p 2).denoms p) (sec4c_ev_isUnit p v)

private theorem sec4c_evLoc_algebraMap (v : Fin 2 → ℚ) (x : Pₚ[2]) :
    sec4c_evLoc p v (algebraMap Pₚ[2] Ploc[2] x) = sec4c_ev p v x :=
  IsLocalization.lift_eq _ _

/-- Paper: Complete Lemma A.4.1.5, p. 507. Joint non-vacuity: the inclusion of the first variable of
`S_(p)[x₀, x₁]` carrying `(x₀)` into `(x₀, x₁)` induces a non-surjective map on `E^alg`. -/
theorem envelopeAlgMap_witness :
    ∃ hI : Ideal.span {(MvPolynomial.X 0 : Pₚ[1])} ≤
        (Ideal.span {(MvPolynomial.X 0 : Pₚ[2]), MvPolynomial.X 1}).comap
          (MvPolynomial.rename (Fin.castLEEmb (by norm_num : 1 ≤ 2)) : Pₚ[1] →ₐ[Sp p] Pₚ[2]),
      ¬ Function.Surjective (envelopeAlgMap p _ _ _ hI) := by
  have hI : Ideal.span {(MvPolynomial.X 0 : Pₚ[1])} ≤
      (Ideal.span {(MvPolynomial.X 0 : Pₚ[2]), MvPolynomial.X 1}).comap
        (MvPolynomial.rename (Fin.castLEEmb (by norm_num : 1 ≤ 2)) : Pₚ[1] →ₐ[Sp p] Pₚ[2]) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      MvPolynomial.rename_X]
    exact Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨hI, fun hsurj => ?_⟩
  let ι := Fin.castLEEmb (by norm_num : 1 ≤ 2)
  obtain ⟨x, hx⟩ := hsurj (algebraMap Pₚ[2] _ (MvPolynomial.X 1))
  have hx' : locRename p ι (x : Ploc[1]) = algebraMap Pₚ[2] Ploc[2] (MvPolynomial.X 1) :=
    congrArg Subtype.val hx
  have hagree : (sec4c_evLoc p ![0, 0]).comp (locRename p ι) =
      (sec4c_evLoc p ![0, 1]).comp (locRename p ι) := by
    apply IsLocalization.ringHom_ext ((toricAmbient p 1).denoms p)
    have hpoly : (sec4c_ev p ![0, 0]).comp (MvPolynomial.rename ι).toRingHom =
        (sec4c_ev p ![0, 1]).comp (MvPolynomial.rename ι).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, sec4c_ev, MvPolynomial.eval₂Hom_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, sec4c_ev, MvPolynomial.eval₂Hom_X']
        fin_cases i
        rfl
    refine RingHom.ext fun z => ?_
    simp only [RingHom.comp_apply]
    rw [sec4c_locRename_algebraMap, sec4c_evLoc_algebraMap, sec4c_evLoc_algebraMap]
    exact RingHom.congr_fun hpoly z
  have h01 := RingHom.congr_fun hagree (x : Ploc[1])
  simp only [RingHom.comp_apply, hx', sec4c_evLoc_algebraMap, sec4c_ev,
    MvPolynomial.eval₂Hom_X'] at h01
  norm_num at h01

end Independence

/-! ### Lemma 4.1.6: reduction and flatness of the coefficient envelope -/

section Reduction

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Lemma A.4.1.6, p. 507. The `p`-adic tower `a ↦ A/pᵃ` of a ring. -/
@[expose] def pAdicSystem (A : Type*) [CommRing A] : System A where
  level a := Ideal.span {(p.val : A) ^ a}
  anti _ _ hab := Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hab)

/-- Paper: Complete Lemma A.4.1.6, p. 507, display (A.4.1.8). `P₀ = P/hP`. -/
@[expose] def specialIdeal (e : ℕ) : Ideal Pₚ[e] := Ideal.span {algebraMap S Pₚ[e] h}

/-- Paper: Complete Lemma A.4.1.6, p. 507, display (A.4.1.8). The ordinary divided power envelope of
`I₀ = (I + hP)/hP` in `P₀ = P/hP`, with the zero base ideal as in Definition 3.3.1. -/
@[expose] def reducedEnvelope {e : ℕ} (I : Ideal Pₚ[e]) :=
  ordinaryEnvelope (Crystalline.botDPRing (Pₚ[e] ⧸ specialIdeal p e))
    (RingHom.id (Pₚ[e] ⧸ specialIdeal p e)) (I.map (Ideal.Quotient.mk (specialIdeal p e)))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Complete Lemma A.4.1.6, p. 507. The projection `E_p → E^{a,m}`. -/
@[expose] def completeToRect {e : ℕ} (I : Ideal Pₚ[e]) (a m : ℕ) :
    envelopeComplete p I →+* envelopeAlg p I ⧸ rectIdeal p (envelopeAlg p I) a m :=
  (hPrecToRect p I m a).comp (completeToHPrec p I m)

/-- Paper: Complete Lemma A.4.1.6, p. 507. Flatness of `E_p(P, I)` over `A_p` for any ideal generated by a
finite list whose Koszul complex remains exact in positive degrees modulo `h` and modulo `(p, h)`
(covering single presentations, length-1 graphs, and graphs of arbitrary strings in §4.2). -/
theorem envelope_flat_of_koszul {e r : ℕ} (I : Ideal Pₚ[e]) (v : Fin r → Pₚ[e])
    (hgen : Ideal.span (Set.range v) = I)
    (hh : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (specialIdeal p e) (v k)))
    (hph : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[e]) (v k))) :
    (apToEnvelope p I).Flat := by
  -- The recursive division presentation uses just the Koszul condition modulo (p, h).
  clear hh
  obtain ⟨ht, hp, _⟩ := KoszulReduction.regular_and_fibre p I v hgen
    (envelopeAlg_of_span p I (Set.range v) hgen) hph
  exact KoszulReduction.flat p I ht hp

/-- Paper: Complete Lemma A.4.1.6, p. 507. Quotient of `E_p(P, I)` modulo `(pᵃ, hᵐ)` for any Koszul-regular
generating list modulo `h` and `(p, h)`. -/
theorem envelope_quotient_rect_of_koszul {e r : ℕ} (I : Ideal Pₚ[e]) (v : Fin r → Pₚ[e])
    (hgen : Ideal.span (Set.range v) = I)
    (hh : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (specialIdeal p e) (v k)))
    (hph : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[e]) (v k)))
    (a m : ℕ) :
    Function.Surjective (completeToRect p I a m) ∧
      RingHom.ker (completeToRect p I a m) =
        rectIdeal p (envelopeComplete p I) a m := by
  -- Splitting successive differences of representatives works for any ideal.
  clear hgen hh hph v
  exact KoszulReduction.rect p I a m

/-- Paper: Complete Lemma A.4.1.6, p. 507. Quotient of `E_p(P, I)` modulo `hᵐ` for any Koszul-regular
generating list modulo `h` and `(p, h)`. -/
theorem envelope_quotient_h_of_koszul {e r : ℕ} (I : Ideal Pₚ[e]) (v : Fin r → Pₚ[e])
    (hgen : Ideal.span (Set.range v) = I)
    (hh : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (specialIdeal p e) (v k)))
    (hph : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[e]) (v k)))
    (m : ℕ) :
    Function.Surjective (completeToHPrec p I m) ∧
      RingHom.ker (completeToHPrec p I m) =
        Ideal.span {algebraMap S (envelopeComplete p I) h ^ m} := by
  clear hh
  obtain ⟨ht, hp, _⟩ := KoszulReduction.regular_and_fibre p I v hgen
    (envelopeAlg_of_span p I (Set.range v) hgen) hph
  exact KoszulReduction.hprec p I ht hp m

/-- Paper: Complete Lemma A.4.1.6, p. 507. Identification of `E_{p,1}(P, I)` with the `p`-completed ordinary
divided power envelope of `I₀` in `P₀`, for any Koszul-regular generating list modulo `h` and
`(p, h)`. -/
theorem envelope_special_of_koszul {e r : ℕ} (I : Ideal Pₚ[e]) (v : Fin r → Pₚ[e])
    (hgen : Ideal.span (Set.range v) = I)
    (hh : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (specialIdeal p e) (v k)))
    (hph : Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[e]) (v k))) :
    let D := (reducedEnvelope p I).object
    let ι := (reducedEnvelope p I).algebraMap.toRingHom
    ∃ φ : envelopeHPrec p I 1 ≃+* (pAdicSystem p D).limit,
      ∀ x : Pₚ[e],
        φ ((rectSystem p _ 1).of (algebraMap _ (envelopeAlg p I) x)) =
          (pAdicSystem p D).of (ι (Ideal.Quotient.mk _ x)) := by
  clear hh
  obtain ⟨_, _, g, hg⟩ := KoszulReduction.regular_and_fibre p I v hgen
    (envelopeAlg_of_span p I (Set.range v) hgen) hph
  let G := pAdicSystem p (reducedEnvelope p I).object
  obtain ⟨φ, hφ⟩ := KoszulReduction.special p g G (fun _ => rfl)
  exact ⟨φ, fun x => (hφ (algebraMap Pₚ[e] (envelopeAlg p I) x)).trans
    (congrArg G.of (hg x))⟩

/-- A variable is a nonzerodivisor modulo an ideal extended from the coefficients. -/
private theorem sec4c_koszul_X_map_C (J : Ideal (Sp p)) :
    Koszul.IsKoszulRegular (fun _ : Fin 1 ↦ Ideal.Quotient.mk (J.map MvPolynomial.C)
      (MvPolynomial.X 0 : Pₚ[1])) := by
  apply (Koszul.isKoszulRegularOn_self_iff _).mp
  apply Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1
  rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
    isSMulRegular_iff_right_eq_zero_of_smul]
  intro y hy
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_map_C_iff] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_map_C_iff]
  intro m
  have hm := hy (m + Finsupp.single 0 1)
  rwa [mul_comm, MvPolynomial.coeff_mul_X] at hm

private theorem sec4c_specialIdeal_eq :
    specialIdeal p 1 = (Ideal.span {algebraMap S (Sp p) h}).map MvPolynomial.C := by
  rw [specialIdeal, Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_apply]

private theorem sec4c_phIdeal_eq :
    phIdeal p Pₚ[1] =
      (Ideal.span {(p.val : Sp p), algebraMap S (Sp p) h}).map MvPolynomial.C := by
  rw [phIdeal, Ideal.map_span, Set.image_pair, MvPolynomial.algebraMap_apply, map_natCast]

/-- Reduction `S_(p) → 𝔽_p` at `q = 1`. -/
private def sec4c_evalSpMod : Sp p →+* ZMod p.val :=
  IsLocalization.lift (M := primeToDenoms p)
    (g := (Polynomial.aeval (R := ℤ) (1 : ZMod p.val)).toRingHom) (by
      rintro ⟨_, n, hn, rfl⟩
      have hle : Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n} ≤
          (IsUnit.submonoid (ZMod p.val)).comap (Int.castRingHom (ZMod p.val)) := by
        refine Submonoid.closure_le.mpr fun k hk => ?_
        simp only [SetLike.mem_coe, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
        refine isUnit_iff_ne_zero.mpr fun hk0 => hk ?_
        rwa [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk0
      have hu := hle hn
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, eq_intCast] at hu
      simpa only [AlgHom.toRingHom_eq_coe, eq_intCast, map_intCast] using hu)

/-- Reduction `P₀ = P/hP → 𝔽_p` at `x₀ = 0`. -/
private def sec4c_evalSpecialMod : Pₚ[1] ⧸ specialIdeal p 1 →+* ZMod p.val :=
  Ideal.Quotient.lift (specialIdeal p 1)
    (MvPolynomial.eval₂Hom (sec4c_evalSpMod p) fun _ ↦ 0) (by
      intro z hz
      rw [specialIdeal, Ideal.mem_span_singleton'] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [map_mul, MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, sec4c_evalSpMod,
        IsLocalization.lift_eq]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h, map_sub, Polynomial.aeval_X,
        map_one, sub_self, mul_zero])

/-- Paper: Complete Lemma A.4.1.6, p. 507. Joint non-vacuity for the Koszul-regular envelope hypotheses and
`reducedEnvelope`: the coordinate variable `x₀` in `S_(p)[x₀]` satisfies both Koszul-regularity
conditions and its `p`-completed ordinary divided power envelope is nontrivial. -/
theorem reducedEnvelope_witness :
    let v : Fin 1 → Pₚ[1] := fun _ ↦ MvPolynomial.X 0
    let I : Ideal Pₚ[1] := Ideal.span (Set.range v)
    Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (specialIdeal p 1) (v k)) ∧
      Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[1]) (v k)) ∧
      Nontrivial (pAdicSystem p (reducedEnvelope p I).object).limit := by
  intro v I
  refine ⟨?_, ?_, ?_⟩
  · rw [sec4c_specialIdeal_eq]
    exact sec4c_koszul_X_map_C p _
  · rw [sec4c_phIdeal_eq]
    exact sec4c_koszul_X_map_C p _
  · let E := reducedEnvelope p I
    let g0 := sec4c_evalSpecialMod p
    have hg0 : (I.map (Ideal.Quotient.mk (specialIdeal p 1))).map g0 ≤ ⊥ := by
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, Ideal.mem_bot, g0,
        sec4c_evalSpecialMod, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X', v]
    let a := Crystalline.dpMorphismToBot
      (Crystalline.botDPRing (Pₚ[1] ⧸ specialIdeal p 1)).dividedPowers g0 (fun z hz => by rw [Ideal.mem_bot.mp hz]; exact map_zero g0)
    let gOver : Crystalline.IdealPair.HomOver (Crystalline.IdealPair.Hom.ofRingHom
        (RingHom.id (Pₚ[1] ⧸ specialIdeal p 1))
        ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))
        (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
      ⟨Crystalline.IdealPair.Hom.ofRingHom g0 hg0,
        Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
    let ψ : E.object →+* ZMod p.val :=
      ((E.homEquiv (Crystalline.botDPRing (ZMod p.val)) a).symm gOver).val.toRingHom
    refine nontrivial_of_ne 1 0 fun h10 => ?_
    have h1 := congrArg (fun z => z.val 1) h10
    simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, Pi.one_apply, Pi.zero_apply] at h1
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at h1
    change (1 : E.object) ∈ Ideal.span {(p.val : E.object) ^ 1} at h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    have hψ := congrArg ψ hc
    rw [map_mul, map_pow, map_natCast, ZMod.natCast_self, map_one, pow_one, mul_zero] at hψ
    exact zero_ne_one hψ

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart S R₁ d₁} {g₂ : Chart S R₂ d₂}
  (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂) (f : R₁ →ₐ[S] R₂)

/-- The list (4.1.3) of Lemma 4.1.3 generates the graph ideal and is Koszul-regular modulo `h`
and modulo `(p, h)`. -/
private theorem sec4c_graph_koszul_data : ∃ v : Fin (T₂.data.arity + T₁.vars) →
      Pₚ[T₁.vars + T₂.vars],
    Ideal.span (Set.range v) = graphIdeal p T₁ T₂ f ∧
      Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (specialIdeal p _) (v k)) ∧
      Koszul.IsKoszulRegular
        (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[T₁.vars + T₂.vars]) (v k)) := by
  obtain ⟨lift, hlift⟩ := exists_graphLift p T₁ T₂ f
  exact ⟨graphList p T₁ T₂ lift, (graphList_regular p T₁ T₂ f lift hlift).1,
    graphList_koszul_mod_h p T₁ T₂ f lift hlift, graphList_koszul_mod_ph p T₁ T₂ f lift hlift⟩

/-- Paper: Complete Lemma A.4.1.6, p. 507. For the polynomial graph presentation, `E_p(P, I)` is flat over
`A_p`, acting through its `(p, h)`-adic model (identified with `ℤ_p[[h]]` by `exists_apEquiv`). -/
theorem envelope_flat : (apToEnvelope p (graphIdeal p T₁ T₂ f)).Flat := by
  obtain ⟨v, hgen, hh, hph⟩ := sec4c_graph_koszul_data p T₁ T₂ f
  exact envelope_flat_of_koszul p _ v hgen hh hph

/-- Paper: Complete Lemma A.4.1.6, p. 507. The quotient of `E_p(P, I)` modulo `(pᵃ, hᵐ)` is `E^{a,m}(P, I)`:
the projection is surjective with kernel `(pᵃ, hᵐ)`. -/
theorem envelope_quotient_rect (a m : ℕ) :
    Function.Surjective (completeToRect p (graphIdeal p T₁ T₂ f) a m) ∧
      RingHom.ker (completeToRect p (graphIdeal p T₁ T₂ f) a m) =
        rectIdeal p (envelopeComplete p (graphIdeal p T₁ T₂ f)) a m := by
  obtain ⟨v, hgen, hh, hph⟩ := sec4c_graph_koszul_data p T₁ T₂ f
  exact envelope_quotient_rect_of_koszul p _ v hgen hh hph a m

/-- Paper: Complete Lemma A.4.1.6, p. 507. The quotient of `E_p(P, I)` modulo `hᵐ` is `E_{p,m}(P, I)`:
the projection is surjective with kernel `(hᵐ)`. -/
theorem envelope_quotient_h (m : ℕ) :
    Function.Surjective (completeToHPrec p (graphIdeal p T₁ T₂ f) m) ∧
      RingHom.ker (completeToHPrec p (graphIdeal p T₁ T₂ f) m) =
        Ideal.span {algebraMap S (envelopeComplete p (graphIdeal p T₁ T₂ f)) h ^ m} := by
  obtain ⟨v, hgen, hh, hph⟩ := sec4c_graph_koszul_data p T₁ T₂ f
  exact envelope_quotient_h_of_koszul p _ v hgen hh hph m

/-- Paper: Complete Lemma A.4.1.6, p. 507. `E_{p,1}(P, I)` is the ordinary `p`-completed divided power
envelope of `I₀` in `P₀`, compatibly with the maps from `P`. -/
theorem envelope_special :
    let D := (reducedEnvelope p (graphIdeal p T₁ T₂ f)).object
    let ι := (reducedEnvelope p (graphIdeal p T₁ T₂ f)).algebraMap.toRingHom
    ∃ φ : envelopeHPrec p (graphIdeal p T₁ T₂ f) 1 ≃+* (pAdicSystem p D).limit,
      ∀ x : Pₚ[T₁.vars + T₂.vars],
        φ ((rectSystem p _ 1).of (algebraMap _ (envelopeAlg p (graphIdeal p T₁ T₂ f)) x)) =
          (pAdicSystem p D).of (ι (Ideal.Quotient.mk _ x)) := by
  obtain ⟨v, hgen, hh, hph⟩ := sec4c_graph_koszul_data p T₁ T₂ f
  exact envelope_special_of_koszul p _ v hgen hh hph

-- TODO(later): needs §4.2 (Definition 4.2.3). Lemma 4.1.6 is applied to the graphs of strings.

end Reduction

end Masullo.ADI.Primewise
