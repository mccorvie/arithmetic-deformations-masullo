module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction
public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope

/-!
# The unit and evaluation on the Chatzistamatiou site

Complete, Lemmas I.3.5.6.2 and I.3.5.7.3, pp. 110–113.
The structure crystal and the comparison on the affine plane are unconditional.
For full faithfulness assume relative envelopes for the receiving tests. The
double of the lift controls independence of the leg used to transport a map.
Over each receiving test, contraction on the second relative envelope shows
that the transported map descends. This uses the coefficient retraction of
Ch Proposition 1.1.2 directly on the given cartesian modules.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets TaylorCrystal
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
local notation "Crystal(" p "," R ")" => ObjectProperty.FullSubcategory (Site.finiteCartesian (rings p R))
local instance instPrimeChUnit (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R}

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Restrict a crystal on the larger
pointed site to the full subcategory with identified residue. -/
@[expose] def restrictToCh (p : Nat.Primes) (R : Type) [CommRing R] :
    Crystal(p,R) ⥤ ChCrystal p R :=
  let V : (ChTest p R)ᵒᵖ ⥤ (Test p R)ᵒᵖ :=
    (ObjectProperty.ι (fun T : Test p R => Function.Bijective T.point)).op
  (Site.finiteCartesian (chRings p R)).lift ((Site.finiteCartesian (rings p R)).ι ⋙
    PresheafOfModules.pushforward₀OfCommRingCat V (rings p R))
    (fun M => ⟨fun _ _ f => M.property.1 (V.op.map f), fun i => M.property.2 (V.op.obj i)⟩)

/-- Both the toric lift and all its dilation arrows survive restriction. -/
@[expose] def Associated.toCh {X : QObj F} (A : Associated p X) : ChAssociated p X where
  crystal := (restrictToCh p R).obj A.crystal
  source := A.source
  op := ⟨A.op.scalar, A.op.D, A.op.quotient, A.op.action, A.op.leibniz, A.op.commute⟩
  iso := A.iso
  recover := A.recover

section TensorUnit

private theorem unit_iso {A E : Type} [CommRing A] [CommRing E] (f : A →+* E) :
    ∃ e : (extendScalars f).obj (ModuleCat.of A A) ≅ ModuleCat.of E E,
      ∀ x : A, e.hom (gen f (ModuleCat.of A A) x) = f x := by
  let := f.toAlgebra
  let : Module A E := Module.compHom E f
  exact ⟨(TensorProduct.AlgebraTensorModule.rid A E E).toModuleIso, fun x => mul_one (f x)⟩

private theorem unit_cart (p : Nat.Primes) (R : Type) [CommRing R] :
    Site.Cartesian (chRings p R) (PresheafOfModulesOfCommRing.unit (chRings p R)) := by
  intro X Y g
  let f := ((chRings p R).map g).hom
  obtain ⟨e,he⟩ := unit_iso f
  let M := PresheafOfModulesOfCommRing.unit (chRings p R)
  have h : extension f (M := M.obj X) (N := M.obj Y) (M.map g) = e.hom := by
    apply ExtendScalars.hom_ext
    intro x
    exact (extension_gen f (M := M.obj X) (N := M.obj Y) (M.map g) x).trans (he x).symm
  change IsIso (extension f (M := M.obj X) (N := M.obj Y) (M.map g))
  rw [h]
  exact e.isIso_hom

end TensorUnit

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The structure crystal assigns
the ring itself to every thickening. Its cartesian comparison is tensor
multiplication, and each value is free on one generator. -/
@[expose] def unitChCrystal (p : Nat.Primes) (R : Type) [CommRing R] : ChCrystal p R :=
  ⟨PresheafOfModulesOfCommRing.unit (chRings p R),
    by exact unit_cart p R, fun T =>
      ⟨inferInstanceAs (Module.Finite ((chRings p R).obj T) ((chRings p R).obj T)),
       inferInstanceAs (Module.Projective ((chRings p R).obj T) ((chRings p R).obj T))⟩⟩

section Unit
local notation "x(" F "," i ")" => ZFrame.x F (MvPolynomial.X i)
local notation "c(" p "," R "," x ")" => PowerSeries.C (algebraMap R Rp(p,R) x)
local notation "step(" a "," i ")" => Lift.chart a PowerSeries.X * Lift.chart a c(p,R,x(F,i))
local notation "qT(" Y ")" => qElt p B(Y)

private theorem unit_shift (a : Lift p F) (i : Fin d) :
    ρ(a.dilation i).comp a.includeBase = a.includeBase.comp (F.lift.shift i).toRingHom := by
  have c := shift_right (Lift.endpoint a) i
  refine Endpoints.eq_of_coordinates (T := Lift.pd a) (F := F)
    ⟨(congrArg ρ(a.dilation i) (Lift.inc_q a)).trans (pqc_q _), c.second, ?_, ?_, c.y⟩ ?_
  · intro z
    have he : a.T.point (PowerSeries.constantCoeff (a.chart.symm (a.includeBase z))) =
        Ideal.Quotient.mk _ (a.includeBase z) := by
      rw [a.residue, Ideal.Quotient.eq, a.ideal, Ideal.mem_span_singleton, ← map_dvd_iff a.chart.symm,
        map_sub, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, PowerSeries.X_dvd_iff, map_sub,
        PowerSeries.constantCoeff_C, sub_self]
    have h := Ideal.add_mem a.T.pair.ideal
      (Ideal.Quotient.eq.mp (((a.dilation i).point _ _ he).symm.trans he)) (c.agree z)
    erw [sub_add_sub_cancel] at h
    exact h
  · intro j
    change a.T.pair.delta.delta (ρ(a.dilation i) (a.includeBase (F.lift.t j))) = 0
    rw [Lift.inc_t a]
    exact ((a.dilation i).hom.map_delta _).symm.trans
      ((congrArg ρ(a.dilation i) (a.toric j)).trans (map_zero _))
  intro j
  change ρ(a.dilation i) (a.includeBase (F.lift.t j)) = a.includeBase (F.lift.shift i (F.lift.t j))
  rw [Lift.inc_t a, a.scale, F.lift.shift_t]
  split
  · rw [map_mul, Lift.inc_q a, Lift.inc_t a]
  · rw [one_mul, Lift.inc_t a]

-- Pull the right Jackson quotient back along the diagonal of the repeated frame.
private theorem unit_quotient (a : Lift p F) (i : Fin d) :
    ∃ D : B(a.T) →+ B(a.T), IsRegular step(a,i) ∧
      ∀ x, step(a,i) * D x = ρ(a.dilation i) x - x := by
  let A := mixedTest F F p.val
  obtain ⟨g,hg⟩ := Lift.leg a A.test A.right A.endpoints.second
  let t := A.toTest (Lift.endpoint a)
  have ht : t.comp g = RingHom.id _ := by
    have he := (A.toTest_spec (Lift.endpoint a)).2.2.2
    apply Lift.ext_map a (Lift.pd a)
    · erw [← Lift.inc_q a, ← RingHom.comp_apply, RingHom.comp_assoc, hg, he, Lift.inc_q a]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc, hg, he, RingHom.id_comp]
  have hs : (sigma A i).comp g = g.comp ρ(a.dilation i) := by
    apply Lift.ext_map a A.test
    · erw [← Lift.inc_q a, ← RingHom.comp_apply, RingHom.comp_assoc, hg, sigma_right]
      rw [(shift_right A.endpoints i).second]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc, hg, sigma_right, RingHom.comp_assoc, unit_shift, ← RingHom.comp_assoc, hg]
  have hu : g step(a,i) = (A.test.q-1) * A.right (F.lift.t i) := by
    erw [map_mul, ← Lift.inc_t a, ← RingHom.comp_apply, hg, Lift.h_eq a, map_sub, map_one,
      ← Lift.inc_q a, ← RingHom.comp_apply, hg, A.endpoints.second]
  have htg (x) : t (g x) = x := RingHom.congr_fun ht x
  refine ⟨t.toAddMonoidHom.comp ((pairD A i).comp g.toAddMonoidHom), ?_, ?_⟩
  · apply isLeftRegular_iff_isRegular.mp
    intro x y h
    have h' := congrArg g h
    dsimp only at h'
    rw [map_mul, map_mul g _ y, hu] at h'
    exact Function.LeftInverse.injective htg ((right_coordinate A i).1.left h')
  intro x
  have h := congrArg t (pairD_spec A i (g x))
  rw [← hu, map_mul, htg, map_sub, ← RingHom.comp_apply (sigma A i), hs,
    RingHom.comp_apply, htg, htg] at h
  exact h

private theorem unit_dilations_commute (a : Lift p F) (i j : Fin d) :
    ρ(a.dilation j).comp ρ(a.dilation i) = ρ(a.dilation i).comp ρ(a.dilation j) := by
  apply Lift.ext_map a (Lift.pd a)
  · change ρ(a.dilation j) (ρ(a.dilation i) (qT(a.T))) - 1 ∈ _
    rw [pqc_q, pqc_q]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hh (u v : Fin d) :
      (ρ(a.dilation u).comp ρ(a.dilation v)).comp a.includeBase =
      a.includeBase.comp ((F.lift.shift u).toRingHom.comp (F.lift.shift v).toRingHom) := by
    erw [RingHom.comp_assoc, unit_shift, ← RingHom.comp_assoc, unit_shift, RingHom.comp_assoc]
  refine (hh j i).trans (Eq.trans ?_ (hh i j).symm)
  exact congrArg a.includeBase.comp (RingHom.ext fun x => F.lift.shift_commute j i x)

private theorem unit_operators (a : Lift p F) :
    ∃ D : ChOperators (unitChCrystal p R) a, ∀ i (x : Ah(R)),
      D.D i (a.includeBase x) = a.includeBase (F.lift.partialOp i x) := by
  choose D hr hd using unit_quotient a
  have he (i x) : ρ(a.dilation i) x = x + step(a,i) * D i x := by
    rw [hd, add_comm, sub_add_cancel]
  have hc (i j : Fin d) (hij : i ≠ j) (x : B(a.T)) :
      step(a,j) * (step(a,i) * D i (D j x)) =
        ρ(a.dilation i) (ρ(a.dilation j) x - x) - (ρ(a.dilation j) x - x) := by
    have hf : ρ(a.dilation i) step(a,j) = step(a,j) := by
      erw [map_mul, Lift.h_eq a, map_sub, map_one, pqc_q, a.scale, ite_eq_right hij.symm, one_mul]
    rw [hd, mul_sub, ← hf, ← map_mul, hf, hd]
  refine ⟨⟨D, D, he, he, ?_, ?_⟩, ?_⟩
  · intro i r
    change ∀ v : B(a.T), D i (r * v) = D i r * v + ρ(a.dilation i) r * D i v
    intro v
    apply (hr i).left
    dsimp only
    rw [hd, map_mul, mul_add, ← mul_assoc, hd, mul_left_comm _ (ρ(a.dilation i) r), hd,
      sub_mul, mul_sub, add_comm, sub_add_sub_cancel]
  · intro i j
    change ∀ v : B(a.T), D i (D j v) = D j (D i v)
    intro v
    by_cases hij : i = j
    · rw [hij]
    apply (hr j).left
    apply (hr i).left
    dsimp only
    rw [mul_left_comm, hc i j hij, hc j i (Ne.symm hij), map_sub, map_sub,
      ← RingHom.comp_apply, unit_dilations_commute, RingHom.comp_apply, sub_sub_sub_comm]
  intro i x
  apply (hr i).left
  change step(a,i) * D i (a.includeBase x) = step(a,i) * a.includeBase (F.lift.partialOp i x)
  have h := congrArg a.includeBase (F.lift.partial_difference i x)
  rw [map_mul, map_mul, Lift.inc_h a, Lift.inc_t a, map_sub] at h
  rw [hd, h]
  exact congrArg (· - a.includeBase x) (RingHom.congr_fun (unit_shift a i) x)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. With a prescribed toric lift,
the unit association can be chosen with the actual structure crystal. -/
theorem unitChAssociated_at (a : Lift p F) :
    ∃ A : ChAssociated p (QObj.unit F), A.crystal = unitChCrystal p R ∧ A.source = a := by
  obtain ⟨D, hd⟩ := unit_operators a
  obtain ⟨e, he⟩ := unit_iso a.includeBase
  refine ⟨⟨unitChCrystal p R, a, D, e, ?_⟩, rfl, rfl⟩
  change ∀ i (v : Ah(R)), D.D i (e.hom (gen a.includeBase (ModuleCat.of _ Ah(R)) v)) =
    e.hom (gen a.includeBase (ModuleCat.of _ Ah(R)) (F.lift.partialOp i v))
  intro i v
  rw [he, he]
  exact hd i v

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The unit connection gives
an associated crystal at every prime. -/
theorem unitChAssociated (p : Nat.Primes) {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    Nonempty (ChAssociated p (QObj.unit F)) := by
  obtain ⟨a⟩ := PComplete.lift_exists p F
  exact ⟨(unitChAssociated_at a).choose⟩

private theorem dilation_ne (a : Lift p F) [Nontrivial Rp(p,R)] (i : Fin d) :
    a.dilation i ≠ 𝟙 a.T := by
  have : Nontrivial B(a.T) := a.chart.injective.nontrivial
  obtain ⟨_,hr,_⟩ := unit_quotient a i
  intro h
  have hs := a.scale i i
  rw [h, ite_eq_left rfl] at hs
  have hz : step(a,i) = 0 := by
    rw [Lift.h_eq, sub_one_mul, ← hs]
    exact sub_self _
  exact one_ne_zero (hr.left (by dsimp only; rw [hz, zero_mul, zero_mul]))

end Unit

section Plane

local notation "plane" => MvPolynomial (Fin 2) ℤ
local notation "rat(" p "," R ")" => Localization.Away ((Subtype.val p : ℕ) : Rp(p,R))
local notation "π(" L "," p "," R "," m ")" => Lift.reduce L (algebraMap Rp(p,R) rat(p,R)) m
local notation "ι(" L "," m ")" => Lift.reduce L (RingHom.id _) m

private theorem second_frame : ∃ G : ZFrame 2 plane, G ≠ ZFrame.polynomial 2 := by
  let e := MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)
  refine ⟨⟨e.toAlgHom, RingHom.Etale.of_bijective e.bijective⟩, fun h => ?_⟩
  have hx := congrArg (fun F : ZFrame 2 plane => F.x (MvPolynomial.X 0)) h
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0 : plane) =
    MvPolynomial.X 0 at hx
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left] at hx
  exact one_ne_zero (MvPolynomial.X_injective hx)

private theorem plane_nontrivial (p : Nat.Primes) : Nontrivial Rp(p,plane) := by
  let I := Ideal.span {(p.val : plane)}
  have hp : I ≠ ⊤ := by
    dsimp only [I]
    rw [ne_eq, Ideal.span_singleton_eq_top]
    intro h
    have h' := h.map (MvPolynomial.eval (0 : Fin 2 → ℤ))
    rw [map_natCast] at h'
    exact (Nat.prime_iff_prime_int.mp p.property).not_isUnit h'
  have : Nontrivial (plane ⧸ I ^ 1) := Ideal.Quotient.nontrivial_iff.mpr (by rw [pow_one]; exact hp)
  exact (AdicCompletion.evalₐ I 1).toRingHom.domain_nontrivial

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Non-vacuity on the affine plane
at p = 5 and m = 2. Both horizontal comparisons come from the same mixed
envelope and agree on the integral lattice. -/
theorem ch_plane_witness :
    let p : Nat.Primes := ⟨5, Nat.prime_five⟩
    let F := ZFrame.polynomial 2
    ∃ (A : ChAssociated p (QObj.unit F)) (G : ZFrame 2 plane) (b : Lift p G)
      (P : ChMixed A.source b),
      A.crystal = unitChCrystal p plane ∧ G ≠ F ∧ A.source.dilation 0 ≠ 𝟙 A.source.T ∧
      Nontrivial (chValue A.crystal A.source.chTest) ∧
      ChHorizontal A.crystal A.source b 2 π(A.source,p,plane,2) π(b,p,plane,2)
        (chComparison A.crystal P 2 (by decide)).hom ∧
      ∃ f : (extendScalars ι(b,2)).obj (chValue A.crystal b.chTest) ≅
          (extendScalars ι(A.source,2)).obj (chValue A.crystal A.source.chTest),
        ChHorizontal A.crystal A.source b 2 ι(A.source,2) ι(b,2) f.hom ∧
        ∀ v, (chComparison A.crystal P 2 (by decide)).hom
          (changeScalars (diagonalInclusion p.val plane 2) (reduce_inclusion b 2) _ v) =
          changeScalars (diagonalInclusion p.val plane 2) (reduce_inclusion A.source 2) _ (f.hom v) := by
  intro p F
  have := plane_nontrivial p
  obtain ⟨a⟩ := PComplete.lift_exists p F
  obtain ⟨A, hA, _⟩ := unitChAssociated_at a
  obtain ⟨G, hG⟩ := second_frame
  obtain ⟨b⟩ := PComplete.lift_exists p G
  have h := chComparison_unconditional A b 2 (by decide)
  refine ⟨A, G, b, chosenMixed A.source b, hA, hG, dilation_ne _ _, ?_, h.2.1,
    h.2.2.2.2 (by decide)⟩
  rw [hA]
  exact A.source.chart.injective.nontrivial

end Plane

open ChRetraction

/-- Availability of the relative envelopes of Ch Proposition 1.1.2, pp. 2–4,
for the chosen frame and arbitrary lifts of its residue coordinates.
The second use of this hypothesis will pull back the first tuple of lifts. -/
@[expose] def HasChEnvelopes (p : Nat.Primes) (F : ZFrame d R) : Prop :=
  ∀ (T : ChTest p R) (b : ChToric.Coordinates T.obj F),
    ∃ W : GeneralEnvelopeWitness T.obj F, W.presentation.coord = b.a

section RelativeEnvelope
open ChToric TauCeti
variable {T U : Test p R}
local notation "P(" T ")" => MvPowerSeries (Fin d) B(T)

-- The δ-structure in a difference presentation agrees with the one on
-- the universal series presenter. First identify the underlying ring map.
private theorem series_id {A : Type} [CommRing A] (f : MvPowerSeries (Fin d) A →+* MvPowerSeries (Fin d) A)
    (hc : f.comp MvPowerSeries.C = MvPowerSeries.C) (hx : ∀ i, f (MvPowerSeries.X i) = MvPowerSeries.X i) :
    f = RingHom.id _ := by
  let P := MvPolynomial (Fin d) A
  let E := MvPowerSeries (Fin d) A
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) A).toRingEquiv
  let g := e.symm.toRingHom
  have hg (x : P) : g (algebraMap P _ x) = (x : E) := by
    have hv : e x = algebraMap P _ x := MvPowerSeries.toAdicCompletion_coe x
    rw [← hv]
    exact e.symm_apply_apply _
  have hf : (f.comp g).comp (algebraMap P _) = g.comp (algebraMap P _) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, hg, MvPolynomial.coe_C]
      exact RingHom.congr_fun hc x
    intro i
    simp only [RingHom.comp_apply, hg, MvPolynomial.coe_X, hx]
  let J := Ideal.span (Set.range (MvPowerSeries.X : Fin d → E))
  have hm : (MvPolynomial.idealOfVars (Fin d) A).map (g.comp (algebraMap P _)) ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    apply Set.range_subset_iff.mpr
    intro i
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, hg, MvPolynomial.coe_X]
    exact Ideal.subset_span ⟨i,rfl⟩
  have he : f.comp g = g := by
    apply AdicCompletion.ringHom_ext (J := J) (MvPolynomial.fg_idealOfVars _ _) _ _ hf
    · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, hf]
    · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  exact RingHom.ext fun z => by
    obtain ⟨w,rfl⟩ := e.symm.surjective z
    exact RingHom.congr_fun he w

private def coordinatesOf (W : GeneralEnvelopeWitness T F) : Coordinates T F :=
  ⟨W.presentation.coord, fun i => (W.presentation.residue i).symm⟩

private theorem presentation_delta (W : GeneralEnvelopeWitness T F) (x : P(T)) :
    (series (coordinatesOf W)).deltaRing.delta x = W.presentation.delta.delta x := by
  let D := W.presentation
  let := T.pair.delta
  let := D.delta
  let K := (precision T).comap (MvPowerSeries.constantCoeff : P(T) →+* B(T))
  have := precision_complete T
  have : IsAdicComplete K P(T) := series_complete d _
  have hc : DeltaRing.IsDeltaMap p.val (MvPowerSeries.C : B(T) →+* P(T)) :=
    ⟨fun z => (D.delta_C z).symm⟩
  have hm : (precision T).map (MvPowerSeries.C : B(T) →+* P(T)) ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change MvPowerSeries.constantCoeff (MvPowerSeries.C z : P(T)) ∈ precision T
    rwa [MvPowerSeries.constantCoeff_C]
  have hn (i : Fin d) : (MvPowerSeries.X i : P(T)) ∈ K.radical := by
    apply Ideal.le_radical
    change MvPowerSeries.constantCoeff (MvPowerSeries.X i : P(T)) ∈ precision T
    rw [MvPowerSeries.constantCoeff_X]
    exact zero_mem _
  have ht (i) : D.delta.delta (MvPowerSeries.X i + MvPowerSeries.C (D.coord i)) = 0 := by
    rw [add_comm, ← D.difference, D.tau_delta, D.frame.toric, map_zero]
  obtain ⟨f, ⟨hd, hf, hx⟩, _⟩ :=
    series_lift (precision_fg T) (precision_p T) D.coord hc hm _ hn ht
  rw [series_id f hf hx] at hd
  obtain ⟨h⟩ := hd
  exact h x

-- A leg from any specified lift, with the prescribed images of its parameters.
private theorem envelope_leg (a : Lift p F) (W : GeneralEnvelopeWitness T F) :
    ∃ l : a.T ⟶ W.U, ∀ i,
      ρ(l) (ChToric.parameter a i) = W.epsilon i + ρ(W.base) (W.presentation.coord i) := by
  obtain ⟨l,hl,_⟩ := toric_arrow a W.residue
    (fun i => ρ(W.leg) (ChToric.parameter W.presentation.frame i))
    (fun i => (W.leg.point _ _ (parameter_residue _ i).symm).symm)
    (fun i => (W.leg.hom.map_delta _).symm.trans (by rw [parameter_delta, map_zero]))
  refine ⟨l, fun i => ?_⟩
  rw [hl, W.epsilon_eq, sub_add_cancel]
  rfl

private theorem envelope_factor (W : GeneralEnvelopeWitness T F) (v : T ⟶ U)
    (a : Lift p F) (w : a.T ⟶ U) :
    ∃ u : W.U ⟶ U, W.base ≫ u = v ∧ ∀ i,
      ρ(u) (W.epsilon i) = ρ(w) (ChToric.parameter a i) - ρ(v) (W.presentation.coord i) := by
  obtain ⟨g,⟨⟨gd,gc,gx⟩,he⟩,_⟩ :=
    (series (coordinatesOf W)).ofArrow a v w
  have hd (x : P(T)) : g (W.presentation.delta.delta x) = U.pair.delta.delta (g x) := by
    rw [← presentation_delta W]
    obtain ⟨h⟩ := gd
    exact h x
  obtain ⟨u,⟨hu,hg⟩,_⟩ := W.universal U v g hd (RingHom.congr_fun gc) gx
  refine ⟨u,hu,fun i => ?_⟩
  exact (RingHom.congr_fun hg (MvPowerSeries.X i)).trans (sub_eq_iff_eq_add.mpr (he i)).symm

end RelativeEnvelope

section Contractions

open TauCeti
variable {T U : Test p R}
local notation "qT(" Y ")" => qElt p B(Y)

private theorem map_digit (u : T ⟶ U) (n : ℕ) {x : B(T)} (hx : x ∈ T.pair.ideal) :
    letI := T.pair.delta
    letI := U.pair.delta
    ρ(u) (digitPower p.val (qT(T)) n x) = digitPower p.val (qT(U)) n (ρ(u) x) := by
  let := T.pair.delta
  let := U.pair.delta
  have hd : DeltaRing.IsDeltaMap p.val ρ(u) := ⟨u.hom.map_delta⟩
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, digitPower_zero, digitPower_zero, map_one]
    obtain ⟨_,hx',hg⟩ := (QCrys.mem_gammaIdeal T.pair.regular).mp (T.pair.gamma_mem hx)
    have hγ : QCrys.gamma p.val (qT(U)) (ρ(u) x) = ρ(u) (QCrys.gamma p.val (qT(T)) x) := by
      apply QCrys.gamma_eq_of_mul_eq U.pair.regular
      have h := congrArg ρ(u) (QCrys.pAnalog_mul_gamma hx')
      rw [map_mul, QCrys.map_qInteger, pqc_q, map_add, hd.map_delta, hd.map_frobenius] at h
      exact h
    conv_rhs => rw [digitPower, dite_eq_right hn]
    rw [digitPower, dite_eq_right hn,
      map_mul, map_pow, hγ, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) p.property.one_lt) hg]

private theorem map_products (W : GeneralEnvelopeWitness T F)
    (V : GeneralEnvelopeWitness W.U F) (u : W.U ⟶ V.U)
    (he : ∀ i, ρ(u) (W.epsilon i) = V.epsilon i) (α : Fin d →₀ ℕ) :
    ρ(u) (W.gamma α) = V.gamma α := by
  let := W.U.pair.delta
  let := V.U.pair.delta
  rw [GeneralEnvelopeWitness.gamma, GeneralEnvelopeWitness.gamma, gammaProduct, gammaProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_digit u _ (show W.epsilon i ∈ W.U.pair.ideal from W.series_X i), he]

-- The second relative envelope uses the pullback of the first tuple.
-- Its constant coefficient on the other leg is the first projection
-- followed by base change, even for an infinite completed expansion.
private theorem retract_other (W : GeneralEnvelopeWitness T F)
    (V : GeneralEnvelopeWitness W.U F) (u : W.U ⟶ V.U)
    (hb : W.base ≫ u = W.base ≫ V.base)
    (he : ∀ i, ρ(u) (W.epsilon i) = V.epsilon i) (y : B(W.U)) :
    V.retract (ρ(u) y) = ρ(W.base) (W.retract y) := by
  let := ρ(W.base).toAlgebra
  let := ρ(V.base).toAlgebra
  have := joint_complete_over W.base
  let f : B(W.U) →ₗ[B(T)] B(W.U) :=
    { toFun x := V.retract (ρ(u) x)
      map_add' x z := by rw [map_add, map_add]
      map_smul' a x := by
        have ha : ρ(u) (ρ(W.base) a) = ρ(V.base) (ρ(W.base) a) :=
          congrArg (fun v => ρ(v) a) hb
        change V.retract (ρ(u) (ρ(W.base) a * x)) = ρ(W.base) a • V.retract (ρ(u) x)
        rw [map_mul, ha]
        exact map_smul V.retract (ρ(W.base) a) _ }
  let g := Algebra.linearMap B(T) B(W.U) ∘ₗ W.retract
  have h : f ∘ₗ W.gammaEquiv.toLinearMap = g ∘ₗ W.gammaEquiv.toLinearMap := by
    apply completion_ext (joint_fg T)
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x z hx hz => rw [map_add, map_add, map_add, hx, hz]
    | single i a =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, W.gammaEquiv_single]
      change f (a • W.gamma i) = g (a • W.gamma i)
      rw [map_smul, map_smul]
      congr 1
      change V.retract (ρ(u) (W.gamma i)) = ρ(W.base) (W.retract (W.gamma i))
      rw [map_products W V u he, V.retract_gamma, W.retract_gamma]
      split <;> simp only [map_one, map_zero]
  obtain ⟨x, rfl⟩ := W.gammaEquiv.surjective y
  exact DFunLike.congr_fun h x

end Contractions

section Descent

variable {X Y Z L : ChTest p R}

private def resCh (C : ChCrystal p R) (f : X ⟶ Y) : chValue C X →+ chValue C Y :=
  (C.obj.map f.op.op).hom.toAddMonoidHom

private theorem resCh_smul (C : ChCrystal p R) (f : X ⟶ Y)
    (r : B(X.obj)) (v : chValue C X) :
    resCh C f (r • v) = χ(f) r • resCh C f v := C.obj.map_smul f.op.op r v

private theorem resCh_comp (C : ChCrystal p R) (f : X ⟶ Y) (g : Y ⟶ Z) (v : chValue C X) :
    resCh C g (resCh C f v) = resCh C (f ≫ g) v := (C.obj.map_comp_apply f.op.op g.op.op v).symm

private theorem resCh_id (C : ChCrystal p R) (v : chValue C X) : resCh C (𝟙 X) v = v :=
  congrArg (fun g => g v) (C.obj.map_id (op (op X)))

private def bc (C : ChCrystal p R) (f : X ⟶ Y) :
    (extendScalars χ(f)).obj (chValue C X) ≅ chValue C Y :=
  (CrystalEvaluation.baseChange (chRings p R) f.op.op).app C

private theorem bc_gen (C : ChCrystal p R) (f : X ⟶ Y) (v : chValue C X) :
    (bc C f).hom (gen χ(f) (chValue C X) v) = resCh C f v :=
  extension_gen χ(f) (M := chValue C X) (N := chValue C Y) (C.obj.map f.op.op) v

private theorem resCh_induction (C : ChCrystal p R) (f : X ⟶ Y)
    (P : chValue C Y → Prop) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (r : B(Y.obj)) (v : chValue C X), P (r • resCh C f v)) (v : chValue C Y) : P v := by
  let := χ(f).toAlgebra
  obtain ⟨w,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (bc C f).hom).mp inferInstance).2 v
  let k : B(Y.obj) ⊗[B(X.obj)] chValue C X →ₗ[B(Y.obj)] chValue C Y := (bc C f).hom.hom
  change P (k w)
  induction (show B(Y.obj) ⊗[B(X.obj)] chValue C X from w) using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul a v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
    change P (a • (bc C f).hom (gen χ(f) (chValue C X) v))
    rw [bc_gen]
    exact hs a v

-- Contract the first tensor factor of the inverse cartesian comparison.
private theorem contract_value (C : ChCrystal p R) (f : X ⟶ Y) :
    letI := χ(f).toAlgebra
    ∀ r : B(Y.obj) →ₗ[B(X.obj)] B(X.obj), r 1 = 1 →
      ∃ t : chValue C Y →+ chValue C X, (∀ v, t (resCh C f v) = v) ∧
        ∀ (b : B(Y.obj)) v, t (b • resCh C f v) = r b • v := by
  let := χ(f).toAlgebra
  intro r hr
  let e := bc C f
  let t := (contract r (chValue C X)).toAddMonoidHom.comp e.inv.hom.toAddMonoidHom
  have ht (b : B(Y.obj)) (v : chValue C X) : t (b • resCh C f v) = r b • v := by
    have hv : e.inv (resCh C f v) = gen χ(f) (chValue C X) v := by
      rw [← bc_gen]
      exact Iso.hom_inv_id_apply e _
    change contract r (chValue C X) (e.inv (b • resCh C f v)) = _
    rw [map_smul, hv]
    exact (congrArg (contract r (chValue C X))
      (TensorProduct.tmul_eq_smul_one_tmul (R := B(X.obj)) b v).symm).trans (contract_tmul r b v)
  refine ⟨t, fun v => ?_, ht⟩
  simpa only [one_smul, hr] using ht 1 v

private structure FrameCover (L X : ChTest p R) where
  Y : ChTest p R
  base : X ⟶ Y
  leg : L ⟶ Y
  factor : ∀ {Z : ChTest p R}, (L ⟶ Z) → ∀ f : X ⟶ Z, ∃ u : Y ⟶ Z, base ≫ u = f
  injective : ∀ C : ChCrystal p R, Function.Injective (resCh C base)
  descend : ∀ (C : ChCrystal p R) (y : chValue C Y),
    (∀ {Z : ChTest p R} (g h : Y ⟶ Z), base ≫ g = base ≫ h → resCh C g y = resCh C h y) →
    ∃ x, resCh C base x = y

private theorem descend_value (C : ChCrystal p R) (f : X ⟶ Y) (g h : Y ⟶ Z)
    (hf : f ≫ h = f ≫ g) :
    letI := χ(f).toAlgebra
    letI := χ(g).toAlgebra
    ∀ (r : B(Y.obj) →ₗ[B(X.obj)] B(X.obj)) (s : B(Z.obj) →ₗ[B(Y.obj)] B(Y.obj)),
      r 1 = 1 → s 1 = 1 → (∀ y, s (χ(h) y) = χ(f) (r y)) →
      ∀ y, resCh C g y = resCh C h y → ∃ x, resCh C f x = y := by
  let := χ(f).toAlgebra
  let := χ(g).toAlgebra
  intro r s hr hs he y hy
  obtain ⟨t,_,ht⟩ := contract_value C f r hr
  obtain ⟨u,hu,hu'⟩ := contract_value C g s hs
  have eq : resCh C f (t y) = u (resCh C h y) := by
    apply resCh_induction C f (fun z => resCh C f (t z) = u (resCh C h z)) _ _ y
    · intro v w hv hw
      rw [map_add, map_add, map_add, map_add, hv, hw]
    intro b v
    rw [ht, resCh_smul, resCh_smul, resCh_comp, hf, ← resCh_comp, hu', he]
  exact ⟨t y, eq.trans (by rw [← hy, hu])⟩

private theorem frame_cover (a : Lift p F) (H : HasChEnvelopes p F) (X : ChTest p R) :
    Nonempty (FrameCover a.chTest X) := by
  obtain ⟨W,_⟩ := H X (ChToric.chooseCoordinates X.obj F)
  let Y : ChTest p R := ⟨W.U, W.residue⟩
  let f : X ⟶ Y := ⟨W.base⟩
  obtain ⟨l,_⟩ := envelope_leg a W
  refine ⟨⟨Y, f, ⟨l⟩, ?_, ?_, ?_⟩⟩
  · intro Z w v
    obtain ⟨u,hu,_⟩ := envelope_factor W v.hom a w.hom
    exact ⟨⟨u⟩, InducedCategory.hom_ext hu⟩
  · intro C
    obtain ⟨t,ht,_⟩ := contract_value C f W.retract W.retract_one
    exact Function.LeftInverse.injective (show Function.LeftInverse t (resCh C f) from ht)
  intro C y hy
  let b : ChToric.Coordinates W.U F :=
    ⟨fun i => ρ(W.base) (W.presentation.coord i),
      fun i => (W.base.point _ _ (W.presentation.residue i)).symm⟩
  obtain ⟨V,hV⟩ := H Y b
  obtain ⟨w,hw⟩ := envelope_leg a V
  obtain ⟨u,hu,he⟩ := envelope_factor W (W.base ≫ V.base) a w
  have hε (i) : ρ(u) (W.epsilon i) = V.epsilon i := by
    rw [he, hw, hV]
    exact add_sub_cancel_right _ _
  let Z : ChTest p R := ⟨V.U, V.residue⟩
  let g : Y ⟶ Z := ⟨V.base⟩
  let h : Y ⟶ Z := ⟨u⟩
  have hf : f ≫ h = f ≫ g := InducedCategory.hom_ext hu
  exact descend_value C f g h hf W.retract V.retract W.retract_one V.retract_one
    (retract_other W V u hu hε) y (hy g h hf.symm)

variable {C D : ChCrystal p R}

-- Extend a linear map along a specified arrow between tests.
private def transportCh (l : L ⟶ Y) (u : chValue C L ⟶ chValue D L) :
    chValue C Y ⟶ chValue D Y :=
  (bc C l).inv ≫ (extendScalars χ(l)).map u ≫ (bc D l).hom

private theorem transportCh_res (l : L ⟶ Y) (u : chValue C L ⟶ chValue D L) (v : chValue C L) :
    transportCh l u (resCh C l v) = resCh D l (u v) := by
  rw [← bc_gen, transportCh, ModuleCat.comp_apply, Iso.hom_inv_id_apply]
  exact bc_gen D l (u v)

private theorem transportCh_comp (l : L ⟶ Y) (g : Y ⟶ Z) (u : chValue C L ⟶ chValue D L)
    (v : chValue C Y) :
    resCh D g (transportCh l u v) = transportCh (l ≫ g) u (resCh C g v) := by
  apply resCh_induction C l (fun w =>
    resCh D g (transportCh l u w) = transportCh (l ≫ g) u (resCh C g w)) _ _ v
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  intro r x
  rw [map_smul, transportCh_res, resCh_smul, resCh_smul, resCh_comp, resCh_comp,
    map_smul, transportCh_res]

private theorem transportCh_unique (l : L ⟶ Y) (u : chValue C L ⟶ chValue D L)
    (v : chValue C Y ⟶ chValue D Y)
    (h : ∀ x, v (resCh C l x) = resCh D l (u x)) : transportCh l u = v := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply resCh_induction C l (fun z => transportCh l u z = v z) _ _ y
  · intro x z hx hz
    rw [map_add, map_add, hx, hz]
  intro r x
  rw [map_smul, map_smul, transportCh_res, h]

private theorem transportCh_independent {a : Lift p F} (P : ChMixed a a)
    (u : chValue C a.chTest ⟶ chValue D a.chTest)
    (h : transportCh P.left u = transportCh P.right u) (l r : a.chTest ⟶ Y) :
    transportCh l u = transportCh r u := by
  let g := P.coproduct.desc (Limits.BinaryCofan.mk l r)
  have hl : P.left ≫ g = l := P.coproduct.fac _ ⟨Limits.WalkingPair.left⟩
  have hr : P.right ≫ g = r := P.coproduct.fac _ ⟨Limits.WalkingPair.right⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply resCh_induction C g (fun z => transportCh l u z = transportCh r u z) _ _ y
  · intro x z hx hz
    rw [map_add, map_add, hx, hz]
  intro b v
  rw [map_smul, map_smul, ← hl, ← hr, ← transportCh_comp, ← transportCh_comp, h]

private theorem local_morphism (K : FrameCover L X) (u : chValue C L ⟶ chValue D L)
    (indep : ∀ {Z : ChTest p R} (l r : L ⟶ Z), transportCh l u = transportCh r u) :
    ∃ v : chValue C X ⟶ chValue D X, ∀ {Z : ChTest p R} (l : L ⟶ Z) (f : X ⟶ Z) (x : chValue C X),
      resCh D f (v x) = transportCh l u (resCh C f x) := by
  have hv (x : chValue C X) :
      ∃ y, resCh D K.base y = transportCh K.leg u (resCh C K.base x) := by
    apply K.descend
    intro Z g h he
    rw [transportCh_comp, transportCh_comp, resCh_comp, resCh_comp, he,
      indep (K.leg ≫ g) (K.leg ≫ h)]
  choose v hv using hv
  let w : chValue C X →ₗ[B(X.obj)] chValue D X :=
    { toFun := v
      map_add' x y := K.injective D (by rw [hv, map_add, map_add, map_add, hv, hv])
      map_smul' b x := K.injective D (by
        change resCh D K.base (v (b • x)) = resCh D K.base (b • v x)
        rw [hv, resCh_smul, resCh_smul, map_smul, hv]) }
  refine ⟨ModuleCat.ofHom w, ?_⟩
  intro Z l f x
  obtain ⟨g,rfl⟩ := K.factor l f
  change resCh D (K.base ≫ g) (v x) = _
  rw [← resCh_comp, hv, transportCh_comp, resCh_comp, indep (K.leg ≫ g) l]

private theorem global_morphism (H : ∀ X, Nonempty (FrameCover L X))
    (u : chValue C L ⟶ chValue D L)
    (indep : ∀ {Z : ChTest p R} (l r : L ⟶ Z), transportCh l u = transportCh r u) :
    ∃ v : C ⟶ D, v.hom.app (op (op L)) = u := by
  let K (X) := Classical.choice (H X)
  choose v hv using fun X => local_morphism (K X) u indep
  have natural {X Y : ChTest p R} (f : X ⟶ Y) (x : chValue C X) :
      v Y (resCh C f x) = resCh D f (v X x) := by
    apply (K Y).injective D
    rw [hv Y (K Y).leg, resCh_comp, resCh_comp, hv X (K Y).leg]
  refine ⟨⟨⟨fun X => v X.unop.unop, ?_⟩⟩, ?_⟩
  · intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact natural f.unop.unop
  change v L = u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := hv L (𝟙 L) (𝟙 L) x
  rw [resCh_id, transportCh_res, resCh_id] at h
  exact h

private theorem unique_morphism (H : ∀ X, Nonempty (FrameCover L X)) (v w : C ⟶ D)
    (he : v.hom.app (op (op L)) = w.hom.app (op (op L))) : v = w := by
  let app (g : C ⟶ D) (X : ChTest p R) : chValue C X ⟶ chValue D X := g.hom.app (op (op X))
  have hn (g : C ⟶ D) {X Y : ChTest p R} (f : X ⟶ Y) (x : chValue C X) :
      app g Y (resCh C f x) = resCh D f (app g X x) :=
    PresheafOfModules.naturality_apply g.hom f.op.op x
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  let T := X.unop.unop
  obtain ⟨K⟩ := H T
  have hY : app v K.Y = app w K.Y := by
    rw [← transportCh_unique K.leg (app v L) _ (hn v K.leg),
      ← transportCh_unique K.leg (app w L) _ (hn w K.leg)]
    exact congrArg (transportCh K.leg) he
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change app v T x = app w T x
  apply K.injective D
  exact (hn v K.base x).symm.trans ((congrArg (fun z => z (resCh C K.base x)) hY).trans (hn w K.base x))

variable {a : Lift p F}

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111. A map between the two
evaluations respects the stratifications if it intertwines the comparison
isomorphisms on the double envelope of the lift. -/
@[expose] def ChIntertwines (P : ChMixed a a) (u : chValue C a.chTest ⟶ chValue D a.chTest) : Prop :=
  (extendScalars χ(P.right)).map u ≫ (chMixedIso D P).hom =
    (chMixedIso C P).hom ≫ (extendScalars χ(P.left)).map u

private theorem intertwines_iff (P : ChMixed a a) (u : chValue C a.chTest ⟶ chValue D a.chTest) :
    ChIntertwines P u ↔ transportCh P.left u = transportCh P.right u := by
  change (extendScalars χ(P.right)).map u ≫ (bc D P.right).hom ≫ (bc D P.left).inv =
    ((bc C P.right).hom ≫ (bc C P.left).inv) ≫ (extendScalars χ(P.left)).map u ↔ _
  rw [← cancel_epi (bc C P.right).inv, ← cancel_mono (bc D P.left).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, transportCh]
  exact eq_comm

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. A crystal map evaluates to
a morphism of stratifications on the repeated lift. -/
@[expose] def chEvalHom (P : ChMixed a a) (v : C ⟶ D) :
    {u : chValue C a.chTest ⟶ chValue D a.chTest // ChIntertwines P u} :=
  ⟨v.hom.app (op (op a.chTest)), by
    apply (intertwines_iff P _).mpr
    have h (l : a.chTest ⟶ P.T) : transportCh l (v.hom.app (op (op a.chTest))) =
        v.hom.app (op (op P.T)) :=
      transportCh_unique l _ _ (PresheafOfModules.naturality_apply v.hom l.op.op)
    exact (h P.left).trans (h P.right).symm⟩

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111, Ch Theorem 1.3.3.
Given the general relative envelopes, evaluation at one lift is fully
faithful into stratified modules. Compatibility is imposed on just the
single double envelope. No family of maps on other tests is required. -/
theorem chEvalHom_bijective (H : HasChEnvelopes p F) (P : ChMixed a a) (C D : ChCrystal p R) :
    Function.Bijective (chEvalHom P (C := C) (D := D)) := by
  have K := frame_cover a H
  constructor
  · intro v w h
    exact unique_morphism K v w (congrArg Subtype.val h)
  rintro ⟨u,hu⟩
  obtain ⟨v,hv⟩ := global_morphism K u
    (transportCh_independent P u ((intertwines_iff P u).mp hu))
  exact ⟨v, Subtype.ext hv⟩

end Descent

section Evaluation
variable {a : Lift p F} {C D : ChCrystal p R}

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. The comparison on the
double determines compatibility with all Jackson operators. This implication
only needs the double, independently of general relative envelopes. -/
theorem ChIntertwines.horizontal {P : ChMixed a a}
    {u : chValue C a.chTest ⟶ chValue D a.chTest} (hu : ChIntertwines P u)
    (E : ChOperators C a) (E' : ChOperators D a) (i : Fin d) (v : chValue C a.chTest) :
    u (E.D i v) = E'.D i (u v) := by
  have h : transportCh (a.chDilation i) u = u := by
    rw [transportCh_independent P u ((intertwines_iff P u).mp hu) _ (𝟙 a.chTest)]
    apply transportCh_unique
    intro x
    rw [resCh_id, resCh_id]
  have he := transportCh_res (a.chDilation i) u v
  rw [h] at he
  have ha (M : ChCrystal p R) (G : ChOperators M a) (x : chValue M a.chTest) :
      resCh M (a.chDilation i) x = x + (a.chart PowerSeries.X *
        a.chart (PowerSeries.C (algebraMap R Rp(p,R) (F.x (MvPolynomial.X i))))) • G.D i x :=
    G.action i x
  rw [ha C E, ha D E', map_add, map_smul] at he
  have : Module.Projective B(a.T) (chValue D a.chTest) := (D.property.2 (op (op a.chTest))).2
  obtain ⟨_,hr,_⟩ := unit_quotient a i
  exact (Module.Flat.isSMulRegular_of_isRegular hr) (add_left_cancel he)

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. The finite projective module
and double-envelope identification retained by evaluation. For full
faithfulness it suffices to keep the comparison without imposing additional
cocycle equations on objects of the target category. -/
structure ChFrameModule (P : ChMixed a a) where
  /-- The value at the chosen lift. -/
  M : ModuleCat.{0} B(a.T)
  /-- The value is finitely generated. -/
  finite : Module.Finite B(a.T) M
  /-- The value is projective. -/
  projective : Module.Projective B(a.T) M
  /-- The comparison runs from the right pullback to the left. -/
  comparison : (extendScalars χ(P.right)).obj M ≅ (extendScalars χ(P.left)).obj M

/-- Maps of evaluated modules intertwine their two pullbacks. -/
instance instCategoryChFrameModule (P : ChMixed a a) : Category (ChFrameModule P) where
  Hom X Y := {u : X.M ⟶ Y.M //
    (extendScalars χ(P.right)).map u ≫ Y.comparison.hom =
      X.comparison.hom ≫ (extendScalars χ(P.left)).map u}
  id X := ⟨𝟙 X.M, by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.val ≫ g.val, by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      g.property, ← Category.assoc, f.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g k := Subtype.ext (Category.assoc f.val g.val k.val)

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111. Evaluate on the given
lift and use the cartesian restrictions along the two coproduct legs. -/
@[expose] def chEvaluation (P : ChMixed a a) : ChCrystal p R ⥤ ChFrameModule P where
  obj C := ⟨chValue C a.chTest, (C.property.2 (op (op a.chTest))).1,
    (C.property.2 (op (op a.chTest))).2, chMixedIso C P⟩
  map v := chEvalHom P v
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. Full faithfulness of
evaluation, conditional on Ch's general-base envelope construction. -/
def chEvaluationFullyFaithful (H : HasChEnvelopes p F) (P : ChMixed a a) :
    (chEvaluation P).FullyFaithful where
  preimage {C D} u := ((chEvalHom_bijective H P C D).surjective u).choose
  map_preimage {C D} u := ((chEvalHom_bijective H P C D).surjective u).choose_spec
  preimage_map {C D} v := (chEvalHom_bijective H P C D).injective
    (((chEvalHom_bijective H P C D).surjective (chEvalHom P v)).choose_spec)

end Evaluation

end Masullo.ADII.Scholze.PComplete.Ch

-- Enable dot notation on associations from the larger pointed site.
namespace Masullo.ADII.Scholze.PComplete.Associated
export Masullo.ADII.Scholze.PComplete.Ch.Associated (toCh)
end Masullo.ADII.Scholze.PComplete.Associated
