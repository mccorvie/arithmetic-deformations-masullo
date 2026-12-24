module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Contraction
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Weights_Imports

/-!
# Fractional Kummer coordinates

Paper: BMS §9. The difference of a reduced fractional character and 1
divides μ. This yields a contraction on each such weight. These calculations
on individual weights do not presume a decomposition of the full completion.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1

section Characters

/-- The character value [ε^(1/p^m)] on a chosen generator. -/
@[expose] public def fractionalCharacter (m : ℕ) : W₀ :=
  WittVector.teichmuller q ((frobeniusEquiv (PreTilt O q) q).symm^[m] c.ε)

public theorem fractionalCharacter_pow (m : ℕ) :
    fractionalCharacter c m ^ (q^m) = WittVector.teichmuller q c.ε := by
  rw [fractionalCharacter, ← map_pow]
  apply congrArg
  induction m with
  | zero => rw [pow_zero, pow_one, Function.iterate_zero_apply]
  | succ m ih =>
    rw [pow_succ', pow_mul, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p, ih]

private theorem geom_unit {R : Type} [CommRing R] [CharP R p.val] (x : R)
    (m a : ℕ) (hx : x ^ (q^m) = 1) (ha : ¬q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, x^j) := by
  rw [← isUnit_pow_iff (pow_ne_zero m hp.out.ne_zero), ← iterateFrobenius_def, map_sum]
  have e : iterateFrobenius R q m x = 1 := hx
  simp only [map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact (CharP.isUnit_natCast_iff hp.out).mpr ha

private theorem geom_character (m a : ℕ) (ha : ¬q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, fractionalCharacter c m ^ j) := by
  rw [WittVector.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
  apply isUnit_of_map_unit (PreTilt.coeff 0)
  simp only [map_sum, map_pow]
  apply geom_unit (p := p) _ m a _ ha
  rw [← map_pow, ← map_pow, fractionalCharacter_pow, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, ← PreTilt.mk_untilt_eq_coeff_zero, c.roots.1, map_one]

/-- For a numerator prime to p the eigenvalue difference divides μ. -/
public theorem fractionalCharacter_dvd (m a : ℕ) (ha : ¬q ∣ a) :
    fractionalCharacter c m ^ a - 1 ∣ μ := by
  rw [← geom_sum_mul, (geom_character c m a ha).mul_left_dvd]
  exact (sub_one_dvd_pow_sub_one (fractionalCharacter c m) (q^m)).trans
    (dvd_of_eq (by rw [fractionalCharacter_pow]))

/-- The cyclotomic quotient μ / φ⁻¹(μ), written without division. -/
@[expose] public def cyclotomicQuotient : W₀ :=
  ∑ j ∈ Finset.range q, fractionalCharacter c 1 ^ j

public theorem cyclotomicQuotient_mul :
    cyclotomicQuotient c * (fractionalCharacter c 1 - 1) = μ := by
  rw [cyclotomicQuotient, geom_sum_mul]
  simpa only [pow_one] using congrArg (· - 1) (fractionalCharacter_pow c 1)

/-- For a genuinely fractional exponent the difference even divides φ⁻¹(μ). -/
public theorem fractionalCharacter_dvd_first (m a : ℕ) (ha : ¬q ∣ a) :
    fractionalCharacter c (m+1) ^ a - 1 ∣ fractionalCharacter c 1 - 1 := by
  have e : fractionalCharacter c (m+1) ^ (q^m) = fractionalCharacter c 1 := by
    rw [fractionalCharacter, fractionalCharacter, ← map_pow]
    apply congrArg
    induction m with
    | zero => rw [pow_zero, pow_one]
    | succ m ih =>
      rw [pow_succ', pow_mul, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p, ih]
  rw [← geom_sum_mul, (geom_character c _ a ha).mul_left_dvd, ← e]
  exact sub_one_dvd_pow_sub_one _ _

end Characters

section Twists

variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

/-- Paper: BMS §9. On a fractional twist of integral coefficients the
difference operator is injective and its image contains φ⁻¹(μ)M.
Here the original generator on M is 1 + μδ. The adic inverse of the
perturbation of the identity implements the successive approximation. -/
public theorem fractionalTwist_division (I : Ideal W₀) [IsAdicComplete I M]
    (hI : cyclotomicQuotient c ∈ I) (hr : IsSMulRegular M (μ))
    (m a : ℕ) (ha : ¬q ∣ a) (δ : Module.End W₀ M) (D : Module.End W₀ M)
    (hD : ∀ x, D x = fractionalCharacter c (m+1) ^ a • (x + (μ) • δ x) - x) :
    Function.Injective D ∧ ∀ x, ∃ y, D y = (fractionalCharacter c 1 - 1) • x := by
  let χ := fractionalCharacter c (m+1) ^ a
  let ξ := cyclotomicQuotient c
  obtain ⟨u,hu⟩ := fractionalCharacter_dvd_first c m a ha
  change fractionalCharacter c 1 - 1 = (χ - 1) * u at hu
  have hμ : (μ) = ξ * ((χ - 1) * u) := by rw [← hu, cyclotomicQuotient_mul]
  let T : Module.End W₀ M := LinearMap.id + ξ • ((u * χ) • δ)
  have hi : TauCeti.IsDerivedComplete I M := TauCeti.IsDerivedComplete.of_isAdicComplete
  have hT : Function.Bijective T :=
    hi.bijective_add_smul hI (u := LinearMap.id) Function.bijective_id _
  have e (x : M) : D x = (χ - 1) • T x := by
    change D x = (χ - 1) • (x + ξ • ((u * χ) • δ x))
    rw [hD, smul_add, smul_add, sub_smul χ 1 x, one_smul, smul_smul, smul_smul, smul_smul]
    have eq : χ * (μ) = (χ - 1) * ξ * (u * χ) := by rw [hμ]; ring
    change χ • x + (χ * (μ)) • δ x - x = _
    rw [eq]
    abel
  constructor
  · intro x y h
    apply hT.1
    apply hr
    dsimp only
    rw [hμ, mul_comm (χ - 1), mul_smul, mul_smul, mul_smul, mul_smul, ← e, ← e, h]
  · intro x
    obtain ⟨y,hy⟩ := hT.2 (u • x)
    exact ⟨y, by rw [e, hy, smul_smul, ← hu]⟩

/-- All-degree acyclicity for a fractional twist of an integral action.
Only one slot needs to admit the expression 1 + μδ before twisting. -/
public theorem fractionalTwist_acyclic (I : Ideal W₀) [IsAdicComplete I M]
    (hI : cyclotomicQuotient c ∈ I) (hr : IsSMulRegular M (μ))
    (m a : ℕ) (ha : ¬q ∣ a) (δ : Module.End W₀ M)
    {r : ℕ} (D : Fin r → Module.End W₀ M) (hc : ∀ i j, Function.Commute (D i) (D j))
    (t : Fin r) (hD : ∀ x, D t x = fractionalCharacter c (m+1) ^ a • (x + (μ) • δ x) - x) :
    ((Masullo.ADI.Scholze.leta (μ)).obj
      ((koszul D hc).extend ComplexShape.embeddingUpNat)).Acyclic := by
  obtain ⟨hi,hd⟩ := fractionalTwist_division c I hI hr m a ha δ (D t) hD
  apply koszul_decalage_acyclic D hc t hi
  intro x
  obtain ⟨y,hy⟩ := hd (cyclotomicQuotient c • x)
  exact ⟨y, by rw [hy, smul_smul, mul_comm, cyclotomicQuotient_mul]⟩

end Twists

section Coordinates

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "π" => periodMap q (towerBase c b U)

private def shiftRoot (i : Fin d) (m : ℕ) : PreTilt T q :=
  PreTilt.ofRoots (fun n => towerRoot c b U i (m+n)) (fun n => towerRoot_pow c b U i (m+n))

/-- The Teichmüller monomial with exponent 1/p^m in the chosen coordinate. -/
public def fractionalCoordinate (i : Fin d) (m : ℕ) : W :=
  WittVector.teichmuller q (shiftRoot c b U i m)

public theorem fractionalCoordinate_theta (i : Fin d) (m : ℕ) :
    WittVector.fontaineTheta T q (fractionalCoordinate c b U i m) = towerRoot c b U i m := by
  rw [fractionalCoordinate, WittVector.fontaineTheta_teichmuller, shiftRoot, PreTilt.untilt_ofRoots, add_zero]

private theorem action_map (g : gamma q d O) :
    wittAction c b U g =
      WittVector.map (PreTilt.map q (completedAction c b U g).toAlgHom.toRingHom) := by
  refine RingHom.ext fun x => WittVector.ext fun i => PreTilt.ext fun j => ?_
  rw [wittAction_coeff, WittVector.map_coeff, PreTilt.coeff_map]

private theorem shiftRoot_action (i j : Fin d) (m : ℕ) :
    PreTilt.map q (completedAction c b U (direction c d j)).toAlgHom.toRingHom
        (shiftRoot c b U i m) =
      if i = j then PreTilt.map q (towerBase c b U)
        ((frobeniusEquiv (PreTilt O q) q).symm^[m] c.ε) * shiftRoot c b U i m
      else shiftRoot c b U i m := by
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, shiftRoot, PreTilt.coeff_ofRoots, ModP.map_mk]
  change Ideal.Quotient.mk _ (completedAction c b U (direction c d j)
    (towerRoot c b U i (m+n))) = _
  rw [towerRoot_action, direction_apply]
  split
  · rw [map_mul, map_mul, PreTilt.coeff_map, PreTilt.coeff_ofRoots,
      PreTilt.coeff_iterate_frobeniusEquiv_symm, add_comm n m,
      PreTilt.coeff_eq_mk_untilt_iterate, ModP.map_mk, root_val]
  · rw [PreTilt.coeff_ofRoots]
    simp only [Subgroup.coe_one, Units.val_one, map_one, one_mul]

/-- Paper: BMS §9. The action on the fractional coordinate itself. -/
public theorem fractionalCoordinate_action (i j : Fin d) (m : ℕ) :
    wittAction c b U (direction c d j) (fractionalCoordinate c b U i m) =
      if i = j then π (fractionalCharacter c m) * fractionalCoordinate c b U i m
      else fractionalCoordinate c b U i m := by
  rw [action_map, fractionalCoordinate, WittVector.map_teichmuller, shiftRoot_action,
    fractionalCharacter, periodMap_teich]
  split
  · rw [map_mul]
  · rfl

/-- The difference on the monomial of exponent a/p^m. -/
public theorem fractionalCoordinate_diff (i : Fin d) (m a : ℕ) :
    towerDiff c b U i (fractionalCoordinate c b U i m ^ a) =
      π (fractionalCharacter c m ^ a - 1) * fractionalCoordinate c b U i m ^ a := by
  rw [towerDiff_apply, map_pow, fractionalCoordinate_action, ite_eq_left rfl, mul_pow, map_sub,
    map_pow, map_one, sub_mul, one_mul]

/-- The μ multiple of the fractional monomial is a difference in the
actual completed Witt ring. -/
public theorem fractionalCoordinate_boundary (i : Fin d) (m a : ℕ) (ha : ¬q ∣ a) :
    ∃ x, towerDiff c b U i x = π (μ) * fractionalCoordinate c b U i m ^ a := by
  obtain ⟨y,hy⟩ := fractionalCharacter_dvd c m a ha
  let g := direction c d i
  have hfix : wittAction c b U g (π y) = π y := by
    have h : (completedAction c b U g).toAlgHom.toRingHom.comp (towerBase c b U) =
        towerBase c b U := RingHom.ext (towerBase_fixed c b U g)
    have e : wittAction c b U g =
        periodMap q (completedAction c b U g).toAlgHom.toRingHom := by
      apply WittVector.ringHom_ext_teichmuller
      intro z
      rw [action_map, WittVector.map_teichmuller, periodMap_teich]
    rw [e, ← RingHom.comp_apply, ← periodMap_comp, h]
  refine ⟨π y * fractionalCoordinate c b U i m ^ a, ?_⟩
  rw [towerDiff_apply, map_mul, hfix, ← mul_sub, ← towerDiff_apply,
    fractionalCoordinate_diff, hy, map_mul, mul_comm _ (π y), mul_assoc]

end Coordinates

section WeightSpace

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] {r : ℕ}
  (D : Fin r → Module.End k M) (t : Fin r) (χ : k)

/-- The eigenspace for a single generator difference. Other directions
are unrestricted, including the integral directions. -/
@[expose] public def differenceWeight : Submodule k M :=
  LinearMap.ker (D t - χ • LinearMap.id)

public theorem mem_differenceWeight (x : M) :
    x ∈ differenceWeight D t χ ↔ D t x = χ • x := by
  rw [differenceWeight, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

private def restrictWeight (hc : ∀ i j, Function.Commute (D i) (D j)) (j : Fin r) :
    Module.End k (differenceWeight D t χ) :=
  (D j).restrict (by
    intro x hx
    rw [mem_differenceWeight] at hx ⊢
    rw [hc t j x, hx, map_smul])

private theorem restrict_commute (hc : ∀ i j, Function.Commute (D i) (D j)) (i j : Fin r) :
    Function.Commute (restrictWeight D t χ hc i) (restrictWeight D t χ hc j) :=
  fun x => Subtype.ext (hc i j x.val)

/-- Koszul complex on the submodule of a single weight. -/
public def weightKoszul (hc : ∀ i j, Function.Commute (D i) (D j)) :
    CochainComplex (ModuleCat k) ℕ :=
  koszul (restrictWeight D t χ hc) (restrict_commute D t χ hc)

/-- Inclusion on coefficients in every exterior degree. -/
public def weightInclusion (hc : ∀ i j, Function.Commute (D i) (D j)) :
    weightKoszul D t χ hc ⟶ koszul D hc :=
  koszulMap (restrict_commute D t χ hc) hc (differenceWeight D t χ).subtype (fun _ _ => rfl)

/-- A weight with eigenvalue difference dividing the regular scalar μ
vanishes after derived décalage. -/
public theorem weightKoszul_acyclic (hc : ∀ i j, Function.Commute (D i) (D j))
    (u₀ : k) (hr : IsSMulRegular M u₀) (hd : χ ∣ u₀) :
    ((Masullo.ADI.Scholze.leta u₀).obj
      ((weightKoszul D t χ hc).extend ComplexShape.embeddingUpNat)).Acyclic := by
  obtain ⟨u,hu⟩ := hd
  let G := restrictWeight D t χ hc
  have e (x : differenceWeight D t χ) : G t x = χ • x :=
    Subtype.ext ((mem_differenceWeight D t χ x.val).mp x.property)
  apply koszul_decalage_acyclic G (restrict_commute D t χ hc) t _ u₀
  · intro x
    exact ⟨u • x, by rw [e, smul_smul, ← hu]⟩
  · intro x y h
    rw [e, e] at h
    apply Subtype.ext
    apply hr
    dsimp only
    rw [hu, mul_comm, mul_smul, mul_smul]
    exact congrArg (u • ·) (congrArg Subtype.val h)

end WeightSpace

section TowerWeight

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "W" => WittVector q (PreTilt (Completed c b U) q)

/-- Membership of the concrete monomial, using the defining scalar equation. -/
public theorem fractionalCoordinate_mem_weight
    (h : towerScalars c b U = periodMap q (towerBase c b U))
    (i : Fin d) (m a : ℕ) :
    letI := (towerScalars c b U).toAlgebra
    fractionalCoordinate c b U i m ^ a ∈
      differenceWeight (towerDiff c b U) i (fractionalCharacter c m ^ a - 1) := by
  let := (towerScalars c b U).toAlgebra
  rw [mem_differenceWeight, fractionalCoordinate_diff, ← h]
  rfl

/-- Paper: BMS §9. Derived décalage kills the entire eigenspace in a
fractional direction, with all remaining directions present. -/
public theorem towerWeight_acyclic [PeriodPair c] (i : Fin d) (m a : ℕ) (ha : ¬q ∣ a) :
    letI := (towerScalars c b U).toAlgebra
    ((decalage (.period c)).obj
      (weightKoszul (k := W₀) (towerDiff c b U) i (fractionalCharacter c m ^ a - 1)
        (towerDiff_commute c b U))).Acyclic := by
  let := (towerScalars c b U).toAlgebra
  have hr : IsSMulRegular W (μ) :=
    (isRegular_iff_mem_nonZeroDivisors.mpr (towerMu_regular c b U)).left
  exact weightKoszul_acyclic (towerDiff c b U) i _ (towerDiff_commute c b U) (μ) hr
    (fractionalCharacter_dvd c m a ha)

end TowerWeight

section CompletedSum

open Filter

variable {k : Type} [CommRing k] (I : Ideal k) (ι M : Type) [AddCommGroup M] [Module k M]

/-- Families tending to zero in the I-adic topology. These are the
restricted series for a completed direct sum of copies of M. -/
@[expose] public def adicRestrictedSum : Submodule k (ι → M) where
  carrier := {x | ∀ n : ℕ, ∀ᶠ i in cofinite, x i ∈ I^n • (⊤ : Submodule k M)}
  zero_mem' n := Eventually.of_forall fun _ => Submodule.zero_mem _
  add_mem' {x y} hx hy n := by
    filter_upwards [hx n, hy n] with i hi hj
    exact Submodule.add_mem _ hi hj
  smul_mem' a x hx n := by
    filter_upwards [hx n] with i hi
    exact Submodule.smul_mem _ a hi

private theorem divide_linear (D : Module.End k M) (hi : Function.Injective D)
    (v : k) (hd : ∀ x, ∃ y, D y = v • x) :
    ∃ H : Module.End k M, ∀ x, D (H x) = v • x := by
  choose f hf using hd
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },hf⟩
  · intro x y
    apply hi
    rw [map_add, hf, hf, hf, smul_add]
  · intro r x
    apply hi
    rw [map_smul, hf, hf, RingHom.id_apply, smul_comm]

private theorem restricted_division (v : k) (d : ι → Module.End k M)
    (h : ∀ i, Function.Injective (d i) ∧ ∀ x, ∃ y, d i y = v • x)
    (D : Module.End k (adicRestrictedSum I ι M)) (hD : ∀ x i, (D x).val i = d i (x.val i)) :
    Function.Injective D ∧ ∀ x, ∃ y, D y = v • x := by
  constructor
  · intro x y e
    apply Subtype.ext
    funext i
    apply (h i).1
    rw [← hD, ← hD, e]
  · choose H hH using fun i => divide_linear M (d i) (h i).1 v (h i).2
    intro x
    have hs : (fun i => H i (x.val i)) ∈ adicRestrictedSum I ι M := by
      intro n
      filter_upwards [x.property n] with i hi
      change H i (x.val i) ∈ I^n • (⊤ : Submodule k M)
      refine Submodule.smul_induction_on hi ?_ ?_
      · intro a ha z _
        rw [map_smul]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
    refine ⟨⟨_,hs⟩, Subtype.ext (funext fun i => ?_)⟩
    rw [hD]
    exact hH i (x.val i)

end CompletedSum

section CompletedTwists

variable (ι M : Type) [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

/-- Paper: BMS §9. Division on a whole completed family with a fixed
fractional slot. The denominators and numerators can vary freely among
the terms of a restricted series. Linearity of the inverses on the image
of φ⁻¹(μ) preserves every power of I uniformly. -/
public theorem restrictedTwist_division (I : Ideal W₀) [IsAdicComplete I M]
    (hI : cyclotomicQuotient c ∈ I) (hr : IsSMulRegular M (μ))
    (m a : ι → ℕ) (ha : ∀ i, ¬q ∣ a i) (δ : ι → Module.End W₀ M)
    (D : Module.End W₀ (adicRestrictedSum I ι M))
    (hD : ∀ x i, (D x).val i =
      fractionalCharacter c (m i+1) ^ a i • (x.val i + (μ) • δ i (x.val i)) - x.val i) :
    Function.Injective D ∧ ∀ x, ∃ y, D y = (μ) • x := by
  let d (i : ι) : Module.End W₀ M := fractionalCharacter c (m i+1) ^ a i •
    (LinearMap.id + (μ) • δ i) - LinearMap.id
  have h i := fractionalTwist_division c I hI hr (m i) (a i) (ha i) (δ i) (d i) (fun _ => rfl)
  obtain ⟨hinj,hdiv⟩ := restricted_division I ι M _ d h D hD
  refine ⟨hinj, fun x => ?_⟩
  obtain ⟨y,hy⟩ := hdiv (cyclotomicQuotient c • x)
  exact ⟨y, by rw [hy, smul_smul, mul_comm, cyclotomicQuotient_mul]⟩

/-- The completed nonintegral block for one slot disappears after Lη. -/
public theorem restrictedTwist_acyclic (I : Ideal W₀) [IsAdicComplete I M]
    (hI : cyclotomicQuotient c ∈ I) (hr : IsSMulRegular M (μ))
    (m a : ι → ℕ) (ha : ∀ i, ¬q ∣ a i) (δ : ι → Module.End W₀ M)
    {r : ℕ} (D : Fin r → Module.End W₀ (adicRestrictedSum I ι M))
    (hc : ∀ i j, Function.Commute (D i) (D j)) (t : Fin r)
    (hD : ∀ x i, (D t x).val i =
      fractionalCharacter c (m i+1) ^ a i • (x.val i + (μ) • δ i (x.val i)) - x.val i) :
    ((Masullo.ADI.Scholze.leta (μ)).obj
      ((koszul D hc).extend ComplexShape.embeddingUpNat)).Acyclic := by
  obtain ⟨hi,hd⟩ := restrictedTwist_division c ι M I hI hr m a ha δ (D t) hD
  exact koszul_decalage_acyclic D hc t hi (μ) hd

end CompletedTwists

section IntegralComparison

variable [PeriodPair c] {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]
  (M : Type) [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

local notation "W" => WittVector q (PreTilt (Completed c b U) q)
local notation "B" I:max ι:max t:max => adicRestrictedSum I (ι t) M

/-- Paper: BMS §9, the integral inclusion given the equivariant
restricted-series expansion. Here M is the integral coefficient module,
E its generator differences, and the families indexed by ι t are grouped
by their first nonintegral coordinate. The expansion and its compatibility
with the action are explicit hypotheses on the chart. -/
public theorem towerIntegral_quasiIso
    (I : Ideal W₀) [IsAdicComplete I M] (hI : cyclotomicQuotient c ∈ I)
    (hr : IsSMulRegular M (μ))
    (E : Fin d → Module.End W₀ M) (he : ∀ i j, Function.Commute (E i) (E j))
    (δ : Fin d → Module.End W₀ M) (hδ : ∀ i x, E i x = (μ) • δ i x)
    (ι : Fin d → Type) (m a : ∀ t, ι t → ℕ) (ha : ∀ t i, ¬q ∣ a t i)
    (F : ∀ t, Fin d → Module.End W₀ (B I ι t)) (hcF : ∀ t i j, Function.Commute (F t i) (F t j))
    (hF : ∀ t x i, (F t t x).val i =
      fractionalCharacter c (m t i+1) ^ a t i • (x.val i + E t (x.val i)) - x.val i) :
    letI := (towerScalars c b U).toAlgebra
    ∀ (f : M →ₗ[W₀] W) (hf : ∀ i x, f (E i x) = towerDiff c b U i (f x))
      (P : W →ₗ[W₀] M) (_ : ∀ i x, P (towerDiff c b U i x) = E i (P x))
      (u : ∀ t, W →ₗ[W₀] (B I ι t)) (v : ∀ t, (B I ι t) →ₗ[W₀] W),
      (∀ t i x, u t (towerDiff c b U i x) = F t i (u t x)) →
      (∀ t i x, v t (F t i x) = towerDiff c b U i (v t x)) →
      (∀ x, P (f x) = x) → (∀ x, f (P x) + ∑ t, v t (u t x) = x) →
      QuasiIso ((decalage (.period c)).map
        (show koszul E he ⟶ towerKoszul c b U from
          koszulMap he (towerDiff_commute c b U) f hf)) := by
  let := (towerScalars c b U).toAlgebra
  intro f hf P hP u v hu hv hpf hs
  have h t := restrictedTwist_division c (ι t) M I hI hr (m t) (a t) (ha t)
    (fun _ => δ t) (F t t) (fun x i => by rw [hF, hδ])
  exact koszul_split_quasiIso (μ) (towerDiff_commute c b U) he f hf P hP
    (fun t => B I ι t) F hcF u v hu hv hpf hs (fun t => (h t).1) (fun t => (h t).2)

end IntegralComparison

end Masullo.Foundations.PrismaticSite.AOmega
