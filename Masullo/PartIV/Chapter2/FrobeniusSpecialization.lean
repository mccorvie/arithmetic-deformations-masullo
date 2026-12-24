module

public import Masullo.PartIV.Chapter2.HodgeFiltrationSpecialization
import Masullo.PartIV.Chapter2.FrobeniusSpecialization_Imports

/-! Complete IV.2.7.3, pp. 434–435. Use the integral model of the one-leg
shtuka at x_C [SW2, Definitions 11.4.1 and 11.4.3]. A further pullback
by ordinary Frobenius moves the parameter to φ_p(ξ) [SW2, 14.1.1 (5)]. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

local notation "loc[" A "," z "]" => algebraMap A (Localization.Away z)

/-- Paper: Complete IV.2.7.3, p. 434. Finite free module with a linearized
Frobenius off the leg. The source is scalar extension along loc ∘ σ.
For ordinary periods this is a Breuil–Kisin–Fargues module at x_C. -/
structure LinearizedFrobenius {A : Type*} [CommRing A] (σ : A →+* A) (z : A)
    (M : Type*) [AddCommGroup M] [Module A M] (r : ℕ) where
  basis : Module.Basis (Fin r) A M
  linear : PullbackModule (loc[A,z].comp σ) M ≃ₗ[Localization.Away z]
    PullbackModule loc[A,z] M

section
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {z : A} {f : A →+* Localization.Away z}

private theorem pullback_raise_denominator (hf : ∀ a : A, ∃ b : A, f b = loc[A,z] a) {n k : ℕ}
    (hn : n ≤ k) {x : PullbackModule f N} {y : N}
    (h : loc[A,z] z ^ n • x = PullbackModule.tmul f 1 y) :
    ∃ y' : N, loc[A,z] z ^ k • x = PullbackModule.tmul f 1 y' := by
  obtain ⟨a, ha⟩ := hf (z ^ (k - n))
  refine ⟨a • y, ?_⟩
  rw [← Nat.sub_add_cancel hn, pow_add, mul_smul, h, PullbackModule.smul_tmul,
    PullbackModule.tmul_smul, mul_one, one_mul, ha, map_pow]

private theorem pullback_clear_denominator (hf : ∀ a : A, ∃ b : A, f b = loc[A,z] a)
    (x : PullbackModule f N) :
    ∃ (n : ℕ) (y : N), loc[A,z] z ^ n • x = PullbackModule.tmul f 1 y := by
  induction x using PullbackModule.inductionOn with
  | tmul s y =>
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj z s
    obtain ⟨b, hb⟩ := hf a
    refine ⟨n, b • y, ?_⟩
    rw [PullbackModule.smul_tmul, mul_comm, ha, PullbackModule.tmul_smul,
      one_mul, hb]
  | add x y hx hy =>
    obtain ⟨m, a, ha⟩ := hx
    obtain ⟨n, b, hb⟩ := hy
    obtain ⟨a', ha'⟩ := pullback_raise_denominator hf (le_max_left m n) ha
    obtain ⟨b', hb'⟩ := pullback_raise_denominator hf (le_max_right m n) hb
    exact ⟨max m n, a' + b', by rw [smul_add, ha', hb', PullbackModule.tmul_add]⟩

private theorem pullback_clear_basis {r : ℕ} {g : A →+* Localization.Away z}
    (hf : ∀ a : A, ∃ b : A, f b = loc[A,z] a) (hg : ∀ a : A, ∃ b : A, f b = g a) (e : Module.Basis (Fin r) A M)
    (T : M →ₛₗ[g] PullbackModule f N) :
    ∃ k : ℕ, ∀ x : M, ∃ y : N, loc[A,z] z ^ k • T x =
      PullbackModule.tmul f 1 y := by
  classical
  choose n y h using fun i => pullback_clear_denominator hf (T (e i))
  refine ⟨Finset.univ.sup n, ?_⟩
  intro x
  choose b hb using fun i => pullback_raise_denominator hf
    (Finset.le_sup (f := n) (Finset.mem_univ i)) (h i)
  choose a ha using fun i => hg (e.repr x i)
  refine ⟨∑ i, a i • b i, ?_⟩
  let base := PullbackModule.toBase f N
  have hterm (i : Fin r) :
      loc[A,z] z ^ (Finset.univ.sup n) • T (e.repr x i • e i) = base (a i • b i) := by
    rw [T.map_smulₛₗ, smul_comm, hb, base.map_smulₛₗ, ha, PullbackModule.toBase_apply]
  calc
    _ = loc[A,z] z ^ (Finset.univ.sup n) • T (∑ i, e.repr x i • e i) := by
      rw [e.sum_repr]
    _ = ∑ i, base (a i • b i) := by rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
    _ = base (∑ i, a i • b i) := (map_sum base _ _).symm
    _ = _ := PullbackModule.toBase_apply _ _

end

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. Both directions have bounded
poles. A single exponent clears the images of all integral generators.
Surjectivity (automatic for the two Witt automorphisms) allows a cleared
element of the pullback to be written as a single tensor 1 ⊗ y.
Deviation: Uses the accepted stand-in `LinearizedFrobenius` (`Masullo.PartIV.Shtukas.LinearizedFrobenius`, Ruling C) axiomatizing the linearized Frobenius datum on the Fargues–Fontaine curve rather than constructing it from vector bundles on `X_FF` natively. -/
theorem LinearizedFrobenius.bounded {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {σ : A →+* A} {z : A} {r : ℕ} (B : LinearizedFrobenius σ z M r)
    (hs : Function.Surjective σ) :
    ∃ n : ℕ, ∀ x : M,
      (∃ y : M, loc[A,z] z ^ n • B.linear (PullbackModule.tmul (loc[A,z].comp σ) 1 x) =
        PullbackModule.tmul loc[A,z] 1 y) ∧
      (∃ y : M, loc[A,z] z ^ n • B.linear.symm (PullbackModule.tmul loc[A,z] 1 x) =
        PullbackModule.tmul (loc[A,z].comp σ) 1 y) := by
  let T := B.linear.toLinearMap.comp (PullbackModule.toBase (loc[A,z].comp σ) M)
  let T' := B.linear.symm.toLinearMap.comp (PullbackModule.toBase loc[A,z] M)
  have hloc (x : A) : ∃ y : A, loc[A,z] y = loc[A,z] x := ⟨x, rfl⟩
  have hσ (x : A) : ∃ y : A, (loc[A,z].comp σ) y = loc[A,z] x := by
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := pullback_clear_basis hloc (fun x => ⟨σ x, rfl⟩) B.basis T
  obtain ⟨k, hk⟩ := pullback_clear_basis hσ hσ B.basis T'
  refine ⟨max n k, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := hn x
    simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
      using pullback_raise_denominator hloc (le_max_left n k) hy
  · obtain ⟨y, hy⟩ := hk x
    simpa only [T', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
      using pullback_raise_denominator hσ (le_max_right n k) hy

variable {p : ℕ} [Fact p.Prime]
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {R : DeRhamPeriods p}
variable {U : DivisionTower G v w p} {J : PeriodEvaluation R U}
variable {r : ℕ} {X : Shtuka G (𝓞 F) r} {a : AdicExtensionAt X v w U.hw}

local notation "D" => LocalDisc F H w (𝓞 F)
local notation "Oₗ" => v.adicCompletionIntegers F
local notation "fᵥ" => Ideal.inertiaDeg (HeightOneSpectrum.asIdeal v) ℤ
local notation "sᵥ" => canonicalLocalGround g (DivisionTower.hw U)
local notation "tᵥ" => familyDivisionFactor G v w (𝓞 F) 1
local notation "Dₜ" => AdicLocalRing G v w (𝓞 F)
local notation "P₁" => PuncturedDivisionDisc G v w (𝓞 F) 1
local notation "P₁⁺" => DivisionDisc G v w (𝓞 F) 1
local notation "N₀" => PullbackModule (localFamilyDiscMap F H w (𝓞 F)) X.carrier
local notation "N₁" => PullbackModule (PeriodEvaluation.i J 1) N₀
local notation "Pᵣ" => RamifiedPeriods.P (PeriodEvaluation.W J)
local notation "zᵣ" => PeriodEvaluation.i J 1 tᵥ
local notation "φᵣ" => RingEquiv.toRingHom (RamifiedPeriods.φ (PeriodEvaluation.W J))
local notation "gen[" m "]" =>
  PullbackModule.tmul (PeriodEvaluation.i J 1) 1
    (PullbackModule.tmul (localFamilyDiscMap F H w (𝓞 F)) 1 m)

section
variable (J)

/-- Paper: Complete IV.2.7.3.1 (sht:localmatrix), p. 434. The module is
P ⊗_{D,i₁} (D ⊗_S M). The equation on generators specifies 1 ⊗ F_N using
the adic comparison, including the canonical target scalar extension. -/
structure FrobeniusSpecialization (a : AdicExtensionAt X v w U.hw) where
  bkf : LinearizedFrobenius φᵣ zᵣ N₁ r
  extend : Dₜ →+* Localization.Away zᵣ
  extend_eq : extend.comp (algebraMap D Dₜ) = loc[Pᵣ,zᵣ].comp (J.i 1)
  target : PullbackModule (legMap G sᵥ (𝓞 F) (algebraMap D Dₜ) 0) X.carrier →ₛₗ[extend]
    PullbackModule loc[Pᵣ,zᵣ] N₁
  target_tmul (m : X.carrier) :
    target (PullbackModule.tmul (legMap G sᵥ (𝓞 F) (algebraMap D Dₜ) 0) 1 m) =
      PullbackModule.tmul loc[Pᵣ,zᵣ] 1 gen[m]
  matrix (m : X.carrier) :
    bkf.linear (PullbackModule.tmul (loc[Pᵣ,zᵣ].comp φᵣ) 1 gen[m]) =
      target (a.adicComp (PullbackModule.tmul (legMap G sᵥ (𝓞 F) (algebraMap D Dₜ) 1) 1 m))

end

section
variable {A D₀ S T V : Type*} [CommRing A] [CommRing D₀] [CommRing S] [CommRing T] [CommRing V]
  {M : Type*} [AddCommGroup M] [Module A M]

private def pullbackThreeToTwo (i : A →+* D₀) (j : D₀ →+* S) (k : S →+* T)
    (l : A →+* V) (u : V →+* T) (h : (k.comp j).comp i = u.comp l) :
    PullbackModule k (PullbackModule j (PullbackModule i M)) ≃ₗ[T]
      PullbackModule u (PullbackModule l M) :=
  (PullbackModule.compEquiv j k (PullbackModule i M)).trans <|
    (PullbackModule.compEquiv i (k.comp j) M).trans <|
      (PullbackModule.congr h M).trans (PullbackModule.compEquiv l u M).symm

private theorem pullbackThreeToTwo_gen (i : A →+* D₀) (j : D₀ →+* S) (k : S →+* T)
    (l : A →+* V) (u : V →+* T) (h : (k.comp j).comp i = u.comp l) (m : M) :
    pullbackThreeToTwo i j k l u h
      (PullbackModule.tmul k 1 (PullbackModule.tmul j 1 (PullbackModule.tmul i 1 m))) =
        PullbackModule.tmul u 1 (PullbackModule.tmul l 1 m) := by
  simp only [pullbackThreeToTwo, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul, map_one, mul_one]

private theorem pullbackBasisOfRank (i : A →+* S) [IsLocalRing S] [Module.Finite A M]
    [Module.Projective A M] {r : ℕ} (hr : ∀ q : PrimeSpectrum A, Module.rankAtStalk M q = r) :
    Nonempty (Module.Basis (Fin r) S (PullbackModule i M)) := by
  let : Algebra A S := i.toAlgebra
  let : Module.Free S (S ⊗[A] M) := Module.free_of_flat_of_isLocalRing
  obtain ⟨q, hq⟩ := Ideal.exists_maximal S
  have h := Module.rankAtStalk_baseChange (R := A) (M := M) ⟨q, hq.isPrime⟩
  rw [Module.rankAtStalk_eq_finrank_of_free, hr] at h
  exact ⟨Module.finBasisOfFinrankEq S (S ⊗[A] M) h⟩

end

/-- Paper: Complete Theorem IV.2.7.3.1 (sht:bkf), p. 434. Every adic
extension gives this rank-r constituent.
Deviation: represents the printed vector bundle with meromorphic Frobenius on the relative period
space via the accepted algebraic stand-in `LinearizedFrobenius` (an `A`-basis together with a
localized scalar-extension linear isomorphism). -/
theorem specializeFrobenius (J : PeriodEvaluation R U) (a : AdicExtensionAt X v w U.hw) :
    Nonempty (FrobeniusSpecialization J a) := by
  let ρ := algebraMap D Dₜ
  let i := localFamilyDiscMap F H w (𝓞 F)
  let l₀ := legMap G sᵥ (𝓞 F) ρ 0
  let l₁ := legMap G sᵥ (𝓞 F) ρ 1
  let k₀ := loc[J.W.P,(J.i 1 tᵥ)]
  let k₁ := k₀.comp J.W.φ.toRingHom
  have hu : IsUnit ((k₀.comp (J.i 1)) tᵥ) := IsLocalization.Away.algebraMap_isUnit (J.i 1 tᵥ)
  let u : Dₜ →+* Localization.Away (J.i 1 tᵥ) := IsLocalization.Away.lift tᵥ hu
  have he : u.comp ρ = k₀.comp (J.i 1) := IsLocalization.Away.lift_comp tᵥ hu
  have h₀ : (k₀.comp (J.i 1)).comp i = u.comp l₀ := by
    simp only [l₀, legMap, pow_zero, RingHom.one_def, RingHom.id_comp, i, ← RingHom.comp_assoc, he]
  have h₁ : (k₁.comp (J.i 1)).comp i = u.comp l₁ := by
    simp only [l₁, legMap, pow_one, ← RingHom.comp_assoc, he]
    dsimp only [k₁]
    simp only [RingHom.comp_assoc (J.i 1) J.W.φ.toRingHom k₀, ← J.first_equivariant]
    rfl
  let E₀ := pullbackThreeToTwo (M := X.carrier) i (J.i 1) k₀ l₀ u h₀
  let E₁ := pullbackThreeToTwo (M := X.carrier) i (J.i 1) k₁ l₁ u h₁
  let e := RingEquiv.ofBijective (LocalDisc.fromBase F H w (𝓞 F))
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
      PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩
  let : IsLocalRing D := e.isLocalRing
  obtain ⟨basis⟩ := pullbackBasisOfRank i X.rank_eq
  let linear := E₁.trans ((PullbackModule.mapEquiv u a.adicComp).trans E₀.symm)
  refine ⟨{
    bkf := ⟨basis.baseChange (ScalarTarget (J.i 1)), linear⟩
    extend := u
    extend_eq := he
    target := E₀.symm.toLinearMap.comp (PullbackModule.toBase u _)
    target_tmul := ?_
    matrix := ?_ }⟩
  · intro m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
    apply E₀.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (pullbackThreeToTwo_gen i (J.i 1) k₀ l₀ u h₀ m).symm
  · intro m
    simp only [linear, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PullbackModule.toBase_apply]
    rw [show E₁ (PullbackModule.tmul k₁ 1 (PullbackModule.tmul (J.i 1) 1 (PullbackModule.tmul i 1 m))) =
      PullbackModule.tmul u 1 (PullbackModule.tmul l₁ 1 m) from
        pullbackThreeToTwo_gen i (J.i 1) k₁ l₁ u h₁ m, PullbackModule.mapEquiv_tmul]

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. The map at the leg is the
extension of α_{w,1} along ε₁. Both paths land in the same B_dR-module
and their values agree on all the generators coming from M. -/
theorem frobenius_at_leg (B : FrobeniusSpecialization J a) (d : DiscPeriods J) :
    ∃ (u : Localization.Away zᵣ →+* R.K) (e : P₁ →+* R.K),
      u.comp loc[Pᵣ,zᵣ] = (algebraMap R.B R.K).comp d.toPlus ∧
      e.comp (algebraMap P₁⁺ P₁) = (algebraMap R.B R.K).comp (d.ε 1) ∧
      let q := globalToPuncturedDisc G v w (𝓞 F) 1
      ∃ α : PullbackModule loc[Pᵣ,zᵣ] N₁ →ₛₗ[u] PullbackModule e (PullbackModule q X.carrier),
        ∀ m : X.carrier,
          α (PullbackModule.tmul loc[Pᵣ,zᵣ] 1 gen[m]) =
            PullbackModule.tmul e 1 (PullbackModule.tmul q 1 m) ∧
          α (B.bkf.linear (PullbackModule.tmul (loc[Pᵣ,zᵣ].comp φᵣ) 1 gen[m])) =
            PullbackModule.tmul e 1 (X.edge v w U.hw 0
              (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) sᵥ 0) 1
                (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) 0) 1 m))) := by
  let k := algebraMap R.B R.K
  let i := localFamilyDiscMap F H w (𝓞 F)
  let ρ := algebraMap D Dₜ
  let q := globalToPuncturedDisc G v w (𝓞 F) 1
  let l := legMap G sᵥ (𝓞 F) ρ 0
  let kP := adicToPuncturedDisc G (𝓞 F) U.hw 0
  let kPlus := algebraMap P₁⁺ P₁
  let zPlus := divisionFactorDisc G v w (𝓞 F) 1
  have hz : IsUnit ((k.comp (d.ε 1)) zPlus) := by
    have hd : d.ε 1 zPlus ∣ R.inc R.ξ :=
      Ideal.span_singleton_le_span_singleton.mp (d.parameter 1).ge
    exact isUnit_of_dvd_unit (map_dvd k hd) (IsLocalization.Away.algebraMap_isUnit _)
  let e : P₁ →+* R.K := IsLocalization.Away.lift zPlus hz
  have he : e.comp kPlus = k.comp (d.ε 1) := IsLocalization.Away.lift_comp zPlus hz
  have hi : d.ε 1 zPlus = d.toPlus zᵣ := RingHom.congr_fun (d.induced 1) tᵥ
  have hu : IsUnit ((k.comp d.toPlus) zᵣ) := by rwa [RingHom.comp_apply, ← hi]
  let u : Localization.Away zᵣ →+* R.K := IsLocalization.Away.lift zᵣ hu
  have hu' : u.comp loc[Pᵣ,zᵣ] = k.comp d.toPlus := IsLocalization.Away.lift_comp zᵣ hu
  have hD : (e.comp kP).comp ρ = (u.comp loc[Pᵣ,zᵣ]).comp (J.i 1) := by
    rw [RingHom.comp_assoc, adicToPuncturedDisc_comp_algebraMap, hu']
    have ht : toPuncturedDisc G v w (𝓞 F) 1 =
        kPlus.comp (toDivisionDisc G v w (𝓞 F) 1) := rfl
    rw [ht, ← RingHom.comp_assoc, he, RingHom.comp_assoc, d.induced, ← RingHom.comp_assoc]
  have hv : u.comp B.extend = e.comp kP := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tᵥ)
    rw [RingHom.comp_assoc, B.extend_eq, ← RingHom.comp_assoc]
    exact hD.symm
  have hl : kP.comp l = q := adicToPuncturedDisc_comp_legMap_zero G (𝓞 F) sᵥ 0
  have hleg : ρ.comp i = l := by
    simp only [l, legMap, pow_zero, RingHom.one_def, RingHom.id_comp, i]
  have hq : ((u.comp loc[Pᵣ,zᵣ]).comp (J.i 1)).comp i = e.comp q := by
    rw [← hD, RingHom.comp_assoc i ρ (e.comp kP), hleg, RingHom.comp_assoc l kP e, hl]
  let E := (PullbackModule.compEquiv loc[Pᵣ,zᵣ] u N₁).trans
    (pullbackThreeToTwo (M := X.carrier) i (J.i 1) (u.comp loc[Pᵣ,zᵣ]) q e hq)
  let α := E.toLinearMap.comp (PullbackModule.toBase u _)
  have hα (m : X.carrier) :
      α (PullbackModule.tmul loc[Pᵣ,zᵣ] 1 gen[m]) =
        PullbackModule.tmul e 1 (PullbackModule.tmul q 1 m) := by
    simp only [α, E, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PullbackModule.toBase_apply, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
      map_one, mul_one]
    exact pullbackThreeToTwo_gen i (J.i 1) (u.comp loc[Pᵣ,zᵣ]) q e hq m
  let γ := (PullbackModule.compEquiv l kP X.carrier).trans (PullbackModule.congr hl X.carrier)
  have hc (x : PullbackModule l X.carrier) :
      α (B.target x) = PullbackModule.tmul e 1 (γ (PullbackModule.tmul kP 1 x)) := by
    induction x using PullbackModule.inductionOn with
    | add x y hx hy => simp only [map_add, PullbackModule.tmul_add, hx, hy]
    | tmul b m =>
      have hb : PullbackModule.tmul l b m = b • PullbackModule.tmul l 1 m := by
        rw [PullbackModule.smul_tmul, mul_one]
      conv_lhs => rw [hb, B.target.map_smulₛₗ, α.map_smulₛₗ, B.target_tmul, hα]
      rw [show u (B.extend b) = e (kP b) from RingHom.congr_fun hv b]
      simp only [γ, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
        PullbackModule.congr_tmul, one_mul, PullbackModule.smul_tmul, mul_one]
      conv_rhs =>
        rw [← mul_one (kP b), ← PullbackModule.smul_tmul, PullbackModule.tmul_smul, one_mul]
  refine ⟨u, e, hu', he, α, fun m => ⟨hα m, ?_⟩⟩
  rw [B.matrix, hc, ← a.restrict_eq 0, restrictAdicComparison_tmul]
  simp only [γ, LinearEquiv.trans_apply, map_one, mul_one]
  rfl

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. For every period-ring map
preserving the Frobenius and leg ideal, scalar extension agrees with the
construction using the composite evaluation. -/
theorem frobenius_baseChange (B : FrobeniusSpecialization J a)
    {P' : Type*} [CommRing P'] [Nontrivial P'] (φ' : P' →+* P') (z' : P')
    (u : Pᵣ →+* P') (comm : u.comp φᵣ = φ'.comp u)
    (leg : Ideal.span {u zᵣ} = Ideal.span {z'}) :
    let i' := u.comp (J.i 1)
    let N' := PullbackModule i' N₀
    ∃ (B' : LinearizedFrobenius φ' z' N' r) (l : Localization.Away zᵣ →+* Localization.Away z')
      (h : PullbackModule loc[Pᵣ,zᵣ] N₁ →ₛₗ[l] PullbackModule loc[P',z'] N'),
      l.comp loc[Pᵣ,zᵣ] = loc[P',z'].comp u ∧
      ∀ n : N₀,
        h (PullbackModule.tmul loc[Pᵣ,zᵣ] 1 (PullbackModule.tmul (J.i 1) 1 n)) =
          PullbackModule.tmul loc[P',z'] 1 (PullbackModule.tmul i' 1 n) ∧
        h (B.bkf.linear (PullbackModule.tmul (loc[Pᵣ,zᵣ].comp φᵣ) 1
          (PullbackModule.tmul (J.i 1) 1 n))) =
          B'.linear (PullbackModule.tmul (loc[P',z'].comp φ') 1 (PullbackModule.tmul i' 1 n)) := by
  let i' := u.comp (J.i 1)
  let N' := PullbackModule i' N₀
  let k := loc[Pᵣ,zᵣ]
  let k' := loc[P',z']
  have hd : u zᵣ ∣ z' := Ideal.span_singleton_le_span_singleton.mp leg.ge
  have hunit : IsUnit ((k'.comp u) zᵣ) :=
    isUnit_of_dvd_unit (map_dvd k' hd) (IsLocalization.Away.algebraMap_isUnit _)
  let l : Localization.Away zᵣ →+* Localization.Away z' := IsLocalization.Away.lift zᵣ hunit
  have hl : l.comp k = k'.comp u := IsLocalization.Away.lift_comp zᵣ hunit
  have h₀ : (l.comp k).comp (J.i 1) = k'.comp i' := by
    rw [hl, RingHom.comp_assoc]
  have h₁ : (l.comp (k.comp φᵣ)).comp (J.i 1) = (k'.comp φ').comp i' := by
    calc
      _ = ((l.comp k).comp φᵣ).comp (J.i 1) :=
        congrArg (fun t => t.comp (J.i 1)) (RingHom.comp_assoc φᵣ k l).symm
      _ = ((k'.comp u).comp φᵣ).comp (J.i 1) := by rw [hl]
      _ = _ := by
        rw [RingHom.comp_assoc φᵣ u k', comm, ← RingHom.comp_assoc u φ' k',
          RingHom.comp_assoc (J.i 1) u (k'.comp φ')]
  let E₀ := pullbackThreeToTwo (M := N₀) (J.i 1) k l i' k' h₀
  let E₁ := pullbackThreeToTwo (M := N₀) (J.i 1) (k.comp φᵣ) l i' (k'.comp φ') h₁
  let basis₀ : Module.Basis (Fin r) P' (PullbackModule u N₁) :=
    B.bkf.basis.baseChange (ScalarTarget u)
  let basis : Module.Basis (Fin r) P' N' :=
    basis₀.map (PullbackModule.compEquiv (J.i 1) u N₀)
  let linear := E₁.symm.trans ((PullbackModule.mapEquiv l B.bkf.linear).trans E₀)
  let h := E₀.toLinearMap.comp (PullbackModule.toBase l _)
  refine ⟨⟨basis, linear⟩, l, h, hl, fun n => ⟨?_, ?_⟩⟩
  · simp only [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (congrArg E₀ (PullbackModule.toBase_apply l _)).trans
      (pullbackThreeToTwo_gen (J.i 1) k l i' k' h₀ n)
  · have he : E₁ (PullbackModule.tmul l 1
        (PullbackModule.tmul (k.comp φᵣ) 1 (PullbackModule.tmul (J.i 1) 1 n))) =
        PullbackModule.tmul (k'.comp φ') 1 (PullbackModule.tmul i' 1 n) :=
      pullbackThreeToTwo_gen (J.i 1) (k.comp φᵣ) l i' (k'.comp φ') h₁ n
    simp only [linear, h, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [← he, LinearEquiv.symm_apply_apply, PullbackModule.mapEquiv_tmul]
    exact congrArg E₀ (PullbackModule.toBase_apply l _)


section
variable (J)

/-- Paper: Complete IV.2.7.3.2 (sht:factors), p. 434. Index ℤ/f by its
representatives 0,…,f−1. Transport P_a back to P₀ using σ^(-a), so the
ordinary Witt scalar on the a-th copy is twisted by φ_p^(-a). -/
structure CyclicFactors where
  positive : 0 < fᵥ
  [zpOL : Algebra ℤ_[p] Oₗ]
  [qpL : Algebra ℚ_[p] (v.adicCompletion F)]
  [finite : FiniteDimensional ℚ_[p] (v.adicCompletion F)]
  coefficients (x : ℤ_[p]) : (algebraMap ℤ_[p] Oₗ x : v.adicCompletion F) =
    algebraMap ℚ_[p] (v.adicCompletion F) (algebraMap ℤ_[p] ℚ_[p] x)
  degree : Module.finrank ℚ_[p] (v.adicCompletion F) = v.asIdeal.ramificationIdx ℤ * fᵥ
  split : R.A ⊗[ℤ_[p]] Oₗ ≃+* (Fin fᵥ → Pᵣ)
  factors (x : R.A) (o : Oₗ) (i : Fin fᵥ) :
    split (x ⊗ₜ[ℤ_[p]] o) i = J.W.base ((R.φp.symm ^ i.val) x) * J.W.ol o
  σ : (R.A ⊗[ℤ_[p]] Oₗ) ≃+* (R.A ⊗[ℤ_[p]] Oₗ)
  sigma_tmul (x : R.A) (o : Oₗ) : σ (x ⊗ₜ[ℤ_[p]] o) = R.φp x ⊗ₜ[ℤ_[p]] o
  next (x : R.A ⊗[ℤ_[p]] Oₗ) (i j : Fin fᵥ) (h : i.val + 1 = j.val) :
    split (σ x) j = split x i
  last (x : R.A ⊗[ℤ_[p]] Oₗ) (i : Fin fᵥ) (h : i.val + 1 = fᵥ) :
    split (σ x) ⟨0, positive⟩ = J.W.φ (split x i)
  cycle (x : R.A ⊗[ℤ_[p]] Oₗ) :
    split ((σ ^ fᵥ) x) ⟨0, positive⟩ = J.W.φ (split x ⟨0, positive⟩)

section IntegralSplitting

open IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension

private theorem integerBasis (U : DivisionTower G v w p) [Algebra ℤ_[p] Oₗ] :
    Nonempty (Module.Basis (Fin (v.asIdeal.ramificationIdx ℤ * fᵥ)) ℤ_[p] Oₗ) := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let q := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm pp
  have hp : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← U.below]
    exact CharP.cast_eq_zero _ _
  have : v.asIdeal.LiesOver q.asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff (R := ℤ) v.isPrime.ne_top pp).mpr hp
  have hnu : ¬ IsUnit (p : Oₗ) := fun hu => period_prime_nonunit p (by
    simpa only [map_natCast] using (hu.map (canonicalLocalGround g U.hw).intMap).map U.emb)
  have : IsHausdorff (Ideal.span {(p : Oₗ)}) Oₗ :=
    IsHausdorff.of_isDomain _ (Ideal.span_singleton_ne_top hnu)
  let e := (PadicInt.adicCompletionIntegersEquiv ℤ pp).toRingEquiv
  let b := Module.finBasisOfFinrankEq (q.adicCompletionIntegers ℚ) Oₗ
    (q.finrank_adicCompletionIntegers_of_finite (K := ℚ) (L := F) v)
  have he : (algebraMap (q.adicCompletionIntegers ℚ) Oₗ).comp e.toRingHom =
      algebraMap ℤ_[p] Oₗ := PadicInt.ringHom_eq_of_isHausdorff _ _
  refine ⟨b.mapCoeffs e.symm fun c x => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, ← he, RingHom.comp_apply,
    show e.toRingHom (e.symm c) = c from e.apply_symm_apply c]

variable {A O P T K S : Type*} [CommRing A] [CommRing O] [CommRing P] [CommRing T]
  [Field K] [CommRing S] {f : ℕ}

-- A bijection modulo a regular parameter lifts on the complete rings.
private theorem liftParameter (g : S →+* (Fin f → P)) (t : S) (u : P)
    [IsDomain P] [IsAdicComplete (Ideal.span {t}) S] [IsAdicComplete (Ideal.span {u}) P]
    (hu : u ≠ 0) (ht : ∀ i, g t i = u)
    (red : (Fin f → P) →+* (Fin f → T))
    (hk : ∀ x, red x = 0 ↔ g t ∣ x)
    (hi : ∀ x, red (g x) = 0 → t ∣ x)
    (hs : Function.Surjective (red.comp g)) : Function.Bijective g := by
  have hm : (Ideal.span {t}).map g = Ideal.span {fun _ : Fin f => u} := by
    rw [Ideal.map_span, Set.image_singleton, funext ht]
  have : IsHausdorff ((Ideal.span {t}).map g) (Fin f → P) := by
    rw [hm]
    exact IsHausdorff.pi_span_singleton (A := fun _ : Fin f => P) (fun _ => u)
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    apply IsHausdorff.haus (I := Ideal.span {t}) inferInstance
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨y, rfl⟩ := hi x (by rw [hx, map_zero])
      rw [pow_succ']
      apply mul_dvd_mul_left
      apply ih
      funext i
      have h := congrFun (show g t * g y = 0 from (map_mul g _ _).symm.trans hx) i
      rw [Pi.mul_apply, ht, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hu
  · apply surjective_of_mk_map_comp_surjective (I := Ideal.span {t})
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := hs (red y)
    refine ⟨x, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton, ← hk, map_sub, sub_eq_zero]
    exact hx

-- A lift of a primitive residue element gives both a power basis and distinct conjugates.
private theorem residuePowers [Fintype K] [Algebra (ZMod p) K]
    (ρ : O →+* K) (onto : Function.Surjective ρ) (π : O) (ker : RingHom.ker ρ = Ideal.span {π})
    (hf : Module.finrank (ZMod p) K = f) :
    ∃ b : O, (Function.Injective fun i : Fin f => ρ b ^ (p ^ i.val)) ∧
      ∀ x : O, ∃ a : Fin f → ℕ, π ∣ x - ∑ j : Fin f, (a j : O) * b ^ j.val := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p) K
  have hd : pb.dim = f := pb.finrank.symm.trans hf
  clear hf
  subst f
  obtain ⟨b, hb⟩ := onto pb.gen
  refine ⟨b, ?_, fun x => ?_⟩
  · let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
    have he (i : Fin pb.dim) : (σ ^ i.val) pb.gen = ρ b ^ p ^ i.val := by
      rw [hb, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        ZMod.card]
    intro i j h
    have e : σ ^ i.val = σ ^ j.val :=
      AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext ((he i).trans (h.trans (he j).symm)))
    have hij := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).injective
      (a₁ := ⟨i.val, by rw [pb.finrank]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by rw [pb.finrank]; exact j.isLt⟩) e
    exact Fin.ext (congrArg (fun t : Fin (Module.finrank (ZMod p) K) => t.val) hij)
  · let c := pb.basis.repr (ρ x)
    refine ⟨fun j => (c j).val, ?_⟩
    rw [← Ideal.mem_span_singleton, ← ker, RingHom.mem_ker, map_sub, sub_eq_zero, map_sum]
    refine (pb.basis.sum_repr (ρ x)).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Algebra.smul_def, pb.basis_eq_pow, map_mul, map_pow, map_natCast, hb]
    have h : algebraMap (ZMod p) K (c j) = ((c j).val : K) :=
      (congrArg (algebraMap (ZMod p) K) (ZMod.natCast_zmod_val (c j)).symm).trans
        (map_natCast (algebraMap (ZMod p) K) (c j).val)
    exact congrArg (· * pb.gen ^ j.val) h

private theorem conjugateMatrix (ι : K →+* T) (a : Fin f → K) (ha : Function.Injective a) :
    Function.Bijective (fun c : Fin f → T => fun i : Fin f => ∑ j : Fin f,
      c j * ι (a i) ^ j.val) := by
  let M := Matrix.vandermonde a
  have hM : IsUnit (ι.mapMatrix M).det := by
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ha)).map ι
  let e := (ι.mapMatrix M).toLinearEquiv' ((ι.mapMatrix M).invertibleOfIsUnitDet hM)
  have he : (fun c : Fin f → T => fun i : Fin f => ∑ j : Fin f, c j * ι (a i) ^ j.val) = ⇑e := by
    funext c i
    dsimp only [e]
    rw [← LinearEquiv.coe_toLinearMap, Matrix.toLinearEquiv'_apply, Matrix.mulVecLin_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
      map_pow, mul_comm]
  rw [he]
  exact e.bijective

variable [Algebra ℤ_[p] A] [Algebra ℤ_[p] O]
local notation "ten" => A ⊗[ℤ_[p]] O

private theorem tensorDigits (π b : O)
    (hb : ∀ x : O, ∃ a : Fin f → ℕ, π ∣ x - ∑ j : Fin f, (a j : O) * b ^ j.val)
    (x : ten) : ∃ c : Fin f → A,
      ((1 : A) ⊗ₜ[ℤ_[p]] π) ∣ x - ∑ j : Fin f, c j ⊗ₜ[ℤ_[p]] (b ^ j.val) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    refine ⟨a + c, ?_⟩
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, add_sub_add_comm]
    exact dvd_add ha hc
  | tmul a o =>
    obtain ⟨c, y, hy⟩ := hb o
    refine ⟨fun j => c j • a, a ⊗ₜ[ℤ_[p]] y, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hy, TensorProduct.tmul_sub,
      TensorProduct.tmul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul, nsmul_eq_mul]

-- Modulo π all tensors have digit expansions. The conjugate matrix detects each digit
-- modulo p, and every multiple of p vanishes modulo π.
private theorem reducedSplit (π b : O)
    (hb : ∀ x : O, ∃ a : Fin f → ℕ, π ∣ x - ∑ j : Fin f, (a j : O) * b ^ j.val)
    (l : A →+* T) (hl : Function.Surjective l) (hk : ∀ a, l a = 0 → (p : A) ∣ a)
    (hp : π ∣ (p : O))
    (e : ten →+* (Fin f → T)) (hπ : e ((1 : A) ⊗ₜ[ℤ_[p]] π) = 0)
    (v : Fin f → T) (hv : Function.Bijective (fun c : Fin f → T =>
      fun i : Fin f => ∑ j : Fin f, c j * v i ^ j.val))
    (he : ∀ (a : A) (j : ℕ) i, e (a ⊗ₜ[ℤ_[p]] (b ^ j)) i = l a * v i ^ j) :
    (∀ x, e x = 0 → ((1 : A) ⊗ₜ[ℤ_[p]] π) ∣ x) ∧ Function.Surjective e := by
  let t := (1 : A) ⊗ₜ[ℤ_[p]] π
  let m (c : Fin f → A) := ∑ j : Fin f, c j ⊗ₜ[ℤ_[p]] (b ^ j.val)
  have hm (c : Fin f → A) : e (m c) = fun i => ∑ j : Fin f, l (c j) * v i ^ j.val := by
    funext i
    simp only [m, map_sum, Finset.sum_apply, he]
  constructor
  · intro x hx
    obtain ⟨c, hc⟩ := tensorDigits π b hb x
    have h := map_dvd e hc
    rw [hπ, zero_dvd_iff, map_sub, hx, zero_sub, neg_eq_zero] at h
    have hc0 : (fun j => l (c j)) = 0 := by
      apply hv.injective
      exact (hm c).symm.trans (h.trans (by simp only [Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, Pi.zero_def]))
    have htp : t ∣ (p : ten) := by
      simpa only [Algebra.TensorProduct.includeRight_apply, map_natCast, t] using
        map_dvd (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A) (B := O)) hp
    have hmc : t ∣ m c := by
      apply Finset.dvd_sum
      intro j _
      obtain ⟨y, hy⟩ := hk _ (congrFun hc0 j)
      rw [hy, ← nsmul_eq_mul, ← TensorProduct.smul_tmul', nsmul_eq_mul]
      exact htp.trans (dvd_mul_right _ _)
    exact (sub_add_cancel x (m c)) ▸ dvd_add hc hmc
  · intro y
    obtain ⟨c, hc⟩ := hv.surjective y
    choose a ha using fun i => hl (c i)
    refine ⟨m a, ?_⟩
    rw [hm, ← hc]
    simp only [ha]

private theorem completeTensor [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O] [IsAdicComplete (Ideal.span {(p : A)}) A]
    {π : O} (hirr : Irreducible π) (hp : ¬ IsUnit (p : O)) :
    IsAdicComplete (Ideal.span {((1 : A) ⊗ₜ[ℤ_[p]] π)}) (ten) := by
  have hc := IsAdicComplete.tensorProduct_of_finite_projective (A := ℤ_[p])
    (Ideal.span {(p : A)}) O
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : O) ≠ 0) hirr
  have hn0 : n ≠ 0 := by
    intro e
    rw [e, pow_zero] at hn
    exact hp (hn.isUnit_iff.mpr isUnit_one)
  have he := hn.map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A) (B := O))
  rw [map_natCast, map_pow, Algebra.TensorProduct.includeRight_apply] at he
  exact IsAdicComplete.of_span_singleton_pow_eq hn0 (le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr he.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr he.symm.dvd))

private theorem tensorMap [IsHausdorff (Ideal.span {(p : P)}) P]
    (l : Fin f → A →+* P) (r : O →+* P) :
    ∃ g : ten →+* (Fin f → P), ∀ x o i, g (x ⊗ₜ[ℤ_[p]] o) i = l i x * r o := by
  let := (r.comp (algebraMap ℤ_[p] O)).toAlgebra
  let r' : O →ₐ[ℤ_[p]] P := { r with commutes' := fun _ => rfl }
  let l' (i : Fin f) : A →ₐ[ℤ_[p]] P :=
    { l i with
      commutes' := fun x => RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
        ((l i).comp (algebraMap ℤ_[p] A)) (algebraMap ℤ_[p] P)) x }
  let g (i : Fin f) := Algebra.TensorProduct.lift (l' i) r' (fun x y => Commute.all _ _)
  refine ⟨RingHom.pi (f := fun _ => P) (fun i => (g i).toRingHom), fun x o i => ?_⟩
  exact Algebra.TensorProduct.lift_tmul (l' i) r' (fun _ _ => Commute.all _ _) x o

-- Untwist each output by its Frobenius power before applying the residue calculation.
private theorem splitCriterion [IsDomain P] [CharP T p] [PerfectRing T p]
    (π : O) (ρ : O →+* K) [Fintype K] [Algebra (ZMod p) K]
    (onto : Function.Surjective ρ) (ker : RingHom.ker ρ = Ideal.span {π})
    (hf : Module.finrank (ZMod p) K = f) (hp : π ∣ (p : O))
    (l : A →+* T) (hl : Function.Surjective l) (hk : ∀ a, l a = 0 → (p : A) ∣ a)
    (u : P) (hu : u ≠ 0) (m : P →+* T) (hm : RingHom.ker m = Ideal.span {u})
    (ι : K →+* T) (g : ten →+* (Fin f → P)) (ht : ∀ i, g ((1 : A) ⊗ₜ[ℤ_[p]] π) i = u)
    (he : ∀ (a : A) (o : O) (i : Fin f),
      m (g (a ⊗ₜ[ℤ_[p]] o) i) ^ p ^ i.val = l a * ι (ρ o ^ p ^ i.val))
    [IsAdicComplete (Ideal.span {((1 : A) ⊗ₜ[ℤ_[p]] π)}) (ten)]
    [IsAdicComplete (Ideal.span {u}) P] : Function.Bijective g := by
  let t := (1 : A) ⊗ₜ[ℤ_[p]] π
  let red : (Fin f → P) →+* (Fin f → T) :=
    RingHom.pi fun i => ((iterateFrobeniusEquiv T p i.val).toRingHom.comp m).comp (Pi.evalRingHom _ i)
  have hred (x : Fin f → P) : red x = 0 ↔ g t ∣ x := by
    rw [funext ht, pi_dvd_iff, funext_iff]
    apply forall_congr'
    intro i
    change (iterateFrobeniusEquiv T p i.val) (m (x i)) = 0 ↔ u ∣ x i
    rw [map_eq_zero_iff _ (iterateFrobeniusEquiv T p i.val).injective,
      ← RingHom.mem_ker, hm, Ideal.mem_span_singleton]
  obtain ⟨b, hi, hb⟩ := residuePowers ρ onto π ker hf
  have he' (a : A) (j : ℕ) (i : Fin f) :
      (red.comp g) (a ⊗ₜ[ℤ_[p]] (b ^ j)) i = l a * ι (ρ b ^ p ^ i.val) ^ j := by
    refine (he a (b ^ j) i).trans ?_
    rw [map_pow ρ, ← pow_mul, Nat.mul_comm j, pow_mul, map_pow ι]
  have hπ : (red.comp g) t = 0 := (hred _).mpr (dvd_refl _)
  obtain ⟨hinj, hsur⟩ := reducedSplit π b hb l hl hk hp (red.comp g) hπ _
    (conjugateMatrix ι _ hi) he'
  exact liftParameter g t u hu ht red hred hinj hsur

private theorem primeNonunitForSplit (p : ℕ) [Fact p.Prime] :
    Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩

attribute [local instance] primeNonunitForSplit

local notation "Tilt" => PreTilt 𝓞_ℂ_[p] p

private theorem residueDegree (U : DivisionTower G v w p)
    [Fintype (IsLocalRing.ResidueField Oₗ)] [Algebra (ZMod p) (IsLocalRing.ResidueField Oₗ)] :
    Module.finrank (ZMod p) (IsLocalRing.ResidueField Oₗ) = fᵥ := by
  have h := absNorm_eq_residueChar_pow_inertiaDeg v
  rw [U.below, Ideal.absNorm_eq_natCard,
    Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv] at h
  have hc : Nat.card (IsLocalRing.ResidueField Oₗ) = p ^ fᵥ := h
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hc
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hc

private theorem wittComplete (R : DeRhamPeriods p) : IsAdicComplete (Ideal.span {(p : R.A)}) R.A := by
  apply (IsAdicComplete.congr_ringEquiv _ R.witt).mp
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact WittVector.isAdicCompleteIdealSpanP

private theorem untwist (R : DeRhamPeriods p) (x : R.A) (n : ℕ) :
    (R.witt ((R.φp.symm ^ n) x)).coeff 0 ^ p ^ n = (R.witt x).coeff 0 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ n ih =>
    let y := (R.φp.symm ^ n) x
    have h : (R.witt (R.φp.symm y)).coeff 0 ^ p = (R.witt y).coeff 0 := by
      rw [← WittVector.coeff_frobenius_charP]
      exact congrArg (fun a => WittVector.coeff a 0)
        ((R.frob_spec (R.φp.symm y)).symm.trans (congrArg R.witt (R.φp.apply_symm_apply y)))
    rw [pow_succ' R.φp.symm, pow_succ' p, pow_mul]
    exact (congrArg (· ^ p ^ n) h).trans ih

private theorem residueSplit [Algebra ℤ_[p] Oₗ] (J : PeriodEvaluation R U)
    (g' : R.A ⊗[ℤ_[p]] Oₗ →+* (Fin fᵥ → J.W.P))
    (hg : ∀ x o i, g' (x ⊗ₜ[ℤ_[p]] o) i =
      J.W.base ((R.φp.symm ^ i.val) x) * J.W.ol o) :
    Function.Bijective g' := by
  let π := canonicalLocalUniformizer v
  let m := IsLocalRing.maximalIdeal Oₗ
  let k := IsLocalRing.ResidueField Oₗ
  have hπ := canonicalLocalUniformizer_irreducible v
  have hm : m = Ideal.span {π} := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hp : ¬ IsUnit (p : Oₗ) := fun hu => period_prime_nonunit p (by
    simpa only [map_natCast] using (hu.map (canonicalLocalGround g U.hw).intMap).map U.emb)
  have hd : π ∣ (p : Oₗ) := by
    rw [← Ideal.mem_span_singleton, ← hm]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hp
  let e : (𝓞 F ⧸ v.asIdeal) ≃+* k := v.residueFieldEquivAdicCompletionIntegers (K := F)
  have : CharP (𝓞 F ⧸ v.asIdeal) p := U.below ▸ (inferInstanceAs (CharP (𝓞 F ⧸ v.asIdeal) (residueChar v)))
  have : CharP k p := charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  let : Fintype k := Fintype.ofEquiv _ e.toEquiv
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let ρ := IsLocalRing.residue Oₗ
  have hk : RingHom.ker ρ = Ideal.span {π} := by
    rw [← hm]
    exact Ideal.ext fun x => (RingHom.mem_ker).trans (IsLocalRing.residue_eq_zero_iff x)
  let ι : k →+* Tilt := Ideal.Quotient.lift m (J.W.modπ.comp J.W.ol) fun x hx => by
    rw [RingHom.comp_apply, ← RingHom.mem_ker, J.W.kernel, Ideal.mem_span_singleton]
    exact map_dvd _ (Ideal.mem_span_singleton.mp (hm ▸ hx))
  let l := (WittVector.constantCoeff (p := p) (R := Tilt)).comp R.witt.toRingHom
  have hl : Function.Surjective l := (WittVector.constantCoeff_surjective p).comp R.witt.surjective
  obtain ⟨b⟩ := integerBasis U
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := wittComplete R
  have := completeTensor (A := R.A) (π := π) hπ hp
  have := J.W.complete
  refine splitCriterion π ρ IsLocalRing.residue_surjective hk (residueDegree U) hd l hl ?_
    (J.W.ol π) (fun h => hπ.ne_zero (J.W.faithful (h.trans J.W.ol.map_zero.symm)))
    J.W.modπ J.W.kernel ι g' ?_ ?_
  · intro a ha
    have h := (WittVector.mem_span_p_iff_coeff_zero_eq_zero (R.witt a)).mpr ha
    rwa [Ideal.mem_span_singleton, ← map_natCast R.witt, map_dvd_iff R.witt] at h
  · intro i
    rw [hg, map_one, map_one, one_mul]
  · intro a o i
    rw [hg, map_mul, mul_pow, J.W.coeff, untwist, map_pow ι]
    rfl

private theorem integralFactors [Algebra ℤ_[p] Oₗ] (J : PeriodEvaluation R U) :
    ∃ e : R.A ⊗[ℤ_[p]] Oₗ ≃+* (Fin fᵥ → J.W.P), ∀ x o i,
      e (x ⊗ₜ[ℤ_[p]] o) i = J.W.base ((R.φp.symm ^ i.val) x) * J.W.ol o := by
  have := J.W.complete
  have : IsHausdorff (Ideal.span {(p : J.W.P)}) J.W.P := by
    apply IsHausdorff.of_le (I := Ideal.span {J.W.ol (canonicalLocalUniformizer v)})
    rw [← J.W.kernel, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ p
  obtain ⟨g', hg⟩ := tensorMap (p := p) (fun i : Fin fᵥ => J.W.base.comp
    (R.φp.symm ^ i.val).toRingHom) J.W.ol
  exact ⟨RingEquiv.ofBijective g' (residueSplit J g' hg), hg⟩

private theorem padicCoefficients (U : DivisionTower G v w p) :
    ∃ (_z : Algebra ℤ_[p] Oₗ) (_q : Algebra ℚ_[p] (v.adicCompletion F)),
      FiniteDimensional ℚ_[p] (v.adicCompletion F) ∧
      (∀ x : ℤ_[p], (algebraMap ℤ_[p] Oₗ x : v.adicCompletion F) =
        algebraMap ℚ_[p] (v.adicCompletion F) (algebraMap ℤ_[p] ℚ_[p] x)) ∧
      Module.finrank ℚ_[p] (v.adicCompletion F) = v.asIdeal.ramificationIdx ℤ * fᵥ := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let q := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm pp
  have hp : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← U.below]
    exact CharP.cast_eq_zero _ _
  have : v.asIdeal.LiesOver q.asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff (R := ℤ) v.isPrime.ne_top pp).mpr hp
  let φ := Padic.adicCompletionEquiv ℤ pp
  let e : ℚ_[p] ≃+* q.adicCompletion ℚ := φ
  let i := (PadicInt.adicCompletionIntegersEquiv ℤ pp).toRingEquiv
  let z := (adicCompletionIntegersExtension ℚ F q v).comp i.toRingHom
  let l := (algebraMap (q.adicCompletion ℚ) (v.adicCompletion F)).comp e.toRingHom
  let : Algebra ℚ_[p] (v.adicCompletion F) := l.toAlgebra
  let b := Module.finBasisOfFinrankEq (q.adicCompletion ℚ) (v.adicCompletion F)
    (q.finrank_adicCompletion_of_finite (K := ℚ) (L := F) v)
  have he (c : q.adicCompletion ℚ) (x : v.adicCompletion F) : e.symm c • x = c • x := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact congrArg (fun t => algebraMap (q.adicCompletion ℚ) (v.adicCompletion F) t * x)
      (e.apply_symm_apply c)
  let b' := b.mapCoeffs e.symm he
  refine ⟨z.toAlgebra, l.toAlgebra, Module.Finite.of_basis b', fun x => ?_,
    (Module.finrank_eq_card_basis b').trans (Fintype.card_fin _)⟩
  refine (coe_adicCompletionIntegersExtension ℚ F q v (i x)).trans ?_
  refine (congrArg (adicCompletionExtension ℚ F q v)
    (PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ pp x)).trans ?_
  exact RingHom.congr_fun (algebraMap_adicCompletionExtensionAlgebra ℚ F q v).symm (e x)

private theorem sigmaTensor (R : DeRhamPeriods p) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    ∃ σ : (R.A ⊗[ℤ_[p]] O) ≃+* (R.A ⊗[ℤ_[p]] O),
      ∀ x o, σ (x ⊗ₜ[ℤ_[p]] o) = R.φp x ⊗ₜ[ℤ_[p]] o := by
  have := wittComplete R
  let σ : R.A ≃ₐ[ℤ_[p]] R.A := AlgEquiv.ofCommutes R.φp
    (RingHom.congr_fun (PadicInt.ringHom_eq_of_isHausdorff
      (R.φp.toRingHom.comp (algebraMap ℤ_[p] R.A)) (algebraMap ℤ_[p] R.A)))
  refine ⟨(Algebra.TensorProduct.congr σ (AlgEquiv.refl : O ≃ₐ[ℤ_[p]] O)).toRingEquiv, fun x o => ?_⟩
  exact Algebra.TensorProduct.map_tmul σ.toAlgHom (AlgEquiv.refl : O ≃ₐ[ℤ_[p]] O).toAlgHom x o

private theorem cancelTwist (σ : A ≃+* A) (x : A) (n : ℕ) :
    (σ ^ n) ((σ.symm ^ n) x) = x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ σ, pow_succ' σ.symm]
    exact (congrArg (σ ^ n) (σ.apply_symm_apply ((σ.symm ^ n) x))).trans ih

private theorem inertiaPositive (v : HeightOneSpectrum (𝓞 F)) : 0 < v.asIdeal.inertiaDeg ℤ := by
  by_contra! h
  have he := absNorm_eq_residueChar_pow_inertiaDeg v
  rw [Nat.eq_zero_of_le_zero h, pow_zero, Ideal.absNorm_eq_one_iff] at he
  exact v.isPrime.ne_top he

end IntegralSplitting

/-- Paper: Complete IV.2.7.3.2, p. 434. Existence of the cyclic decomposition,
including the ramified case. -/
theorem cyclicFactors_exist : Nonempty (CyclicFactors J) := by
  obtain ⟨z, q, hq, hc, hd⟩ := padicCoefficients U
  obtain ⟨e, he⟩ := integralFactors J
  obtain ⟨σ, hσ⟩ := sigmaTensor R Oₗ
  have hpos := inertiaPositive v
  have hpow (n : ℕ) (x : R.A) (o : Oₗ) :
      (σ ^ n) (x ⊗ₜ[ℤ_[p]] o) = ((R.φp ^ n) x) ⊗ₜ[ℤ_[p]] o := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ' σ, pow_succ' R.φp]
      exact (congrArg σ ih).trans (hσ _ _)
  refine ⟨{ positive := hpos
            zpOL := z
            qpL := q
            finite := hq
            coefficients := hc
            degree := hd
            split := e
            factors := he
            σ := σ
            sigma_tmul := hσ
            next := ?_
            last := ?_
            cycle := ?_ }⟩
  · intro x i j hij
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]
    | tmul a o =>
      rw [hσ, he, he, ← hij, pow_succ]
      exact congrArg (fun x => J.W.base ((R.φp.symm ^ i.val) x) * J.W.ol o)
        (R.φp.symm_apply_apply a)
  · intro x i hi
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hx, hy]
    | tmul a o =>
      rw [hσ, he, he, map_mul, J.W.phi_ol, J.W.phi_base, Fin.val_mk, pow_zero]
      have ha : (R.φp ^ fᵥ) ((R.φp.symm ^ i.val) a) = R.φp a := by
        rw [show R.φp ^ fᵥ = R.φp * R.φp ^ i.val from
          (congrArg (R.φp ^ ·) hi.symm).trans (pow_succ' R.φp i.val)]
        exact congrArg R.φp (cancelTwist R.φp a i.val)
      rw [ha]
      rfl
  · intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hx, hy]
    | tmul a o =>
      rw [hpow, he, he, map_mul, J.W.phi_ol, J.W.phi_base, Fin.val_mk, pow_zero]
      rfl

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. Inverting ξ in the
distinguished factor also inverts i₁(t). -/
theorem first_parameter_isUnit :
    IsUnit (loc[Pᵣ,J.W.base R.ξ] zᵣ) := by
  have h : J.W.base R.ξ ∈ RingHom.ker J.W.θL := by
    rw [RingHom.mem_ker, J.W.theta_base, ← RingHom.mem_ker, R.ker_theta]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← J.first_parameter, Ideal.mem_span_singleton] at h
  exact isUnit_of_dvd_unit (map_dvd loc[Pᵣ,J.W.base R.ξ] h)
    (IsLocalization.Away.algebraMap_isUnit _)

end

local notation "Aξ" => Localization.Away (DeRhamPeriods.ξ R)
local notation "ιξ" => algebraMap R.A Aξ
local notation "φι" => RingHom.comp ιξ (RingEquiv.toRingHom (DeRhamPeriods.φp R))
local notation "sumN" => Fin fᵥ → N₁

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. Ordinary BKF realization
of the sum of the transported modules. At the wrap from f−1 to 0, clear
a power of ξ in the image of the ramified matrix. The scalar action is
that of the decomposition (IV.2.7.3.2). -/
structure CyclicBKF (C : CyclicFactors J) (B : FrobeniusSpecialization J a) where
  [action : Module R.A (sumN)]
  scalar (s : R.A) (x : sumN) (i : Fin fᵥ) :
    (s • x) i = J.W.base ((R.φp.symm ^ i.val) s) • x i
  ordinary : LinearizedFrobenius R.φp.toRingHom R.ξ (sumN)
    (r * (v.asIdeal.ramificationIdx ℤ * fᵥ))
  next (i j : Fin fᵥ) (h : i.val + 1 = j.val) (x : N₁) :
    ordinary.linear (PullbackModule.tmul φι 1 (Pi.single i x)) =
      PullbackModule.tmul ιξ 1 (Pi.single j x)
  last (i : Fin fᵥ) (h : i.val + 1 = fᵥ) (x : N₁) :
    ∃ (n : ℕ) (y : N₁),
      loc[Pᵣ,zᵣ] (J.W.base R.ξ) ^ n •
          B.bkf.linear (PullbackModule.tmul (loc[Pᵣ,zᵣ].comp φᵣ) 1 x) =
        PullbackModule.tmul loc[Pᵣ,zᵣ] 1 y ∧
      ιξ R.ξ ^ n • ordinary.linear (PullbackModule.tmul φι 1 (Pi.single i x)) =
        PullbackModule.tmul ιξ 1 (Pi.single ⟨0, C.positive⟩ y)
  commutes (o : Oₗ) :
    ∃ act : PullbackModule ιξ (sumN) →ₗ[Aξ] PullbackModule ιξ (sumN),
      ∀ x : sumN, act (PullbackModule.tmul ιξ 1 x) =
        PullbackModule.tmul ιξ 1 (fun i => J.W.ol o • x i) ∧
        act (ordinary.linear (PullbackModule.tmul φι 1 x)) =
          ordinary.linear (PullbackModule.tmul φι 1 (fun i => J.W.ol o • x i))

section OrdinaryDescent

variable {A P M : Type*} [CommRing A] [CommRing P] [AddCommGroup M] [Module P M]
  {f n : ℕ}

private theorem splitBasis {S : Type*} [CommRing S] [Algebra A S]
    (e : S ≃+* (Fin f → P)) (b : Module.Basis (Fin n) A S) (m : Module.Basis (Fin r) P M)
    [Module A (Fin f → M)] (hs : ∀ (a : A) (x : Fin f → M) (i : Fin f),
      (a • x) i = e (algebraMap A S a) i • x i) :
    Nonempty (Module.Basis (Fin (r * n)) A (Fin f → M)) := by
  let F : (Fin f → M) ≃ (Fin r → S) :=
    ((Equiv.arrowCongr (Equiv.refl (Fin f)) m.equivFun.toEquiv).trans
      (Equiv.piComm fun _ _ => P)).trans (Equiv.arrowCongr (Equiv.refl _) e.symm.toEquiv)
  have hF (x : Fin f → M) (i : Fin r) (j : Fin f) :
      e (F.toFun x i) j = m.equivFun (x j) i :=
    congrFun (e.apply_symm_apply _) j
  let l : (Fin f → M) ≃ₗ[A] (Fin r → S) :=
    { F with
      map_add' := by
        intro x y
        funext i
        apply e.injective
        funext j
        rw [Pi.add_apply, map_add, Pi.add_apply, hF, hF, hF, Pi.add_apply, map_add, Pi.add_apply]
      map_smul' := by
        intro a x
        funext i
        apply e.injective
        funext j
        rw [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, map_mul, Pi.mul_apply,
          hF, hF, hs, map_smul, Pi.smul_apply, smul_eq_mul] }
  let g : (Fin r → S) ≃ₗ[A] (Fin r × Fin n → A) :=
    { ((Equiv.arrowCongr (Equiv.refl (Fin r)) b.equivFun.toEquiv).trans
        (Equiv.curry _ _ _).symm) with
      map_add' := fun x y => funext fun i => congrFun (map_add b.equivFun (x i.1) (y i.1)) i.2
      map_smul' := fun a x => funext fun i => congrFun (map_smul b.equivFun a (x i.1)) i.2 }
  exact ⟨(Module.Basis.ofEquivFun (l.trans g)).reindex finProdFinEquiv⟩

private theorem injectiveIntegral {B : Type*} [CommRing B] [Module.Flat P M]
    (l : P →+* B) (hl : Function.Injective l) :
    Function.Injective (PullbackModule.toBase l M) := by
  let i : P →ₗ[P] ScalarTarget l := Algebra.linearMap P (ScalarTarget l)
  have hi : Function.Injective i := hl
  intro x y h
  apply (TensorProduct.lid P M).symm.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := M) i hi
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show i 1 = 1 from l.map_one]
  rw [PullbackModule.toBase_apply, PullbackModule.toBase_apply] at h
  exact h

-- Clear both directions with the same power. The image then contains the double power.
private theorem clearRamified [IsDomain P] {τ : P ≃+* P} {z d : P}
    (B : LinearizedFrobenius τ.toRingHom z M r) (hz : z ≠ 0) (hd : z ∣ d) :
    ∃ (n : ℕ) (T : M →ₛₗ[τ.toRingHom] M),
      (∀ x, loc[P,z] d ^ n • B.linear (PullbackModule.tmul (loc[P,z].comp τ.toRingHom) 1 x) =
        PullbackModule.tmul loc[P,z] 1 (T x)) ∧
      ∀ x, ∃ y, T y = d ^ (n + n) • x := by
  have := Module.Free.of_basis B.basis
  let l := loc[P,z]
  let j := PullbackModule.toBase l M
  let i := PullbackModule.toBase (l.comp τ.toRingHom) M
  have hj : Function.Injective j := injectiveIntegral l (IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hz))
  obtain ⟨n, hn⟩ := B.bounded τ.surjective
  obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd hd n
  have he : l d ^ n = l c * l z ^ n := by rw [← map_pow, hc, map_mul, map_pow, mul_comm]
  have h (x : M) : ∃ y, l d ^ n • B.linear (i x) = j y := by
    obtain ⟨y, hy⟩ := (hn x).1
    refine ⟨c • y, ?_⟩
    rw [he, mul_smul, j.map_smulₛₗ]
    simp only [i, j, PullbackModule.toBase_apply]
    exact congrArg (l c • ·) hy
  choose t ht using h
  let T : M →ₛₗ[τ.toRingHom] M :=
    { toFun := t
      map_add' := fun x y => hj (by rw [map_add, ← ht, ← ht, ← ht, map_add, map_add, smul_add])
      map_smul' := fun a x => hj (by
        rw [j.map_smulₛₗ, ← ht, ← ht, i.map_smulₛₗ, map_smul, RingHom.comp_apply, smul_comm]) }
  refine ⟨n, T, fun x => ?_, fun x => ?_⟩
  · have hx := ht x
    simp only [i, j, PullbackModule.toBase_apply] at hx
    exact hx
  obtain ⟨y, hy⟩ := (hn x).2
  have hy' : l d ^ n • B.linear.symm (j x) = i (τ.symm c • y) := by
    rw [he, mul_smul, i.map_smulₛₗ, RingHom.comp_apply,
      show τ.toRingHom (τ.symm c) = c from τ.apply_symm_apply c]
    simp only [i, j, PullbackModule.toBase_apply]
    exact congrArg (l c • ·) hy
  refine ⟨τ.symm c • y, hj ((ht _).symm.trans ?_)⟩
  rw [← hy', map_smul, LinearEquiv.apply_symm_apply, j.map_smulₛₗ, map_pow, pow_add, mul_smul]

private def assembleShift {k : ℕ} (σ : A →+* A) (ξ : A) (τ : P →+* P)
    (β : Fin (k + 1) → A →+* P) [Module A (Fin (k + 1) → M)]
    (hs : ∀ (a : A) (x : Fin (k + 1) → M) i, (a • x) i = β i a • x i)
    (hn : ∀ i j : Fin (k + 1), i.val + 1 = j.val → ∀ a, β j (σ a) = β i a)
    (hw : ∀ i : Fin (k + 1), i.val + 1 = k + 1 → ∀ a, β 0 (σ a) = τ (β i a))
    (T : M →ₛₗ[τ] M) (t : (Fin (k + 1) → M) → Fin (k + 1) → M)
    (h0 : ∀ x, t x 0 = T (x (Fin.last k)))
    (h1 : ∀ x (i : Fin k), t x i.succ = β i.succ ξ ^ n • x i.castSucc) :
    (Fin (k + 1) → M) →ₛₗ[σ] (Fin (k + 1) → M) :=
  { toFun := t
    map_add' := by
      intro x y
      funext i
      cases i using Fin.cases with
      | zero => rw [h0, Pi.add_apply, map_add, Pi.add_apply, h0, h0]
      | succ j => rw [h1, Pi.add_apply, smul_add, Pi.add_apply, h1, h1]
    map_smul' := by
      intro a x
      funext i
      cases i using Fin.cases with
      | zero =>
        rw [h0, hs, T.map_smulₛₗ, hs, h0]
        exact congrArg (· • T (x (Fin.last k))) (hw (Fin.last k) rfl a).symm
      | succ j => rw [h1, hs, hs, h1, hn j.castSucc j.succ rfl, smul_comm] }

-- The same coordinate description also covers a single factor, where the shift wraps at once.
private theorem shiftSingles {k : ℕ} (ξ : A) {τ : P →+* P}
    (β : Fin (k + 1) → A →+* P) [Module A (Fin (k + 1) → M)]
    (hs : ∀ (a : A) (x : Fin (k + 1) → M) i, (a • x) i = β i a • x i)
    (T : M →ₛₗ[τ] M) (t : (Fin (k + 1) → M) → Fin (k + 1) → M)
    (h0 : ∀ x, t x 0 = T (x (Fin.last k)))
    (h1 : ∀ x (i : Fin k), t x i.succ = β i.succ ξ ^ n • x i.castSucc) :
    (∀ i j : Fin (k + 1), i.val + 1 = j.val → ∀ x : M,
      t (Pi.single i x) = ξ ^ n • Pi.single j x) ∧
    (∀ i : Fin (k + 1), i.val + 1 = k + 1 → ∀ x : M, t (Pi.single i x) = Pi.single 0 (T x)) := by
  constructor
  · intro i j hij x
    funext l
    cases l using Fin.cases with
    | zero =>
      rw [h0, hs, Pi.single_eq_of_ne (show Fin.last k ≠ i by
        intro e; subst i; simp only [Fin.val_last] at hij; omega),
        Pi.single_eq_of_ne (show (0 : Fin (k + 1)) ≠ j by
        intro e; subst j; simp only [Fin.val_zero] at hij; omega), map_zero, smul_zero]
    | succ l =>
      rw [h1, hs, map_pow, Pi.single_apply, Pi.single_apply]
      simp only [show l.castSucc = i ↔ l.succ = j by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega]
  · intro i hi x
    have ei : i = Fin.last k := Fin.ext (Nat.succ.inj hi)
    subst i
    funext l
    cases l using Fin.cases with
    | zero => rw [h0, Pi.single_eq_same, Pi.single_eq_same]
    | succ l => rw [h1, Pi.single_eq_of_ne l.castSucc_ne_last,
        Pi.single_eq_of_ne l.succ_ne_zero, smul_zero]

private theorem integralShift (hf : 0 < f) (σ : A →+* A) (ξ : A) (τ : P →+* P)
    (β : Fin f → A →+* P) [Module A (Fin f → M)]
    (hs : ∀ (a : A) (x : Fin f → M) i, (a • x) i = β i a • x i)
    (hn : ∀ i j : Fin f, i.val + 1 = j.val → ∀ a, β j (σ a) = β i a)
    (hw : ∀ i : Fin f, i.val + 1 = f → ∀ a, β ⟨0, hf⟩ (σ a) = τ (β i a))
    (T : M →ₛₗ[τ] M) (ht : ∀ x, ∃ y, T y = β ⟨0, hf⟩ ξ ^ (n + n) • x) :
    ∃ L : (Fin f → M) →ₛₗ[σ] (Fin f → M),
      (∀ i j : Fin f, i.val + 1 = j.val → ∀ x : M,
        L (Pi.single i x) = ξ ^ n • Pi.single j x) ∧
      (∀ i : Fin f, i.val + 1 = f → ∀ x : M, L (Pi.single i x) = Pi.single ⟨0, hf⟩ (T x)) ∧
      (∀ x, ∃ y, L y = ξ ^ (n + n) • x) ∧
      ∀ a : P, τ a = a → ∀ x, L (fun i => a • x i) = fun i => a • L x i := by
  cases f with
  | zero => exact False.elim (Nat.lt_irrefl _ hf)
  | succ k =>
    let t (x : Fin (k + 1) → M) : Fin (k + 1) → M :=
      Fin.cases (motive := fun _ => M) (T (x (Fin.last k)))
        (fun i => β i.succ ξ ^ n • x i.castSucc)
    have h0 (x) : t x 0 = T (x (Fin.last k)) := Fin.cases_zero
    have h1 (x) (i : Fin k) : t x i.succ = β i.succ ξ ^ n • x i.castSucc := Fin.cases_succ i
    let L := assembleShift (n := n) σ ξ τ β hs hn hw T t h0 h1
    obtain ⟨hnxt, hlast⟩ := shiftSingles (n := n) ξ β hs T t h0 h1
    refine ⟨L, hnxt, hlast, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := ht (x 0)
      let z : Fin (k + 1) → M := Fin.lastCases (motive := fun _ => M) y
        (fun i => β i.succ ξ ^ n • x i.succ)
      refine ⟨z, ?_⟩
      funext l
      change t z l = _
      rw [hs, map_pow]
      cases l using Fin.cases with
      | zero => rw [h0, show z (Fin.last k) = y from Fin.lastCases_last]; exact hy
      | succ l =>
        rw [h1, show z l.castSucc = _ from Fin.lastCases_castSucc l, pow_add, mul_smul]
    · intro a ha x
      funext l
      change t (fun i => a • x i) l = a • t x l
      cases l using Fin.cases with
      | zero =>
        refine (h0 (fun i => a • x i)).trans ?_
        rw [T.map_smulₛₗ, ha, h0]
      | succ l =>
        refine (h1 (fun i => a • x i) l).trans ?_
        rw [h1, smul_comm]

-- Divide the shift by the common power and use equal finite free ranks for injectivity.
private theorem localizeShift {N : Type*} [AddCommGroup N] [Module A N]
    (σ : A →+* A) (ξ : A) (b : Module.Basis (Fin r) A N) (L : N →ₛₗ[σ] N)
    (hL : ∀ x, ∃ y, L y = ξ ^ (n + n) • x) :
    ∃ B : LinearizedFrobenius σ ξ N r, ∀ x,
      loc[A,ξ] ξ ^ n • B.linear (PullbackModule.tmul (loc[A,ξ].comp σ) 1 x) =
        PullbackModule.tmul loc[A,ξ] 1 (L x) := by
  let l := loc[A,ξ]
  let j := PullbackModule.toBase l N
  let u := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξ) ξ).pow n).unit
  let : RingHomCompTriple σ l (l.comp σ) := ⟨rfl⟩
  let T : N →ₛₗ[l.comp σ] PullbackModule l N := (↑u⁻¹ : Localization.Away ξ) • j.comp L
  let E : PullbackModule (l.comp σ) N →ₗ[Localization.Away ξ] PullbackModule l N :=
    PullbackModule.liftSemi (l.comp σ) (RingHom.id _) T
  have he (x : N) : l ξ ^ n • E (PullbackModule.tmul (l.comp σ) 1 x) = j (L x) := by
    rw [show l ξ ^ n = u.val from rfl]
    have hT : E (PullbackModule.tmul (l.comp σ) 1 x) = T x := by
      simp only [E, PullbackModule.liftSemi_tmul, map_one, one_smul]
    rw [hT]
    change u.val • ((↑u⁻¹ : Localization.Away ξ) • j (L x)) = _
    rw [smul_smul, Units.mul_inv, one_smul]
  have hsur : Function.Surjective E := by
    intro x
    induction x using PullbackModule.inductionOn with
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | tmul s x =>
      obtain ⟨y, hy⟩ := hL x
      have h := he y
      rw [hy, j.map_smulₛₗ, map_pow, pow_add, mul_smul] at h
      have h' := (u.isUnit.smul_left_cancel).mp h
      refine ⟨s • (↑u⁻¹ : Localization.Away ξ) • PullbackModule.tmul (l.comp σ) 1 y, ?_⟩
      rw [map_smul, map_smul, h', show l ξ ^ n = u.val from rfl, smul_smul (↑u⁻¹ : Localization.Away ξ),
        Units.inv_mul, one_smul, PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one]
  let b₀ : Module.Basis (Fin r) (Localization.Away ξ) (PullbackModule l N) :=
    b.baseChange (ScalarTarget l)
  let b₁ : Module.Basis (Fin r) (Localization.Away ξ) (PullbackModule (l.comp σ) N) :=
    b.baseChange (ScalarTarget (l.comp σ))
  have := Module.Finite.of_basis b₀
  let e := b₁.equiv b₀ (Equiv.refl _)
  have hb := OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap E e.injective hsur
  refine ⟨⟨b, LinearEquiv.ofBijective E hb⟩, fun x => ?_⟩
  exact (he x).trans (PullbackModule.toBase_apply l (L x))

private theorem shiftAction (σ : A →+* A) (ξ : A) [Module A (Fin f → M)]
    (β : Fin f → A →+* P)
    (hs : ∀ (a : A) (x : Fin f → M) i, (a • x) i = β i a • x i)
    (L : (Fin f → M) →ₛₗ[σ] (Fin f → M)) (B : LinearizedFrobenius σ ξ (Fin f → M) r)
    (h : ∀ x, loc[A,ξ] ξ ^ n • B.linear (PullbackModule.tmul (loc[A,ξ].comp σ) 1 x) =
      PullbackModule.tmul loc[A,ξ] 1 (L x))
    (a : P) (ha : ∀ x, L (fun i => a • x i) = fun i => a • L x i) :
    ∃ act : PullbackModule loc[A,ξ] (Fin f → M) →ₗ[Localization.Away ξ]
        PullbackModule loc[A,ξ] (Fin f → M),
      ∀ x, act (PullbackModule.tmul loc[A,ξ] 1 x) =
          PullbackModule.tmul loc[A,ξ] 1 (fun i => a • x i) ∧
        act (B.linear (PullbackModule.tmul (loc[A,ξ].comp σ) 1 x)) =
          B.linear (PullbackModule.tmul (loc[A,ξ].comp σ) 1 (fun i => a • x i)) := by
  let m : (Fin f → M) →ₗ[A] (Fin f → M) :=
    { toFun := fun x i => a • x i
      map_add' := fun x y => funext fun i => smul_add a (x i) (y i)
      map_smul' := by
        intro b x
        funext i
        rw [RingHom.id_apply, hs, hs]
        exact smul_comm _ _ _ }
  refine ⟨PullbackModule.map loc[A,ξ] m, fun x => ⟨PullbackModule.map_tmul _ _ _ _, ?_⟩⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ξ) ξ).pow n).smul_left_cancel.mp
  rw [← map_smul, h, h, PullbackModule.map_tmul, ha]
  rfl

private theorem leg_ne_zero (J : PeriodEvaluation R U) : J.i 1 tᵥ ≠ 0 := by
  intro h
  let a := familyDivisionFactor G v w (𝓞 F) 0
  have ha : J.i 0 a = J.i 1 a * J.i 1 tᵥ := period_parameter_zero J
  rw [h, mul_zero] at ha
  have hφ : J.W.φ (J.i 1 a) = J.i 0 a := (RingHom.congr_fun J.first_equivariant a).symm.trans
    (RingHom.congr_fun (J.i_phi 0) a)
  have h₁ := J.W.φ.injective ((hφ.trans ha).trans J.W.φ.map_zero.symm)
  apply U.point_one_ne_zero
  rw [← J.theta_i, RingHom.comp_apply, h₁, map_zero]

private theorem shiftData (C : CyclicFactors J) (B : FrobeniusSpecialization J a)
    (β : Fin fᵥ → R.A →+* Pᵣ) [Module R.A (sumN)]
    (hs : ∀ (a : R.A) (x : sumN) i, (a • x) i = β i a • x i)
    (hb : ∀ i x, β i x = J.W.base ((R.φp.symm ^ i.val) x)) :
    ∃ (n : ℕ) (L : (sumN) →ₛₗ[R.φp.toRingHom] (sumN)),
      (∀ i j : Fin fᵥ, i.val + 1 = j.val → ∀ x : N₁,
        L (Pi.single i x) = R.ξ ^ n • Pi.single j x) ∧
      (∀ i : Fin fᵥ, i.val + 1 = fᵥ → ∀ x : N₁, ∃ y : N₁,
        loc[Pᵣ,zᵣ] (J.W.base R.ξ) ^ n •
          B.bkf.linear (PullbackModule.tmul (loc[Pᵣ,zᵣ].comp φᵣ) 1 x) =
          PullbackModule.tmul loc[Pᵣ,zᵣ] 1 y ∧
        L (Pi.single i x) = Pi.single ⟨0, C.positive⟩ y) ∧
      (∀ x, ∃ y, L y = R.ξ ^ (n + n) • x) ∧
      ∀ o, ∀ x, L (fun i => J.W.ol o • x i) = fun i => J.W.ol o • L x i := by
  let := C.zpOL
  have he (i : Fin fᵥ) (x : R.A) : C.split (x ⊗ₜ[ℤ_[p]] (1 : Oₗ)) i = β i x := by
    rw [C.factors, map_one, mul_one, hb]
  have hn (i j : Fin fᵥ) (h : i.val + 1 = j.val) (x : R.A) : β j (R.φp x) = β i x := by
    rw [← he, ← C.sigma_tmul, C.next _ i j h, he]
  have hw (i : Fin fᵥ) (h : i.val + 1 = fᵥ) (x : R.A) :
      β ⟨0, C.positive⟩ (R.φp x) = J.W.φ (β i x) := by
    rw [← he, ← C.sigma_tmul, C.last _ i h, he]
  have hd : J.W.base R.ξ ∈ RingHom.ker J.W.θL := by
    rw [RingHom.mem_ker, J.W.theta_base, ← RingHom.mem_ker, R.ker_theta]
    exact Ideal.mem_span_singleton_self _
  rw [← J.first_parameter, Ideal.mem_span_singleton] at hd
  obtain ⟨n, T, ht, hT⟩ := clearRamified (τ := J.W.φ) B.bkf (leg_ne_zero J) hd
  have h₀ : β ⟨0, C.positive⟩ R.ξ = J.W.base R.ξ := by rw [hb, Fin.val_mk, pow_zero]; rfl
  obtain ⟨L, next, last, sur, comm⟩ := integralShift (n := n) C.positive
    R.φp.toRingHom R.ξ φᵣ β hs hn hw T (by rw [h₀]; exact hT)
  exact ⟨n, L, next, fun i h x => ⟨T x, ht x, last i h x⟩, sur,
    fun o => comm _ (J.W.phi_ol o)⟩

end OrdinaryDescent

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. The cyclic shift gives the
ordinary module of rank r[L:ℚ_p] with commuting 𝒪_L-action.
Deviation: represents the printed vector bundle with meromorphic Frobenius on the relative period
space via the accepted algebraic stand-in `LinearizedFrobenius` (an `A`-basis together with a
localized scalar-extension linear isomorphism). -/
theorem specializeOrdinary (C : CyclicFactors J) (B : FrobeniusSpecialization J a) :
    Nonempty (CyclicBKF C B) := by
  let := C.zpOL
  let β (i : Fin fᵥ) := J.W.base.comp (R.φp.symm ^ i.val).toRingHom
  let : Module R.A (sumN) := Module.compHom (sumN) (RingHom.pi (f := fun _ => Pᵣ) β)
  have hs (a : R.A) (x : sumN) (i : Fin fᵥ) : (a • x) i = β i a • x i := rfl
  obtain ⟨b⟩ := integerBasis U
  have he (s : R.A) (x : sumN) (i : Fin fᵥ) :
      (s • x) i = C.split (algebraMap R.A (R.A ⊗[ℤ_[p]] Oₗ) s) i • x i := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, C.factors,
      map_one, mul_one]
    exact hs s x i
  obtain ⟨basis⟩ := splitBasis C.split (b.baseChange R.A) B.bkf.basis he
  obtain ⟨n, L, hn, hw, hL, hc⟩ := shiftData C B β hs (fun _ _ => rfl)
  obtain ⟨E, hE⟩ := localizeShift (n := n) R.φp.toRingHom R.ξ basis L hL
  refine ⟨{ action := ‹Module R.A (sumN)›
            scalar := hs
            ordinary := E
            next := ?_
            last := ?_
            commutes := fun o => shiftAction _ _ β hs L E hE _ (hc o) }⟩
  · intro i j h x
    apply ((IsLocalization.Away.algebraMap_isUnit (S := Aξ) R.ξ).pow n).smul_left_cancel.mp
    rw [hE, hn i j h, PullbackModule.tmul_smul, one_mul, map_pow,
      PullbackModule.smul_tmul, mul_one]
  · intro i h x
    obtain ⟨y, hy, he⟩ := hw i h x
    exact ⟨n, y, hy, (hE _).trans (congrArg (PullbackModule.tmul ιξ 1) he)⟩

/-- Paper: Complete Theorem IV.2.7.3.1, p. 434. The rank-one trivial adic
shtuka witnesses simultaneous specialization, with a nonzero module. -/
theorem frobenius_specialization_witness (d : DiscPeriods J) :
    let X := (trivialAdicShtuka G (𝓞 F) 1).toShtuka
    ∃ (a : AdicExtensionAt X v w U.hw) (B : FrobeniusSpecialization J a)
      (C : CyclicFactors J), Nonempty (CyclicBKF C B) ∧
      Nontrivial (PullbackModule (J.i 1)
        (PullbackModule (localFamilyDiscMap F H w (𝓞 F)) X.carrier)) ∧
      d.ε 1 (divisionFactorDisc G v w (𝓞 F) 1) ≠ 0 := by
  let Y := trivialAdicShtuka G (𝓞 F) 1
  let a₀ : AdicExtensionAt Y.toShtuka v w U.hw :=
    { adicComp := Y.adicComp v w U.hw
      restrict_eq := fun _ => rfl }
  obtain ⟨B⟩ := specializeFrobenius J a₀
  obtain ⟨C⟩ := cyclicFactors_exist J
  refine ⟨a₀, B, C, specializeOrdinary C B, B.bkf.basis.equivFun.toEquiv.nontrivial, ?_⟩
  intro hz
  have hξ := d.parameter 1
  rw [hz, Ideal.span_singleton_zero, eq_comm, Ideal.span_singleton_eq_bot] at hξ
  have hu := IsLocalization.Away.algebraMap_isUnit (S := R.K) (R.inc R.ξ)
  rw [hξ, map_zero] at hu
  exact not_isUnit_zero hu


namespace DeRhamPeriods

variable (R)

/-- Paper: Complete Example IV.2.7.3.2 (sht:nonext), p. 435. The tilt is a
valuation domain, and the image of the primitive element modulo p is nonzero. -/
theorem witt_reduction :
    IsDomain R.A ∧ (Ideal.span {(p : R.A)}).IsPrime ∧ R.ξ ∉ Ideal.span {(p : R.A)} := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := R.complete
  let : IsDomain (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isDomain ℂ_[p] _ _ (PadicComplexInt.integers p) p
  let : IsAlgClosed ℂ_[p] := PadicComplex.isAlgClosed p
  let red := (WittVector.constantCoeff (p := p) (R := PreTilt 𝓞_ℂ_[p] p)).comp R.witt.toRingHom
  have hr : RingHom.ker red = Ideal.span {(p : R.A)} := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply]
    change (R.witt x).coeff 0 = 0 ↔ x ∈ Ideal.span {(p : R.A)}
    rw [← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, ← map_natCast R.witt, map_dvd_iff R.witt]
  have hpRoot : Function.Surjective fun x : 𝓞_ℂ_[p] ↦ x ^ p := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) (Fact.out : p.Prime).pos
    have hyval : Valued.v y ≤ 1 := by
      apply (pow_le_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero).mp
      rw [← map_pow, hy]
      exact x.property
    exact ⟨⟨y, hyval⟩, Subtype.ext hy⟩
  have hk : RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) ≤
      Ideal.span {R.witt R.ξ} := by
    intro x hx
    obtain ⟨y, rfl⟩ := R.witt.surjective x
    have hy : y ∈ Ideal.span {R.ξ} := by
      rw [← R.ker_theta, RingHom.mem_ker, R.theta_spec]
      exact hx
    exact Ideal.mem_span_singleton.mpr (map_dvd R.witt (Ideal.mem_span_singleton.mp hy))
  have hd := WittVector.untilt_coeff_zero_dvd_natCast hk hpRoot
  refine ⟨R.witt.injective.isDomain R.witt, hr ▸ RingHom.ker_isPrime red, ?_⟩
  intro h
  rw [← hr, RingHom.mem_ker] at h
  change (R.witt R.ξ).coeff 0 = 0 at h
  rw [h, PreTilt.untilt_zero, zero_dvd_iff] at hd
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hd

/-- Paper: Complete Example IV.2.7.3.2, p. 435. All powers of ξ are p-saturated
since the quotient by ξ maps injectively into 𝒪_C. -/
theorem xi_saturated (n : ℕ) (x : R.A) (h : (p : R.A) * x ∈ Ideal.span {R.ξ} ^ n) :
    x ∈ Ideal.span {R.ξ} ^ n := by
  let _ := R.witt_reduction.1
  have hξ : R.ξ ≠ 0 := fun e => R.witt_reduction.2.2 (e ▸ Ideal.zero_mem _)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hx : R.ξ ∣ x := by
      have hx' := Ideal.mem_span_singleton.mpr (dvd_trans (dvd_mul_right _ _) h)
      rw [← R.ker_theta, RingHom.mem_ker, map_mul, map_natCast] at hx'
      have hp : (p : 𝓞_ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [← Ideal.mem_span_singleton, ← R.ker_theta, RingHom.mem_ker]
      exact (mul_eq_zero.mp hx').resolve_left hp
    obtain ⟨y, rfl⟩ := hx
    rw [mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih y ((mul_dvd_mul_iff_left hξ).mp h))

section
variable [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
  [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]

private theorem complex_tilt_eq_zero {a c : PreTilt 𝓞_ℂ_[p] p}
    (hc : ¬ IsUnit c.untilt) (h : ∀ n : ℕ, c ^ n ∣ a) : a = 0 := by
  let val := (PadicComplex.valued p).v.comap (algebraMap 𝓞_ℂ_[p] ℂ_[p])
  have val_le (x : 𝓞_ℂ_[p]) : val x ≤ 1 := (PadicComplexInt.integers p).map_le_one x
  have hv : val c.untilt < 1 :=
    lt_of_le_of_ne (val_le _) (mt (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one.mpr hc)
  by_contra ha
  have ha' : 0 < val a.untilt := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hz' : (a.untilt : ℂ_[p]) = 0 := (PadicComplex.valued p).v.zero_iff.mp hz
    exact ha (PreTilt.untilt_eq_zero_iff.mp (Subtype.ext hz'))
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ha' hv
  obtain ⟨b, hb⟩ := map_dvd PreTilt.untilt (h n)
  have hle : val a.untilt ≤ val c.untilt ^ n := by
    rw [hb, map_mul, map_pow, map_pow]
    exact mul_le_of_le_one_right zero_le (val_le b)
  exact (not_lt_of_ge hle) hn

end

/-- Paper: Complete Example IV.2.7.3.2, p. 435. Separation by powers of ξ,
by reduction in the tilt followed by successive division by p. -/
theorem xi_separated (x : R.A) (hx : ∀ n : ℕ, x ∈ Ideal.span {R.ξ} ^ n) : x = 0 := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  let : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := R.complete
  let red := (WittVector.constantCoeff (p := p) (R := PreTilt 𝓞_ℂ_[p] p)).comp R.witt.toRingHom
  have hθ : R.θ R.ξ = 0 := by
    rw [← RingHom.mem_ker, R.ker_theta]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hmod : (red R.ξ).untilt ∈ Ideal.span {(p : 𝓞_ℂ_[p])} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, PreTilt.mk_untilt_eq_coeff_zero]
    change PreTilt.coeff 0 ((R.witt R.ξ).coeff 0) = 0
    rw [← WittVector.mk_fontaineTheta, ← R.theta_spec, hθ, map_zero]
  have hnonunit : ¬ IsUnit (red R.ξ).untilt := fun hu =>
    period_prime_nonunit p (isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp hmod) hu)
  have hdiv (y : R.A) (hy : ∀ n : ℕ, y ∈ Ideal.span {R.ξ} ^ n) : (p : R.A) ∣ y := by
    have hred : red y = 0 := complex_tilt_eq_zero hnonunit fun n => by
      have hn := hy n
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn
      simpa only [map_pow] using map_dvd red hn
    have hw : R.witt y ∈ Ideal.span {(p : WittVector p (PreTilt 𝓞_ℂ_[p] p))} :=
      (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hred
    rw [Ideal.mem_span_singleton, ← map_natCast R.witt, map_dvd_iff R.witt] at hw
    exact hw
  have hp (n : ℕ) (y : R.A) (hy : ∀ k : ℕ, y ∈ Ideal.span {R.ξ} ^ k) : (p : R.A) ^ n ∣ y := by
    induction n generalizing y with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨b, rfl⟩ := hdiv y hy
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih b fun k => R.xi_saturated k b (hy k))
  apply R.witt.injective
  rw [map_zero]
  apply WittVector.ext
  intro n
  have hn := map_dvd R.witt (hp (n + 1) x hx)
  rw [map_pow, map_natCast, ← Ideal.mem_span_singleton] at hn
  rw [WittVector.zero_coeff]
  exact (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ _).mp hn n (Nat.lt_succ_self n)

/-- Paper: Complete Example IV.2.7.3.2, p. 435. The completion map is
injective even on the original integral Witt vectors. -/
theorem inc_injective : Function.Injective R.inc := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨e, he⟩ := R.completion
  rw [← he, map_eq_zero_iff _ e.injective] at hx
  apply R.xi_separated
  intro n
  let A' := Localization.Away (p : R.A)
  let u := algebraMap R.A A'
  have hu : u x ∈ (Ideal.span {R.ξ} ^ n).map u := by
    rw [Ideal.map_pow, ← Ideal.Quotient.eq_zero_iff_mem, ← AdicCompletion.evalₐ_of, hx, map_zero]
  obtain ⟨m, hm, hmx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (p : R.A)) A' _ x).mp hu
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  clear hm
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hmx
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hmx
    exact ih (R.xi_saturated _ _ hmx)

/-- Paper: Complete Example IV.2.7.3.2, p. 435. The comparison after inverting ξ. -/
@[expose] def awayToDeRham : Aξ →+* R.K :=
  IsLocalization.Away.lift R.ξ (g := (algebraMap R.B R.K).comp R.inc)
    (IsLocalization.Away.algebraMap_isUnit (R.inc R.ξ))

/-- Paper: Complete Example IV.2.7.3.2, p. 435. Injectivity after localization. -/
theorem awayToDeRham_injective : Function.Injective R.awayToDeRham := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers R.ξ)
  intro x hx
  rw [awayToDeRham, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (R.inc R.ξ))] at hx
  obtain ⟨⟨m, hm⟩, h⟩ := hx
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hm
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers R.ξ)]
  refine ⟨⟨R.ξ ^ n, ⟨n, rfl⟩⟩, R.inc_injective ?_⟩
  rw [map_mul, map_zero]
  exact (congrArg (fun y => y * R.inc x) (map_pow R.inc R.ξ n)).trans h

/-- Paper: Complete Example IV.2.7.3.2, p. 435. No power of ξ is divisible
by p, so p remains a nonunit on deleting the leg. -/
theorem p_nonunit_away : ¬ IsUnit (p : Aξ) := by
  rw [← map_natCast ιξ, IsLocalization.Away.algebraMap_isUnit_iff R.ξ]
  rintro ⟨n, hn⟩
  exact R.witt_reduction.2.2 (R.witt_reduction.2.1.mem_of_pow_mem n
    (Ideal.mem_span_singleton.mpr hn))

/-- Paper: Complete Example IV.2.7.3.2, p. 435. No Frobenius matrix on the
given integral line agrees with multiplication by p over B_dR. -/
theorem no_integral_line : ¬ ∃ u : (Aξ)ˣ, R.awayToDeRham u = (p : R.K) := by
  rintro ⟨u, hu⟩
  have e : (u : Aξ) = (p : Aξ) := R.awayToDeRham_injective (hu.trans (map_natCast _ _).symm)
  exact R.p_nonunit_away (e ▸ u.isUnit)

end DeRhamPeriods


section TrivialModification
variable {d : DiscPeriods J} {j : ℕ} {k : DiscFields d j} {b : HodgeReduction k X}
local notation "T₀" => PullbackModule (DiscFields.specialize k) X.carrier
local notation "τ₀" => AlgHom.comp (DiscFields.ι k) (DiscFields.step k)
local notation "W₀" =>
  PullbackModule (RingHom.comp (AlgHom.toRingHom (DiscFields.step k)) (DiscFields.incl k)) T₀
local notation "K₀" => PullbackModule R.zp T₀
local notation "V[" τ "]" => PullbackModule (DiscFields.factor k τ) T₀
local notation "spanGen[" τ "]" =>
  Submodule.span R.B (Set.range (PullbackModule.toBase (DiscFields.factor k τ) T₀))
local notation "spanGen₀" => Submodule.span R.B (Set.range (PullbackModule.toBase R.zp T₀))

-- The integral range descriptions follow the private arguments in ElementaryDivisors.
private theorem pullback_span {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (f : A →+* B) :
    Submodule.span B (Set.range (PullbackModule.toBase f M)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    have h := Submodule.subset_span (R := B)
      (Set.mem_range_self m : PullbackModule.toBase f M m ∈ Set.range (PullbackModule.toBase f M))
    simpa only [PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one] using
      Submodule.smul_mem _ b h
  | add x y hx hy => exact Submodule.add_mem _ (hx (Submodule.mem_top)) (hy (Submodule.mem_top))

private def integralPullbackMap {O K M V : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup M] [Module O M] [AddCommGroup V] [Module O V]
    [Module K V] [IsScalarTower O K V]
    (e : PullbackModule (algebraMap O K) M ≃ₗ[K] V) : M →ₗ[O] V where
  toFun m := e (PullbackModule.tmul (algebraMap O K) 1 m)
  map_add' x y := by rw [PullbackModule.tmul_add, map_add]
  map_smul' a m := by
    rw [PullbackModule.tmul_smul, one_mul]
    have h := PullbackModule.smul_tmul (algebraMap O K) (algebraMap O K a) 1 m
    rw [mul_one] at h
    rw [← h, map_smul, algebraMap_smul, RingHom.id_apply]

private theorem ambientLattice_eq_range {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    ambientLattice X v w j = LinearMap.range
      (integralPullbackMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)) := by
  let f := globalToDivisionDisc G v w (𝓞 F) j
  let m := integralPullbackMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)
  have h : (fun x => m (PullbackModule.toBase f X.carrier x)) =
      PullbackModule.toBase (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier := by
    funext x
    simp only [m, integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, PullbackModule.toBase_apply,
      divisionToPuncturedEquiv_tmul, map_one, one_mul, f]
  rw [ambientLattice, ← h, Set.range_comp', ← Submodule.map_span, pullback_span,
    Submodule.map_top]

private theorem frobAmbientLattice_eq_range {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    frobAmbientLattice X hw j = LinearMap.range
      (integralPullbackMap
        (frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) (𝓞 F) j X.carrier)) := by
  let s := canonicalLocalGround g hw
  let d := divisionDiscFrob G (𝓞 F) s j
  let f := puncturedDiscFrob G (𝓞 F) s j
  let f₀ := globalToDivisionDisc G v w (𝓞 F) j
  let f₁ := globalToPuncturedDisc G v w (𝓞 F) j
  let k := algebraMap (DivisionDisc G v w (𝓞 F) j) (PuncturedDivisionDisc G v w (𝓞 F) j)
  let k' := algebraMap (DivisionDisc G v w (𝓞 F) (j + 1))
    (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
  let u := integralPullbackMap (divisionToPuncturedEquiv G v w (𝓞 F) j X.carrier)
  let t := integralPullbackMap (frobDivisionToPuncturedEquiv G s (𝓞 F) j X.carrier)
  have hc (m : PullbackModule f₀ X.carrier) :
      t (PullbackModule.toBase d _ m) = PullbackModule.tmul f 1 (u m) := by
    induction m using PullbackModule.inductionOn with
    | tmul b x =>
      simp only [t, u, integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk,
        PullbackModule.toBase_apply, s, d, f, f₀, frobDivisionToPuncturedEquiv_tmul,
        divisionToPuncturedEquiv_tmul, map_one, one_mul]
      have hs : PullbackModule.tmul f₁ (k b) x = (k b) • PullbackModule.tmul f₁ 1 x := by
        rw [PullbackModule.smul_tmul, mul_one]
      rw [hs, PullbackModule.tmul_smul, one_mul]
      exact congrArg (fun a => PullbackModule.tmul f a (PullbackModule.tmul f₁ 1 x))
        (RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j) b).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, PullbackModule.tmul_add]
  have hg : Set.range (fun x : ambientLattice X v w j => PullbackModule.tmul f 1
      (x : PullbackModule f₁ X.carrier)) =
      Set.range (fun m => t (PullbackModule.toBase d _ m)) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [ambientLattice_eq_range] at hx
      obtain ⟨m, rfl⟩ := hx
      exact ⟨m, hc m⟩
    · rintro ⟨m, rfl⟩
      have hm : u m ∈ ambientLattice X v w j := by
        rw [ambientLattice_eq_range]
        exact ⟨m, rfl⟩
      exact ⟨⟨u m, hm⟩, (hc m).symm⟩
  rw [frobAmbientLattice, hg, Set.range_comp', ← Submodule.map_span, pullback_span,
    Submodule.map_top]

private theorem comparisonLattice_eq_of_identifies (X : Shtuka G (𝓞 F) r)
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (h : IdentifiesLattices X v w hw j) :
    comparisonLattice X hw j = frobAmbientLattice X hw j := by
  obtain ⟨e, he⟩ := (identifiesLattices_iff X v w hw j).mp h
  let O := DivisionDisc G v w (𝓞 F) (j + 1)
  let f := frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) (𝓞 F) j X.carrier
  let i := divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) X.carrier
  let α := X.edge v w hw j
  have hc : (α.toLinearMap.restrictScalars O).comp (integralPullbackMap f) =
      (integralPullbackMap i).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun he (integralPullbackMap f x)
    simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
      integralPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, f, i, α, LinearEquiv.symm_apply_apply,
      PullbackModule.map_tmul] using hx.symm
  have hm : (frobAmbientLattice X hw j).map (α.toLinearMap.restrictScalars O) =
      ambientLattice X v w (j + 1) := by
    rw [frobAmbientLattice_eq_range, ambientLattice_eq_range, ← LinearMap.range_comp, hc,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)]
  rw [comparisonLattice, ← hm, Submodule.comap_map_eq_of_injective]
  exact α.injective

private theorem filtration_self {O K E M W : Type*} [CommRing O] [CommRing K] [Field E]
    [Algebra O K] [AddCommGroup M] [Module O M] [Module K M] [IsScalarTower O K M]
    [AddCommGroup W] [Module E W] {π : O →+* E} [RingHomSurjective π]
    {L : Submodule O M} (z : Kˣ) (t : O) (ht : algebraMap O K t = z) (ρ : L →ₛₗ[π] W)
    (onto : Function.Surjective ρ)
    (ker : ∀ y : L, ρ y = 0 ↔ ∃ u ∈ L, (z : K) • u = y.val) (n : ℤ) :
    latticeFiltration z L ρ n = if n ≤ 0 then ⊤ else ⊥ := by
  have hsmul (a : ℤ) (ha : 0 ≤ a) (x : M) (hx : x ∈ L) : (↑(z ^ a) : K) • x ∈ L := by
    rw [← Int.toNat_of_nonneg ha, zpow_natCast, Units.val_pow_eq_pow_val, ← ht,
      ← map_pow, algebraMap_smul]
    exact L.smul_mem _ hx
  by_cases hn : n ≤ 0
  · rw [ite_eq_left hn, eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := onto x
    rw [mem_latticeFiltration]
    refine ⟨y, ⟨(↑(z ^ (-n)) : K) • y.val, hsmul _ (neg_nonneg.mpr hn) _ y.property, ?_⟩, rfl⟩
    rw [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  · rw [ite_eq_right hn, eq_bot_iff]
    intro x hx
    obtain ⟨y, ⟨u, hu, hy⟩, rfl⟩ := (mem_latticeFiltration z L ρ n x).mp hx
    refine (Submodule.mem_bot E).mpr ((ker y).mpr ⟨(↑(z ^ (n - 1)) : K) • u,
      hsmul _ (by omega) _ hu, ?_⟩)
    have he : 1 + (n - 1) = n := by omega
    rw [smul_smul, ← Units.val_mul, ← zpow_one_add, he]
    exact hy

private theorem unchanged_filtration (h : IdentifiesLattices X v w U.hw j) (n : ℤ) :
    b.fil n = if n ≤ 0 then ⊤ else ⊥ := by
  rw [HodgeReduction.fil, comparisonLattice_eq_of_identifies X U.hw j h]
  exact filtration_self _ _ (IsUnit.unit_spec _).symm b.ρ b.onto b.kernel n

private theorem rees_of_trivial_filtration (S : HodgeSpecialization b)
    (hfil : ∀ n : ℤ, b.fil n = if n ≤ 0 then ⊤ else ⊥) :
    reesLattice b S.lift = spanGen[τ₀] := by
  let u := algebraMap R.B R.K
  let L := spanGen[τ₀]
  have hbase (t : T₀) : PullbackModule.tmul (k.factor τ₀) 1 t ∈ L :=
    Submodule.subset_span ⟨t, PullbackModule.toBase_apply _ t⟩
  have hlift (x : W₀) : S.lift x ∈ L := by
    induction x using PullbackModule.inductionOn with
    | add x y hx hy => rw [map_add]; exact L.add_mem hx hy
    | tmul s t =>
      rw [S.lift_tmul]
      have hs : u ((R.lift k.ι).toRingHom s) • PullbackModule.tmul (k.factor τ₀) 1 t ∈ L := by
        rw [algebraMap_smul R.K]
        exact L.smul_mem ((R.lift k.ι).toRingHom s) (hbase t)
      simpa only [u, PullbackModule.smul_tmul, mul_one, RingHom.comp_apply] using hs
  apply le_antisymm
  · apply iSup_le
    intro n
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change u (R.inc R.ξ) ^ (-n) • S.lift x ∈ L
    by_cases hn : n ≤ 0
    · rw [← Int.toNat_of_nonneg (neg_nonneg.mpr hn), zpow_natCast, ← map_pow, algebraMap_smul]
      exact L.smul_mem _ (hlift x)
    · rw [hfil, ite_eq_right hn] at hx
      rw [(Submodule.mem_bot k.E).mp hx, map_zero, smul_zero]
      exact L.zero_mem
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    apply (le_iSup (fun n : ℤ => Submodule.span R.B
      ((fun x => u (R.inc R.ξ) ^ (-n) • S.lift x) '' (b.fil n : Set W₀))) 0)
    apply Submodule.subset_span
    refine ⟨PullbackModule.tmul (k.step.toRingHom.comp k.incl) 1 t, ?_, ?_⟩
    · rw [hfil, ite_eq_left le_rfl]
      exact Submodule.mem_top
    · simp only [neg_zero, zpow_zero, one_smul, S.lift_tmul, map_one,
        PullbackModule.toBase_apply]

-- Clear denominators in the finite coefficient field before using the integral generators.
private theorem hodge_split_coefficients (S : HodgeSpecialization b) (t : T₀)
    (a : (k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) → R.B) :
    S.split.symm (fun τ => algebraMap R.B R.K (a τ) •
      PullbackModule.tmul (k.factor τ) 1 t) ∈ spanGen₀ := by
  let u := algebraMap R.B R.K
  let L := spanGen₀
  let : Algebra ℤ_[p] k.E₀ := ((algebraMap ℚ_[p] k.E₀).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : IsScalarTower ℤ_[p] ℚ_[p] k.E₀ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := R.split k.E₀
  obtain ⟨c, rfl⟩ := e.surjective a
  induction c using TensorProduct.inductionOn with
  | add x y hx hy =>
    have hadd : (fun τ => u (e (x + y) τ) • PullbackModule.tmul (k.factor τ) 1 t) =
        (fun τ => u (e x τ) • PullbackModule.tmul (k.factor τ) 1 t) +
          (fun τ => u (e y τ) • PullbackModule.tmul (k.factor τ) 1 t) := by
      funext τ
      simp only [map_add, Pi.add_apply, add_smul]
    rw [hadd, map_add]
    exact L.add_mem hx hy
  | tmul b₀ x =>
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Rₘ := ℚ_[p]) (nonZeroDivisors ℤ_[p]) x (Algebra.IsAlgebraic.isIntegral.isIntegral x)
    obtain ⟨o, ho⟩ := (k.integral _).mpr hm
    let q := algebraMap ℤ_[p] ℚ_[p] (m : ℤ_[p])
    let f := algebraMap ℚ_[p] R.B
    have hq : q ≠ 0 := (IsFractionRing.injective ℤ_[p] ℚ_[p]).ne (nonZeroDivisors.coe_ne_zero m)
    have ho' : k.incl o = algebraMap ℚ_[p] k.E₀ q * x := by
      rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] k.E₀]
      simpa only [Submonoid.smul_def, Algebra.smul_def] using ho
    have hcoeff (τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) :
        (b₀ * f q⁻¹) * R.lift τ (k.incl o) = b₀ * R.lift τ x := by
      rw [ho', map_mul, AlgHom.commutes, mul_assoc, ← mul_assoc (f _), ← map_mul,
        inv_mul_cancel₀ hq, map_one, one_mul]
    have hL : (b₀ * f q⁻¹) • PullbackModule.toBase R.zp T₀ (o • t) ∈ L :=
      L.smul_mem _ (Submodule.subset_span (Set.mem_range_self (o • t)))
    convert hL using 1
    apply S.split.injective
    rw [LinearEquiv.apply_symm_apply, ← algebraMap_smul R.K (b₀ * f q⁻¹), map_smul]
    funext τ
    change u (e (b₀ ⊗ₜ[ℚ_[p]] x) τ) • PullbackModule.tmul (k.factor τ) 1 t =
      u (b₀ * f q⁻¹) • S.split (PullbackModule.toBase R.zp T₀ (o • t)) τ
    rw [PullbackModule.toBase_apply, S.split_tmul, PullbackModule.tmul_smul, one_mul, he]
    conv_rhs =>
      rw [← mul_one (k.factor τ o), ← PullbackModule.smul_tmul, ← mul_smul]
    have hfac : k.factor τ o = u (R.lift τ (k.incl o)) := rfl
    rw [hfac, ← map_mul, hcoeff]

private theorem hodge_split_span (S : HodgeSpecialization b) (x : K₀) :
    x ∈ spanGen₀ ↔ ∀ τ, S.split x τ ∈ spanGen[τ] := by
  classical
  let L := spanGen₀
  constructor
  · intro hx τ
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      rw [PullbackModule.toBase_apply, S.split_tmul]
      exact Submodule.subset_span ⟨t, PullbackModule.toBase_apply _ t⟩
    | zero => rw [map_zero, Pi.zero_apply]; exact Submodule.zero_mem _
    | add x y hx hy h₁ h₂ => rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ h₁ h₂
    | smul c x hx h₁ =>
      rw [← algebraMap_smul R.K c, map_smul, Pi.smul_apply, algebraMap_smul]
      exact Submodule.smul_mem _ _ h₁
  · intro hx
    have hins (τ) (y : V[τ]) (hy : y ∈ spanGen[τ]) : S.split.symm (Pi.single τ y) ∈ L := by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, rfl⟩ := hz
        have he : Pi.single τ (PullbackModule.toBase (k.factor τ) T₀ t) =
            fun κ => algebraMap R.B R.K ((Pi.single τ 1 : (k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) → R.B) κ) •
              PullbackModule.tmul (k.factor κ) 1 t := by
          funext κ
          by_cases h : κ = τ
          · subst κ
            rw [Pi.single_eq_same, Pi.single_eq_same, map_one, one_smul, PullbackModule.toBase_apply]
          · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, zero_smul]
        rw [he]
        exact hodge_split_coefficients S t _
      | zero => rw [Pi.single_zero, map_zero]; exact L.zero_mem
      | add x y hx hy h₁ h₂ =>
        rw [Pi.single_add, map_add]
        exact L.add_mem h₁ h₂
      | smul c x hx h₁ =>
        rw [← algebraMap_smul R.K c, Pi.single_smul, map_smul, algebraMap_smul]
        exact L.smul_mem _ h₁
    let : Fintype (k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) := Fintype.ofFinite _
    have hsum := Submodule.sum_mem L (t := Finset.univ) (fun τ _ => hins τ (S.split x τ) (hx τ))
    have hsum_eq : (∑ τ, Pi.single τ (S.split x τ)) = S.split x := by
      funext τ
      rw [Finset.sum_apply, Fintype.sum_pi_single]
    rw [← map_sum, hsum_eq, LinearEquiv.symm_apply_apply] at hsum
    exact hsum

end TrivialModification

/-- Paper: Complete Example IV.2.7.3.2, p. 435. Any comparison identifying
the two lattices gives the trivial filtration and original completed lattice. -/
theorem unchanged_modification {d : DiscPeriods J} {j : ℕ} {k : DiscFields d j}
    {b : HodgeReduction k X} (S : HodgeSpecialization b) (h : IdentifiesLattices X v w U.hw j) :
    (∀ n : ℤ, b.fil n = if n ≤ 0 then ⊤ else ⊥) ∧
      S.pair.Ξ = Submodule.span R.B
        (Set.range (PullbackModule.toBase R.zp (PullbackModule k.specialize X.carrier))) := by
  have hfil := unchanged_filtration (b := b) h
  refine ⟨hfil, ?_⟩
  ext x
  rw [S.components, rees_of_trivial_filtration S hfil, hodge_split_span S]
  refine ⟨?_, fun hx => ⟨hx _, fun τ _ => hx τ⟩⟩
  rintro ⟨h₀, hrest⟩ τ
  by_cases hτ : τ = k.ι.comp k.step
  · subst τ
    exact h₀
  · exact hrest τ hτ

section RationalLine

variable {gQ : Ground ℚ ℚ} {cQ : CoherentGenerators gQ} (GQ : IntegralModel cQ)
variable (vQ : HeightOneSpectrum (𝓞 ℚ))

section

private theorem rational_uniformizer_associated (vQ : HeightOneSpectrum (𝓞 ℚ)) :
    Associated (canonicalLocalUniformizer vQ) (residueChar vQ : vQ.adicCompletionIntegers ℚ) := by
  have hm : (residueChar vQ : 𝓞 ℚ) ∈ vQ.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero (𝓞 ℚ ⧸ vQ.asIdeal) (residueChar vQ)
  have he : residueChar vQ = Rat.HeightOneSpectrum.natGenerator vQ := by
    rw [← Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact ((residueChar_prime vQ).dvd_iff_eq (Rat.HeightOneSpectrum.prime_absNorm_asIdeal vQ).ne_one).mp
      ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd vQ).mp hm)
  have hval : Valued.v ((residueChar vQ : vQ.adicCompletionIntegers ℚ) : vQ.adicCompletion ℚ) =
      WithZero.exp (-1 : ℤ) := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) (vQ.adicCompletionIntegers ℚ)),
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_natCast,
      he, Rat.HeightOneSpectrum.valuation_natGenerator]
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer
      (residueChar vQ : vQ.adicCompletionIntegers ℚ)).mpr
    (Valuation.IsUniformizer.is_generator (TauCeti.isUniformizer_adicCompletion_iff.mpr hval))
  exact IsDiscreteValuationRing.associated_of_irreducible _
    (canonicalLocalUniformizer_irreducible vQ) hirr

end

/-- Paper: Complete Example IV.2.7.3.2, p. 434. The chosen local uniformizer
used in uniformizerTwistLine is associated to p, and that line has trivial
lattice modification. -/
theorem rational_uniformizer_twist (h : vQ.asIdeal.LiesOver vQ.asIdeal) :
    Associated (canonicalLocalUniformizer vQ) (residueChar vQ : vQ.adicCompletionIntegers ℚ) ∧
    IdentifiesLattices (uniformizerTwistLine GQ vQ vQ h) vQ vQ h 0 := by
  exact ⟨rational_uniformizer_associated vQ,
    uniformizerTwistLine_identifiesLattices GQ vQ vQ h vQ vQ h 0⟩

section

private theorem prime_unit_division (u w' : HeightOneSpectrum (𝓞 ℚ))
    (hw' : w'.asIdeal.LiesOver u.asIdeal) (j : ℕ) :
    IsUnit (residueChar u : DivisionDisc GQ u w' (𝓞 ℚ) j) := by
  let s := canonicalLocalGround gQ hw'
  let k := (LocalDisc.fromBase ℚ ℚ w' (𝓞 ℚ)).comp
    (PowerSeries.C.comp s.intMap)
  have hπ : k (canonicalLocalUniformizer u) = localDiscUniformizer ℚ ℚ u w' (𝓞 ℚ) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, canonicalLocalUniformizer_eq, s.intMap_extends]
    rfl
  have h := (rational_uniformizer_associated u).map k
  rw [hπ, map_natCast] at h
  let f := algebraMap (LocalDisc ℚ ℚ w' (𝓞 ℚ)) (LocalDiscInv ℚ ℚ u w' (𝓞 ℚ))
  have hu := (h.map f).isUnit_iff.mp
    (IsLocalization.Away.algebraMap_isUnit (S := LocalDiscInv ℚ ℚ u w' (𝓞 ℚ))
      (localDiscUniformizer ℚ ℚ u w' (𝓞 ℚ)))
  have hu' := hu.map (algebraMap (LocalDiscInv ℚ ℚ u w' (𝓞 ℚ)) (DivisionDisc GQ u w' (𝓞 ℚ) j))
  simpa only [map_natCast] using hu'

end

/-- Paper: Complete Example IV.2.7.3.2, p. 434. The prime itself is
invertible on the punctured rational division disc. -/
theorem prime_unit_punctured (u w' : HeightOneSpectrum (𝓞 ℚ))
    (hw' : w'.asIdeal.LiesOver u.asIdeal) (j : ℕ) :
    IsUnit (residueChar u : PuncturedDivisionDisc GQ u w' (𝓞 ℚ) (j + 1)) := by
  simpa only [map_natCast] using (prime_unit_division GQ u w' hw' (j + 1)).map
    (algebraMap (DivisionDisc GQ u w' (𝓞 ℚ) (j + 1)) (PuncturedDivisionDisc GQ u w' (𝓞 ℚ) (j + 1)))

/-- Paper: Complete Example IV.2.7.3.2, p. 434. Use exactly p at the
specified first puncture and 1 elsewhere. This fixes the unit ambiguity
in uniformizerTwistLine without imposing a choice on the global uniformizer. -/
@[expose] def primeTwistLine : Shtuka GQ (𝓞 ℚ) 1 where
  carrier := GlobalDisc ℚ ℚ (𝓞 ℚ)
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_self_rankAtStalk (𝓞 ℚ)
  edge u w' hw' j :=
    letI := Classical.decEq (HeightOneSpectrum (𝓞 ℚ))
    trivialLineEdge GQ (𝓞 ℚ) (canonicalLocalGround gQ hw') j
      (if u = vQ ∧ w' = vQ ∧ j = 0 then (prime_unit_punctured GQ u w' hw' j).unit else 1)

/-- Paper: Complete Example IV.2.7.3.2, p. 434. The first edge has scalar p. -/
theorem primeTwistLine_scalar (h : vQ.asIdeal.LiesOver vQ.asIdeal) :
    PullbackModule.selfEquiv (globalToPuncturedDisc GQ vQ vQ (𝓞 ℚ) 1)
      ((primeTwistLine GQ vQ).edge vQ vQ h 0
        (PullbackModule.tmul (puncturedDiscFrob GQ (𝓞 ℚ) (canonicalLocalGround gQ h) 0)
          1 (PullbackModule.tmul (globalToPuncturedDisc GQ vQ vQ (𝓞 ℚ) 0)
            1 (1 : GlobalDisc ℚ ℚ (𝓞 ℚ))))) = residueChar vQ := by
  simp only [primeTwistLine, trivialLineEdge, and_self, ite_true]
  erw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,
    PullbackModule.compEquiv_tmul, PullbackModule.selfEquiv_tmul, map_one, map_one, mul_one, mul_one]
  change (↑(prime_unit_punctured GQ vQ vQ h 0).unit : PuncturedDivisionDisc GQ vQ vQ (𝓞 ℚ) 1) *
    1 = _
  rw [mul_one, IsUnit.unit_spec]

section LineLatticeHelpers

-- As in Shtukas, extend multiplication by an integral unit to the punctured disc.
private def integralScalarEdge (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    (u : (DivisionDisc G v w (𝓞 F) (j + 1))ˣ) :
    PullbackModule (divisionDiscFrob G (𝓞 F) s j)
      (PullbackModule (globalToDivisionDisc G v w (𝓞 F) j) (GlobalDisc F H (𝓞 F)))
      ≃ₗ[DivisionDisc G v w (𝓞 F) (j + 1)]
      PullbackModule (globalToDivisionDisc G v w (𝓞 F) (j + 1)) (GlobalDisc F H (𝓞 F)) :=
  ((PullbackModule.compEquiv _ _ _).trans
      (PullbackModule.selfEquiv
        ((divisionDiscFrob G (𝓞 F) s j).comp (globalToDivisionDisc G v w (𝓞 F) j)))).trans
    ((LinearEquiv.smulOfUnit u).trans (PullbackModule.selfEquiv _).symm)

private theorem integralScalarEdge_baseChange (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    (u : (DivisionDisc G v w (𝓞 F) (j + 1))ˣ) :
    let k := algebraMap (DivisionDisc G v w (𝓞 F) (j + 1)) (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
    let M := GlobalDisc F H (𝓞 F)
    (divisionToPuncturedEquiv G v w (𝓞 F) (j + 1) M).toLinearMap.comp
      ((PullbackModule.map k (integralScalarEdge G s j u).toLinearMap).comp
        (frobDivisionToPuncturedEquiv G s (𝓞 F) j M).symm.toLinearMap) =
      (trivialLineEdge G (𝓞 F) s j (Units.map k.toMonoidHom u)).toLinearMap := by
  dsimp only
  apply PullbackModule.semilinear_ext (g := RingHom.id (PuncturedDivisionDisc G v w (𝓞 F) (j + 1)))
  intro z
  induction z using PullbackModule.inductionOn with
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]
  | tmul q m =>
    have hm := RingHom.congr_fun (frobDivisionToPunctured_ringHom_eq G s (𝓞 F) j) m
    simp only [RingHom.comp_apply] at hm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      frobDivisionToPuncturedEquiv_symm_tmul, divisionToPuncturedEquiv_tmul, PullbackModule.map_tmul,
      integralScalarEdge, trivialLineEdge, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
      PullbackModule.selfEquiv_tmul, PullbackModule.selfEquiv_symm_apply, LinearEquiv.smulOfUnit,
      DistribMulAction.toLinearEquiv_apply, Units.smul_def, smul_eq_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_one, map_mul, one_mul, mul_one,
      RingHom.comp_apply, hm]
    rw [mul_left_comm]

end LineLatticeHelpers

/-- Paper: Complete Example IV.2.7.3.2, p. 434. The actual p-matrix
identifies lattices, so unchanged_modification applies. -/
theorem primeTwistLine_trivial (h : vQ.asIdeal.LiesOver vQ.asIdeal) :
    IdentifiesLattices (primeTwistLine GQ vQ) vQ vQ h 0 := by
  have hw : @Ideal.LiesOver (𝓞 ℚ) _ (𝓞 ℚ) _ (inst_ringOfIntegersAlgebra ℚ ℚ)
      vQ.asIdeal vQ.asIdeal := h
  let s := canonicalLocalGround gQ hw
  let k := algebraMap (DivisionDisc GQ vQ vQ (𝓞 ℚ) 1) (PuncturedDivisionDisc GQ vQ vQ (𝓞 ℚ) 1)
  let u := (prime_unit_division GQ vQ vQ hw 1).unit
  have hu : Units.map k.toMonoidHom u = (prime_unit_punctured GQ vQ vQ hw 0).unit := by
    apply Units.ext
    simp only [u, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec, map_natCast]
  have hedge : (primeTwistLine GQ vQ).edge vQ vQ hw 0 =
      trivialLineEdge GQ (𝓞 ℚ) s 0 (Units.map k.toMonoidHom u) := by
    simp only [primeTwistLine, and_self, ite_true, hu]
    rfl
  exact (identifiesLattices_iff (primeTwistLine GQ vQ) vQ vQ hw 0).mpr
    ⟨integralScalarEdge GQ s 0 u, (integralScalarEdge_baseChange GQ s 0 u).trans
      (congrArg LinearEquiv.toLinearMap hedge.symm)⟩

end RationalLine

/-- Paper: Complete Example IV.2.7.3.2, p. 435. Joint witness for the
trivial flag and the obstruction on the integral line at the same prime. -/
theorem nonextension_witness (p : ℕ) [Fact p.Prime] :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ))
      (R : DeRhamPeriods p) (U : DivisionTower G v v p) (J : PeriodEvaluation R U)
      (d : DiscPeriods J) (k : DiscFields d 0) (b : HodgeReduction k (primeTwistLine G v)),
      residueChar v = p ∧ Nonempty (HodgeSpecialization b) ∧ b.fil 0 = ⊤ ∧ b.fil 1 = ⊥ ∧
      Function.Injective R.awayToDeRham ∧
      ¬ ∃ u : (Localization.Away R.ξ)ˣ, R.awayToDeRham u = (p : R.K) := by
  obtain ⟨g, c, G, v, R, U, J, d, _⟩ := period_specialization_witness p
  obtain ⟨k⟩ := discFields_exist d 0
  obtain ⟨b⟩ := hodgeReduction_exists k (primeTwistLine G v)
  obtain ⟨S⟩ := specializeHodge b
  have hf := (unchanged_modification S (primeTwistLine_trivial G v U.hw)).1
  exact ⟨g, c, G, v, R, U, J, d, k, b, U.below, ⟨S⟩,
    (hf 0).trans (ite_eq_left le_rfl), (hf 1).trans (ite_eq_right (by decide)),
    R.awayToDeRham_injective, R.no_integral_line⟩

end Masullo.PartIV.Shtukas
