module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Kummer

/-!
# Local solutions of Artin–Schreier equations at one coefficient

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3; BMS §5. Let `X` be a locally
noetherian analytic space over the integers of `C` in which `p` is invertible, let `𝒪̂^+♭` be the integral
tilted sheaf on its pro-étale site and let `t = p♭`. The `n`-th coefficient of a section of `𝒪̂^+♭` is a section
of `𝒪⁺/p`, and the `n`-th coefficient of `t` is the class of `w = p^(1/p^n)`.

* `exists_residue_root`: for a section `z` of `𝒪⁺/p` and an exponent `k` the equation `r ^ p - w ^ k r = z` has a
  solution in `𝒪⁺` modulo `p` on a pro-étale covering. This comes from a finite étale covering.
* `coefficient_surjective`: every section of `𝒪⁺/p` is, on a pro-étale covering, the `n`-th coefficient of a
  section of `𝒪̂^+♭`. This comes from a tower of `p`-power roots.
* `exists_coefficient_root`: the combination. For a section `z` of `𝒪⁺/p` there is, on a pro-étale covering, a
  section `x` of `𝒪̂^+♭` such that the `n`-th coefficient of `x ^ p - t ^ k x` is `z`.
* `exists_tilted_root_at`: for a section `a` of `𝒪̂^+♭` there is, on a pro-étale covering, a section `x` such that
  `x ^ p - t ^ (m (p - 1)) x` and `a` have the same `n`-th coefficient.
* `circle_coefficient_root`, `circle_tilted_root_at`: the case of the analytic circle.
* `circle_numerator_root`: on the circle, the equation `x ^ p - t ^ (m (p - 1)) x = t ^ (p m - d) a` at one
  coefficient `n`, for suitable `m` and `n` with `d ≤ p m < p ^ n`.

Scope: these are statements about one coefficient `n`. The passage to all coefficients is not done here.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity (leg)
open AnalyticASRoot AnalyticCoker
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Scalars
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

/-- A natural number prime to `p` is a unit in the integers of `C`. -/
theorem integer_isUnit {m : ℕ} (hm : m.Coprime p.val) : IsUnit (m : 𝒪[c.C]) := by
  have hp' : ¬ IsUnit (p.val : 𝒪[c.C]) := Fact.out
  obtain ⟨u, v, h⟩ := (Nat.isCoprime_iff_coprime.mpr hm)
  have h := congrArg (Int.cast : ℤ → 𝒪[c.C]) h
  push_cast at h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with h | h
  · exact isUnit_of_mul_isUnit_right h
  · exact absurd (isUnit_of_mul_isUnit_right h) hp'

/-- If `p` is invertible in a ring with a map from the integers of `C`, then all nonzero natural numbers are. -/
theorem natCast_isUnit {A : Type} [CommRing A] (φ : 𝒪[c.C] →+* A) (h : IsUnit (p.val : A)) (m : ℕ) (hm : m ≠ 0) :
    IsUnit (m : A) := by
  obtain ⟨e, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p.val hp.out.ne_one
  have hn' : n.Coprime p.val := ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn).symm
  have h' := (integer_isUnit c hn').map φ
  rw [map_natCast] at h'
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (h.pow e).mul h'

end Scalars

section Lift
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

include c b in
/-- A compatible system of `p`-power roots of an integral function gives a section of the tilted sheaf whose
`n`-th coefficient is the class of this function. -/
theorem exists_section_of_roots {V : (objects S).FullSubcategory} (n : ℕ)
    (σ : ℕ → (integralPresheaf S Γ).obj (op V)) (hσ : ∀ m, σ (m + 1) ^ p.val = σ m) :
    ∃ x : (tiltedSheaf S Γ p.val).obj.obj (op V),
      coefficient S Γ p.val n (op V) x = classHom S Γ p V (σ 0) := by
  by_cases h : IsUnit (p.val : (integralPresheaf S Γ).obj (op V))
  · have h₀ : classHom S Γ p V (σ 0) = classHom S Γ p V 0 :=
      congrArg ((toMod S Γ p.val).app (op V)).hom ((modClass_eq S Γ p.val).mpr h.dvd)
    exact ⟨0, by rw [h₀, map_zero, map_zero]⟩
  · have : Fact (¬ IsUnit (p.val : (integralPresheaf S Γ).obj (op V))) := ⟨h⟩
    let τ (m : ℕ) : (integralPresheaf S Γ).obj (op V) := σ (m - n) ^ p.val ^ (n - m)
    have hτ (m : ℕ) : τ (m + 1) ^ p.val = τ m := by
      change (σ (m + 1 - n) ^ p.val ^ (n - (m + 1))) ^ p.val = σ (m - n) ^ p.val ^ (n - m)
      rcases Nat.lt_or_ge m n with hm | hm
      · rw [Nat.sub_eq_zero_of_le (by omega : m + 1 ≤ n), Nat.sub_eq_zero_of_le hm.le, ← pow_mul, ← pow_succ]
        congr 2
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ m + 1), Nat.sub_eq_zero_of_le hm, pow_zero, pow_one, pow_one,
          Nat.sub_add_comm hm, hσ]
    refine ⟨sectionOfTilt S Γ c b (op V) (RingEquiv.refl _) (PreTilt.ofRoots τ hτ), ?_⟩
    rw [coefficient_sectionOfTilt, PreTilt.coeff_ofRoots]
    have e : τ n = σ 0 := by
      change σ (n - n) ^ p.val ^ (n - n) = σ 0
      rw [Nat.sub_self, pow_zero, pow_one]
    rw [e]
    rfl

end Lift

section Space
variable {X : AdicSpace.{0}} [HasFiniteLimits (AnalyticEtale X)]
  {p : Nat.Primes} [hp : Fact p.val.Prime]

/-- The integers of `C` as integral functions on `X`. -/
@[expose] def baseScalar (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X)))) :
    𝒪[c.C] →+* adicPlus.obj (op X) := stageScalar (analyticPlus X) c b (AnalyticEtale.base hX)

theorem pullScalar_baseScalar (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X)))) (x : 𝒪[c.C]) (W : AnalyticEtale X) :
    pullScalar (baseScalar hX c b x) W = stageScalar (analyticPlus X) c b W x := by
  let π : W ⟶ AnalyticEtale.base hX := AnalyticEtale.homMk W.π (Category.comp_id _)
  have e : π ≫ terminal.from _ = terminal.from W := terminal.hom_ext _ _
  rw [stageScalar, ← e, op_comp, Functor.map_comp]
  rfl

/-- Every integral function on a pro-étale object comes from a map to an étale space. -/
theorem exists_stage (hX : X.IsLocallyNoetherianAnalytic)
    {V : (objects (analyticData X hX)).FullSubcategory}
    (f : (integralPresheaf (analyticData X hX) (analyticPlus X)).obj (op V)) :
    ∃ (W : AnalyticEtale X) (i : V ⟶ (ν (analyticData X hX)).obj W) (y : (analyticPlus X).obj (op W)),
      (stageMap (analyticData X hX) (analyticPlus X) i).hom y = f := by
  obtain ⟨I, _, _, A, -⟩ := Stages.of_mem (analyticData X hX) V.property
  obtain ⟨i, y, h⟩ := stage_exists (analyticData X hX) (analyticPlus X) A f
  exact ⟨_, leg (analyticData X hX) A i, y, h⟩

theorem nat_isUnit (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))))
    (h : IsUnit (p.val : globalFunctions.obj (op X))) (m : ℕ) (hm : m ≠ 0) :
    IsUnit (m : globalFunctions.obj (op X)) :=
  natCast_isUnit c ((plusVal X).comp (baseScalar hX c b)) h m hm

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Roots modulo `p`.** Let `z` be a
section of `𝒪⁺/p` and let `v` be an element of the integers of `C`. On a pro-étale covering there is an
integral function `r` such that the class of `r ^ p - v r` is `z`. The covering is the pullback of an étale
covering of a stage, on which `r` is a root of a separable polynomial. -/
theorem exists_residue_root (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))))
    (h : IsUnit (p.val : globalFunctions.obj (op X))) (v : 𝒪[c.C])
    {U : (objects (analyticData X hX)).FullSubcategory} (z : (modSheaf (analyticData X hX) (analyticPlus X)
        p.val).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite (analyticData X hX) U, ∀ ⦃V : (objects (analyticData X hX)).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ r : (integralPresheaf (analyticData X hX) (analyticPlus X)).obj (op V),
        classHom (analyticData X hX) (analyticPlus X) p V (r ^ p.val - proScalar (analyticData X hX) (analyticPlus X)
            c b V v * r) = ((modSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map g.op).hom z := by
  obtain ⟨R, hR, H⟩ := toMod_local (analyticData X hX) (analyticPlus X) p.val z
  refine covering_trans ?_ hR ?_
  · rintro V V' g k ⟨r, hr⟩
    refine ⟨((integralPresheaf (analyticData X hX) (analyticPlus X)).map k.op).hom r, ?_⟩
    rw [← proScalar_map k v, ← map_mul, ← map_pow, ← map_sub, ← classHom_map, hr, op_comp, Functor.map_comp]
    rfl
  · intro V g hg
    obtain ⟨f, hf⟩ := H g hg
    obtain ⟨W, i, y, rfl⟩ := exists_stage hX f
    obtain ⟨R', hR', H'⟩ := exists_etale_root hX hp.out.two_le (nat_isUnit hX c b h) (baseScalar hX c b v) W y
    rw [← analyticEtaleSite_eq X hX] at hR'
    refine ⟨_, stage_cover (analyticData X hX) i hR', ?_⟩
    rintro V' k ⟨Y, d, l, hd, hl⟩
    obtain ⟨r, hr⟩ := H' d hd
    refine ⟨(stageMap (analyticData X hX) (analyticPlus X) l).hom r, ?_⟩
    have e := map_dvd (stageMap (analyticData X hX) (analyticPlus X) l).hom hr
    rw [map_natCast, map_sub, map_sub, map_mul, map_pow, pullScalar_baseScalar, stageMap_scalar] at e
    have e' : (stageMap (analyticData X hX) (analyticPlus X) l).hom (((analyticPlus X).map d.op).hom y) =
        ((integralPresheaf (analyticData X hX) (analyticPlus X)).map k.op).hom
            ((stageMap (analyticData X hX) (analyticPlus X) i).hom y) :=
      (stageMap_target_apply (analyticData X hX) (analyticPlus X) l d y).trans
        ((congrArg (fun q ↦ (stageMap (analyticData X hX) (analyticPlus X) q).hom y) hl.symm).trans
            (stageMap_source_apply (analyticData X hX) (analyticPlus X) k i y).symm)
    rw [e'] at e
    refine (congrArg ((toMod (analyticData X hX) (analyticPlus X) p.val).app (op V')).hom
        ((modClass_eq (analyticData X hX) (analyticPlus X) p.val).mpr e)).trans ?_
    refine (classHom_map (p := p) k _).symm.trans ((congrArg _ hf).trans ?_)
    rw [op_comp, Functor.map_comp]
    rfl

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 §3 and Theorem 9.3; BMS §5. **The coefficient maps are
locally surjective.** Every section `z` of `𝒪⁺/p` is, on a pro-étale covering, the `n`-th coefficient of a
section of the integral tilted sheaf. -/
theorem coefficient_surjective (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))))
    (h : IsUnit (p.val : globalFunctions.obj (op X))) (n : ℕ)
    {U : (objects (analyticData X hX)).FullSubcategory} (z : (modSheaf (analyticData X hX) (analyticPlus X)
        p.val).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite (analyticData X hX) U, ∀ ⦃V : (objects (analyticData X hX)).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ x : (tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.obj (op V),
        coefficient (analyticData X hX) (analyticPlus X) p.val n (op V) x =
            ((modSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map g.op).hom z := by
  obtain ⟨R, hR, H⟩ := toMod_local (analyticData X hX) (analyticPlus X) p.val z
  refine covering_trans ?_ hR ?_
  · rintro V V' g k ⟨x, hx⟩
    refine ⟨((tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map k.op).hom x, ?_⟩
    refine (coefficient_map (analyticData X hX) (analyticPlus X) p.val k.op n x).symm.trans ((congrArg _ hx).trans ?_)
    rw [op_comp, Functor.map_comp]
    rfl
  · intro V g hg
    obtain ⟨f, hf⟩ := H g hg
    obtain ⟨W, i, y, rfl⟩ := exists_stage hX f
    obtain ⟨R', hR', H'⟩ := exists_pro_roots hX hp.out.two_le (nat_isUnit hX c b h) i y
    refine ⟨R', hR', fun V' k hk ↦ ?_⟩
    obtain ⟨σ, h₁, h₂⟩ := H' k hk
    obtain ⟨x, hx⟩ := exists_section_of_roots (analyticData X hX) (analyticPlus X) c b n σ h₁
    have e : (stageMap (analyticData X hX) (analyticPlus X) (k ≫ i)).hom y =
        ((integralPresheaf (analyticData X hX) (analyticPlus X)).map k.op).hom
        ((stageMap (analyticData X hX) (analyticPlus X) i).hom y) :=
      (stageMap_source_apply (analyticData X hX) (analyticPlus X) k i y).symm
    rw [e] at h₂
    refine ⟨x, hx.trans ?_⟩
    refine (congrArg ((toMod (analyticData X hX) (analyticPlus X) p.val).app (op V')).hom
        ((modClass_eq (analyticData X hX) (analyticPlus X) p.val).mpr h₂)).trans ?_
    refine (classHom_map (p := p) k _).symm.trans ((congrArg _ hf).trans ?_)
    rw [op_comp, Functor.map_comp]
    rfl

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The equation at one
coefficient.** Let `z` be a section of `𝒪⁺/p`, let `n` and `k` be natural numbers and let `t = p♭`. On a pro-étale
covering there is a section `x` of the integral tilted sheaf such that the `n`-th coefficient of
`x ^ p - t ^ k x` is `z`. -/
theorem exists_coefficient_root (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))))
    (h : IsUnit (p.val : globalFunctions.obj (op X))) (n k : ℕ)
    {U : (objects (analyticData X hX)).FullSubcategory} (z : (modSheaf (analyticData X hX) (analyticPlus X)
        p.val).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite (analyticData X hX) U, ∀ ⦃V : (objects (analyticData X hX)).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ x : (tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.obj (op V),
        coefficient (analyticData X hX) (analyticPlus X) p.val n (op V)
            (x ^ p.val - (tiltParameter (analyticData X hX) (analyticPlus X) c b (primeFlat c)).val (op V) ^ k * x) =
          ((modSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map g.op).hom z := by
  obtain ⟨R, hR, H⟩ := exists_residue_root hX c b h (primeRoots c n ^ k) z
  refine covering_trans ?_ hR ?_
  · rintro V V' g l ⟨x, hx⟩
    refine ⟨((tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map l.op).hom x, ?_⟩
    have e : ((tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map l.op).hom
        ((tiltParameter (analyticData X hX) (analyticPlus X) c b (primeFlat c)).val (op V)) =
        (tiltParameter (analyticData X hX) (analyticPlus X) c b (primeFlat c)).val (op V') :=
            (tiltParameter (analyticData X hX) (analyticPlus X) c b (primeFlat c)).map_val l.op
    rw [← e, ← map_pow, ← map_pow, ← map_mul, ← map_sub]
    refine (coefficient_map (analyticData X hX) (analyticPlus X) p.val l.op n _).symm.trans ((congrArg _ hx).trans ?_)
    rw [op_comp, Functor.map_comp]
    rfl
  · intro V g hg
    obtain ⟨r, hr⟩ := H g hg
    obtain ⟨R', hR', H'⟩ := coefficient_surjective hX c b h n (classHom (analyticData X hX) (analyticPlus X) p V r)
    refine ⟨R', hR', fun V' l hl ↦ ?_⟩
    obtain ⟨x, hx⟩ := H' l hl
    refine ⟨x, ?_⟩
    rw [map_sub, map_mul, map_pow, map_pow, coefficient_parameter, hx,
      ← map_pow (classHom (analyticData X hX) (analyticPlus X) p V'),
      ← map_pow (proScalar (analyticData X hX) (analyticPlus X) c b V'), ← proScalar_map l, ← classHom_map,
      ← map_pow, ← map_mul, ← map_sub,
      ← map_pow, ← map_mul, ← map_sub, hr, op_comp, Functor.map_comp]
    rfl

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The equation for a tilted
section at one coefficient.** Let `a` be a section of the integral tilted sheaf. On a pro-étale covering there
is a section `x` such that `x ^ p - t ^ (m (p - 1)) x` and `a` have the same `n`-th coefficient. -/
theorem exists_tilted_root_at (hX : X.IsLocallyNoetherianAnalytic) (c : Cyclo p)
    (b : 𝒪[c.C] →+* (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))))
    (h : IsUnit (p.val : globalFunctions.obj (op X))) (n m : ℕ)
    {U : (objects (analyticData X hX)).FullSubcategory} (a : (tiltedSheaf (analyticData X hX) (analyticPlus X)
        p.val).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite (analyticData X hX) U, ∀ ⦃V : (objects (analyticData X hX)).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ x : (tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.obj (op V),
        coefficient (analyticData X hX) (analyticPlus X) p.val n (op V)
            (x ^ p.val - (tiltParameter (analyticData X hX) (analyticPlus X) c b (primeFlat c)).val (op V) ^
                (m * (p.val - 1)) * x) =
          coefficient (analyticData X hX) (analyticPlus X) p.val n (op V)
              (((tiltedSheaf (analyticData X hX) (analyticPlus X) p.val).obj.map g.op).hom a) := by
  obtain ⟨R, hR, H⟩ := exists_coefficient_root hX c b h n (m * (p.val - 1))
      (coefficient (analyticData X hX) (analyticPlus X) p.val n (op U) a)
  refine ⟨R, hR, fun V g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := H g hg
  exact ⟨x, hx.trans (coefficient_map (analyticData X hX) (analyticPlus X) p.val g.op n a)⟩

end Space

section Circle
open Masullo.Foundations.PrismaticSite.KummerTorus Masullo.Complete.BettiLattices.ProperBeta
open Masullo.Foundations.PrismaticSite.Analytification KummerCircle
attribute [local instance] KummerTorus.nonunit cycloGeometry
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Dc" => fibreTest c circleRing
local notation "Sc" => analyticData (Test.space Dc) (test_noetherian Dc)
local notation "Γc" => analyticPlus (Test.space Dc)

/-- The prime `p` is invertible on the circle. -/
theorem circle_prime_isUnit : IsUnit (p.val : globalFunctions.obj (op (Test.space Dc))) :=
  prime_isUnit Dc (fibreTest_uniformizer c circleRing) (𝟙 _)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The equation at one coefficient
on the circle.** Let `U` be an object of the pro-étale site of the circle and let `z` be a section of `𝒪⁺/p`
over `U`. On a covering of `U` there is a section `x` of `𝒪̂^+♭` such that the `n`-th coefficient of
`x ^ p - t ^ k x` is `z`, where `t = p♭`. -/
theorem circle_coefficient_root (n k : ℕ) {U : (objects Sc).FullSubcategory}
    (z : (modSheaf Sc Γc p.val).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite Sc U, ∀ ⦃V : (objects Sc).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ x : (tiltedSheaf Sc Γc p.val).obj.obj (op V),
        coefficient Sc Γc p.val n (op V)
            (x ^ p.val - (tiltParameter Sc Γc c (circleScalars c) (primeFlat c)).val (op V) ^ k * x) =
          ((modSheaf Sc Γc p.val).obj.map g.op).hom z :=
  exists_coefficient_root (test_noetherian Dc) c (circleScalars c) (circle_prime_isUnit c) n k z

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The equation for a tilted section
on the circle at one coefficient.** Let `a` be a section of `𝒪̂^+♭` over an object `U` of the pro-étale site of the
circle. On a covering of `U` there is a section `x` of `𝒪̂^+♭` such that `x ^ p - t ^ (m (p - 1)) x` and `a` have
the same `n`-th coefficient. -/
theorem circle_tilted_root_at (n m : ℕ) {U : (objects Sc).FullSubcategory}
    (a : (tiltedSheaf Sc Γc p.val).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite Sc U, ∀ ⦃V : (objects Sc).FullSubcategory⦄ (g : V ⟶ U), R g →
      ∃ x : (tiltedSheaf Sc Γc p.val).obj.obj (op V),
        coefficient Sc Γc p.val n (op V)
            (x ^ p.val - (tiltParameter Sc Γc c (circleScalars c) (primeFlat c)).val (op V) ^ (m * (p.val - 1)) * x) =
          coefficient Sc Γc p.val n (op V) (((tiltedSheaf Sc Γc p.val).obj.map g.op).hom a) :=
  exists_tilted_root_at (test_noetherian Dc) c (circleScalars c) (circle_prime_isUnit c) n m a

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **The equation with a numerator
on the circle.** Let `a` be a section of `𝒪̂^+♭` over an object `U` of the pro-étale site of the circle and let `d`
be a natural number. There are `m` and `n` with `d ≤ p m < p ^ n` such that on a covering of `U` there is a section
`x` of `𝒪̂^+♭` for which `x ^ p - t ^ (m (p - 1)) x` and `t ^ (p m - d) a` have the same `n`-th coefficient. -/
theorem circle_numerator_root {U : (objects Sc).FullSubcategory}
    (a : (tiltedSheaf Sc Γc p.val).obj.obj (op U)) (d : ℕ) :
    ∃ m n : ℕ, d ≤ p.val * m ∧ p.val * m < p.val ^ n ∧
      ∃ R ∈ ProEtaleSite Sc U, ∀ ⦃V : (objects Sc).FullSubcategory⦄ (g : V ⟶ U), R g →
        ∃ x : (tiltedSheaf Sc Γc p.val).obj.obj (op V),
          coefficient Sc Γc p.val n (op V)
              (x ^ p.val - (tiltParameter Sc Γc c (circleScalars c) (primeFlat c)).val (op V) ^ (m * (p.val - 1)) * x) =
            coefficient Sc Γc p.val n (op V)
              ((tiltParameter Sc Γc c (circleScalars c) (primeFlat c)).val (op V) ^ (p.val * m - d) *
                ((tiltedSheaf Sc Γc p.val).obj.map g.op).hom a) := by
  let t := tiltParameter Sc Γc c (circleScalars c) (primeFlat c)
  refine ⟨d, p.val * d, Nat.le_mul_of_pos_left d hp.out.pos, Nat.lt_pow_self hp.out.one_lt, ?_⟩
  obtain ⟨R, hR, H⟩ := circle_tilted_root_at c (p.val * d) d (t.val (op U) ^ (p.val * d - d) * a)
  refine ⟨R, hR, fun V g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := H g hg
  have e : ((tiltedSheaf Sc Γc p.val).obj.map g.op).hom (t.val (op U)) = t.val (op V) := t.map_val g.op
  refine ⟨x, hx.trans ?_⟩
  rw [map_mul, map_pow, e]

end Circle
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
