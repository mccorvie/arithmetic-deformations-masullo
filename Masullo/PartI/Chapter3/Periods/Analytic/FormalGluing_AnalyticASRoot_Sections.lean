module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Rational

/-!
# Artin–Schreier equations on tilted sections

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; BMS §5; Sch1 Theorem 9.3. For `ϖ` in the tilt of the
integers of `C` let `𝒪̂^♭ = 𝒪̂^+♭[1/ϖ]` (`rationalTilt`). Let `Z → Y` be a morphism of pro-étale objects
whose completed integral functions are given by a morphism of Huber pairs
`φ : (T, T⁺) → (U, U⁺)`.

* `tiltSection`: the map `T♭ → 𝒪̂^♭(Y)`, defined on the whole tilt and not only on `T♭⁺`.
* `tiltSection_natural`: compatibility with `φ♭`.
* `artinSchreier_rational`: a solution of `y ^ p - y = φ♭(a)` in `U♭` gives a solution of
  `F(y) - y = res(a)` in `𝒪̂^♭(Z)`, for every `a ∈ T♭`.
* `artinSchreier_cleared`: the same equation in `𝒪̂^+♭(Z)`, after clearing denominators.
* `artinSchreier_integral`: if `a` is integral, the solution is a section of `𝒪̂^+♭`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime]

private theorem split_exponent {p : ℕ} (h : 0 < p) (N : ℕ) : p * N = N * (p - 1) + N := by
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h, Nat.mul_comm]

section Sheaf
variable (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C))) (ϖ : PreTilt 𝒪[c.C] p.val)

/-- Paper: BMS §5. The section of the tilted integral sheaf given by an element of the tilt of the
base. -/
@[expose] def tiltParameter : GlobalSection (tiltedSheaf S Γ p.val).obj where
  val X := ((tiltBase S Γ c b).app X).hom (ULift.up ϖ)
  map_val {_ _} f :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((tiltBase S Γ c b).naturality f))
      (ULift.up ϖ)).symm

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. The rational tilted
sheaf `𝒪̂^♭ = 𝒪̂^+♭[1/ϖ]`. The case of interest is `ϖ = p♭`. -/
@[expose] def rationalTilt : Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  awaySheaf (tiltedSheaf S Γ p.val) (tiltParameter S Γ c b ϖ)

/-- The map from the integral tilted sheaf to the rational one. -/
@[expose] def toRationalTilt : tiltedSheaf S Γ p.val ⟶ rationalTilt S Γ c b ϖ :=
  toAwaySheaf (tiltedSheaf S Γ p.val) (tiltParameter S Γ c b ϖ)

end Sheaf

variable {S Γ} {Y Z : (objects S).FullSubcategory} {A : Stages Y.obj ℕᵒᵖ} {A' : Stages Z.obj ℕᵒᵖ}
  {c : Cyclo p} {b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C))} {ϖ : PreTilt 𝒪[c.C] p.val}

section Object
variable {T : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] [Nontrivial T]
  {Q : Pair T} (u : StageMaps A Γ p.val Q.plus) {δ : (Q.tilt (p := p.val)).plus}

omit [Nontrivial T] in
/-- The tilt is the localization of the integral tilt at a pseudouniformizer. -/
theorem tilt_isLocalization (hδ : IsPseudoUniformizer δ.val) : IsLocalization.Away δ (uniformTilt p.val T) :=
  (Q.tilt (p := p.val)).plus.isLocalizationAway_of_isOpen
    (Q.tilt (p := p.val)).isRingOfIntegralElements.isOpen δ hδ.isTopologicallyNilpotent hδ.isUnit

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. The elements of the
tilt `T♭`, not necessarily integral, as sections of `𝒪̂^♭`. -/
def tiltSection (hδ : IsPseudoUniformizer δ.val)
    (hu : integralEval u δ = (tiltParameter S Γ c b ϖ).val (op Y)) :
    uniformTilt p.val T →+* (rationalTilt S Γ c b ϖ).obj.obj (op Y) :=
  have := tilt_isLocalization hδ
  rationalSection (uniformTilt p.val T) (integralEval u) hu

/-- On the integral tilt the sections come from the integral tilted sheaf. -/
theorem tiltSection_integral (hδ : IsPseudoUniformizer δ.val)
    (hu : integralEval u δ = (tiltParameter S Γ c b ϖ).val (op Y))
    (x : (Q.tilt (p := p.val)).plus) :
    tiltSection u hδ hu x.val =
      ((toRationalTilt S Γ c b ϖ).hom.app (op Y)).hom (integralEval u x) :=
  have := tilt_isLocalization hδ
  rationalSection_algebraMap (integralEval u) hu x

end Object

section Natural
variable {T U : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] [Nontrivial T]
  [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U]
  [IsTateRing U] [CompleteSpace U] [T2Space U] [IsUniform U]
  [Fact (IsTopologicallyNilpotent (p.val : U))] [IsTateRing (uniformTilt p.val U)] [Nontrivial U]
  {Q : Pair T} {Q' : Pair U} (u : StageMaps A Γ p.val Q.plus) (u' : StageMaps A' Γ p.val Q'.plus)
  (φ : Pair.Hom Q Q')

omit [Nontrivial T] [Nontrivial U] in
theorem homTiltPlus_uniformizer {δ : (Q.tilt (p := p.val)).plus} (hδ : IsPseudoUniformizer δ.val) :
    IsPseudoUniformizer (homTiltPlus φ δ).val :=
  hδ.map (φ.tilt (p := p.val)).continuous_toRingHom

variable (r : Z ⟶ Y) (t : A'.F ⟶ A.F)

/-- The section `ϖ` over the source is the image of the same element. -/
theorem integralEval_parameter {δ : (Q.tilt (p := p.val)).plus}
    (h : A'.Represents A r.hom t)
    (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = homPlus φ (u.map n x))
    (hu : integralEval u δ = (tiltParameter S Γ c b ϖ).val (op Y)) :
    integralEval u' (homTiltPlus φ δ) = (tiltParameter S Γ c b ϖ).val (op Z) :=
  (integralEval_natural u u' φ r t h hφ δ).symm.trans
    ((congrArg ((tiltedSheaf S Γ p.val).obj.map r.op).hom hu).trans
      ((tiltParameter S Γ c b ϖ).map_val r.op))

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; Sch1 Theorem 9.3. The sections given by
elements of the tilts are compatible with restriction. -/
theorem tiltSection_natural {δ : (Q.tilt (p := p.val)).plus}
    (h : A'.Represents A r.hom t)
    (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = homPlus φ (u.map n x))
    (hδ : IsPseudoUniformizer δ.val)
    (hu : integralEval u δ = (tiltParameter S Γ c b ϖ).val (op Y))
    (x : uniformTilt p.val T) :
    ((rationalTilt S Γ c b ϖ).obj.map r.op).hom (tiltSection u hδ hu x) =
      tiltSection u' (homTiltPlus_uniformizer φ hδ)
        (integralEval_parameter u u' φ r t h hφ hu) ((φ.tilt (p := p.val)).toRingHom x) := by
  have := tilt_isLocalization hδ
  have := tilt_isLocalization (homTiltPlus_uniformizer φ hδ)
  exact rationalSection_natural (integralEval u) (integralEval u') hu
    (integralEval_parameter u u' φ r t h hφ hu) r.op (homTiltPlus φ)
    (φ.tilt (p := p.val)).toRingHom (fun _ ↦ rfl) (integralEval_natural u u' φ r t h hφ) x

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The Artin–Schreier equation
on rational tilted sections.** A solution of `y ^ p - y = φ♭(a)` in the tilt gives a solution of
`F(y) - y = res(a)` in the sections of `𝒪̂^♭`. The element `a` of the tilt is arbitrary. -/
theorem artinSchreier_rational {δ : (Q.tilt (p := p.val)).plus}
    (h : A'.Represents A r.hom t)
    (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = homPlus φ (u.map n x))
    (hδ : IsPseudoUniformizer δ.val)
    (hu : integralEval u δ = (tiltParameter S Γ c b ϖ).val (op Y))
    (a : uniformTilt p.val T) (y : uniformTilt p.val U)
    (hy : y ^ p.val - y = (φ.tilt (p := p.val)).toRingHom a) :
    tiltSection u' (homTiltPlus_uniformizer φ hδ)
        (integralEval_parameter u u' φ r t h hφ hu) y ^ p.val -
      tiltSection u' (homTiltPlus_uniformizer φ hδ)
        (integralEval_parameter u u' φ r t h hφ hu) y =
      ((rationalTilt S Γ c b ϖ).obj.map r.op).hom (tiltSection u hδ hu a) := by
  rw [← map_pow, ← map_sub, hy]
  exact (tiltSection_natural u u' φ r t h hφ hδ hu a).symm

omit [Nontrivial U] in
/-- A solution of the equation `x ^ p - d x = e` with `d` and `e` integral is integral. -/
theorem mem_plus_of_artinSchreier {x : uniformTilt p.val U} (d : (Q'.tilt (p := p.val)).plus)
    (hx : x ^ p.val - d.val * x ∈ (Q'.tilt (p := p.val)).plus) :
    x ∈ (Q'.tilt (p := p.val)).plus := by
  have hi := (Q'.tilt (p := p.val)).isRingOfIntegralElements.isIntegrallyClosedIn
  let z : (Q'.tilt (p := p.val)).plus := ⟨_, hx⟩
  have h : IsIntegral (Q'.tilt (p := p.val)).plus x := by
    refine ⟨Polynomial.X ^ p.val - (Polynomial.C d * Polynomial.X + Polynomial.C z), ?_, ?_⟩
    · refine Polynomial.monic_X_pow_sub ((Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_))
      · exact (Polynomial.degree_C_mul_X_le d).trans_lt (by exact_mod_cast hp.out.one_lt)
      · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
      change x ^ p.val - (d.val * x + (x ^ p.val - d.val * x)) = 0
      ring
  obtain ⟨w, hw⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  exact hw ▸ w.property

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The integral case.** If `a`
is integral, the solution is a section of the integral tilted sheaf `𝒪̂^+♭`. -/
theorem artinSchreier_integral (h : A'.Represents A r.hom t)
    (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = homPlus φ (u.map n x))
    (a : (Q.tilt (p := p.val)).plus) (y : uniformTilt p.val U)
    (hy : y ^ p.val - y = (φ.tilt (p := p.val)).toRingHom a.val) :
    ∃ hm : y ∈ (Q'.tilt (p := p.val)).plus,
      integralEval u' ⟨y, hm⟩ ^ p.val - integralEval u' ⟨y, hm⟩ =
        ((tiltedSheaf S Γ p.val).obj.map r.op).hom (integralEval u a) := by
  have hm : y ∈ (Q'.tilt (p := p.val)).plus :=
    mem_plus_of_artinSchreier 1 (by
      rw [OneMemClass.coe_one, one_mul, hy]
      exact (φ.tilt (p := p.val)).map_mem_plus _ a.property)
  refine ⟨hm, ?_⟩
  rw [← map_pow, ← map_sub, integralEval_natural u u' φ r t h hφ a]
  exact congrArg (integralEval u') (Subtype.ext hy)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The equation without
denominators.** For an arbitrary `a` in the tilt there is an `N` such that `ϖ ^ (p N) a` and
`z = ϖ ^ N y` are integral, and `F(z) - ϖ ^ (N (p - 1)) z = res(ϖ ^ (p N) a)` in the sections of the
integral tilted sheaf. -/
theorem artinSchreier_cleared {δ : (Q.tilt (p := p.val)).plus}
    (h : A'.Represents A r.hom t)
    (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = homPlus φ (u.map n x))
    (hδ : IsPseudoUniformizer δ.val)
    (hu : integralEval u δ = (tiltParameter S Γ c b ϖ).val (op Y))
    (a : uniformTilt p.val T) (y : uniformTilt p.val U)
    (hy : y ^ p.val - y = (φ.tilt (p := p.val)).toRingHom a) :
    ∃ (N : ℕ) (a' : (Q.tilt (p := p.val)).plus) (z : (Q'.tilt (p := p.val)).plus),
      a'.val = δ.val ^ (p.val * N) * a ∧
      z.val = (φ.tilt (p := p.val)).toRingHom δ.val ^ N * y ∧
      integralEval u' z ^ p.val -
          (tiltParameter S Γ c b ϖ).val (op Z) ^ (N * (p.val - 1)) * integralEval u' z =
        ((tiltedSheaf S Γ p.val).obj.map r.op).hom (integralEval u a') := by
  have := tilt_isLocalization hδ
  obtain ⟨N, a₀, ha₀⟩ := IsLocalization.Away.surj δ a
  let a' : (Q.tilt (p := p.val)).plus := δ ^ (N * (p.val - 1)) * a₀
  have ha' : a'.val = δ.val ^ (p.val * N) * a := by
    have e : a₀.val = a * δ.val ^ N := ha₀.symm
    have e' : p.val * N = N * (p.val - 1) + N := split_exponent hp.out.pos N
    change δ.val ^ (N * (p.val - 1)) * a₀.val = _
    rw [e, e', pow_add]
    ring
  let δ' := homTiltPlus φ δ
  let z₀ : uniformTilt p.val U := δ'.val ^ N * y
  have hz₀ : z₀ ^ p.val - (δ' ^ (N * (p.val - 1))).val * z₀ = (homTiltPlus φ a').val := by
    have e₁ : (homTiltPlus φ a').val = δ'.val ^ (p.val * N) * (y ^ p.val - y) := by
      rw [hy]
      change (φ.tilt (p := p.val)).toRingHom a'.val = _
      rw [ha', map_mul, map_pow]
      rfl
    have e₂ : p.val * N = N * (p.val - 1) + N := split_exponent hp.out.pos N
    rw [e₁, SubmonoidClass.coe_pow, mul_pow, ← pow_mul, mul_comm N p.val, mul_sub]
    congr 1
    rw [e₂, pow_add]
    ring
  have hz : z₀ ∈ (Q'.tilt (p := p.val)).plus :=
    mem_plus_of_artinSchreier (δ' ^ (N * (p.val - 1))) (hz₀ ▸ (homTiltPlus φ a').property)
  refine ⟨N, a', ⟨z₀, hz⟩, ha', rfl, ?_⟩
  rw [integralEval_natural u u' φ r t h hφ a', ← integralEval_parameter u u' φ r t h hφ hu,
    ← map_pow, ← map_pow, ← map_mul, ← map_sub]
  exact congrArg (integralEval u') (Subtype.ext hz₀)

end Natural

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
