module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Circle
public import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# The section `p♭` of the tilted sheaf

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5; Sch1 Theorem 9.3. The element
`p♭ = (p, p^(1/p), …)` of the tilt of `𝒪_C` gives a section of the tilted integral sheaf over every
object of the pro-étale site. Over an object whose integral functions are described by a Huber pair
`(T, T⁺)` through `StageMaps`, this section is the image of the element `parameter` of the integral
tilt of `T`. This element is a pseudouniformizer, so the elements of `T♭` give sections of the
rational tilted sheaf `𝒪̂^+♭[1/p♭]`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open ArtinSchreier
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

/-- The chosen compatible system of `p`-power roots of `p` in the integers of `C`. -/
def primeRoots : ℕ → 𝒪[c.C] := (exists_prime_roots c).choose

theorem primeRoots_zero : primeRoots c 0 = (p.val : 𝒪[c.C]) := (exists_prime_roots c).choose_spec.1

theorem primeRoots_pow (n : ℕ) : primeRoots c (n + 1) ^ p.val = primeRoots c n :=
  (exists_prime_roots c).choose_spec.2 n

/-- Paper: BMS §5; Sch1 Theorem 9.3. The element `p♭` of the tilt of the integers of `C`. -/
def primeFlat : PreTilt 𝒪[c.C] p.val := PreTilt.ofRoots (primeRoots c) (primeRoots_pow c)

theorem coeff_primeFlat (n : ℕ) :
    PreTilt.coeff n (primeFlat c) = Ideal.Quotient.mk _ (primeRoots c n) :=
  PreTilt.coeff_ofRoots _ _ n

/-- The sharp of `p♭` is `p`. -/
theorem untilt_primeFlat : (primeFlat c).untilt = (p.val : 𝒪[c.C]) :=
  (PreTilt.untilt_ofRoots _ _).trans (primeRoots_zero c)

section Element
variable {T : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] {Q : Pair T}
  (f : 𝒪[c.C] →+* Q.plus)

/-- The image of `p♭` in the integral tilt, for a map from the integers of `C` to the plus ring. -/
def parameter : (Q.tilt (p := p.val)).plus :=
  ⟨uniformTilt.mk (fun n ↦ (f (primeRoots c n)).val) fun n ↦ by
      rw [← SubmonoidClass.coe_pow, ← map_pow, primeRoots_pow], by
    rw [Pair.tilt_plus]
    refine uniformTilt.mem_plusSubring_iff.mpr fun n ↦ ?_
    rw [uniformTilt.coeff_mk]
    exact (f (primeRoots c n)).property⟩

theorem coeff_parameter (n : ℕ) :
    uniformTilt.coeff p.val T n (parameter c f).val = (f (primeRoots c n)).val :=
  uniformTilt.coeff_mk ..

/-- Paper: Sch1 Theorem 9.3. If `p` is a pseudouniformizer of `T`, then `p♭` is a pseudouniformizer
of the tilt. -/
theorem parameter_uniformizer (h : IsPseudoUniformizer (p.val : T)) :
    IsPseudoUniformizer (parameter c f).val := by
  rw [uniformTilt.isPseudoUniformizer_iff_coeff_zero, coeff_parameter, primeRoots_zero, map_natCast]
  exact h

theorem parameter_preTilt [Nontrivial T] :
    Pair.tiltPlusEquivPreTilt p.val Q (parameter c f) =
      PreTilt.map p.val f (primeFlat c) := by
  refine PreTilt.ext fun n ↦ ?_
  rw [PreTilt.coeff_map, coeff_primeFlat, ModP.map_mk,
    coeff_tiltPlusEquiv _ n (coeff_mem_plus _ n)]
  exact congrArg _ (Subtype.ext (coeff_parameter c f n))

end Element

section Sections
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {Y : (objects S).FullSubcategory} {A : Stages Y.obj ℕᵒᵖ}
  {T : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] [Nontrivial T]
  {Q : Pair T} (u : StageMaps A Γ p.val Q.plus) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

/-- The structure map from the integers of `C` to the plus ring, read off from the integral
sheaf. -/
@[expose] def structureScalars : 𝒪[c.C] →+* Q.plus :=
  u.onColimit.comp ((integralBase S Γ c b).app (op Y)).hom

/-- Paper: BMS §5. The section `p♭` of the tilted integral sheaf is the image of the element `p♭` of
the integral tilt of `T`. -/
theorem integralEval_prime : integralEval u (parameter c (structureScalars c u b)) =
    (tiltParameter S Γ c b (primeFlat c)).val (op Y) :=
  integralEval_base u c b (structureScalars c u b) (fun _ ↦ rfl) (primeFlat c) _
    (parameter_preTilt c _)

end Sections

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
