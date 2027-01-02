module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalAdmissible_Functions
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalAdmissible_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Values
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Support

/-!
# The localized Čech powers are affinoid perfectoid

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5.1, pp. 44–46, and Proposition 9.14,
pp. 77–80. Let `F` be a very small frame of `E`, let `f` be an arbitrary element of `𝒪_C ⊗ E` and let
`k` be a natural number. We prove that the Čech power `cechObject c F f k` of the localized Kummer
tower is admissibly affinoid perfectoid on the pro-étale site of the affine generic fibre.

* `overIntegral_dvd`, `overIntegral_root`, `overIntegral_regular`: the integral presheaf on the
  localized tower, before completion.
* `cechCompletedIso`: the completed integral presheaf on the Čech power is the completed ring of
  locally constant functions on tuples. `cechCompletedIso_eval` gives its values.
* `cechCompleted_regular`, `cechCompleted_perfectoid`, `cechCompleted_perfectoidPlus`: regularity of
  `p`, integral perfectoidness and the plus ring.
* `cechObject_admissible`, `cechDiagram_admissible`: the conclusion for every `f` and every degree,
  including the empty open.
* `cechCompleted_nonunit_iff`: `p` is not a unit exactly on the nonempty opens. The empty open is
  treated in `cechCompleted_empty`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Ideal
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.Perfectoid affineGeneric AnalyticSite ProEtale
open Masullo.ADI.Scholze AOmega.FormalLeg
open KummerTorus EtaleKummerTower EnlargedKummer LocalizedTower AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

section Rings

variable {A W : Type} [CommRing A] [CommRing W] (u : A →+* W) {n : ℕ}

private theorem map_dvd_pow (k : ℕ) {x : A} (h : (n : A) ^ k ∣ x) : (n : W) ^ k ∣ u x := by
  have h' := map_dvd u h
  rwa [map_pow, map_natCast] at h'

private theorem map_root {a : A} (h : a ^ n = n) : u a ^ n = n := by
  rw [← map_pow, h, map_natCast]

private theorem dvd_sub_root {x y : A} {w : W} (h : (n : W) ∣ u x - w ^ n) (h' : (n : W) ∣ w - u y) :
    (n : W) ^ 1 ∣ u (x - y ^ n) := by
  rw [pow_one, map_sub, map_pow, ← sub_add_sub_cancel _ (w ^ n)]
  exact dvd_add h (h'.trans (sub_dvd_pow_sub_pow w _ n))

end Rings

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "Γ" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Lim" => LocalLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) f
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Int" => integralPresheaf (ProEtale.analyticData (affineGeneric c E) hX) Γₓ
local notation "Ĉ" => completedColimit (ProEtale.analyticData (affineGeneric c E) hX) Γₓ (p : ℕ)

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance admissibleLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Tower

/-- The map from the integral presheaf on the localized tower, before completion, to the completed
localization of the Kummer limit. -/
@[expose] def overIntegral : (Int).obj (op (overObject c F f)) →+* Lim :=
  (overStageMaps c F f).onColimit

theorem overIntegral_leg (n : ℕ) (x : (Γₓ).obj (op (localOver c F f n))) :
    overIntegral c F f (overLeg c F f n x) = (overStageMaps c F f).map n x :=
  (overStageMaps c F f).onColimit_leg n x

/-- The map to the completion is the restriction of `overSections`. -/
theorem overIntegral_sections (x : (Int).obj (op (overObject c F f))) :
    overSections c F f (algebraMap _ PComp(q, (Int).obj (op (overObject c F f))) x) =
      overIntegral c F f x := (overStageMaps c F f).completedSections_of x

theorem overIntegral_injective : Function.Injective (overIntegral c F f) :=
  (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨n, y, rfl⟩ := overLeg_surjective c F f x
    have hy := (injective_iff_map_eq_zero _).mp ((overStageMaps c F f).injective n) y
      ((overIntegral_leg c F f n y).symm.trans hx)
    exact (congrArg (overLeg c F f n) hy).trans (map_zero (overLeg c F f n))

/-- Divisibility by powers of `p` before completion is tested in the completed limit. -/
theorem overIntegral_dvd (n : ℕ) (x : (Int).obj (op (overObject c F f)))
    (h : (q : Lim) ^ n ∣ overIntegral c F f x) :
    (q : (Int).obj (op (overObject c F f))) ^ n ∣ x := by
  obtain ⟨m, y, rfl⟩ := overLeg_surjective c F f x
  exact map_dvd_pow (overLeg c F f m) n ((overStageMaps c F f).dvd m n y
    (h.trans (dvd_of_eq (overIntegral_leg c F f m y))))

/-- Paper: BMS Proposition 9.14. Frobenius is surjective modulo `p` on the integral presheaf of the
localized tower, for every `f`. -/
theorem overIntegral_root (x : (Int).obj (op (overObject c F f))) :
    ∃ y, (q : (Int).obj (op (overObject c F f))) ∣ x - y ^ q := by
  have := localLimit_perfectoid c F.d F.torus f F.torus_etale
  obtain ⟨w, hw⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := q) (overIntegral c F f x)
  obtain ⟨n, y, hy⟩ := (overStageMaps c F f).dense w
  refine ⟨overLeg c F f n y, ?_⟩
  have hy' : (q : Lim) ∣ w - overIntegral c F f (overLeg c F f n y) :=
    hy.trans (dvd_of_eq (congrArg (w - ·) (overIntegral_leg c F f n y).symm))
  have h := overIntegral_dvd c F f 1 _ (dvd_sub_root (overIntegral c F f) hw hy')
  rwa [pow_one] at h

end Tower

section Functions

variable (k : ℕ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The completed integral presheaf,
before sheafification, on the Čech power at an arbitrary `f` is the `p`-completion of the ring of
locally constant functions on tuples with values in the integral functions on the localized tower. -/
def cechCompletedIso : (Ĉ).obj (op (cechObject c F f k)) ≅ CommRingCat.of
    PComp(q, LocallyConstant (Fin k → Γ) ((Int).obj (op (overObject c F f)))) :=
  (completeRing q).mapIso (cechIntegral c F f k).toCommRingCatIso

/-- The isomorphism on functions before completion. -/
theorem cechCompletedIso_of (x : (Int).obj (op (cechObject c F f k))) :
    (cechCompletedIso c F f k).hom.hom
      (algebraMap _ PComp(q, (Int).obj (op (cechObject c F f k))) x) =
        algebraMap _ PComp(q, LocallyConstant (Fin k → Γ) ((Int).obj (op (overObject c F f))))
          (cechIntegral c F f k x) := KummerTorus.extend_of q _ x

/-- The value at the tuple `g` is the pullback along the map `cechPoint c F f g`. -/
theorem cechCompletedIso_eval (g : Fin k → Γ) (x : (Ĉ).obj (op (cechObject c F f k))) :
    KummerTorus.extend q (LocallyConstant.evalRingHom
      (Y := (Int).obj (op (overObject c F f))) g).toIntAlgHom ((cechCompletedIso c F f k).hom.hom x) =
        ((Ĉ).map (cechPoint c F f g).op).hom x := by
  have : IsAdicComplete (span {(q : PComp(q, (Int).obj (op (overObject c F f))))})
    PComp(q, (Int).obj (op (overObject c F f))) := KummerTorus.complete q _
  refine DFunLike.congr_fun (completion_ext q
    (u := (KummerTorus.extend q (LocallyConstant.evalRingHom (Y := (Int).obj
      (op (overObject c F f))) g).toIntAlgHom).toRingHom.comp (cechCompletedIso c F f k).hom.hom)
    (v := ((Ĉ).map (cechPoint c F f g).op).hom) fun y => ?_) x
  refine (congrArg (KummerTorus.extend q _) (cechCompletedIso_of c F f k y)).trans ?_
  refine (KummerTorus.extend_of q _ _).trans (Eq.trans ?_ (KummerTorus.extend_of q _ y).symm)
  exact congrArg (algebraMap _ _) (cechIntegral_apply c F f k y g)

/-- The `p`-th root of `p` from `𝒪_C` in the integral functions on a pro-étale object. -/
theorem integral_root (Y : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ) :
    ∃ a : (Int).obj Y, a ^ q = q := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : O) hp.out.pos
  let i := ((integralBase Dₓ Γₓ c (analyticScalars c (affineGenericScalars c E) hX)).app Y).hom
  exact ⟨i a, (map_pow i a q).symm.trans ((congrArg i ha).trans (map_natCast i q))⟩

/-- Multiplication by `p` is injective on the integral presheaf before completion. -/
theorem cechIntegral_regular : (q : (Int).obj (op (cechObject c F f k))) ∈
    ((Int).obj (op (cechObject c F f k)))⁰ :=
  (integral_table c F f k).regular (overIntegral c F f) (overIntegral_injective c F f)
    (localLimit_regular c F.d F.torus f F.torus_etale)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5.1, pp. 44–46. The completed integral presheaf
on the Čech power is the plus ring of a perfectoid Tate ring, for every `f` and every degree. -/
theorem cechCompleted_perfectoidPlus :
    PerfectoidPlus q ((Ĉ).obj (op (cechObject c F f k))) := by
  have := localLimit_closed c F.d F.torus f F.torus_etale
  obtain ⟨a, ha⟩ := integral_root c (op (cechObject c F f k))
  exact (integral_table c F f k).perfectoidPlus (overIntegral c F f) (overIntegral_injective c F f)
    (overIntegral_dvd c F f) (localLimit_regular c F.d F.torus f F.torus_etale)
      (overIntegral_root c F f) a ha

/-- The same statement for the completed ring of locally constant functions. -/
theorem cechFunctions_perfectoidPlus : PerfectoidPlus q
    PComp(q, LocallyConstant (Fin k → Γ) ((Int).obj (op (overObject c F f)))) := by
  have := localLimit_closed c F.d F.torus f F.torus_etale
  obtain ⟨a, ha⟩ := integral_root c (op (cechObject c F f k))
  exact (locallyConstant_table (Fin k → Γ) _).perfectoidPlus (overIntegral c F f)
    (overIntegral_injective c F f) (overIntegral_dvd c F f)
      (localLimit_regular c F.d F.torus f F.torus_etale) (overIntegral_root c F f)
        (cechIntegral c F f k a) (map_root (cechIntegral c F f k).toRingHom ha)

/-- The completed integral presheaf on the Čech power is integral perfectoid. -/
theorem cechCompleted_perfectoid :
    IsIntegralPerfectoid q ((Ĉ).obj (op (cechObject c F f k))) :=
  (cechCompleted_perfectoidPlus c F f k).1

/-- Multiplication by `p` is injective on the completed integral presheaf on the Čech power. -/
theorem cechCompleted_regular : (q : (Ĉ).obj (op (cechObject c F f k))) ∈
    ((Ĉ).obj (op (cechObject c F f k)))⁰ :=
  (cechCompleted_perfectoidPlus c F f k).2.choose_spec.choose

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5.1, pp. 44–46, and Proposition 9.14,
pp. 77–80. For every `f` in `𝒪_C ⊗ E` and every `k` the Čech power with `k + 1` factors of the
localized Kummer tower over the open `|f| = 1` is admissibly affinoid perfectoid. The presentation
by the powers of the finite levels computes the integral functions, has finite étale surjective
transition maps and consists of affinoids. The empty open is allowed. -/
theorem cechObject_admissible : AdmissibleAffinoidPerfectoid hX q (cechObject c F f k) :=
  ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, (overPowers c F f k).W, cechTransitions c F f k,
    cechLevel_affinoid c F f k⟩, _, ⟨cechCompletedIso c F f k⟩, cechFunctions_perfectoidPlus c F f k⟩

end Functions

section Support

variable (k : ℕ)

/-- On the empty open the completed integral presheaf on every Čech power is the zero ring. -/
theorem cechCompleted_empty (h : principalOpen ψ f = ⊥) :
    Subsingleton ((Ĉ).obj (op (cechObject c F f k))) := by
  have h₁ : Subsingleton ((limitPresheaf c F.d F.torus).obj (op (principalObj ψ f))) :=
    (presheaf_empty c F.d F.torus (b := principalObj ψ f) h).2
  have h₂ : Subsingleton ((Ĉ).obj (op (overObject c F f))) :=
    ((overSections c F f).trans (limitPresheafEquiv c F.d F.torus f)).injective.subsingleton
  exact ⟨fun x y => (completed_table c F f k).separates x y fun _ => h₂.elim _ _⟩

/-- Paper: BMS §5.1. The prime `p` is not a unit in the completed integral functions on a Čech power
exactly if the principal open `D(f)` is not empty. -/
theorem cechCompleted_nonunit_iff :
    ¬IsUnit (q : (Ĉ).obj (op (cechObject c F f k))) ↔ principalOpen ψ f ≠ ⊥ := by
  constructor
  · intro h e
    have := cechCompleted_empty c F f k e
    exact h (isUnit_of_subsingleton _)
  · intro h hu
    let v := (overSections c F f).toRingHom.comp ((Ĉ).map (cechPoint c F f (k := k) 1).op).hom
    have hv : IsUnit (q : Lim) := (map_natCast v q) ▸ hu.map v
    obtain ⟨n, hn⟩ := power_dvd_of_subsingleton c F.d F.torus F.torus_etale f
      (subsingleton_of_unit (p := q) hv)
    exact h (principalOpen_eq_bot c n hn)

/-- On a nonempty principal open `p` is not a unit. This is the instance which the tilt and the
evaluation map of tilted acyclicity take as input. -/
theorem cechCompleted_nonunit (h : principalOpen ψ f ≠ ⊥) :
    Fact ¬IsUnit (q : (Ĉ).obj (op (cechObject c F f k))) :=
  ⟨(cechCompleted_nonunit_iff c F f k).mpr h⟩

end Support

section Diagram

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. All terms of the diagram of the localized Čech
powers, over all principal opens and all simplicial degrees, are admissibly affinoid perfectoid. -/
theorem cechDiagram_admissible (x : BasisOpens 𝓑 × SimplexCategoryᵒᵖ) :
    AdmissibleAffinoidPerfectoid hX q ((cechDiagram c F).obj x) :=
  cechObject_admissible c F (equation c x.1) x.2.unop.len

/-- On a nonempty principal open `p` is not a unit on any term of the Čech diagram. -/
theorem cechDiagram_nonunit_iff (x : BasisOpens 𝓑 × SimplexCategoryᵒᵖ) :
    ¬IsUnit (q : (Ĉ).obj (op ((cechDiagram c F).obj x))) ↔ x.1.open ≠ ⊥ := by
  refine (cechCompleted_nonunit_iff c F (equation c x.1) x.2.unop.len).trans ?_
  rw [equation_open]

end Diagram

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
