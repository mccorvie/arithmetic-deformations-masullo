module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Period
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Perfection_Imports

/-!
# Perfection on arbitrary sections of the tilted sheaf

Paper: BMS Definition 5.4(v). The sections can be the zero ring. We recover
the power formula for the transition using the public scalar projection
formula. A natural operation on reductions modulo p is polynomial, and its
values on scalars determine the polynomial since the residue field is infinite.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Polynomial

open Polynomial

private def applyPoly {R : Type*} [CommRing R] (P : ℤ[X]) (x : R) : R :=
  eval₂ (Int.castRingHom R) x P

private theorem poly_map {R S : Type*} [CommRing R] [CommRing S]
    (P : ℤ[X]) (f : R →+* S) (x : R) :
    f (applyPoly P x) = applyPoly P (f x) := by
  rw [applyPoly, hom_eval₂, Subsingleton.elim (f.comp (Int.castRingHom R))
    (Int.castRingHom S), applyPoly]

private theorem special_polynomial (p : ℕ) [Fact p.Prime] :
    ∃ P : ℤ[X], ∀ (R : CommRingCat.{0}) (x : ModP R p),
      ((specialFrob p).app R).hom x = applyPoly P x := by
  let A := CommRingCat.of ℤ[X]
  let u : ℤ[X] →+* ModP ℤ[X] p := Ideal.Quotient.mk _
  obtain ⟨P,hP⟩ := Ideal.Quotient.mk_surjective (((specialFrob p).app A).hom (u X))
  refine ⟨P, fun R x => ?_⟩
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : A ⟶ R := CommRingCat.ofHom (eval₂RingHom (Int.castRingHom R) r)
  have e := ConcreteCategory.congr_hom ((specialFrob p).naturality f) (u X)
  change ((specialFrob p).app R).hom (ModP.map p f.hom (u X)) =
    ModP.map p f.hom (((specialFrob p).app A).hom (u X)) at e
  have hX : f.hom X = r := eval₂_X _ _
  change u P = _ at hP
  rw [← hP, show u = Ideal.Quotient.mk _ from rfl, ModP.map_mk, ModP.map_mk, hX] at e
  exact e.trans (poly_map P (Ideal.Quotient.mk _) r)

private theorem determine_pow {O R : Type*} [CommRing O] [IsLocalRing O]
    [Infinite (IsLocalRing.ResidueField O)] [CommRing R] [Nontrivial R]
    (p : ℕ) [hp : Fact p.Prime] (a : O →+* R) (hz : (p : R) = 0)
    (P : ℤ[X]) (h : ∀ x, applyPoly P (a x) = a x ^ p) (y : R) :
    applyPoly P y = y ^ p := by
  let K := IsLocalRing.ResidueField O
  let r := IsLocalRing.residue O
  have hn (x : O) (he : a x = 0) : r x = 0 := by
    by_contra hne
    exact not_isUnit_zero (he ▸ ((IsLocalRing.residue_ne_zero_iff_isUnit x).mp hne).map a)
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    ((map_natCast r p).symm.trans (hn _ ((map_natCast a p).trans hz)))
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  let Q := P - X ^ p
  have hK : Q.map (Int.castRingHom K) = 0 := by
    apply Polynomial.funext
    intro z
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective z
    rw [eval_zero, eval_map]
    change applyPoly Q (r x) = 0
    rw [← poly_map]
    apply hn
    rw [poly_map, applyPoly, show Q = P - X ^ p from rfl, eval₂_sub, eval₂_pow, eval₂_X]
    exact sub_eq_zero.mpr (h x)
  have hR : Q.map (Int.castRingHom R) = 0 := by
    ext n
    have he := congrArg (fun v : K[X] => v.coeff n) hK
    rw [coeff_map, coeff_zero, Int.coe_castRingHom] at he
    rw [coeff_map, coeff_zero, Int.coe_castRingHom, CharP.intCast_eq_zero_iff R p]
    exact (CharP.intCast_eq_zero_iff K p _).mp he
  have e := congrArg (eval y) hR
  rw [eval_map, eval_zero, show Q = P - X ^ p from rfl, eval₂_sub, eval₂_pow, eval₂_X] at e
  exact sub_eq_zero.mp e

private theorem sheafify_polynomial {D : Type 1} [Category.{0} D]
    (J : GrothendieckTopology D) (F : Dᵒᵖ ⥤ CommRingCat.{1}) (m : F ⟶ F)
    (P : ℤ[X]) (h : ∀ U x, (m.app U).hom x = applyPoly P x)
    (U : Dᵒᵖ) (x : (sheafify J F).obj U) :
    ((sheafifyMap J m).app U).hom x = applyPoly P x := by
  let u := toSheafify J F
  let Q := sheafify J F
  let : Presheaf.IsLocallySurjective J u := Presheaf.isLocallySurjective_toSheafify' J F
  have hQ := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp
    ((presheafToSheaf J _).obj F).property
  have sep := (isSheaf_iff_isSheaf_of_type _ _).mp hQ
  apply (sep.isSeparated _ (Presheaf.imageSieve_mem J u x)).ext
  rintro Y f ⟨y, hy⟩
  change (u.app (op Y)).hom y = (Q.map f.op).hom x at hy
  change (Q.map f.op).hom (((sheafifyMap J m).app U).hom x) =
    (Q.map f.op).hom (applyPoly P x)
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((sheafifyMap J m).naturality f.op).symm) x
  refine e.trans ?_
  change ((sheafifyMap J m).app (op Y)).hom ((Q.map f.op).hom x) = _
  rw [poly_map, ← hy]
  have t := NatTrans.congr_app (toSheafify_naturality J m) (op Y)
  refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t.symm) y).trans ?_
  change (u.app (op Y)).hom ((m.app (op Y)).hom y) = _
  rw [h, poly_map]

end Polynomial

section Tilt

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime]
  (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  (U : (objects S).FullSubcategoryᵒᵖ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "I" => integralPresheaf S Γ
local notation "F" => (I ⋙ reduction q) ⋙ liftRing
local notation "L" => tiltTower S Γ q
local notation "A" => CommRingCat.carrier (Functor.obj (Functor.obj
  (sheafToPresheaf (ProEtaleSite S) CommRingCat) (tiltedSheaf S Γ q)) U)
local notation "R" => CommRingCat.carrier (Functor.obj (sheafify (ProEtaleSite S) F) U)
local notation "φ" => CommRingCat.Hom.hom (NatTrans.app
  (sheafifyMap (ProEtaleSite S) (Functor.whiskerRight
    (Functor.whiskerLeft I (specialFrob q)) liftRing)) U)

private def proj (n : ℕ) : A →+* R := ((limit.π L (op n)).hom.app U).hom

private theorem step (x : A) (n : ℕ) :
    φ (proj (p := p) S Γ U (n+1) x) = proj (p := p) S Γ U n x := by
  have e := limit.w L (homOfLE n.le_succ).op
  rw [tiltTower, Functor.ofOpSequence_map_homOfLE_succ] at e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun t => t.hom.app U) e)) x

private def scalar : ModP O q →+* R :=
  ((toSheafify (ProEtaleSite S) F).app U).hom.comp (ULift.ringEquiv.symm.toRingHom.comp
    (ModP.map q ((integralBase S Γ c b).app U).hom))

private theorem scalar_frob (x : ModP O q) :
    φ (scalar S Γ c b U x) = scalar S Γ c b U x ^ q := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  have hs : Function.Surjective (frobenius (ModP O q) q) := by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t,ht⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hp.out.pos
    exact ⟨Ideal.Quotient.mk _ t, (map_pow (Ideal.Quotient.mk _) t q).symm.trans (congrArg _ ht)⟩
  obtain ⟨z,rfl⟩ : ∃ z : PreTilt O q, PreTilt.coeff 1 z = x :=
    Perfection.coeff_surjective hs 1 x
  let y := ((tiltBase S Γ c b).app U).hom (ULift.up z)
  have e (n : ℕ) : proj (p := p) S Γ U n y = scalar S Γ c b U (PreTilt.coeff n z) :=
    tiltBase_proj S Γ c b U z n
  rw [← map_pow, PreTilt.coeff_pow_p z 0, ← e, ← e]
  exact step S Γ U y 0

include b in
private theorem step_pow (x : A) (n : ℕ) :
    proj (p := p) S Γ U (n+1) x ^ q = proj (p := p) S Γ U n x := by
  rcases subsingleton_or_nontrivial (R) with hz | hr
  · exact hz.elim _ _
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨P,hP⟩ := special_polynomial q
  have h (z : R) : φ z = applyPoly P z := by
    apply sheafify_polynomial _ F _ P _ U z
    intro Y y
    exact (congrArg ULift.up (hP ((I).obj Y) y.down)).trans
      (poly_map P ULift.ringEquiv.symm.toRingHom y.down)
  have hz : (q : R) = 0 := by
    rw [← map_natCast (scalar S Γ c b U) q, CharP.cast_eq_zero (ModP O q) q, map_zero]
  let a := (scalar S Γ c b U).comp (Ideal.Quotient.mk _)
  refine Eq.trans ?_ (step (p := p) S Γ U x n)
  rw [h]
  exact (determine_pow q a hz P (fun t => (h (a t)).symm.trans
    (scalar_frob S Γ c b U _)) _).symm

private def shifted : Cone L where
  pt := limit L
  π := NatTrans.ofOpSequence (G := L) (fun n => limit.π L (op (n+1))) (by
    intro n
    have e := limit.w L (homOfLE (n+1).le_succ).op
    simp only [Functor.const_obj_map, tiltTower,
      Functor.ofOpSequence_map_homOfLE_succ] at e ⊢
    exact e.symm)

include b in
private theorem perfect : PerfectRing (A) q := by
  constructor
  constructor
  · intro x y h
    apply Concrete.isLimit_ext _ (isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj U)
      (limit.isLimit L))
    rintro ⟨n⟩
    have e := congrArg (proj (p := p) S Γ U (n+1)) h
    rw [map_pow, map_pow, step_pow S Γ c b, step_pow S Γ c b] at e
    exact e
  · intro x
    let v := limit.lift L (shifted (p := p) S Γ)
    refine ⟨(v.hom.app U).hom x, ?_⟩
    apply Concrete.isLimit_ext _ (isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj U)
      (limit.isLimit L))
    rintro ⟨n⟩
    have e : proj (p := p) S Γ U n ((v.hom.app U).hom x) = proj (p := p) S Γ U (n+1) x :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (congrArg (fun t => t.hom.app U) (limit.lift_π (shifted (p := p) S Γ) (op n)))) x
    change proj (p := p) S Γ U n ((v.hom.app U).hom x ^ q) = proj (p := p) S Γ U n x
    erw [map_pow, e, step_pow S Γ c b]

include b in
private theorem cast_zero : (q : A) = 0 := by
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj U)
    (limit.isLimit L))
  rintro ⟨n⟩
  change proj (p := p) S Γ U n q = proj (p := p) S Γ U n 0
  rw [map_zero, map_natCast, ← map_natCast (scalar S Γ c b U) q,
    CharP.cast_eq_zero (ModP O q) q, map_zero]

end Tilt

section Analytic

open AnalyticSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {X : AdicSpace.{0}} (b : 𝒪[c.C] →+* adicPlus.obj (op X))

include b in
/-- Perfection holds on every object, without affinoid or acyclicity assumptions. -/
theorem analyticTilted_perfect (hX : X.IsLocallyNoetherianAnalytic)
    (U : (AnalyticProEtale X hX)ᵒᵖ) :
    PerfectRing ((analyticTilted hX p.val).obj.obj U) p.val := by
  let := AnalyticEtale.finiteLimits hX
  exact perfect (ProEtale.analyticData X hX) ((AnalyticEtale.toAdic X).op ⋙ adicPlus) c (analyticScalars c b hX) U

include b in
/-- The prime vanishes on all sections, including those of the empty object. -/
theorem analyticTilted_cast_zero (hX : X.IsLocallyNoetherianAnalytic)
    (U : (AnalyticProEtale X hX)ᵒᵖ) :
    (p.val : (analyticTilted hX p.val).obj.obj U) = 0 := by
  let := AnalyticEtale.finiteLimits hX
  exact cast_zero (ProEtale.analyticData X hX) ((AnalyticEtale.toAdic X).op ⋙ adicPlus) c (analyticScalars c b hX) U

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
