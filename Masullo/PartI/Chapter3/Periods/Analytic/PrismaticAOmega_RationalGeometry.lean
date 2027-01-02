module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalGeometry_Stages
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalGeometry_Laurent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity
import Mathlib.Tactic.Ring

/-!
# The binary integral row on the pro-étale site

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5.
Separate ordinary integral gluing, a uniform denominator bound and the
comparison with the characteristic p Laurent pair. Work before sheafification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TauCeti
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Correction

variable {O L R D : Type*} [CommRing O] [CommRing L] [CommRing R] [CommRing D]

private theorem boundedLift (p : ℕ) (l : L →+* D) (r : R →+* D)
    (α : O →+* L) (β : O →+* R) (γ : O →+* D)
    (hl : ∀ x, l (α x) = γ x) (hr : ∀ x, r (β x) = γ x)
    (hs : ∀ x : O, ¬ IsUnit x → ∃ y : O, ¬ IsUnit y ∧ x = y * y)
    (one : ∀ x : O, ¬ IsUnit x → ∀ z : D, ∃ a b w, γ x * z = l a - r b + p * w)
    (N : ℕ) (bound : ∀ z : D, ∃ a b, (p : D) ^ N * z = l a - r b)
    (x : O) (hx : ¬ IsUnit x) (z : D) : ∃ a b, γ x * z = l a - r b := by
  have lift (n : ℕ) (x : O) (hx : ¬ IsUnit x) (z : D) :
      ∃ a b w, γ x * z = l a - r b + (p : D) ^ n * w := by
    induction n generalizing x z with
    | zero => exact ⟨0, 0, γ x * z, by simp only [map_zero, sub_zero, pow_zero, one_mul, zero_add]⟩
    | succ n ih =>
      obtain ⟨y, hy, rfl⟩ := hs x hx
      obtain ⟨a,b,w,hw⟩ := one y hy z
      obtain ⟨c,d,t,ht⟩ := ih y hy w
      refine ⟨α y * a + p * c, β y * b + p * d, t, ?_⟩
      simp only [map_add, map_mul, map_natCast, hl, hr]
      rw [mul_assoc, hw, mul_add, mul_left_comm (γ y) (p : D), ht, pow_succ]
      ring
  obtain ⟨a,b,w,hw⟩ := lift N x hx z
  obtain ⟨c,d,ht⟩ := bound w
  exact ⟨a+c,b+d,by rw [hw, ht, map_add, map_add, add_sub_add_comm]⟩

end Correction

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

section Separated

private theorem separated {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (G : Geometry S)
    (h : Testable S Γ (p.val : Γ.obj (op (⊤_ C)))) :
    ∀ {U : (objects S).FullSubcategory} {Y : C} (b : U ⟶ (ν S).obj Y)
      {ι : Type} {Z : ι → C} (d : ∀ i, Z i ⟶ Y),
      (∀ x : (ProEtale.points S).obj Y, ∃ i, x ∈ Set.range ((ProEtale.points S).map (d i))) →
      ∀ {V : ι → (objects S).FullSubcategory} (a : ∀ i, V i ⟶ (ν S).obj (Z i))
        (q : ∀ i, V i ⟶ U), (∀ i, IsPullback (a i) (q i) ((ν S).map (d i)) b) →
      ∀ x y : (modPresheaf S Γ p.val).obj (op U),
        (∀ i, (modPresheaf S Γ p.val).map (q i).op x = (modPresheaf S Γ p.val).map (q i).op y) → x = y := by
  intro U Y b ι Z d hd V a q sq x y he
  have hcov : stagePull S b d ∈ ProEtaleSite S U := by
    apply (refinement S G.products _).mpr
    intro z
    obtain ⟨W, f, hf, ht, hz⟩ := relative_stagePull S G b d hd z
    exact ⟨W, f, hf, of_relative S ht, hz⟩
  apply toMod_injective S Γ p.val h (op U)
  apply ring_separated _ hcov
  rintro W f ⟨i, g, hg⟩
  rw [toMod_natural, toMod_natural]
  have hf := (sq i).lift_snd g f hg
  have hmap (t : (modPresheaf S Γ p.val).obj (op U)) :
      (modPresheaf S Γ p.val).map f.op t =
        (modPresheaf S Γ p.val).map ((sq i).lift g f hg).op
          ((modPresheaf S Γ p.val).map (q i).op t) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hf]
  rw [hmap, hmap, he]

open AnalyticSite

/-- For a pullback of a pointwise covering ordinary family, the first map
of the residue row is injective, including when one open is empty. -/
theorem stageInjective {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) :
    letI := AnalyticEtale.finiteLimits hX
    let S := ProEtale.analyticData X hX
    let M := modPresheaf S (analyticPlus X) p.val
    ∀ {U : AnalyticProEtale X hX} {Y : AnalyticEtale X} (b : U ⟶ (ν S).obj Y)
      {ι : Type} {Z : ι → AnalyticEtale X} (d : ∀ i, Z i ⟶ Y),
      (∀ x : (ProEtale.points S).obj Y, ∃ i, x ∈ Set.range ((ProEtale.points S).map (d i))) →
      ∀ {V : ι → AnalyticProEtale X hX} (a : ∀ i, V i ⟶ (ν S).obj (Z i))
        (q : ∀ i, V i ⟶ U), (∀ i, IsPullback (a i) (q i) ((ν S).map (d i)) b) →
      ∀ x y : M.obj (op U), (∀ i, M.map (q i).op x = M.map (q i).op y) → x = y := by
  let := AnalyticEtale.finiteLimits hX
  intro S M U Y b ι Z d hd V a q
  exact separated S (analyticPlus X) (analyticGeometry X hX) (testable_prime c u hX) b d hd a q

end Separated

section Mixed

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
  {U V W Z : (objects S).FullSubcategory}

local notation "F" => integralPresheaf S Γ
local notation "M" => modPresheaf S Γ p.val
local notation "k" Y:max => modClass S Γ p.val (op Y)
local notation "s" Y:max => CommRingCat.Hom.hom (NatTrans.app (integralBase S Γ c b) (op Y))
local notation "m" Y:max => CommRingCat.Hom.hom (NatTrans.app (residueScalars S Γ c b) (op Y))

/-- The right-hand almost exactness test for the two restrictions to an overlap. -/
@[expose] def Difference (l : Z ⟶ V) (r : Z ⟶ W) : Prop :=
  ∀ x : 𝒪[c.C], ¬ IsUnit x → ∀ z : (M).obj (op Z), ∃ a d,
    (m Z) (ULift.up x) * z = (M).map l.op a - (M).map r.op d

section

private theorem scalar (l : Z ⟶ V) (x : 𝒪[c.C]) :
    (F).map l.op ((s V) x) = (s Z) x := by
  rw [integralBase_constant, integralBase_constant, constantAt_map_apply]

private theorem integralDifference (l : Z ⟶ V) (r : Z ⟶ W)
    (diff : Difference c S Γ b l r) (N : ℕ)
    (bound : ∀ z : (F).obj (op Z), ∃ a d,
      (p.val : (F).obj (op Z)) ^ N * z = (F).map l.op a - (F).map r.op d)
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) (z : (F).obj (op Z)) :
    ∃ a d, (s Z) x * z = (F).map l.op a - (F).map r.op d := by
  refine boundedLift p.val ((F).map l.op).hom ((F).map r.op).hom (s V) (s W) (s Z)
    (scalar c S Γ b l) (scalar c S Γ b r) (fun _ => integer_nonunit_factors c) ?_
    N bound x hx z
  intro y hy w
  obtain ⟨a,d,he⟩ := diff y hy ((k Z) w)
  obtain ⟨a, rfl⟩ := modClass_surjective S Γ p.val (op V) a
  obtain ⟨d, rfl⟩ := modClass_surjective S Γ p.val (op W) d
  change (k Z) ((s Z) y) * _ = _ at he
  rw [modClass_map, modClass_map, ← map_mul, ← map_sub, modClass_eq] at he
  obtain ⟨t,ht⟩ := he
  exact ⟨a,d,t,(sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)⟩

end

/-- The middle term of the binary row. A bounded integral cokernel and
almost surjectivity modulo p suffice to correct a matching pair before gluing. -/
theorem glueResidues (f : V ⟶ U) (g : W ⟶ U) (l : Z ⟶ V) (r : Z ⟶ W)
    (glue : ∀ a : (F).obj (op V), ∀ d : (F).obj (op W),
      (F).map l.op a = (F).map r.op d → ∃ z, (F).map f.op z = a ∧ (F).map g.op z = d)
    (diff : Difference c S Γ b l r) (N : ℕ)
    (bound : ∀ z : (F).obj (op Z), ∃ a d,
      (p.val : (F).obj (op Z)) ^ N * z = (F).map l.op a - (F).map r.op d)
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) (a : (M).obj (op V)) (d : (M).obj (op W))
    (h : (M).map l.op a = (M).map r.op d) :
    ∃ z, (M).map f.op z = (m V) (ULift.up x) * a ∧
      (M).map g.op z = (m W) (ULift.up x) * d := by
  obtain ⟨a, rfl⟩ := modClass_surjective S Γ p.val (op V) a
  obtain ⟨d, rfl⟩ := modClass_surjective S Γ p.val (op W) d
  rw [modClass_map, modClass_map, modClass_eq] at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨u,v,hv⟩ := integralDifference c S Γ b l r diff N bound x hx w
  have eq : (F).map l.op ((s V) x * a - p.val * u) =
      (F).map r.op ((s W) x * d - p.val * v) := by
    simp only [map_mul, map_sub, map_natCast, scalar]
    rw [← sub_eq_zero, sub_sub_sub_comm, ← mul_sub, hw, mul_left_comm, hv, mul_sub,
      sub_self]
  obtain ⟨z,hz,ht⟩ := glue _ _ eq
  refine ⟨(k U) z, ?_, ?_⟩
  · rw [modClass_map, hz]
    change _ = (k V) ((s V) x) * _
    rw [← map_mul, modClass_eq, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · rw [modClass_map, ht]
    change _ = (k W) ((s W) x) * _
    rw [← map_mul, modClass_eq, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)

section Comparison

open Huber UniformSpace
open scoped Classical

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (B : Subring A) (f : A)
  (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away f R]
  [CommRing H] [Algebra A H] [IsLocalization.Away f H]

local notation "T" => ({1, f * f} : Finset A)
local notation "Tl" => (Singleton.singleton f : Finset A)
local notation "Tr" => ({1} : Finset A)

/-- The characteristic p model suffices for the actual overlap if its
discrete comparison is almost onto on ordinary sections, lifts the
nonunit scalars and respects the images of the two plus restrictions.
There is no identification of the two ambient Tate rings. -/
theorem differenceOfLaurent [PerfectRing A p.val] (hp0 : (p.val : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ B)
    (hb : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr f R)
    (w : P.HasDenominatorPower T f H) (l : Z ⟶ V) (r : Z ⟶ W)
    {I : Type} [SmallCategory I] [IsCofiltered I] (J : Stages Z.obj I) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr f R e
    letI := P.isUniformAddGroup_locUniformSpace Tr f R e
    letI := P.isTopologicalRing_locUniformSpace Tr f R e
    letI := P.locUniformSpace T f H w
    letI := P.isUniformAddGroup_locUniformSpace T f H w
    letI := P.isTopologicalRing_locUniformSpace T f H w
    let LL := P.completedPlusSubring B Tl 1 L d
    let RR := P.completedPlusSubring B Tr f R e
    let D := P.completedPlusSubring B T f H w
    let left := P.restrictionRingHom Tl 1 L d T f H w f (one_mul f).symm (by simp)
    let right := P.restrictionRingHom Tr f R e T f H w 1 (mul_one f).symm (by simp)
    ∀ σ : D →+* (M).obj (op Z), IsLocallyConstant σ →
      (∀ x : 𝒪[c.C], ¬ IsUnit x → ∃ y : D, IsTopologicallyNilpotent (y : Completion H) ∧
        σ y = (m Z) (ULift.up x)) →
      (∀ x : 𝒪[c.C], ¬ IsUnit x → ∀ i (z : Γ.obj (op (J.F.obj i))),
        (m Z) (ULift.up x) * (k Z) (stageMap S Γ (leg S J i) z) ∈ σ.range) →
      (∀ a : LL, ∀ z : D, (z : Completion H) = left a →
        σ z ∈ ((M).map l.op).hom.range) →
      (∀ a : RR, ∀ z : D, (z : Completion H) = right a →
        σ z ∈ ((M).map r.op).hom.range) →
      Difference c S Γ b l r := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr f R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr f R e
  have _ := P.isTopologicalRing_locUniformSpace Tr f R e
  let _ := P.locUniformSpace T f H w
  have _ := P.isUniformAddGroup_locUniformSpace T f H w
  have _ := P.isTopologicalRing_locUniformSpace T f H w
  intro LL RR DD left right σ hσ hsc hstage hleft hright x hx z
  obtain ⟨u, v, hu, hv, split⟩ := laurentModel P B f L R H p.val hp0 hI hb d e w
    (D := (M).obj (op Z))
  obtain ⟨y, hy, rfl⟩ := integer_nonunit_factors c hx
  obtain ⟨t, ht, hty⟩ := hsc y hy
  obtain ⟨z, rfl⟩ := modClass_surjective S Γ p.val (op Z) z
  obtain ⟨i, z, rfl⟩ := stage_exists S Γ J z
  obtain ⟨q,hq⟩ := hstage y hy i z
  obtain ⟨a,j,ha⟩ := split σ hσ t ht q
  obtain ⟨a₁,h₁⟩ := hleft a (u a) (DFunLike.congr_fun hu a)
  obtain ⟨a₂,h₂⟩ := hright j (v j) (DFunLike.congr_fun hv j)
  refine ⟨a₁,a₂,?_⟩
  change (m Z) (ULift.up y * ULift.up y) * _ = _
  rw [map_mul, mul_assoc]
  rw [map_mul, hty, hq, map_sub, ← h₁, ← h₂] at ha
  exact ha

end Comparison

end Mixed

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
