module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatch

/-!
# Products of punctured completions

Paper: Complete I.3.5.3.2–3, pp. 103–104. On each level of the finite affine
cover, keep the original projections to the ordered intersections through
completion, localization and passage to spectra.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles Descent
open ArcSupport ProperPuncturedModel

namespace ProperPuncturedModel

section Completion

variable (q : ℕ)

/-- A map from a complete ring to a separated ring is bijective if it is
bijective modulo every power of `q`. Divisibility detects injectivity on reductions
in the presence of torsion. -/
private theorem bijective_of_reductions {R S : Type} [CommRing R] [CommRing S]
    [IsAdicComplete (Ideal.span {(q : R)}) R] [IsHausdorff (Ideal.span {(q : S)}) S]
    (f : R →+* S)
    (detect : ∀ (n : ℕ) x, (q : S) ^ n ∣ f x → (q : R) ^ n ∣ x)
    (dense : ∀ (y : S) (n : ℕ), ∃ x, (q : S) ^ n ∣ y - f x) :
    Function.Bijective f := by
  constructor
  · refine (injective_iff_map_eq_zero f).mpr fun x hx =>
      IsHausdorff.eq_zero_of_forall_pow_dvd (q : R) fun n => detect n x ?_
    rw [hx]
    exact dvd_zero _
  · intro y
    choose x hx using dense y
    have hc : AdicCompletion.IsAdicCauchy (Ideal.span {(q : R)}) R x := by
      refine (AdicCompletion.isAdicCauchy_iff _ _ _).mpr fun n =>
        (TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mpr (detect n _ ?_)
      rw [map_sub]
      simpa only [sub_sub_sub_cancel_left] using
        dvd_sub ((pow_dvd_pow (q : S) (Nat.le_succ n)).trans (hx (n+1))) (hx n)
    obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := Ideal.span {(q : R)}) inferInstance (f := x) hc
    refine ⟨a, Eq.symm (sub_eq_zero.mp
      (IsHausdorff.eq_zero_of_forall_pow_dvd (q : S) fun n => ?_))⟩
    have h := map_dvd f ((TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mp (ha n))
    rw [map_pow, map_natCast, map_sub] at h
    simpa only [sub_add_sub_cancel] using dvd_add (hx n) h

local notation:max "K(" R ")" => AdicCompletion (Ideal.span {(q : R)}) R
local notation:max "η(" R ")" => algebraMap R K(R)

/-- Complete the evaluation maps. At each precision, representatives and
witnesses to divisibility can both be chosen coordinatewise. -/
private theorem completion_pi {ι : Type} (A : ι → Type) [∀ i, CommRing (A i)] :
    Function.Bijective (RingHom.pi fun i =>
      Completed.adicHom (Pi.evalRingHom A i) (map_natCast _ q)) := by
  have := LiftConstants.complete q (∀ i, A i)
  have (i : ι) := LiftConstants.complete q (A i)
  have hs : IsHausdorff (Ideal.span {(q : ∀ i, K(A i))}) (∀ i, K(A i)) :=
    IsHausdorff.pi_span_singleton (fun i => (q : K(A i)))
  apply bijective_of_reductions q
  · intro n x hx
    obtain ⟨a, ha⟩ := ArcPatch.approximate q n x
    have hd : (q : ∀ i, A i) ^ n ∣ a := by
      refine pi_dvd_iff.mpr fun i => ArcPatch.reflect q n ?_
      have h := ArcPatch.transport (Pi.evalRingHom A i) ha
      have hi : (q : K(A i)) ^ n ∣ Completed.adicHom (Pi.evalRingHom A i) (map_natCast _ q) x :=
        pi_dvd_iff.mp hx i
      simpa only [sub_sub_cancel, Pi.evalRingHom_apply] using dvd_sub hi h
    have h := map_dvd η(∀ i, A i) hd
    rw [map_pow, map_natCast] at h
    simpa only [sub_add_cancel] using dvd_add ha h
  · intro y n
    choose a ha using fun i => ArcPatch.approximate q n (y i)
    refine ⟨η(∀ i, A i) a, pi_dvd_iff.mpr fun i => ?_⟩
    change (q : K(A i)) ^ n ∣ y i -
      Completed.adicHom (Pi.evalRingHom A i) (map_natCast _ q) (η(∀ i, A i) a)
    rw [Completed.adicHom_of]
    exact ha i

end Completion

section Localization

variable (q : ℕ)
local notation:max "L(" R ")" => Localization.Away (q : R)

/-- The finite localization comparison clears all denominators by a common
power of `q`. Its components are the maps of the given localization functor. -/
private theorem away_pi {ι : Type} [Finite ι] (A : ι → Type) [∀ i, CommRing (A i)] :
    Function.Bijective (RingHom.pi fun i => loc q (Pi.evalRingHom A i)) := by
  let M := Submonoid.powers (q : ∀ i, A i)
  have (i : ι) : IsLocalization (M.map (Pi.evalRingHom A i)) L(A i) := by
    have h : M.map (Pi.evalRingHom A i) = Submonoid.powers (q : A i) :=
      Submonoid.map_powers (Pi.evalRingHom A i).toMonoidHom _
    rw [h]
    infer_instance
  have he : (RingHom.pi fun i => loc q (Pi.evalRingHom A i)) =
      IsLocalization.lift (M := M) (S := L(∀ i, A i))
        (IsLocalization.isUnit_piRingHom_algebraMap_comp_piEvalRingHom A (fun i => L(A i)) M) := by
    refine IsLocalization.ringHom_ext M ?_
    rw [IsLocalization.lift_comp]
    exact RingHom.ext fun x => funext fun i => loc_eq q (Pi.evalRingHom A i) x
  rw [he]
  exact IsLocalization.bijective_lift_piRingHom_algebraMap_comp_piEvalRingHom
    A (fun i => L(A i)) L(∀ i, A i) M

end Localization

section Preservation

/-- To test preservation, use the explicit function ring as the limit cone. -/
private theorem preserves_of_pi (F : CommRingCat.{0} ⥤ CommRingCat.{0})
    (h : ∀ {ι : Type} [Finite ι] (A : ι → CommRingCat.{0}),
      Function.Bijective (RingHom.pi fun i => (F.map ((CommRingCat.piFan A).proj i)).hom)) :
    PreservesFiniteProducts F := by
  constructor
  intro n
  have (A : Fin n → CommRingCat.{0}) : PreservesLimit (Discrete.functor A) F := by
    apply preservesLimit_of_preserves_limit_cone (CommRingCat.piFanIsLimit A)
    refine (isLimitMapConeFanMkEquiv F A (CommRingCat.piFan A).proj).symm ?_
    let e := RingEquiv.ofBijective _ (h A)
    exact IsLimit.ofIsoLimit (CommRingCat.piFanIsLimit (fun i => F.obj (A i)))
      (Fan.ext e.toCommRingCatIso (fun i => rfl)).symm
  exact preservesLimitsOfShape_of_discrete F

/-- Paper: Complete I.3.5.3.2, p. 103. Completion followed by localization
preserves finite products, including the empty product. -/
theorem punctured_preservesFiniteProducts (q : ℕ) : PreservesFiniteProducts (punctured q) := by
  have : PreservesFiniteProducts (LiftConstants.completion.{0} q) :=
    preserves_of_pi _ fun A => completion_pi q (fun i => A i)
  have : PreservesFiniteProducts (away.{0} q) :=
    preserves_of_pi _ fun A => away_pi q (fun i => A i)
  exact comp_preservesFiniteProducts (LiftConstants.completion q) (away q)

end Preservation

section Fans

variable {ι : Type*} [Finite ι]

/-- Paper: Complete I.3.5.3.2, p. 103. The images of the specified projections
are product projections for the punctured completions. -/
theorem punctured_fan {A : ι → CommRingCat.{0}} {P : CommRingCat.{0}}
    (π : ∀ i, P ⟶ A i) (q : ℕ) (h : IsLimit (Fan.mk P π)) :
    Nonempty (IsLimit (Fan.mk ((punctured q).obj P) (fun i => (punctured q).map (π i)))) := by
  have := punctured_preservesFiniteProducts q
  exact ⟨isLimitFanMkObjOfIsLimit (punctured q) A π h⟩

/-- Paper: Complete I.3.5.3.2, p. 103. The spectra of the projections of a
finite product exhibit its spectrum as a coproduct in schemes. -/
theorem spec_cofan {A : ι → CommRingCat} {P : CommRingCat}
    (π : ∀ i, P ⟶ A i) (h : IsLimit (Fan.mk P π)) :
    Nonempty (IsColimit (Cofan.mk (Spec P) (fun i => Spec.map (π i)))) :=
  ⟨isColimitCofanMkObjOfIsColimit Scheme.Spec (fun i => Opposite.op (A i))
    (fun i => (π i).op) (Fan.IsLimit.op h)⟩

end Fans

end ProperPuncturedModel

namespace OrderedCochains
open ProperPunctured ProperAnalytic AnalyticModel

variable {N : ℕ+} {Z : Scheme.{0}}
    {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
    {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "U" => modelCover g d M.smooth M.W

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. The product formula for the
integral level rings suffices for the disjoint union on punctured levels. -/
theorem disjointUnion_of_tupleRingMap
    (h : ∀ n : SimplexCategory, Nonempty (IsLimit (Fan.mk ((chartRings U).obj n)
      (fun x : Fin (n.len+1) → M.W.ι => tupleRingMap U (n := n) x)))) :
    DisjointUnion M := by
  have : Finite M.W.ι := M.W.finite
  intro n
  obtain ⟨hn⟩ := h n
  obtain ⟨hp⟩ := punctured_fan _ p.val hn
  exact spec_cofan (projectRing M n) hp

end OrderedCochains

end Masullo.Complete.BettiLattices.FormalGluing
