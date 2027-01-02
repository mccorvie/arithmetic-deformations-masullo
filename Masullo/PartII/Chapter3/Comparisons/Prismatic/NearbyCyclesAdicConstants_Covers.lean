module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Charts
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.AdicSeparated
import StacksFrontier.AlgebraicGeometry.Groupoids.InvariantPointsHelpers
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Lifting points to refinements of the analytic basis

Complete, Theorem II.3.8.4.1, p. 211. Every separated valuation test in
`JAdic` embeds locally in an absolutely integrally closed complete test.
The embedding is injective by separatedness at p, without coarsening the
valuation. For an integral extension of a rational chart, it suffices to
check membership of the kernel of the point in the image on spectra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Opposite AlgebraicGeometry TauCeti

universe u

/-! ## Rational bounds inside Zariski covering sieves -/

section Zariski

private theorem basic_neighbourhood {R : Type u} [CommRing R]
    (S : Sieve (Spec (CommRingCat.of R))) (hs : S ∈ Scheme.zariskiTopology _)
    (q : PrimeSpectrum R) :
    ∃ g : R, g ∉ q.asIdeal ∧ ∀ {B : Type u} [CommRing B] (a : R →+* B),
      IsUnit (a g) → S (Spec.map (CommRingCat.ofHom a)) := by
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hs
  let j := 𝒰.f (𝒰.idx q)
  have hq : q ∈ Set.range j := 𝒰.covers q
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg, hle⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hq (IsOpenImmersion.isOpen_range j)
  refine ⟨g, hg, ?_⟩
  intro B _ a ha
  let t := Spec.map (CommRingCat.ofHom a)
  have ht : Set.range t ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    let w : PrimeSpectrum B := z
    have : w.asIdeal.IsPrime := w.isPrime
    exact hle ((PrimeSpectrum.mem_basicOpen g _).mpr
      (Ideal.notMem_of_isUnit w.asIdeal ha))
  have hj : S j := h𝒰 _ _ (Presieve.ofArrows.mk _)
  change S t
  rw [← IsOpenImmersion.lift_fac j t ht]
  exact S.downward_closed hj (IsOpenImmersion.lift j t ht)

variable (p : ℕ) {R W : Type u} [CommRing R] [CommRing W] [IsDomain W] [ValuationRing W]

private theorem inverts {A : Type u} [CommRing A] (a : R →+* A) {f : R} {k : ℕ}
    (ha : a f ∣ (p : A) ^ k) {g : Localization.Away (p : R)} {n : ℕ}
    (hg : g * algebraMap R _ (p : R) ^ n = algebraMap R _ f) :
    IsUnit (invertMap p a g) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A)
  have hu := isUnit_of_dvd_unit (map_dvd (algebraMap A (Localization.Away (p : A))) ha)
    (by rw [map_pow]; exact h.pow k)
  rw [← invertMap_apply, ← hg, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- Every Zariski covering sieve contains the image of every chart satisfying
a suitable rational bound at the specified point, in any valuation rank. -/
theorem zariski_bound (S : Sieve (Spec (CommRingCat.of (Localization.Away (p : R)))))
    (hs : S ∈ Scheme.zariskiTopology _) (x : R →+* W) (hp : (p : W) ≠ 0)
    [IsHausdorff (Ideal.span {(p : W)}) W] :
    ∃ (f : R) (k : ℕ), x f ∣ (p : W) ^ k ∧ ∀ {A : Type u} [CommRing A] (a : R →+* A),
      a f ∣ (p : A) ^ k → S (Spec.map (CommRingCat.ofHom (invertMap p a))) := by
  let i := algebraMap W (FractionRing W)
  have hi : Function.Injective i := IsFractionRing.injective W _
  have hu : IsUnit ((i.comp x) (p : R)) := by
    rw [RingHom.comp_apply, map_natCast x]
    exact (show i p ≠ 0 from fun he ↦ hp (hi (he.trans (map_zero i).symm))).isUnit
  let t : Localization.Away (p : R) →+* FractionRing W := IsLocalization.Away.lift (p : R) hu
  obtain ⟨g, hg, hS⟩ := basic_neighbourhood S hs ⟨RingHom.ker t, RingHom.ker_isPrime t⟩
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj (p : R) g
  have hn : x f ≠ 0 := by
    intro he
    have hz : t (algebraMap R _ f) = 0 := by
      change IsLocalization.Away.lift (p : R) hu _ = 0
      rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, he, map_zero]
    rw [← hf, map_mul] at hz
    exact hg ((mul_eq_zero.mp hz).resolve_right
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : R)) (p : R)).pow n
        |>.map t).ne_zero)
  obtain ⟨k, hk⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := (p : W)) hn
  exact ⟨f, k, hk, fun a ha ↦ hS _ (inverts p a ha hf)⟩

end Zariski

section Points

private theorem test_injective {V W : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing W] [IsDomain W] (p : ℕ) [IsHausdorff (Ideal.span {(p : V)}) V]
    (e : V →+* W) (hp : e p ≠ 0) : Function.Injective e := by
  apply (injective_iff_map_eq_zero e).mpr
  intro z hz
  by_contra h
  obtain ⟨n, y, hy⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff
    (ϖ := (p : V)) h
  exact pow_ne_zero n hp (by rw [← map_pow, hy, map_mul, hz, zero_mul])

private theorem integral_lift {R B W : Type u} [CommRing R] [CommRing B]
    [CommRing W] [IsDomain W] [TauCeti.IsAbsolutelyIntegrallyClosed W]
    (f : R →+* B) (g : R →+* W) (hf : f.IsIntegral) (hk : RingHom.ker f ≤ RingHom.ker g) :
    ∃ y : B →+* W, y.comp f = g := by
  let K := FractionRing W
  let i := algebraMap W K
  have : IsAlgClosed K := TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := W) K
  let w := Ideal.Quotient.lift (RingHom.ker f) g (fun a ha ↦ RingHom.mem_ker.mp (hk ha))
  have hfq : (RingHom.kerLift f).IsIntegral := by
    intro b
    have h : ((RingHom.kerLift f).comp (Ideal.Quotient.mk (RingHom.ker f))).IsIntegralElem b :=
      hf b
    exact h.of_comp
  obtain ⟨φ, hq⟩ := exists_ringHom_comp_eq_of_isIntegral (RingHom.kerLift f) hfq
    (RingHom.kerLift_injective f) (i.comp w)
  have hφ : φ.comp f = i.comp g :=
    RingHom.ext fun a ↦ RingHom.congr_fun hq (Ideal.Quotient.mk (RingHom.ker f) a)
  have hi : Function.Injective i := IsFractionRing.injective W K
  have hm (b : B) : φ b ∈ i.range := by
    obtain ⟨q, hq, he⟩ := (hφ ▸ (hf b).map φ).of_comp
    obtain ⟨r, -, hr⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero i hq he
    exact ⟨r, hr⟩
  refine ⟨φ.codRestrictOfInjective i hi hm, RingHom.ext fun a ↦ hi ?_⟩
  exact (φ.codRestrictOfInjective_comp_apply i hi hm (f a)).trans (RingHom.congr_fun hφ a)

end Points

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {X : PadicFormalTarget P}

/-- A composite must still give a basis object for the specified target. -/
@[expose] def InBasis (U : AdicEt (eta X)) {B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (a : (ULift.down U.unop).obj.obj ⟶ B) : Prop :=
  (eta X).basis ((eta X).points.elementsMk B
    ((models P).map a.op ≫ (ULift.down U.unop).obj.val))

/-- The map of spectra induced by a map of plus rings. -/
@[expose] def onSpec {A B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (a : A ⟶ B) :
    Spec (CommRingCat.of (Localization.Away (p : B))) ⟶
      Spec (CommRingCat.of (Localization.Away (p : A))) :=
  Spec.map (CommRingCat.ofHom (invertMap p a.hom.toRingHom))

/-- A test for covering using complete absolutely integrally closed points.
The sieve may be arbitrary, with no finiteness condition. -/
theorem cover_of_points (U : AdicEt (eta X)) (S : Sieve ((generic X).obj U))
    (h : ∀ (W : Type u) [CommRing W] [IsDomain W] [ValuationRing W]
        [TauCeti.IsAbsolutelyIntegrallyClosed W], PlusRing p W → ¬IsUnit (p : W) →
        ∀ x : (ULift.down U.unop).obj.obj →+* W,
          ∃ (B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (a : (ULift.down U.unop).obj.obj ⟶ B),
          InBasis U a ∧
          S (onSpec a) ∧ ∃ y : B →+* W, y.comp a.hom.toRingHom = x) :
    S.functorPullback (generic X) ∈ JAdic (eta X) U := by
  rw [← Sieve.generate_sieve (S.functorPullback (generic X))]
  refine Precoverage.generate_mem_toGrothendieck ?_
  intro V _ _ _ hp hn hs x
  obtain ⟨W, c, d, v, _, e, hc, he, hl⟩ :=
    exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hp) hn
  have hi := test_injective p e he
  rw [map_natCast] at hc he
  have hw : PlusRing p W := ⟨hc, IsRegular.of_ne_zero he,
    IsIntegrallyClosedIn.of_isLocalization_of_le_nonZeroDivisors
      (powers_le_nonZeroDivisors_of_noZeroDivisors he)⟩
  have hnu : ¬IsUnit (p : W) := fun hu ↦ hn (isUnit_of_map_unit e _ (by rwa [map_natCast]))
  obtain ⟨B, a, ha, ht, y, hy⟩ := h W hw hnu (e.comp x)
  let D : AdicEt (eta X) := op (ULift.up ⟨_, ha⟩)
  let f : D ⟶ U := Quiver.Hom.op (ULift.up (ObjectProperty.homMk (Functor.Elements.homMk a rfl)))
  exact ⟨D, f, ht, W, c, d, v, e, y, hi, hl, hc.toIsHausdorff, hy⟩

/-- Residual finite étale refinement problem. Around each complete point,
choose a rational chart through the point, then a finite étale chart above
its support, landing in the sieve. The composite must belong to the basis. -/
@[expose] def HasEtaleRefinement (U : AdicEt (eta X)) (S : Sieve ((generic X).obj U)) : Prop :=
  ∀ (W : Type u) [CommRing W] [IsDomain W] [ValuationRing W]
    [TauCeti.IsAbsolutelyIntegrallyClosed W], PlusRing p W → ¬IsUnit (p : W) →
    ∀ x : (ULift.down U.unop).obj.obj →+* W,
      ∃ (A B : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (a : (ULift.down U.unop).obj.obj ⟶ A) (b : A ⟶ B) (z : A →+* W),
      RationalChart (P := P) a ∧ z.comp a.hom.toRingHom = x ∧
      FiniteEtaleChart (P := P) b ∧ RingHom.ker b.hom.toRingHom ≤ RingHom.ker z ∧
      InBasis U (a ≫ b) ∧ S (onSpec (a ≫ b))

/-- The finite étale chart needs no separately postulated lift of the valuation. -/
theorem cover_of_etale_refinement (U : AdicEt (eta X)) (S : Sieve ((generic X).obj U))
    (h : HasEtaleRefinement U S) : S.functorPullback (generic X) ∈ JAdic (eta X) U := by
  apply cover_of_points U S
  intro W _ _ _ _ hw hn x
  obtain ⟨A, B, a, b, z, -, hz, hb, hk, he, hs⟩ := h W hw hn x
  obtain ⟨y, hy⟩ := integral_lift b.hom.toRingHom z hb.2.1 hk
  exact ⟨B, a ≫ b, he, hs, y, (congrArg (fun g ↦ RingHom.comp g a.hom.toRingHom) hy).trans hz⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
