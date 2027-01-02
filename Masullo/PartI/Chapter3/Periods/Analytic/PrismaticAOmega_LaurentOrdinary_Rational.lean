module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary_Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy

/-!
# The universal property on integral functions

Paper: Complete I.3.5.3.1, pp. 102–103. The open immersion can be any
presentation of the rational open, including an ordinary base change.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber AdicSpace AnalyticSite
open LocalizedTower ProEtale
open scoped nonZeroDivisors Classical

open TauCeti.Localization UniformSpace ValuationSpectrum
open PreAdicSpace (IsOpenImmersion)

/-- Restriction along r identifies maps into E with those satisfying the test. -/
structure Universal {R S E : Type} [CommRing R] [CommRing S] [CommRing E]
    (r : R →+* S) (test : (R →+* E) → Prop) : Prop where
  valid : ∀ g : S →+* E, test (g.comp r)
  lift : ∀ f, test f → ∃! g : S →+* E, g.comp r = f

section

variable {R S E : Type} [CommRing R] [CommRing S] [CommRing E]
  {r : R →+* S} {test : (R →+* E) → Prop}

theorem Universal.ext (h : Universal r test) {g k : S →+* E}
    (e : g.comp r = k.comp r) : g = k :=
  (h.lift _ (h.valid k)).unique e rfl

theorem Universal.congr (h : Universal r test) {t : (R →+* E) → Prop}
    (e : ∀ f, test f ↔ t f) : Universal r t :=
  (funext fun f => propext (e f)) ▸ h

end

/-- The denominator becomes invertible and all required fractions are integral. -/
@[expose] def Fractions {R D : Type} [CommRing R] [CommRing D] (T : Finset R) (s : R)
    (V : Subring D) (u : R →+* D) : Prop :=
  ∃ hs : IsUnit (u s), ∀ t ∈ T, u t * ↑hs.unit⁻¹ ∈ V

section

variable {R D : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
  [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D]

private theorem rationalPairs (U : Pair R) (V : Pair D)
    (P : PairOfDefinition R) (hP : P.ringOfDefinition ≤ U.plus)
    (T : Finset R) (s : R) (L : Type) [CommRing L] [Algebra R L] [IsLocalization.Away s L]
    (d : P.HasDenominatorPower T s L) :
    letI := P.locUniformSpace T s L d
    letI := P.isUniformAddGroup_locUniformSpace T s L d
    letI := P.isTopologicalRing_locUniformSpace T s L d
    letI := P.isHuberRing_completion_locTopology T s L d
    let W := P.rationalLocalizationPair U hP T s L d
    let a := P.toCompletionLoc T s L d
    (∀ g : Pair.Hom W V, Fractions T s V.plus (g.toRingHom.comp a)) ∧
      ∀ f : Pair.Hom U V, Fractions T s V.plus f.toRingHom →
        ∃! g : Pair.Hom W V, g.toRingHom.comp a = f.toRingHom := by
  let _ := P.locUniformSpace T s L d
  have _ := P.isUniformAddGroup_locUniformSpace T s L d
  have _ := P.isTopologicalRing_locUniformSpace T s L d
  have _ := P.isHuberRing_completion_locTopology T s L d
  intro W a
  have hw : W.plus = P.completedPlusSubring U.plus T s L d :=
    P.rationalLocalizationPair_plus U hP T s L d
  have frac (v : Completion L →+* D) (hv : IsUnit (v (a s))) (t : R) :
      v ((divBy t s : L) : Completion L) = v (a t) * ↑hv.unit⁻¹ := by
    apply hv.mul_right_cancel
    rw [mul_assoc, hv.val_inv_mul, mul_one, ← map_mul]
    dsimp only [a]
    rw [P.toCompletionLoc_apply, ← Completion.coe_mul, divBy_mul_algebraMap,
      P.toCompletionLoc_apply]
  constructor
  · intro g
    have hs := (P.isUnit_toCompletionLoc_of_dvd T s L d (dvd_refl s)).map g.toRingHom
    refine ⟨hs, fun t ht => ?_⟩
    rw [RingHom.comp_apply, ← frac g.toRingHom hs]
    apply g.map_mem_plus
    rw [hw]
    exact P.divBy_mem_completedPlusSubring U.plus T s L d ht
  · rintro f ⟨hs, h⟩
    obtain ⟨v, ⟨hc, he⟩, hu⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
      T s L d f.continuous_toRingHom.continuousAt hs
      (fun t ht => V.isRingOfIntegralElements.isPowerBounded_of_mem (h t ht))
    have heq (x : R) : v (a x) = f.toRingHom x := DFunLike.congr_fun he x
    have hi := V.isRingOfIntegralElements.isIntegrallyClosedIn
    have hm : W.plus ≤ V.plus.comap v := by
      rw [hw]
      apply P.completedPlusSubring_le_comap U.plus T s L d
        (V.plus.toAddSubgroup.isClosed_of_isOpen V.isRingOfIntegralElements.isOpen) hc
      · intro x hx
        erw [heq]
        exact f.map_mem_plus x hx
      · intro t ht
        simp only [frac v (by rw [heq]; exact hs), heq]
        exact h t ht
    exact ⟨⟨v, hc, fun _ hx => hm hx⟩, he, fun g hg =>
      Pair.Hom.ext (hu _ ⟨g.continuous_toRingHom, hg⟩)⟩

end

variable {A B : TateChart.{0}} {p : ℕ} {E : Type} [CommRing E]
local notation "O" X:max => adicPlus.obj (op X)
local notation "Q" => GenericRing.pair p E

/-- Underlying rational subset of a chart. -/
@[expose] def locus (A : TateChart.{0}) (T : Finset A.R) (s : A.R) : Set A.space.obj :=
  ofPairHomeomorph A.pair A.sheaf ⁻¹' (spaBasicOpen A.pair.plus T s : Set (spa A.pair.plus))

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : E)}) E]
  [IsIntegrallyClosedIn E (GenericRing p E)]

private theorem transport (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (T : Finset A.R) (s : A.R) (i : B.space ⟶ A.space)
    (h : (∀ g : Pair.Hom B.pair Q, Fractions T s (Q).plus (g.toRingHom.comp (ringMap i))) ∧
      ∀ f : Pair.Hom A.pair Q, Fractions T s (Q).plus f.toRingHom →
        ∃! g : Pair.Hom B.pair Q, g.toRingHom.comp (ringMap i) = f.toRingHom) :
    Universal (adicPlus.map i.op).hom
      (fun f : O A.space →+* E => Fractions T s (Q).plus (extend hp f).toRingHom) := by
  have hb := pseudoMap hp i
  constructor
  · intro g
    rw [← extend_comp]
    exact h.1 _
  · intro f hf
    obtain ⟨v, hv, hu⟩ := h.2 (extend hp f) hf
    obtain ⟨g, rfl⟩ := (extend_bijective hb hr).surjective v
    refine ⟨g, (extend_bijective hp hr).injective (Pair.Hom.ext ?_), fun k hk => ?_⟩
    · rw [← extend_comp]
      exact hv
    · apply (extend_bijective hb hr).injective
      apply hu
      rw [extend_comp, hk]

/-- A strongly noetherian rational chart representing the fraction test. -/
theorem existsRational [IsStronglyNoetherian A.R]
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (T : Finset A.R) (s : A.R) (hT : IsOpen (Ideal.span (T : Set A.R) : Set A.R)) :
    ∃ (B : TateChart.{0}) (i : B.space ⟶ A.space), IsStronglyNoetherian B.R ∧
      IsOpenImmersion i.hom ∧ Set.range i.hom.base = locus A T s ∧
      Universal (adicPlus.map i.op).hom
        (fun f : O A.space →+* E => Fractions T s (Q).plus (extend hp f).toRingHom) := by
  obtain ⟨P, hP, _⟩ := A.sheaf.exists_compatible_isSheaf
  let L := Localization.Away s
  have d := P.hasDenominatorPower_of_isOpen_span T s L hT
  let _ := P.locUniformSpace T s L d
  have _ := P.isUniformAddGroup_locUniformSpace T s L d
  have _ := P.isTopologicalRing_locUniformSpace T s L d
  have _ := P.isHuberRing_completion_locTopology T s L d
  let W := P.rationalLocalizationPair A.pair hP T s L d
  let a := P.toCompletionLocHom A.pair hP T s L d
  have ha := P.isTopologicallyFiniteType_toCompletionLocHom A.pair hP T s L d
    (Ideal.isOpen_of_isOpen_subideal (Ideal.span_mono (Set.subset_insert _ _)) hT)
  have : IsTateRing (Completion L) :=
    IsTateRing.of_continuous (φ := a.toRingHom) a.continuous_toRingHom
  have hn : IsStronglyNoetherian (Completion L) :=
    ha.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  have ht : IsStablySheafyRing.{0,0} (Completion L) :=
    isStablySheafyRing_of_isStronglyNoetherian
  have hW := ht.isSheafyRing.isSheafyForEveryPresentation W.isRingOfIntegralElements
  let B : TateChart.{0} := { R := Completion L, pair := W, sheaf := hW }
  let i := comapOfPair A.sheaf hW a
  refine ⟨B, i, hn, isOpenImmersion_comapOfPair_toCompletionLocHom P A.pair hP T s L d hT
    A.sheaf hW, range_comapOfPair_toCompletionLocHom P A.pair hP T s L d A.sheaf hW,
    transport (B := B) hp hr T s i ?_⟩
  have : T2Space (GenericRing p E) := t2Space_of_hasBasis (GenericRing.basis p E) hr
  have : CompleteSpace (GenericRing p E) := completeSpace_of_hasBasis (GenericRing.basis p E) hr
  have he : ringMap (A := A) (B := B) i = P.toCompletionLoc T s L d := by
    erw [ringMap, ofPairHomEquiv_comapOfPair A.sheaf hW a]
    exact P.toRingHom_toCompletionLocHom A.pair hP T s L d
  rw [he]
  exact rationalPairs A.pair Q P hP T s L d

section

variable {X Y Z : AdicSpace.{0}}

local notation "pull" i:max => CommRingCat.Hom.hom (adicPlus.map (Quiver.Hom.op i))

theorem pull_comp (u : Y ⟶ X) (v : Z ⟶ Y) :
    (pull v).comp (pull u) = pull (v ≫ u) := by
  rw [op_comp, Functor.map_comp, CommRingCat.hom_comp]

/-- Transfer the universal property to any open immersion with the same image. -/
theorem ofRange {i : Y ⟶ X} {j : Z ⟶ X} [IsOpenImmersion i.hom] [IsOpenImmersion j.hom]
    (e : Set.range i.hom.base = Set.range j.hom.base)
    {test : (O X →+* E) → Prop} (h : Universal (pull i) test) : Universal (pull j) test := by
  let a := liftOfIsOpenImmersion i j e.ge
  let b := liftOfIsOpenImmersion j i e.le
  have ha : a ≫ i = j := liftOfIsOpenImmersion_fac _ _ _
  have hb : b ≫ j = i := liftOfIsOpenImmersion_fac _ _ _
  have hab : a ≫ b = 𝟙 Z := by rw [← cancel_mono j, Category.assoc, hb, ha, Category.id_comp]
  constructor
  · intro g
    have := h.valid (g.comp (pull a))
    rwa [RingHom.comp_assoc, pull_comp, ha] at this
  · intro f hf
    obtain ⟨g, hg, hu⟩ := h.lift f hf
    refine ⟨g.comp (pull b), by dsimp only; rw [RingHom.comp_assoc, pull_comp, hb, hg], fun k hk => ?_⟩
    have hk2 : k.comp (pull a) = g := hu _ (by dsimp only; rw [RingHom.comp_assoc, pull_comp, ha, hk])
    rw [← hk2, RingHom.comp_assoc, pull_comp, hab, op_id, CategoryTheory.Functor.map_id]
    rfl

/-- The actual pullback on integral functions represents the rational test. -/
theorem rational [IsStronglyNoetherian A.R]
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (T : Finset A.R) (s : A.R) (hT : IsOpen (Ideal.span (T : Set A.R) : Set A.R))
    (i : Y ⟶ A.space) [IsOpenImmersion i.hom] (hi : Set.range i.hom.base = locus A T s) :
    Universal (pull i)
      (fun f : O A.space →+* E => Fractions T s (Q).plus (extend hp f).toRingHom) := by
  obtain ⟨B, j, _, hj, he, hu⟩ := existsRational hp hr T s hT
  exact ofRange (he.trans hi.symm) hu

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary
