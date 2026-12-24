module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Projection
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Basic

/-!
# The enlarged Kummer tower on an affine generic fibre

Paper: Complete, I.3.5.3.1, p. 102, via BMS §5.2 and BS 17.2.
Surjectivity between successive levels follows by taking one more root of
each current root. This gives a faithfully flat cover factoring through
the prescribed transition, even for a redundant list of units.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

private theorem flat_factor {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (g : S →+* T) (hf : f.Etale) (h : (g.comp f).FaithfullyFlat) :
    f.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective] at h ⊢
  refine ⟨(RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).1, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := h.2 x
  exact ⟨PrimeSpectrum.comap g y, rfl⟩

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "S" n:max => Aux(q, c, b, U, n)
local notation "K" n:max => Kn(q, c, b, U, n)

theorem kummerBase_faithfullyFlat (n : ℕ) :
    (localMap q (GenericRing q A) (K n) (base c b U n)).FaithfullyFlat := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (torsor c b U n).faithfullyFlat

/-- The transition is faithfully flat on generic rings. -/
theorem kummerStep_faithfullyFlat (n : ℕ) :
    (transitionK c b U n (n+1) n.le_succ).FaithfullyFlat := by
  let b' := (base c b U n).comp b
  let V : Fin d → (S n)ˣ := fun i => (unitRoot_unit c b U n i).unit
  let T := Aux(q, c, b', V, 1)
  let a : S n →+* T := base c b' V 1
  let x : Fin d → Tˣ := fun i => (unitRoot_unit c b' V 1 i).unit
  have hx (i : Fin d) : (x i).val ^ q = a (unitRoot c b U n i) := by
    have h := unitRoot_pow c b' V 1 i
    rw [pow_one] at h
    exact h
  have hy (i : Fin d) : (x i).val ^ (q ^ (n+1)) =
      (a.comp (base c b U n)) (U i).val := by
    rw [pow_succ', pow_mul, hx, ← map_pow, unitRoot_pow, RingHom.comp_apply]
  let g := liftRoots c b U (n+1) (a.comp (base c b U n)) x hy
  have e : g.comp (advance c b U n.le_succ) = a := by
    apply aux_ext c b U n
    · intro t
      rw [RingHom.comp_apply, advance_base]
      exact liftRoots_base c b U _ _ _ hy t
    · intro i
      rw [RingHom.comp_apply, advance_root, map_pow]
      exact (congrArg (· ^ q) (liftRoots_root c b U _ _ _ hy i)).trans (hx i)
  apply flat_factor (localMap q (K (n+1)) (GenericRing q T) g)
    (transitionK_finiteEtale c b U n.le_succ).2
  have eg : (localMap q (K (n+1)) (GenericRing q T) g).comp
      (transitionK c b U n (n+1) n.le_succ) = localMap q (K n) (GenericRing q T) a := by
    apply generic_ext q
    intro y
    rw [RingHom.comp_apply, transitionK_apply, localMap_apply, localMap_apply]
    exact congrArg (algebraMap T _) (DFunLike.congr_fun e y)
  rw [eg]
  exact kummerBase_faithfullyFlat c b' V 1

end

section

private def invertEquiv (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    GenericRing p A ≃+* GenericRing p B := by
  refine RingEquiv.ofRingHom (localMap p _ _ e.toRingHom) (localMap p _ _ e.symm.toRingHom)
    (generic_ext p fun x => ?_) (generic_ext p fun x => ?_)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap B _) (e.apply_symm_apply x)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap A _) (e.symm_apply_apply x)

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

/-- The Huber pair and sheaf used by the actual affine generic fibre. -/
@[expose] def affineChart (E : smoothZ.FullSubcategory) : TateChart.{0} where
  R := GenericRing q (CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E))
  pair := affinePair c E
  sheaf := affinePair_sheafy c E

/-- Scalar map from the coordinate ring of the generic fibre to the nth cover. -/
def periodMap (n : ℕ) : (affineChart c E).R →+* K n :=
  (localMap q (GenericRing q A) (K n) (base c b U n)).comp
    (invertEquiv q (formalEquiv c F).symm).toRingHom

/-- The structural homomorphism on the formal model inside the generic limit. -/
theorem periodMap_model (n : ℕ) (x : Model) :
    intoK c b U n (periodMap c F s n (algebraMap Model (GenericRing q Model) x)) =
      algebraMap A (GenericLimit c b U) ((formalEquiv c F).symm x) := by
  change intoK c b U n (localMap q (GenericRing q A) (K n) (base c b U n)
    (localMap q (GenericRing q Model) (GenericRing q A) (formalEquiv c F).symm.toRingHom
      (algebraMap Model _ x))) = _
  rw [localMap_apply, localMap_apply, ← modelToK_apply, modelToK_base]
  rfl

theorem periodMap_finiteEtale (n : ℕ) : (periodMap c F s n).Finite ∧ (periodMap c F s n).Etale :=
  let e := invertEquiv q (formalEquiv c F).symm
  let h := generic_finiteEtale c b U n
  ⟨h.1.comp e.finite, RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) h.2⟩

theorem periodMap_faithfullyFlat (n : ℕ) : (periodMap c F s n).FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition _ _
    (.of_bijective (invertEquiv q (formalEquiv c F).symm).bijective)
    (kummerBase_faithfullyFlat c b U n)

theorem periodMap_transition {m n : ℕ} (h : m ≤ n) :
    (transitionK c b U m n h).comp (periodMap c F s m) = periodMap c F s n := by
  erw [periodMap, ← RingHom.comp_assoc, transitionK_base c b U h]
  rfl

/-- The normalized finite analytic chart, including its projection to the base. -/
def periodModel (n : ℕ) : FiniteModel (affineChart c E) (periodMap c F s n) :=
  letI : IsStronglyNoetherian (affineChart c E).R :=
    inferInstanceAs (IsStronglyNoetherian (GenericRing q Model))
  FiniteModel.realize _ (periodMap_finiteEtale c F s n)

section Diagram

theorem realize_id {T : TateChart.{0}} {R : Type} [CommRing R] {i : T.R →+* R}
    (B : FiniteModel T i) (r : R →+* R) (h : r.comp i = i) (hr : r = RingHom.id _) :
    B.arrow B r h = 𝟙 _ := by
  subst r
  exact B.arrow_id h

theorem realize_comp {T : TateChart.{0}} {R S W : Type} [CommRing R] [CommRing S]
    [CommRing W] {i : T.R →+* R} {j : T.R →+* S} {k : T.R →+* W}
    (B : FiniteModel T i) (C : FiniteModel T j) (D : FiniteModel T k)
    (r : R →+* S) (u : S →+* W) (t : R →+* W)
    (hr : r.comp i = j) (hu : u.comp j = k) (ht : t.comp i = k) (e : t = u.comp r) :
    B.arrow D t ht = C.arrow D u hu ≫ B.arrow C r hr := by
  subst t
  exact B.arrow_comp C D r u hr hu ht

/-- The enlarged Kummer diagram on the small analytic étale site. -/
@[expose] def periodTower : ℕᵒᵖ ⥤ AnalyticEtale (affineGeneric c E) where
  obj n := (periodModel c F s n.unop).obj
  map {n m} f := (periodModel c F s m.unop).arrow (periodModel c F s n.unop)
    (transitionK c b U _ _ (leOfHom f.unop)) (periodMap_transition c F s _)
  map_id n := realize_id (periodModel c F s n.unop) (transitionK c b U _ _ le_rfl)
    (periodMap_transition c F s _) (RingHom.ext fun x => (directed c b U).map_self x)
  map_comp {n m l} f g := realize_comp (periodModel c F s l.unop) (periodModel c F s m.unop)
    (periodModel c F s n.unop) (transitionK c b U _ _ (leOfHom g.unop))
    (transitionK c b U _ _ (leOfHom f.unop)) (transitionK c b U _ _ (leOfHom (f ≫ g).unop))
    (periodMap_transition c F s _) (periodMap_transition c F s _) (periodMap_transition c F s _)
    (RingHom.ext fun x => ((directed c b U).map_map (leOfHom g.unop) (leOfHom f.unop) x).symm)

/-- Paper: Complete, I.3.5.3.1, p. 102. The Kummer charts with global functions,
finite étale morphisms of Huber pairs and surjections on valuations. -/
@[expose] def periodCharts :
    KummerCharts c b U
      (analyticData (affineGeneric c E) (affineGeneric_isLocallyNoetherianAnalytic c E))
      (periodTower c F s) (analyticFunctions (affineGeneric c E)) where
  sections := NatIso.ofComponents (fun n => (periodModel c F s n).functionsIso)
    (fun {m n} f => (periodModel c F s m).functions_naturality (periodModel c F s n)
      (transitionK c b U m n (leOfHom f)) (periodMap_transition c F s _))
  criterion {m n} f _ _ := affinoidFiniteEtale_of_chart
    ((periodModel c F s m).arrow_finite (periodModel c F s n) f)
  surjective n := (periodModel c F s n).arrow_surj (periodModel c F s (n+1))
    (transitionK c b U _ _ n.le_succ) (periodMap_transition c F s _) (kummerStep_faithfullyFlat c b U n)

local notation "S₀" => analyticData (affineGeneric c E) (affineGeneric_isLocallyNoetherianAnalytic c E)

theorem periodStep (n : ℕ) :
    (S₀).transition ((periodTower c F s).map (homOfLE n.le_succ).op) :=
  kummer_transitions c b U S₀ _ _ (periodCharts c F s) n

/-- The pro-étale object presented by the normalized finite Kummer levels. -/
@[expose] def periodObject :
    AnalyticProEtale (affineGeneric c E) (affineGeneric_isLocallyNoetherianAnalytic c E) :=
  ofTower S₀ (periodTower c F s) (sequence_transitions S₀ _ (periodStep c F s))

/-- The projection of the tower covers the level-zero chart. -/
theorem periodTower_cover :
    Sieve.generate (Presieve.singleton
      (sequenceProjection S₀ (periodTower c F s) (periodStep c F s))) ∈
        ProEtaleSite S₀ ((ν S₀).obj ((periodTower c F s).obj (op 0))) :=
  letI := AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)
  kummer_cover c b U S₀ _ _ (periodCharts c F s)

end Diagram

end Masullo.Foundations.PrismaticSite.ProEtale
