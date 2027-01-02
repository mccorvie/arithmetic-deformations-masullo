module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.GeometricRestriction
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Charts
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Joint
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Realization
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Tests
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction

/-!
# The primewise comparison is canonical

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204, clause c3. We normalize the identification of
`K_p(X)` with the marked cochains by its restriction to the uncompleted site, which determines it.
The resulting comparison `canonicalAlpha` does not depend on the joint completion, on the
identification of the test categories, on the system of marked envelopes or on the presentations
of the charts. For the two choices of fractions the comparisons correspond under a canonical
isomorphism of the targets.

The named comparison `adamsAlpha` uses the unique realization compatible with strings of charts.
We identify it with `canonicalAlpha` in `adamsAlpha_eq_canonical`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.CompletedSupplements PrimeComparison StringCobar
open Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section

private theorem iso_symm_right_iff {C : Type*} [Category* C] {S T W : C} (a : S ≅ T)
    (e e' : W ≅ T) : a ≪≫ e.symm = a ≪≫ e'.symm ↔ e = e' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (fun t : S ≅ W => a.symm ≪≫ t) h
  simp only [Iso.symm_self_id_assoc] at h'
  exact Iso.symm_eq_iff.mp h' |>.trans (Iso.symm_symm_eq e')

private theorem factor_symm {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {S P T : C}
    {K : D} (s : S ⟶ P) (a : P ⟶ T) (b : S ⟶ T) (h : s ≫ a = b) (e : K ≅ F.obj T) :
    F.map s ≫ F.map a ≫ e.inv = F.map b ≫ e.inv := by
  rw [← h, F.map_comp, Category.assoc]

private theorem iso_change {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {S T T' : C}
    {K K' : D} {a : S ≅ T} {b : S ≅ T'} {t : T ≅ T'} (h : a ≪≫ t = b)
    (e : K ≅ F.obj T) (e' : K' ≅ F.obj T') :
    (F.mapIso a ≪≫ e.symm) ≪≫ e ≪≫ F.mapIso t ≪≫ e'.symm = F.mapIso b ≪≫ e'.symm := by
  subst h
  ext
  simp

private theorem iso_absorb {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {S T T' : C}
    {K : D} {a : S ≅ T} {b : S ≅ T'} {t : T ≅ T'} (h : a ≪≫ t = b) (e : K ≅ F.obj T) :
    F.mapIso b ≪≫ (e ≪≫ F.mapIso t).symm = F.mapIso a ≪≫ e.symm := by
  subst h
  ext
  simp

private theorem iso_cancel {C : Type*} [Category* C] {S T K : C} {a : S ≅ T} {c c' : T ≅ K}
    (h : a ≪≫ c = a ≪≫ c') : c = c' :=
  Iso.ext ((cancel_epi a.hom).mp (congrArg Iso.hom h))

private theorem through_square {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {S T : C}
    {W K K' : D} {s : W ⟶ K} {e : K ≅ F.obj S} {m : W ⟶ F.obj S} {t : S ≅ T} {n : F.obj S ⟶ F.obj T}
    (h : s ≫ e.hom = m) (h' : F.map t.hom = n) (e' : K' ≅ F.obj T) :
    s ≫ (e ≪≫ F.mapIso t ≪≫ e'.symm).hom ≫ e'.hom = m ≫ n := by
  subst h h'
  simp

private theorem unit_change {C : Type*} [Category* C] {W S K K' : C} {w : W ⟶ S}
    {a : S ⟶ K} {a' : S ⟶ K'} {c : K ⟶ K'} {x : W ⟶ K} {x' : W ⟶ K'}
    (h : w ≫ a = x) (h' : w ≫ a' = x') (hc : a ≫ c = a') : x ≫ c = x' := by
  rw [← h, ← h', ← hc, Category.assoc]

private theorem comp_eqToHom_self {C : Type*} [Category* C] {W S : C} {a b : W ⟶ S}
    (hS : S = S) (h : a = b) : a ≫ eqToHom hS = b := by
  rw [h, eqToHom_refl, Category.comp_id]

private theorem unit_transport {C : Type*} [Category* C] {W S S' K K' : C} {w : W ⟶ S}
    {w' : W ⟶ S'} {a : S ≅ K} {a' : S' ≅ K'} {x : W ⟶ K} {x' : W ⟶ K'} {hS : S = S'}
    (h : w ≫ a.hom = x) (h' : w' ≫ a'.hom = x') (hw : w ≫ eqToHom hS = w') :
    x ≫ (a.symm ≪≫ eqToIso hS ≪≫ a').hom = x' := by
  subst h h' hw
  simp

private theorem transport_squares {C : Type*} [Category* C] {S S' T T' K K' L L' : C}
    {a : S ≅ K} {a' : S' ≅ K'} {b : T ≅ L} {b' : T' ≅ L'} {hS : S = S'} {hT : T = T'}
    {d : S ⟶ T} {d' : S' ⟶ T'} {r : K ⟶ L} {r' : K' ⟶ L'}
    (h : a.hom ≫ r = d ≫ b.hom) (h' : a'.hom ≫ r' = d' ≫ b'.hom)
    (hd : eqToHom hS ≫ d' = d ≫ eqToHom hT) :
    (a.symm ≪≫ eqToIso hS ≪≫ a').hom ≫ r' = r ≫ (b.symm ≪≫ eqToIso hT ≪≫ b').hom := by
  have hr : r = a.inv ≫ d ≫ b.hom := by rw [← h, Iso.inv_hom_id_assoc]
  subst hS hT
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hd
  subst hd
  simp [hr, h']

private theorem unit_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {I P S T : C}
    {W K : D} {w : W ⟶ F.obj I} {u : I ⟶ P} {s : S ≅ P} {a : P ⟶ T} {b : S ⟶ T} {v : I ⟶ T}
    {e : K ≅ F.obj T} {x : W ⟶ K} (h : s.hom ≫ a = b) (hv : u ≫ a = v)
    (hx : x ≫ e.hom = w ≫ F.map v) : w ≫ F.map (u ≫ s.inv) ≫ F.map b ≫ e.inv = x := by
  have h' : (u ≫ s.inv) ≫ b = v := by rw [← h, Category.assoc, Iso.inv_hom_id_assoc, hv]
  rw [← F.map_comp_assoc, h', ← Category.assoc, ← hx, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

private theorem square_symm {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {S S' T T' : C} {K K' : D} {a : S ⟶ T} {b : S' ⟶ T'} {d : S ⟶ S'} {r : T ⟶ T'}
    (h : a ≫ r = d ≫ b) (e : K ≅ F.obj T) (e' : K' ≅ F.obj T') (q : K ⟶ K')
    (h' : e.hom ≫ F.map r = q ≫ e'.hom) :
    (F.map a ≫ e.inv) ≫ q = F.map d ≫ F.map b ≫ e'.inv := by
  have hq : q = e.hom ≫ F.map r ≫ e'.inv := by
    rw [← Category.assoc, h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hq, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, h, F.map_comp,
    Category.assoc]

private theorem glue_squares {C : Type*} [Category* C] {S S' T T' W W' : C} {t : S ⟶ T}
    {t' : S' ⟶ T'} {d : S ⟶ S'} {m : T ⟶ T'} {x : T ⟶ W} {x' : T' ⟶ W'} {r : W ⟶ W'}
    (h : t ≫ m = d ≫ t') (h' : x ≫ r = m ≫ x') : (t ≫ x) ≫ r = d ≫ t' ≫ x' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem cancel_squares {C : Type*} [Category* C] {S S' K K' Q Q' : C} (a : S ≅ K)
    (a' : S' ≅ K') {b : S ≅ Q} {b' : S' ≅ Q'} {c : K ≅ Q} {c' : K' ≅ Q'} {d : S ⟶ S'}
    {q : K ⟶ K'} {q' : Q ⟶ Q'} (h : a.hom ≫ q = d ≫ a'.hom) (h' : b.hom ≫ q' = d ≫ b'.hom)
    (e : a ≪≫ c = b) (e' : a' ≪≫ c' = b') : c.hom ≫ q' = q ≫ c'.hom := by
  subst e
  subst e'
  apply (cancel_epi a.hom).mp
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc] at h'
  rw [h', reassoc_of% h]

end

section Canonical

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "Δ(" J ")" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)

/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.6), p. 202. The primewise comparison
for a given identification of `K_p(X)` with the marked cochains. -/
@[expose] def realizedAlpha [Smooth f]
    (e : (raise Â).obj (Kp f N k p) ≅ (Rs).obj (KpB f N k p J)) :
    (Rs).obj Δ(J) ≅ (raise Â).obj (Kp f N k p) :=
  (Rs).mapIso (adamsAlphaB f N k p J) ≪≫ e.symm

/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.6), p. 202. The canonical primewise
comparison `α_X`, normalized on the cohomology of the uncompleted site. -/
@[expose] def canonicalAlpha [Smooth f] : (Rs).obj Δ(J) ≅ (raise Â).obj (Kp f N k p) :=
  realizedAlpha f N k p J (canonicalUnderlying f N k p J)

/-- The comparison `adamsAlpha` uses the realization of the site chosen in `KpUnderlying`. -/
theorem adamsAlpha_eq_realized [Smooth f] :
    adamsAlpha f N k p J = realizedAlpha f N k p J (KpUnderlying f N k p J) :=
  Iso.ext ((adamsAlpha_factor f N k p J).symm.trans
    (factor_symm (Rs) _ _ _ (adamsAlphaB_factor f N k p J) (KpUnderlying f N k p J)))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c3. The comparison determines the
identification of `K_p(X)` with the marked cochains and conversely. -/
theorem realizedAlpha_eq_iff [Smooth f]
    (e e' : (raise Â).obj (Kp f N k p) ≅ (Rs).obj (KpB f N k p J)) :
    realizedAlpha f N k p J e = realizedAlpha f N k p J e' ↔ e = e' :=
  iso_symm_right_iff _ e e'

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c3. A realization of the site gives the
canonical comparison exactly when it is the joint completion of strings of charts on the
uncompleted site. -/
theorem realizedAlpha_eq_canonical_iff [Smooth f]
    (e : (raise Â).obj (Kp f N k p) ≅ (Rs).obj (KpB f N k p J)) :
    realizedAlpha f N k p J e = canonicalAlpha f N k p J ↔
      siteToKp f N k p ≫ (restrictAdicRaised G).map e.hom = (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom :=
  (realizedAlpha_eq_iff f N k p J e _).trans (eq_canonicalUnderlying_iff f N k p J e)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c3. The comparison `adamsAlpha` is the
canonical one exactly when its realization of the site satisfies the normalization. -/
theorem adamsAlpha_eq_canonical_iff [Smooth f] :
    adamsAlpha f N k p J = canonicalAlpha f N k p J ↔
      siteToKp f N k p ≫ (restrictAdicRaised G).map (KpUnderlying f N k p J).hom =
        (siteStrings f N k).hom ≫
          (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
            (markedValue f N k p J).hom := by
  rw [adamsAlpha_eq_realized]
  exact realizedAlpha_eq_canonical_iff f N k p J (KpUnderlying f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c3. The named comparison uses the
canonical realization of the uncompleted site. -/
theorem adamsAlpha_eq_canonical [Smooth f] :
    adamsAlpha f N k p J = canonicalAlpha f N k p J :=
  (adamsAlpha_eq_canonical_iff f N k p J).mpr
    ((eq_canonicalUnderlying_iff f N k p J (KpUnderlying f N k p J)).mp rfl)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c3. The canonical comparison is the only
isomorphism which on the uncompleted site is compatible with the evaluation on marked charts. -/
theorem canonicalAlpha_unique [Smooth f] :
    ∃! a : (Rs).obj Δ(J) ≅ (raise Â).obj (Kp f N k p),
      siteCompletion f N k p ≫ a.inv ≫ (Rs).map (adamsAlphaB f N k p J).hom =
        chartMap f N k p J := by
  let b := (Rs).mapIso (adamsAlphaB f N k p J)
  have key (a : (Rs).obj Δ(J) ≅ (raise Â).obj (Kp f N k p)) :
      a = realizedAlpha f N k p J (a.symm ≪≫ b) := by
    apply Iso.ext
    change a.hom = b.hom ≫ b.inv ≫ a.hom
    rw [Iso.hom_inv_id_assoc]
  refine ⟨canonicalAlpha f N k p J, ?_, fun a ha => ?_⟩
  · refine Eq.trans ?_ (canonicalUnderlying_spec f N k p J)
    refine congrArg (siteCompletion f N k p ≫ ·) ?_
    change ((canonicalUnderlying f N k p J).hom ≫ b.inv) ≫ b.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine (key a).trans ((realizedAlpha_eq_iff f N k p J _ _).mpr ?_)
    obtain ⟨e, _, he⟩ := existsUnique_underlying f N k p J
    exact (he _ ha).trans (he _ (canonicalUnderlying_spec f N k p J)).symm

/-! ### The test categories and the marked envelopes -/

variable {f N p J}

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical identification of `K_p(X)` with the
cochains on an arbitrary system of marked envelopes, for either choice of their fractions. -/
@[expose] def underlyingCharts [Smooth f] {k₁ : AllOrders.Choice} (M : MarkedCharts f N k₁ p J) :
    (raise Â).obj (Kp f N k p) ≅ (Rs).obj ((TC).obj (chartAlgebra M)) :=
  canonicalUnderlying f N k p J ≪≫ (Rs).mapIso (chartTransition (markedCharts f N k p J) M)

/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.6), p. 202. The comparison computed
with arbitrary choices of the identification of test categories, of the marked envelopes and of
the fractions in the latter. -/
@[expose] def alphaOfChoices [Smooth f] {k₁ : AllOrders.Choice}
    (t : TestIdentification (J.structureMap f) J.normalization p) (M : MarkedCharts f N k₁ p J) :
    (Rs).obj Δ(J) ≅ (raise Â).obj (Kp f N k p) :=
  (Rs).mapIso (t.toTotal ≪≫ @asIso _ _ _ _ ((TC).map (evaluateCharts M))
    (evaluateCharts_isIso M)) ≪≫ (underlyingCharts k M).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c3. The comparison is independent of the
identification of the test categories and of the system of marked envelopes. -/
theorem alphaOfChoices_eq [Smooth f] {k₁ : AllOrders.Choice}
    (t : TestIdentification (J.structureMap f) J.normalization p) (M : MarkedCharts f N k₁ p J) :
    alphaOfChoices k t M = canonicalAlpha f N k p J := by
  unfold alphaOfChoices
  rw [t.toTotal_eq]
  exact iso_absorb (Rs) ((congrArg (· ≪≫ _) (alphaCharts_markedCharts f N k p J).symm).trans
    (alphaCharts_transition (markedCharts f N k p J) M)) (canonicalUnderlying f N k p J)

/-! ### The joint completion -/

variable (f p) in
/-- The source of the comparison is the same for all normalized generators and all joint
completions, since the λ-structure and the Cartier ideals of `Â` do not depend on them. -/
theorem source_eq {N₁ : AllOrders.Normalized G} (J : JointCompletion N) (J₁ : JointCompletion N₁) :
    (restrictBase J.prism p).obj Δ(J) = (restrictBase J₁.prism p).obj Δ(J₁) := by
  have h := jointCompletion_prism_eq J J₁
  obtain ⟨Q, _, _, _, _⟩ := J
  obtain ⟨Q₁, _, _, _, _⟩ := J₁
  obtain rfl : Q = Q₁ := h
  rfl

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204, clause c3. The comparisons for two joint
completions, two identifications of the test categories and two systems of marked envelopes
agree. -/
theorem alphaOfChoices_independent [Smooth f] {J J₁ : JointCompletion N}
    {k₁ k₂ : AllOrders.Choice}
    (t : TestIdentification (J.structureMap f) J.normalization p) (M : MarkedCharts f N k₁ p J)
    (t₁ : TestIdentification (J₁.structureMap f) J₁.normalization p)
    (M₁ : MarkedCharts f N k₂ p J₁) :
    alphaOfChoices k t M = eqToIso (source_eq f p J J₁) ≪≫ alphaOfChoices k t₁ M₁ := by
  obtain rfl := jointCompletion_unique J J₁
  rw [alphaOfChoices_eq, alphaOfChoices_eq]
  exact (Iso.refl_trans _).symm

variable (f N p) in
/-- The comparison `adamsAlpha` is independent of the joint completion. -/
theorem adamsAlpha_joint [Smooth f] (J J₁ : JointCompletion N) :
    adamsAlpha f N k p J = eqToIso (source_eq f p J J₁) ≪≫ adamsAlpha f N k p J₁ := by
  obtain rfl := jointCompletion_unique J J₁
  exact (Iso.refl_trans _).symm

/-! ### The fractions -/

variable (f N p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, and Definition II.1.3.1.1. The canonical
identification of `K_p(X)` for the two choices of fractions, prime-power or of all orders. On the
marked cochains it is the isomorphism fixing the marked envelopes. -/
@[expose] def fractionChange [Smooth f] (k₁ k₂ : AllOrders.Choice) :
    (raise Â).obj (Kp f N k₁ p) ≅ (raise Â).obj (Kp f N k₂ p) :=
  canonicalUnderlying f N k₁ p J ≪≫
    (Rs).mapIso (chartTransition (markedCharts f N k₁ p J) (markedCharts f N k₂ p J)) ≪≫
      (canonicalUnderlying f N k₂ p J).symm

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204, clause c3. The comparisons for the two
choices of fractions correspond under the canonical identification of the targets. -/
theorem canonicalAlpha_fractionChange [Smooth f] (k₁ k₂ : AllOrders.Choice) :
    canonicalAlpha f N k₁ p J ≪≫ fractionChange f N p J k₁ k₂ = canonicalAlpha f N k₂ p J :=
  iso_change (Rs) (((congrArg (· ≪≫ _) (alphaCharts_markedCharts f N k₁ p J).symm).trans
    (alphaCharts_transition (markedCharts f N k₁ p J) (markedCharts f N k₂ p J))).trans
      (alphaCharts_markedCharts f N k₂ p J)) _ _

/-- The identification for the two choices of fractions is the only one compatible with the
comparisons. -/
theorem fractionChange_unique [Smooth f] (k₁ k₂ : AllOrders.Choice)
    (c : (raise Â).obj (Kp f N k₁ p) ≅ (raise Â).obj (Kp f N k₂ p))
    (h : canonicalAlpha f N k₁ p J ≪≫ c = canonicalAlpha f N k₂ p J) :
    c = fractionChange f N p J k₁ k₂ :=
  iso_cancel (h.trans (canonicalAlpha_fractionChange f N p J k₁ k₂).symm)

theorem fractionChange_refl [Smooth f] :
    fractionChange f N p J k k = Iso.refl _ :=
  (fractionChange_unique f N p J k k (Iso.refl _) (Iso.trans_refl _)).symm

/-- The identification for the two choices of fractions is independent of the joint completion. -/
theorem fractionChange_joint [Smooth f] (J J₁ : JointCompletion N) (k₁ k₂ : AllOrders.Choice) :
    fractionChange f N p J k₁ k₂ = fractionChange f N p J₁ k₁ k₂ := by
  rw [jointCompletion_unique J J₁]

theorem fractionChange_trans [Smooth f] (k₁ k₂ k₃ : AllOrders.Choice) :
    fractionChange f N p J k₁ k₂ ≪≫ fractionChange f N p J k₂ k₃ =
      fractionChange f N p J k₁ k₃ := by
  refine fractionChange_unique f N p J k₁ k₃ _ ?_
  rw [← Iso.trans_assoc]
  exact (congrArg (· ≪≫ _) (canonicalAlpha_fractionChange f N p J k₁ k₂)).trans
    (canonicalAlpha_fractionChange f N p J k₂ k₃)

/-- On the uncompleted site the identification for the two choices of fractions is computed by any
isomorphism of the two systems of marked envelopes. -/
theorem fractionChange_site [Smooth f] (k₁ k₂ : AllOrders.Choice)
    (ρ : (markedCharts f N k₁ p J).test ≅ (markedCharts f N k₂ p J).test) :
    siteCompletion f N k₁ p ≫ (fractionChange f N p J k₁ k₂).hom ≫
        (canonicalUnderlying f N k₂ p J).hom =
      chartMap f N k₁ p J ≫ (Rs).map ((TC).map (chartAlgebraIso ρ).hom) :=
  through_square (canonicalUnderlying_spec f N k₁ p J)
    (congrArg (fun e => (Rs).map (Iso.hom e)) (chartTransition_eq ρ)) _

/-! ### The unit -/

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical comparison preserves the units. -/
theorem canonicalAlpha_unit [Smooth f] :
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
      (Rs).map
        (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
          (adamsToSections f N p J).inv) ≫ (canonicalAlpha f N k p J).hom =
        (raise Â).map (KpUnit f N k p) :=
  unit_square (Rs) (adamsAlphaB_factor f N k p J) (alpha_multiplicative f N k p J).2.2.1
    (canonicalUnderlying_unit f N k p J)

/-- The canonical identification for the two choices of fractions preserves the units. -/
theorem fractionChange_unit [Smooth f] (k₁ k₂ : AllOrders.Choice) :
    (raise Â).map (KpUnit f N k₁ p) ≫ (fractionChange f N p J k₁ k₂).hom =
      (raise Â).map (KpUnit f N k₂ p) := by
  have h := congrArg Iso.hom (canonicalAlpha_fractionChange f N p J k₁ k₂)
  exact unit_change (canonicalAlpha_unit f N k₁ p J) (canonicalAlpha_unit f N k₂ p J)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))

/-! ### All choices together -/

section Choices

variable {N₁ N₂ N₃ : AllOrders.Normalized G} (J₁ : JointCompletion N₁) (J₂ : JointCompletion N₂)
  (J₃ : JointCompletion N₃) (k₁ k₂ k₃ : AllOrders.Choice)

private theorem unit_cancel {C : Type*} [Category* C] {W S P T : C} {u : W ⟶ P} {a : S ≅ P}
    {t : S ≅ T} {e : P ≅ T} (h : a = t ≪≫ e.symm) : u ≫ a.inv = (u ≫ e.hom) ≫ t.inv := by
  subst h
  simp

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The unit of the source, read on the opposite of
the flat site as the unit of its cosimplicial algebra. -/
theorem sections_unit (J : JointCompletion N) :
    prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
        (adamsToSections f N p J).inv =
      totalUnit (replacement (deltaRings (completedBP p J.normalization)
        (adamsOver p J.normalization (J.structureMap f)))) ≫
          (toDelta (J.structureMap f) J.normalization p).hom := by
  have he := (testTotal_exists f N p J).choose_spec.1
  have ha : adamsToSections f N p J = formerSectionsToTotal (J.structureMap f) J.normalization p ≪≫
      (testTotal_exists f N p J).choose.symm := Iso.ext (adamsToSections_hom f N p J)
  refine (unit_cancel ha).trans ((congrArg (· ≫ _) he).trans ?_)
  let t := chosenTestIdentification (J.structureMap f) J.normalization p
  rw [TestIdentification.formerSectionsToTotal_inv_eq t]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (toDelta (J.structureMap f) J.normalization p).hom) (totalUnit_map t.read))

/-- The scalar units on the source agree under `source_eq`. -/
theorem source_unit [Smooth f] :
    (degreeZeroBaseMap J₁.prism p (baseUnitMap J₁.prism p) ≫
      (restrictBase J₁.prism p).map
        (prismaticUnit (J₁.structureMap f) J₁.normalization p (wholeSpace X) ≫
          (adamsToSections f N₁ p J₁).inv)) ≫ eqToHom (source_eq f p J₁ J₂) =
      degreeZeroBaseMap J₂.prism p (baseUnitMap J₂.prism p) ≫
        (restrictBase J₂.prism p).map
          (prismaticUnit (J₂.structureMap f) J₂.normalization p (wholeSpace X) ≫
            (adamsToSections f N₂ p J₂).inv) := by
  rw [sections_unit, sections_unit]
  have h := jointCompletion_prism_eq J₁ J₂
  obtain ⟨Q, _, _, _, _⟩ := J₁
  obtain ⟨Q₂, _, _, _, _⟩ := J₂
  obtain rfl : Q = Q₂ := h
  exact comp_eqToHom_self rfl rfl

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204, clause c3. The identification of the
completed cochains `K_p(X)` for two families of normalized generators, two joint completions and
two choices of fractions. It is defined through the common source of the two comparisons. For one
family of generators it is `fractionChange`, which is defined on the marked envelopes. -/
@[expose] def choiceChange [Smooth f] :
    (raise Â).obj (Kp f N₁ k₁ p) ≅ (raise Â).obj (Kp f N₂ k₂ p) :=
  (canonicalAlpha f N₁ k₁ p J₁).symm ≪≫ eqToIso (source_eq f p J₁ J₂) ≪≫
    canonicalAlpha f N₂ k₂ p J₂

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204, clause c3. The comparisons for any two
systems of choices correspond under `choiceChange`. -/
theorem canonicalAlpha_choiceChange [Smooth f] :
    canonicalAlpha f N₁ k₁ p J₁ ≪≫ choiceChange f p J₁ J₂ k₁ k₂ =
      eqToIso (source_eq f p J₁ J₂) ≪≫ canonicalAlpha f N₂ k₂ p J₂ :=
  Iso.self_symm_id_assoc _ _

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204, clause c3. The same with arbitrary
identifications of the test categories and arbitrary systems of marked envelopes. -/
theorem alphaOfChoices_choiceChange [Smooth f] {c₁ c₂ : AllOrders.Choice}
    (t₁ : TestIdentification (J₁.structureMap f) J₁.normalization p)
    (M₁ : MarkedCharts f N₁ c₁ p J₁)
    (t₂ : TestIdentification (J₂.structureMap f) J₂.normalization p)
    (M₂ : MarkedCharts f N₂ c₂ p J₂) :
    alphaOfChoices k₁ t₁ M₁ ≪≫ choiceChange f p J₁ J₂ k₁ k₂ =
      eqToIso (source_eq f p J₁ J₂) ≪≫ alphaOfChoices k₂ t₂ M₂ := by
  rw [alphaOfChoices_eq, alphaOfChoices_eq]
  exact canonicalAlpha_choiceChange f p J₁ J₂ k₁ k₂

/-- The identification for two systems of choices is the only one compatible with the
comparisons. -/
theorem choiceChange_unique [Smooth f]
    (c : (raise Â).obj (Kp f N₁ k₁ p) ≅ (raise Â).obj (Kp f N₂ k₂ p))
    (h : canonicalAlpha f N₁ k₁ p J₁ ≪≫ c =
      eqToIso (source_eq f p J₁ J₂) ≪≫ canonicalAlpha f N₂ k₂ p J₂) :
    c = choiceChange f p J₁ J₂ k₁ k₂ :=
  iso_cancel (h.trans (canonicalAlpha_choiceChange f p J₁ J₂ k₁ k₂).symm)

/-- For one family of normalized generators the identification is computed on the marked
envelopes, for any two joint completions. -/
theorem choiceChange_eq_fractionChange [Smooth f] (J J' : JointCompletion N) :
    choiceChange f p J J' k₁ k₂ = fractionChange f N p J k₁ k₂ := by
  obtain rfl := jointCompletion_unique J J'
  refine (choiceChange_unique f p J J k₁ k₂ _ ?_).symm
  exact (canonicalAlpha_fractionChange f N p J k₁ k₂).trans (Iso.refl_trans _).symm

theorem choiceChange_trans [Smooth f] :
    choiceChange f p J₁ J₂ k₁ k₂ ≪≫ choiceChange f p J₂ J₃ k₂ k₃ =
      choiceChange f p J₁ J₃ k₁ k₃ := by
  refine choiceChange_unique f p J₁ J₃ k₁ k₃ _ ?_
  ext
  simp [choiceChange]

/-- The identification for two systems of choices preserves the units. -/
theorem choiceChange_unit [Smooth f] :
    (raise Â).map (KpUnit f N₁ k₁ p) ≫ (choiceChange f p J₁ J₂ k₁ k₂).hom =
      (raise Â).map (KpUnit f N₂ k₂ p) :=
  unit_transport ((Category.assoc _ _ _).trans (canonicalAlpha_unit f N₁ k₁ p J₁))
    ((Category.assoc _ _ _).trans (canonicalAlpha_unit f N₂ k₂ p J₂))
    (source_unit f p J₁ J₂)

end Choices

end Canonical

section Restriction

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "P₀" => completedBP p (JointCompletion.normalization J)
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)
local notation "d" => deltaPullback P₀ (overMap π f N p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Over `B` the evaluation on marked charts commutes
with the geometric pullback, for the restriction of the chosen marked envelopes. -/
theorem adamsAlphaB_restrict [Smooth f] :
    let ρ := (marked_restriction_iso π f N k p J (markedCharts f N k p J)
      (markedCharts (π ≫ f) N k p J)).choose
    let r := (marked_pullback π f N k p J (markedCharts f N k p J)
      (markedCharts (π ≫ f) N k p J) ρ).choose
    (adamsAlphaB f N k p J).hom ≫ (TC).map r = d ≫ (adamsAlphaB (π ≫ f) N k p J).hom := by
  intro ρ r
  have hr := (marked_pullback π f N k p J (markedCharts f N k p J)
    (markedCharts (π ≫ f) N k p J) ρ).choose_spec
  have h : (TC).map (alphaAlgebra f N k p J ≫ r) =
      (TC).map (restrictTests π f N p J ≫ alphaAlgebra (π ≫ f) N k p J) :=
    evaluateStrings_iso (PrismTest.rings (J.structureMap f) J.normalization p)
      _ _ ρ (alphaAlgebra f N k p J ≫ r)
      fun a x s => hr a (((alphaAlgebra f N k p J).app a).hom x) s
  rw [← alphaCharts_markedCharts, ← alphaCharts_markedCharts]
  exact glue_squares (formerSections_natural π f N p J)
    (((TC).map_comp _ _).symm.trans (h.trans ((TC).map_comp _ _)))

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The canonical comparison commutes with
geometric pullback along every étale morphism. -/
theorem canonicalAlpha_restrict [Smooth f] :
    (canonicalAlpha f N k p J).hom ≫ (raise Â).map (KpRestriction π f N k p) =
      (Rs).map d ≫ (canonicalAlpha (π ≫ f) N k p J).hom :=
  square_symm (Rs) (adamsAlphaB_restrict π f N k p J) _ _ _
    (canonicalUnderlying_restrict π f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The canonical identification for the two
choices of fractions commutes with étale restriction. -/
theorem fractionChange_restrict [Smooth f] (k₁ k₂ : AllOrders.Choice) :
    (fractionChange f N p J k₁ k₂).hom ≫ (raise Â).map (KpRestriction π f N k₂ p) =
      (raise Â).map (KpRestriction π f N k₁ p) ≫ (fractionChange (π ≫ f) N p J k₁ k₂).hom :=
  cancel_squares _ _ (canonicalAlpha_restrict π f N k₁ p J) (canonicalAlpha_restrict π f N k₂ p J)
    (canonicalAlpha_fractionChange f N p J k₁ k₂)
    (canonicalAlpha_fractionChange (π ≫ f) N p J k₁ k₂)

variable {N₁ N₂ : AllOrders.Normalized G} (J₁ : JointCompletion N₁) (J₂ : JointCompletion N₂)
  (k₁ k₂ : AllOrders.Choice)

/-- Geometric pullback along an étale morphism agrees for two systems of choices under
`source_eq`. -/
theorem source_restrict [Smooth f] :
    eqToHom (source_eq f p J₁ J₂) ≫ (restrictBase J₂.prism p).map
        (deltaPullback (completedBP p J₂.normalization) (overMap π f N₂ p J₂)) =
      (restrictBase J₁.prism p).map
        (deltaPullback (completedBP p J₁.normalization) (overMap π f N₁ p J₁)) ≫
          eqToHom (source_eq (π ≫ f) p J₁ J₂) := by
  have h := jointCompletion_prism_eq J₁ J₂
  obtain ⟨Q, _, _, _, _⟩ := J₁
  obtain ⟨Q₂, _, _, _, _⟩ := J₂
  obtain rfl : Q = Q₂ := h
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The identification for two systems of
choices commutes with étale restriction. -/
theorem choiceChange_restrict [Smooth f] :
    (choiceChange f p J₁ J₂ k₁ k₂).hom ≫ (raise Â).map (KpRestriction π f N₂ k₂ p) =
      (raise Â).map (KpRestriction π f N₁ k₁ p) ≫ (choiceChange (π ≫ f) p J₁ J₂ k₁ k₂).hom :=
  transport_squares (canonicalAlpha_restrict π f N₁ k₁ p J₁)
    (canonicalAlpha_restrict π f N₂ k₂ p J₂) (source_restrict π f p J₁ J₂)

end Restriction

end Masullo.ADIV.PrimewiseComparisonUncompleted
