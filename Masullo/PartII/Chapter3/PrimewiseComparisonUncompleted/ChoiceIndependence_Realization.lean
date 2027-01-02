module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartsBase
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsComparison
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsThetaClose
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Lift
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Nakayama
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction

/-!
# The canonical realization of the completed site on charts

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204, and Lemma II.3.3.3.1. The identification of
`K_p(X)` with the cochains on the marked Adams envelopes is determined by its restriction to the
cohomology of the uncompleted site, where it is the joint completion at the last vertex of every
string of charts. We construct it with this property and prove that it is unique. It satisfies all
the conditions of `SiteRealization` and it commutes with étale restriction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper StringCobar
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section

private theorem base_square {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F] (P : C ⥤ D) (Q : E ⥤ F) (L : E ⥤ C) (T : F ⥤ D)
    (e : L ⋙ P ≅ Q ⋙ T) {X : C} {Y Z : E} (f : X ⟶ L.obj Y) (g : Y ⟶ Z) :
    P.map (f ≫ L.map g) ≫ e.hom.app Z = (P.map f ≫ e.hom.app Y) ≫ T.map (Q.map g) := by
  rw [Category.assoc, P.map_comp, Category.assoc]
  exact congrArg (P.map f ≫ ·) (e.hom.naturality g)

private theorem map_follow {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W : D} {X Y Z : C} {a : W ⟶ P.obj Y} {d : W ⟶ P.obj X}
    {b : X ⟶ Y} (h : a = d ≫ P.map b) (c : Y ⟶ Z) :
    a ≫ P.map c = d ≫ P.map (b ≫ c) := by rw [h, Category.assoc, Functor.map_comp]

private theorem bijective_comp {C : Type*} [Category* C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y}
    (ha : Function.Bijective (fun q : X ⟶ Z => a ≫ q))
    (hb : Function.Bijective (fun q : Y ⟶ Z => b ≫ q)) :
    Function.Bijective (fun q : Y ⟶ Z => (a ≫ b) ≫ q) := by
  have h : (fun q : Y ⟶ Z => (a ≫ b) ≫ q) = (fun q : X ⟶ Z => a ≫ q) ∘ fun q => b ≫ q :=
    funext fun q => Category.assoc a b q
  exact h ▸ ha.comp hb

private theorem follow_reduction {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W X Y Z : C} {S Q : D} {u : S ⟶ P.obj X} {w : S ⟶ P.obj W} {t : W ⟶ X}
    (h : u = w ≫ P.map t) {e : X ⟶ Y} {m : W ⟶ Y} (he : t ≫ e = m) {g : Y ⟶ Z}
    {q : P.obj Z ⟶ Q} : u ≫ P.map (e ≫ g) ≫ q = w ≫ P.map (m ≫ g) ≫ q := by
  rw [h, ← he, Category.assoc, ← P.map_comp_assoc, Category.assoc]

private theorem natural_of_universal {C : Type*} [Category* C] {X X' Y Y' Z Z' : C}
    {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {e : Y ⟶ Z} {e' : Y' ⟶ Z'} {a : X ⟶ Z} {b : X' ⟶ Z'}
    (h₀ : Function.Bijective fun t : Y ⟶ Z' => u ≫ t)
    (h₁ : u ≫ g = f ≫ v) (h₂ : u ≫ e = a) (h₃ : v ≫ e' = b) (h₄ : a ≫ h = f ≫ b) :
    e ≫ h = g ≫ e' := by
  apply h₀.injective
  change u ≫ e ≫ h = u ≫ g ≫ e'
  rw [← Category.assoc, h₂, h₄, ← Category.assoc, h₁, Category.assoc, h₃]

private theorem trans_square {C : Type*} [Category* C] {W X Y S T Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {c : W ⟶ S} {d : S ⟶ T}
    {x : X ⟶ T} {y : Y ⟶ Z} {z : T ⟶ Z}
    (h : a ≫ x = c ≫ d) (h' : b ≫ y = x ≫ z) : (a ≫ b) ≫ y = c ≫ d ≫ z := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem map_unit_square {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C}
    (Q : C ⥤ D) (η₀ : 𝟭 C ⟶ P) {X Y : C} (f : X ⟶ Y) :
    Q.map (η₀.app X) ≫ Q.map (P.map f) = Q.map f ≫ Q.map (η₀.app Y) := by
  rw [← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (η₀.naturality f).symm

private theorem map_comp_three {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z} {d : W ⟶ Y} {e : W ⟶ Z}
    (h : a ≫ b = d) (h' : e = d ≫ c) : Q.map e = Q.map a ≫ Q.map b ≫ Q.map c := by
  rw [h', ← h, Category.assoc, Q.map_comp, Q.map_comp]

end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "R" => restrictBase J.prism p
local notation "U" => raise Â
local notation "V" => restrictAdicRaised G
local notation "C(" f ")" => DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)
local notation "Orig(" f ")" => Functor.obj (raise Â) (Functor.obj (derivedBaseChange (algebraMap A Â))
  (Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)))
local notation "L(" f ")" => Functor.obj R (KpB f N k p J)
local notation "M(" f ")" => markedCharts f N k p J
local notation "η" => completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)
local notation "b₀" => algebraMap A Â (UncompletedSiteCompletion.generator N)
local notation "pull(" π "," f ")" => CategoryTheory.Functor.map (raise Â)
  (CategoryTheory.Functor.map (derivedBaseChange (algebraMap A Â))
    (CategoryTheory.Functor.map DerivedCategory.Plus.ι (siteRestriction π f N k)))

/-- Paper: Complete Theorem II.3.7.1.2, Equation (II.3.7.1.4), p. 202. The cohomology of the
uncompleted site, with scalars extended to `Â`, maps to `K_p(X)` by the completion of the
structure sheaf along `I` and the completion at `p`. -/
@[expose] def siteCompletion : Orig(f) ⟶ (U).obj (Kp f N k p) :=
  (U).map (completionMap f N k) ≫ (U).map ((η).app C(f))

/-- The map from the site to `K_p(X)` over the original base is `siteCompletion` after the
extension of scalars. -/
theorem siteToKp_eq : siteToKp f N k p =
    scalarUnit f N k ≫ (V).map (siteCompletion f N k p) := by
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  have h₀ : DerivedCategory.Plus.ι.map (completionTheta f N k) =
      ad.unit.app _ ≫ (restrictAdic G).map (completionMap f N k) :=
    ((ad.homEquiv _ _).apply_symm_apply
      (DerivedCategory.Plus.ι.map (completionTheta f N k))).symm.trans (ad.homEquiv_unit _ _ _)
  have h := map_follow (restrictAdic G) h₀ ((η).app C(f))
  unfold siteToKp siteCompletion
  erw [h, ← CategoryTheory.Functor.map_comp (U)]
  exact base_square (raise A) (U) (restrictAdic G) (V)
    (restrictRaise (algebraMap A Â)) _ (completionMap f N k ≫ (η).app C(f))

private theorem complete_at [Smooth f] (x : Â)
    (hx : x ∈ Ideal.span {(p.val : Â)} ⊔ J.prism.I) : IsDerivedCompleteAt L(f) x :=
  restricted_total_complete (toCompletedBase J.prism p)
    (Ideal.span {(p.val : Â)} ⊔ J.prism.I) (KpAlgebra f N k p J)
    (fun a => TauCeti.IsDerivedComplete.pi (fun s : Fin (a.len + 1) ⥤ _ =>
      test_ring_complete ((M(f)).test.obj (s.obj (Fin.last a.len))))) x hx

private theorem complete_divisor [Smooth f] : IsDerivedCompleteAt L(f) b₀ :=
  complete_at f N k p J _ (Ideal.mem_sup_right (by
    rw [J.ideal_eq]
    exact Ideal.mem_map_of_mem _ (by
      rw [(UncompletedSiteCompletion.generator_spec N).1]
      exact Ideal.mem_span_singleton_self _)))

private theorem complete_prime [Smooth f] : IsDerivedCompleteAt L(f) (p.val : Â) :=
  complete_at f N k p J _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

private theorem reflect_divisor [Smooth f] :
    IsDerivedCompleteAt ((U).obj C(f)) b₀ ∧
    ∀ E, IsDerivedCompleteAt E b₀ → Function.Bijective
      fun q : (U).obj C(f) ⟶ E => (U).map (completionMap f N k) ≫ q :=
  raised_completion_reflection (hI := completedIdeal_fg)
    (by rw [completedIdeal, (UncompletedSiteCompletion.generator_spec N).1, Ideal.map_span,
      Set.image_singleton]) (completionMap f N k)
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose_spec

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Maps from `K_p(X)` to a complex which is derived
complete along `I` and `p` are determined by their restriction to the uncompleted site. -/
theorem siteCompletion_universal [Smooth f] (T : DerivedCategory (ModuleCat.{u+1} Â))
    (h : IsDerivedCompleteAt T b₀) (h' : IsDerivedCompleteAt T (p.val : Â)) :
    Function.Bijective fun q : (U).obj (Kp f N k p) ⟶ T => siteCompletion f N k p ≫ q :=
  bijective_comp ((reflect_divisor f N k).2 T h) (raised_prime_bijective C(f) (p.val : Â) T h')

/-- Maps from `K_p(X)` to the marked cochains of an étale `X`-scheme are determined on the
uncompleted site. -/
theorem siteCompletion_bijective [Smooth f] :
    Function.Bijective fun q : (U).obj (Kp f N k p) ⟶ L(π ≫ f) => siteCompletion f N k p ≫ q :=
  siteCompletion_universal f N k p _ (complete_divisor (π ≫ f) N k p J)
    (complete_prime (π ≫ f) N k p J)

private theorem siteCompletion_injective [Smooth f] {q q' : (U).obj (Kp f N k p) ⟶ L(f)}
    (h : siteCompletion f N k p ≫ q = siteCompletion f N k p ≫ q') : q = q' :=
  (siteCompletion_universal f N k p _ (complete_divisor f N k p J)
    (complete_prime f N k p J)).injective h

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. There is exactly one identification of `K_p(X)`
with the marked cochains which extends the comparison `chartMap` on the uncompleted site. -/
theorem existsUnique_underlying [Smooth f] :
    ∃! e : (U).obj (Kp f N k p) ≅ L(f), siteCompletion f N k p ≫ e.hom = chartMap f N k p J := by
  obtain ⟨hy, hu⟩ := reflect_divisor f N k
  obtain ⟨t, ht, hp⟩ := extend_closed_fibre (chartMap_fibre f N k p J)
    ((U).map (completionMap f N k)) hu hy (complete_divisor f N k p J)
  obtain ⟨e, he⟩ := prime_iso_of_cone C(f) (p.val : Â) t (complete_prime f N k p J) hp
  have h : siteCompletion f N k p ≫ e.hom = chartMap f N k p J :=
    (Category.assoc _ _ _).trans ((congrArg ((U).map (completionMap f N k) ≫ ·) he).trans ht)
  exact ⟨e, h, fun e' h' => Iso.ext (siteCompletion_injective f N k p J (h'.trans h.symm))⟩

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical identification of `K_p(X)` with the
marked cochains. -/
def canonicalUnderlying [Smooth f] : (U).obj (Kp f N k p) ≅ L(f) :=
  (existsUnique_underlying f N k p J).choose

theorem canonicalUnderlying_spec [Smooth f] :
    siteCompletion f N k p ≫ (canonicalUnderlying f N k p J).hom = chartMap f N k p J :=
  (existsUnique_underlying f N k p J).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. An identification of `K_p(X)` with the marked
cochains is the canonical one exactly when it extends the joint completion of strings of charts
on the cohomology of the uncompleted site. This description over `A` involves no choice of a map
over `Â`. -/
theorem eq_canonicalUnderlying_iff [Smooth f] (e : (U).obj (Kp f N k p) ≅ L(f)) :
    e = canonicalUnderlying f N k p J ↔
      siteToKp f N k p ≫ (V).map e.hom = (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J M(f))) ≫ (markedValue f N k p J).hom := by
  have h (e : (U).obj (Kp f N k p) ≅ L(f)) : siteToKp f N k p ≫ (V).map e.hom =
      scalarUnit f N k ≫ (V).map (siteCompletion f N k p ≫ e.hom) := by
    rw [siteToKp_eq, Category.assoc, ← Functor.map_comp]
  rw [h, ← chartMap_unit]
  constructor
  · rintro rfl
    rw [canonicalUnderlying_spec]
  · intro he
    apply Iso.ext
    apply siteCompletion_injective f N k p J
    exact ((scalarUnit_universal f N k).ext he).trans (canonicalUnderlying_spec f N k p J).symm

/-- The canonical identification preserves the units. -/
theorem canonicalUnderlying_unit [Smooth f] :
    (U).map (KpUnit f N k p) ≫ (canonicalUnderlying f N k p J).hom =
      degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (R).map (totalUnit (KpAlgebra f N k p J)) := by
  have hu : (U).map (KpUnit f N k p) =
      (U).map (extendedUnit f N k) ≫ siteCompletion f N k p :=
    map_comp_three (U) (extendedUnit_completion_unconditional f N k) (Category.assoc _ _ _).symm
  rw [hu, Category.assoc, canonicalUnderlying_spec]
  exact chartMap_one f N k p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical identification satisfies the
conditions of a realization of the site: the unit and the reductions at every chart, simplicial
degree and joint precision. -/
@[expose] def canonicalRealization [Smooth f] : SiteRealization f N k p J where
  iso := canonicalUnderlying f N k p J
  unit := canonicalUnderlying_unit f N k p J
  reduction i m := by
    let a := chartReduction f N k p J M(f) i m
    refine ⟨chartOrder p m, a.bound, a.d, a.q, a.hd, a.hq, ?_⟩
    exact (follow_reduction (V) (siteToKp_eq f N k p) (canonicalUnderlying_spec f N k p J)).trans
      ((chartMap_vertex f N k p J i m).trans (Category.assoc _ _ _))

/-- The map from the site to `K_p` commutes with étale restriction. -/
theorem siteCompletion_restrict [Smooth f] :
    siteCompletion f N k p ≫ (U).map (KpRestriction π f N k p) =
      pull(π,f) ≫ siteCompletion (π ≫ f) N k p := by
  refine trans_square (x := (U).map (completedRestriction π f N k)) ?_ ?_
  · rw [← Functor.map_comp, ← Functor.map_comp, completedRestriction_comm]
  · exact map_unit_square (U) (η) (completedRestriction π f N k)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical identification commutes with étale
restriction. -/
theorem canonicalUnderlying_restrict [Smooth f] :
    let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
    let r := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose
    (canonicalUnderlying f N k p J).hom ≫ (R).map ((total B).map r) =
      (U).map (KpRestriction π f N k p) ≫ (canonicalUnderlying (π ≫ f) N k p J).hom :=
  natural_of_universal (siteCompletion_bijective π f N k p J)
    (siteCompletion_restrict π f N k p) (canonicalUnderlying_spec f N k p J)
    (canonicalUnderlying_spec (π ≫ f) N k p J) (chartMap_restrict π f N k p J)

end Masullo.ADIV.PrimewiseComparisonUncompleted
