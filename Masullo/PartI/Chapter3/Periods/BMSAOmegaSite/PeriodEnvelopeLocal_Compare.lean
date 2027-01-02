module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodEnvelopeLocal_Small
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison

/-!
# The period comparison without a choice of envelopes

Complete, Theorem I.3.5.3.1, p. 102. The local comparisons on the period
blocks are natural on the basis of presented smooth algebras, and extend
to all smooth ℤ-algebras along retracts. We prove that the results are
equal to the comparisons defined with a chosen family of small envelopes.
This is a leaf: it holds the statements which need the basis of
presentations, declared together with the earlier comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Scholze.ToricNerve

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

section SplitDescent

variable {D : Type*} [Category* D] {F G : SmoothZ ⥤ D}

/-- Descend the components through the split idempotents. For a map of
retracts use its composite with the projection and inclusion to get a
single map on the basis, where all maps are allowed. -/
private theorem descend_iso (v : ∀ B : PeriodBasis, F.obj B.A ≅ G.obj B.A)
    (hv : ∀ (B C : PeriodBasis) (f : B.A ⟶ C.A),
      F.map f ≫ (v C).hom = (v B).hom ≫ G.map f) :
    ∃ e : F ≅ G, ∀ B : PeriodBasis, e.app B.A = v B := by
  choose b hb using periodBasis_retract
  let r (X : SmoothZ) : Retract X (b X).A := (hb X).some
  let a (X : SmoothZ) := F.map (r X).i ≫ (v (b X)).hom ≫ G.map (r X).r
  have nat {X Y : SmoothZ} (f : X ⟶ Y) : F.map f ≫ a Y = a X ≫ G.map f := by
    let g := (r X).r ≫ f ≫ (r Y).i
    have hF : F.map (r X).i ≫ F.map g = F.map f ≫ F.map (r Y).i := by
      rw [← F.map_comp, show (r X).i ≫ g = f ≫ (r Y).i from
        (r X).retract_assoc _, F.map_comp]
    have hG : G.map g ≫ G.map (r Y).r = G.map (r X).r ≫ G.map f := by
      rw [← G.map_comp, show g ≫ (r Y).r = (r X).r ≫ f by
        dsimp only [g]
        rw [Category.assoc, Category.assoc, (r Y).retract, Category.comp_id],
        G.map_comp]
    dsimp only [a]
    rw [← Category.assoc, ← hF, Category.assoc, ← Category.assoc (F.map g), hv,
      Category.assoc, hG, Category.assoc, Category.assoc]
  let η : F ⟶ G := ⟨a, fun _ _ f => nat f⟩
  have he (B : PeriodBasis) : η.app B.A = (v B).hom := by
    dsimp only [η, a]
    rw [← Category.assoc, hv, Category.assoc, ← G.map_comp, Retract.retract,
      G.map_id, Category.comp_id]
  have hi (X : SmoothZ) : IsIso (η.app X) := by
    apply MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
      (η.retractArrowApp (r X))
    rw [he]
    exact (v (b X)).isIso_hom
  have : IsIso η := NatIso.isIso_of_isIso_app η
  exact ⟨asIso η, fun B => Iso.ext (he B)⟩

end SplitDescent

attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The local comparison on
presented smooth algebras, with the period blocks as small envelopes. -/
def periodLocal : TaylorOnBasis c ≅ QOnBasis c :=
  NatIso.ofComponents (fun X => periodLabelledIso c X.q X.A X.φ)
    (fun {X Y} f => periodLabelledIso_natural c X.q X.A X.φ Y.q Y.φ (periodBasisForget.map f))

/-- The component at a presentation is the comparison on its own blocks. -/
theorem periodLocal_app (X : PeriodBasis) :
    (periodLocal c).app X = periodLabelledIso c X.q X.A X.φ := by rfl

private theorem periodLocal_extension :
    ∃ e : taylorOverPeriod c ≅ qSections (.period c),
      ∀ B : PeriodBasis, e.app B.A = periodLabelledIso c B.q B.A B.φ :=
  descend_iso (F := taylorOverPeriod c) (G := qSections (.period c))
    (fun B => periodLabelledIso c B.q B.A B.φ)
    (fun {B C} f => periodLabelledIso_natural c B.q B.A B.φ C.q C.φ f)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The additive period
comparison on all smooth ℤ-algebras, with the period blocks as small
envelopes and BS Remark 16.16 as the only cited input. -/
def periodTaylorQ [s : PeriodPair c] : taylorOverPeriod c ≅ qSections (.period c) := by
  rw [periodPair_unique c s (instPeriodPairCyclo c)]
  exact (periodLocal_extension c).choose

/-- On each presented algebra this is the local comparison. -/
theorem periodTaylorQ_app (B : PeriodBasis) :
    (periodTaylorQ c).app B.A = (periodLocal c).app B :=
  (periodLocal_extension c).choose_spec B

section Equality

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

attribute [local instance] chosenSmallEnvelopes

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The local comparison does
not depend on whether the period blocks or the chosen envelopes are used. -/
theorem periodLabelledIso_eq_labelledPeriodIso :
    periodLabelledIso c q A φ = labelledPeriodIso c q A φ := by
  have := smallRes_isIso_period c A (present c q A φ)
  apply Iso.ext
  apply (cancel_mono (smallRes (.period c) A (present c q A φ))).mp
  exact (periodLabelledIso_restrict_chosen c q A φ).trans
    ((congrArg (fun z => (labelledComparison c q A φ).hom ≫ z) (labelledN_hom c q A φ)).symm.trans
      (labelledPeriodIso_restrict c q A φ).symm)

end Equality

/-- The two local comparisons on presented algebras are equal. -/
theorem periodLocal_eq_localPeriod : periodLocal c = localPeriod c := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact congrArg Iso.hom ((periodLocal_app c X).trans
    ((periodLabelledIso_eq_labelledPeriodIso c X.q X.A X.φ).trans (localPeriod_app c X).symm))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison on all smooth
ℤ-algebras is the earlier one, for every instance of the period pair. -/
theorem periodTaylorQ_eq_taylorQ [s : PeriodPair c] : periodTaylorQ c = taylorQ c := by
  have h : @periodTaylorQ p _ c (instPeriodPairCyclo c) = @taylorQ p _ c (instPeriodPairCyclo c) :=
    taylorQ_unique c _ fun B => (periodTaylorQ_app c B).trans
      (congrArg (fun e => e.app B) (periodLocal_eq_localPeriod c))
  obtain rfl := periodPair_unique c s (instPeriodPairCyclo c)
  exact h

end Masullo.Foundations.PrismaticSite
