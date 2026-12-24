module

public import Masullo.Foundations.PrismaticSite.BaseChange
public import Masullo.Foundations.PrismaticSite.TestSections
import Masullo.Foundations.PrismaticSite.TestCompleteness_Imports

/-!
# Derived `p`-completeness of relative prismatic cohomology

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5) (p. 4)
and Construction 4.4 (p. 37). Complete, Theorem II.3.8.2.1, p. 208.

Using the universe-polymorphic diagram limit comparison (`testSections_iso`) and the
derived `p`-completeness of every bounded prism ring, `RGammaDelta P V` is derived
`p`-complete over the base prism ring without passing through any crystalline comparison.
Over a crystalline base this directly inverts the derived completion unit `(completeUnit P).app`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti
open KoszulCompletion CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Over a crystalline bounded prism `Q`, the derived `(l, J)`-completion unit is an
isomorphism on every derived `l`-complete complex. -/
theorem completeUnit_crystalline {l : ℕ} [Fact l.Prime] (Q : BP.{u} l)
    (hc : Q.obj.prism.IsCrystalline) {K : DerivedCategory (ModuleCat.{u + 1} Q.obj.carrier)}
    (h : _root_.IsDerivedComplete (Ideal.span {(l : Q.obj.carrier)}) K) :
    IsIso ((completeUnit Q).app K) := by
  apply (canonicalCompletion_criterion (generators Q)
    (canonicalDerivedTensorProduct (ULift.{u + 1} Q.obj.carrier)) K).mp
  rwa [span_generators, Q.obj.prism.isCrystalline_iff.mp hc, sup_idem]

section Diagram

open CategoryTheory.Limits DerivedCompleteRecurrence

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- TauCeti's telescope is the recurrence for `1 - a • shift` on a countable product. -/
private theorem complete_telescope (M : ModuleCat.{u} R)
    (h : TauCeti.IsDerivedComplete I M) (a : R) (ha : a ∈ I) :
    IsIso (oneSubSmulShift M a) := by
  rw [isIso_oneSubSmulShift_moduleCat_iff]
  have e : recurrence (M := M) a = telescope M a := by
    ext x n
    rw [recurrence_apply, telescope_apply]
  rw [e]
  exact h.bijective ha

/-- Evaluation commutes with countable products, so `1 - a • shift` can be inverted
degreewise before localizing the complex. -/
private theorem complete_complex (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : ∀ n, TauCeti.IsDerivedComplete I (K.X n)) :
    _root_.IsDerivedComplete I (DerivedCategory.Q.obj K) := by
  let : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{u} R)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  intro a ha
  apply isDerivedCompleteAt_map DerivedCategory.Q K a
  rw [isDerivedCompleteAt_iff_isIso]
  suffices ∀ n, IsIso ((oneSubSmulShift K a).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  let E := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) n
  let e := piComparison E (fun _ : ℕ => K)
  have he : e ≫ oneSubSmulShift (E.obj K) a = E.map (oneSubSmulShift K a) ≫ e := by
    apply Pi.hom_ext
    intro j
    simp only [e, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      piComparison_comp_π, ← E.map_comp, E.map_sub]
    rfl
  have : IsIso (oneSubSmulShift (E.obj K) a) := complete_telescope _ (hK n) a ha
  have hi : IsIso (e ≫ oneSubSmulShift (E.obj K) a) := inferInstance
  rw [he, isIso_comp_right_iff] at hi
  exact hi

/-- Each Roos cochain module is a product of diagram values at last vertices.
Extension to negative degrees adds only zero modules. -/
private theorem complete_roos {C : Type u} [SmallCategory C] (M : C ⥤ ModuleCat.{u} R)
    (hM : ∀ c, TauCeti.IsDerivedComplete I (M.obj c)) (j : ℤ) :
    TauCeti.IsDerivedComplete I
      (((Masullo.Roos.complexFunctor.obj M).extend ComplexShape.embeddingUpNat).X j) := by
  let K := Masullo.Roos.complexFunctor.obj M
  rcases lt_or_ge j 0 with hj | hj
  · have hz := ModuleCat.isZero_iff_subsingleton.mp (Masullo.Roos.isZero_extend_X_neg K j hj)
    exact (TauCeti.isDerivedComplete_top_iff.mpr hz).of_le le_top
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have hn : TauCeti.IsDerivedComplete I (K.X n) :=
    TauCeti.IsDerivedComplete.pi
      (fun σ : Fin (n + 1) ⥤ C => hM (σ.obj (Fin.last n)))
  exact hn.of_linearEquiv (K.extendXIso ComplexShape.embeddingUpNat rfl).symm.toLinearEquiv

/-- For a diagram of complete modules, the Roos comparison identifies the derived
limit with a degreewise complete complex. -/
private theorem complete_diagram_sections {A C : Type (u + 1)} [CommRing A] [SmallCategory C]
    (M : C ⥤ ModuleCat.{u + 1} A) {J : Ideal A}
    (hM : ∀ c, TauCeti.IsDerivedComplete J (M.obj c)) :
    _root_.IsDerivedComplete J (DerivedCategory.Plus.ι.obj (testDiagramSections M)) := by
  obtain ⟨L, ⟨e⟩⟩ := Masullo.Roos.exists_injectiveResolution_roos_iso M
  let i := (lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _).rightDerivedFunctorPlusInjectiveResolutionIso
    M L.toCochainComplexResolution
  exact isDerivedComplete_of_iso (e ≪≫ i.symm)
    (complete_complex _ (complete_roos M hM))

end Diagram

section Tests

/-- The joint completeness of each test prism gives completeness at the prime,
also after lifting the module universe and changing the coefficient ring. -/
private theorem complete_test_module {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (T : Under P) :
    TauCeti.IsDerivedComplete (Ideal.span {(l : ULift.{u + 1} P.obj.carrier)})
      ((testModules P).obj T) := by
  let f : ULift.{u + 1} P.obj.carrier →+* T.right.obj.carrier :=
    T.hom.hom.toRingHom.comp ULift.ringEquiv.toRingHom
  let := f.toAlgebra
  have h : TauCeti.IsDerivedComplete (Ideal.span {(l : ULift.{u + 1} P.obj.carrier)})
      T.right.obj.carrier := by
    apply TauCeti.IsDerivedComplete.of_map (S := T.right.obj.carrier)
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact T.right.obj.prism.isDerivedComplete.of_le le_sup_left
  exact h.of_linearEquiv ULift.moduleEquiv.symm

/-- Lowering the coefficients of the derived limit preserves completeness at the prime. -/
private theorem complete_test_diagram {l : ℕ} [Fact l.Prime] (P : BP.{u} l)
    (V : PadicFormalTarget P) :
    _root_.IsDerivedComplete (Ideal.span {(l : P.obj.carrier)})
      ((testDiagram P).obj (Opposite.op V)) := by
  apply (isDerivedComplete_restrictScalars_iff P.obj.carrier (ULift.{u + 1} P.obj.carrier)
    (ULift.ringEquiv (R := P.obj.carrier)).symm.toRingHom _
    (DerivedCategory.Plus.ι.obj (testDiagramSections (deltaPre P V)))).mpr
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact complete_diagram_sections (deltaPre P V)
    (fun T => complete_test_module P ((toUnder P V).obj T))

end Tests

/-- Paper: BS Construction 4.4, p. 37; Complete Theorem II.3.8.2.1, p. 208.
Relative prismatic cohomology `RGammaDelta P V` is derived `l`-complete over the base
prism ring for every bounded prism `P` and every `l`-adic formal target `V`. -/
theorem delta_p_complete {l : ℕ} [Fact l.Prime] (P : BP.{u} l) (V : PadicFormalTarget P) :
    _root_.IsDerivedComplete (Ideal.span {(l : P.obj.carrier)}) (RGammaDelta P V) := by
  have := testSections_iso P
  exact DerivedCompleteRecurrence.isDerivedComplete_of_iso
    ((asIso (testSheafification P)).app (Opposite.op V)) (complete_test_diagram P V)

/-- Paper: BS Theorem 1.8(5), p. 4; Complete Theorem II.3.8.2.1, p. 208.
Over a crystalline bounded prism `P`, the derived completion unit on `RGammaDelta P V`
is an isomorphism. -/
theorem delta_unit_iso {l : ℕ} [Fact l.Prime] (P : BP.{u} l)
    (hc : P.obj.prism.IsCrystalline) (V : PadicFormalTarget P) :
    IsIso ((completeUnit P).app (RGammaDelta P V)) :=
  completeUnit_crystalline P hc (delta_p_complete P V)

end Masullo.Foundations.PrismaticSite
