module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Model
import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Comparison_Imports

/-!
# The bound-one comparison on structure sheaves

The algebraic quotient and the completion of the generic Huber pair
are isomorphic. To handle arbitrary models we also compare the spectrum
of a sheafy pair with that of its separated completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

open AdicSpace

section Completion

variable {D E : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsHuberRing D] [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsHuberRing E] {S : Pair D} {T : Pair E}

private theorem sheaf_transfer (f : Pair.Hom S T) (g : Pair.Hom T S)
    (hf : g.comp f = Pair.Hom.id S) (hg : f.comp g = Pair.Hom.id T)
    (hS : IsSheafyForEveryPresentation S.plus) : IsSheafyForEveryPresentation T.plus := by
  have h₁ (x) : g.toRingHom (f.toRingHom x) = x := by
    rw [← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hf, Pair.Hom.toRingHom_id]
    rfl
  have h₂ (y) : f.toRingHom (g.toRingHom y) = y := by
    rw [← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hg, Pair.Hom.toRingHom_id]
    rfl
  let e := RingEquiv.ofRingHom f.toRingHom g.toRingHom (RingHom.ext h₂) (RingHom.ext h₁)
  have h : S.plus.map f.toRingHom = T.plus := le_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact f.map_mem_plus x hx)
    (fun y hy => ⟨_, g.map_mem_plus y hy, h₂ y⟩)
  rw [← h]
  exact hS.map e f.continuous_toRingHom g.continuous_toRingHom

private theorem iso_of_inverse (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (f : Pair.Hom S T) (g : Pair.Hom T S)
    (hf : g.comp f = Pair.Hom.id S) (hg : f.comp g = Pair.Hom.id T) :
    IsIso (comapOfPair hS hT f) := by
  refine ⟨comapOfPair hT hS g, ?_, ?_⟩
  · rw [← comapOfPair_comp, hg, comapOfPair_id]
  · rw [← comapOfPair_comp, hf, comapOfPair_id]

private theorem adic_iso_of_hom {X Y : AdicSpace.{0}} (f : X ⟶ Y) (h : IsIso f.hom) :
    IsIso f := by
  refine ⟨ObjectProperty.homMk (inv f.hom), ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    exact IsIso.hom_inv_id _
  · apply ObjectProperty.hom_ext
    exact IsIso.inv_hom_id _

open PreAdicSpace.CompleteAffinoidOpen in
private theorem completion_model (hS : IsSheafyForEveryPresentation S.plus) :
    ∃ (L : Test) (u : Pair.Hom S L.pair), IsIso (comapOfPair hS L.sheaf u) ∧
      ∀ (C : Test) (φ : Pair.Hom S C.pair), ∃! ψ : Pair.Hom L.pair C.pair, ψ.comp u = φ := by
  obtain ⟨P, hP, hs⟩ := hS.exists_compatible_isSheaf
  let C := ofCompletion (S := S) P hP hs
  let u := toCompletionHom (S := S) P hP hs
  let L : Test := { R := C.Ring, pair := C.pair, sheaf := C.isSheafyForEveryPresentation }
  refine ⟨L, u, ?_, fun _ φ => existsUnique_pairHom_comp_toCompletionHom P hP hs φ⟩
  let Q := C.pairOfDefinition
  have hQ := C.le_plus
  have hi : IsIso (comapOfPresentation S P hP hs C.pair Q hQ C.isSheaf u) := by
    apply adic_iso_of_hom
    rw [comapOfPresentation_hom, ← ofCompletion_hom]
    infer_instance
  rw [(Iso.eq_comp_inv _).mpr
    (ofPairIsoOfPresentation_hom_comapOfPresentation hS C.isSheafyForEveryPresentation
      P hP Q hQ u).symm]
  infer_instance

/-- Completion changes neither the sheafy adic spectrum nor its structure sheaf. -/
theorem completion_isIso (hS : IsSheafyForEveryPresentation S.plus)
    (hc : IsSheafyForEveryPresentation S.completion.plus) :
    IsIso (comapOfPair hS hc S.completionHom) := by
  let C : Test := { R := UniformSpace.Completion D, pair := S.completion, sheaf := hc }
  obtain ⟨L, u, hu, h⟩ := completion_model hS
  obtain ⟨v, hv, _⟩ := h C S.completionHom
  have hv' : u.extension.comp v = Pair.Hom.id L.pair := by
    apply (h L u).unique
    · rw [Pair.Hom.comp_assoc, hv, Pair.Hom.extension_comp_completionHom]
    · rw [Pair.Hom.id_comp]
  have hv'' : v.comp u.extension = Pair.Hom.id S.completion := by
    apply Pair.Hom.ext_completion
    rw [Pair.Hom.comp_assoc, Pair.Hom.extension_comp_completionHom, hv, Pair.Hom.id_comp]
  have := iso_of_inverse L.sheaf hc v u.extension hv' hv''
  rw [← hv, comapOfPair_comp hS L.sheaf hc]
  infer_instance

end Completion

local notation "Hat" x:max D:max => AdicCompletion (Ideal.span {x}) D
local notation "par" x:max D:max => algebraMap D (Hat x D) x

namespace Model

open Formal

variable {K R A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing R] [Algebra 𝒪[K] R] [CommRing A] [Algebra K A] [Algebra R A]
  {P : Presentation K A} {r : R} (M : Model P r) [IsLocalization.Away r A]
variable {G : Type} [CommRing G] [Algebra (Hat r R) G] [IsLocalization.Away (par r R) G]
  [UniformSpace G] [IsUniformAddGroup G] [IsTopologicalRing G] [IsTateRing G]

/-- The coefficient comparison from the formal generic ring to the bounded Tate algebra. -/
def comparison (h : Formal.Basis r G) : Pair.Hom (pair r h) (P.chart 0).pair :=
  (M.fromFormal h).choose

theorem comparison_apply (h : Formal.Basis r G) (x : R) :
    (M.comparison h).toRingHom (coeff r x) = P.point 0 (algebraMap R A x) :=
  (M.fromFormal h).choose_spec x

/-- The inverse map to the separated completion of the formal generic ring. -/
def inverse (h : Formal.Basis r G) : Pair.Hom (P.chart 0).pair (pair r h).completion :=
  (M.toFormal h).choose

theorem inverse_apply (h : Formal.Basis r G) (x : R) :
    (M.inverse h).toRingHom (P.point 0 (algebraMap R A x)) =
      (pair r h).completionHom.toRingHom (coeff r x) := (M.toFormal h).choose_spec x

theorem comparison_inverse (h : Formal.Basis r G) :
    (M.comparison h).extension.comp (M.inverse h) = Pair.Hom.id _ := by
  apply P.pair_ext 0 (B := P.chart 0)
  apply IsLocalization.ringHom_ext (.powers r)
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, Pair.Hom.toRingHom_comp, M.inverse_apply,
    Pair.Hom.extension_toRingHom_completionHom, M.comparison_apply, Pair.Hom.toRingHom_id,
    RingHom.id_apply]

theorem inverse_comparison (h : Formal.Basis r G) :
    (M.inverse h).comp (M.comparison h).extension = Pair.Hom.id _ := by
  apply Pair.Hom.ext_completion
  apply Formal.ext r h
  intro x
  simp only [RingHom.comp_apply, Pair.Hom.toRingHom_comp, M.inverse_apply,
    Pair.Hom.extension_toRingHom_completionHom, M.comparison_apply, Pair.Hom.toRingHom_id,
    RingHom.id_apply]

include M in
theorem completed_sheaf (h : Formal.Basis r G) :
    IsSheafyForEveryPresentation (pair r h).completion.plus :=
  sheaf_transfer (M.inverse h) (M.comparison h).extension (M.comparison_inverse h)
    (M.inverse_comparison h) (P.chart 0).sheaf

include M in
theorem sheaf (h : Formal.Basis r G) : IsSheafyForEveryPresentation (pair r h).plus := by
  apply (isSheafyForEveryPresentation_completionPlus_iff (pair r h).isRingOfIntegralElements).mp
  rw [← Pair.completion_plus]
  exact M.completed_sheaf h

/-- The adic space of the completed integral model with the parameter inverted. -/
@[expose] def formal (h : Formal.Basis r G) := ofPair (pair r h) (M.sheaf h)

theorem comparison_isIso (h : Formal.Basis r G) :
    IsIso (comapOfPair (M.sheaf h) (P.chart 0).sheaf (M.comparison h)) := by
  have := completion_isIso (M.sheaf h) (M.completed_sheaf h)
  have := iso_of_inverse (M.completed_sheaf h) (P.chart 0).sheaf (M.comparison h).extension
    (M.inverse h) (M.inverse_comparison h) (M.comparison_inverse h)
  rw [← (M.comparison h).extension_comp_completionHom,
    comapOfPair_comp (M.sheaf h) (M.completed_sheaf h) (P.chart 0).sheaf]
  infer_instance

/-- The unit-radius chart is canonically the formal generic affinoid.
The forward morphism is induced by the coefficient comparison. -/
def boundOneIso (h : Formal.Basis r G) : (P.chart 0).space ≅ M.formal h :=
  @asIso _ _ _ _ (comapOfPair (M.sheaf h) (P.chart 0).sheaf (M.comparison h))
    (M.comparison_isIso h)

theorem boundOneIso_hom (h : Formal.Basis r G) :
    (M.boundOneIso h).hom = comapOfPair (M.sheaf h) (P.chart 0).sheaf (M.comparison h) := by
  rfl

end Model

end Masullo.Foundations.PrismaticSite.Analytification
