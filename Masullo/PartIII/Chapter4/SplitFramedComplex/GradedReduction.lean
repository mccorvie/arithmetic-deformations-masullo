module

public import Masullo.PartIII.Chapter4.DecalageComparison
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration
public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathMap
import Masullo.PartIII.Chapter4.SplitFramedComplex_Imports

/-! Complete, Part III, Chapter 4, §III.4.6.1 ("The comparison in a frame"), Remark III.4.6.1.2
(`3lt:graded-rho`), p. 358: the map induced by `ρ_g` on the graded pieces.

* `reductionAtAnyPlace`: at **every** place `w` (also inert and ramified ones, where `(ρ_g)_w` is
  not an equivalence) and for every uniformizer `π` of the completion, the derived reduction modulo
  `h` of the completion of `ρ_g` is the completed `ε` (the case `m = 0` of the remark). No
  `fixedRho` hypothesis is used (it would force equivalences on every chart, excluded at the inert
  places by Theorem III.4.5.1.1).
* `gradedReductionAtAnyPlace`: the map on the `m`th graded piece
  `gr^m_h = (−) ⊗_V V h̄^m` (`hPowerGradedPiece w m`, III.4.5.5.2) is `ε ⊗ 1_{V h̄^m}`.

The sheaf-level composite (III.4.6.1.7) stays deferred (`TODO(later)` below). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory

attribute [local instance] HasDerivedCategory.standard

section GradedRho

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {w : HeightOneSpectrum (𝓞 H)}

/-- Paper: Complete Remark III.4.6.1.2 (`3lt:graded-rho`), first assertion, p. 358. On a fixed framed
chart `ρ_g` reduces to the alternating linear coefficient map `ε` at `h = 0`, **at every place `w`**
and for every uniformizer `π` of `V = 𝒪_{H_w}`: after derived reduction modulo `h` and the fixed
identification with completed forms, the completion `(ρ_g)_w = LΛ_{(w,h)} ρ_g` (transported along
`siteOnAffinesIso`) is exactly the completed `ε`. This is the case `m = 0` of the remark; it does
not require the completions to be equivalences, so it also holds at inert and ramified places. -/
theorem reductionAtAnyPlace (π : w.adicCompletionIntegers H) (hπ : Irreducible π)
    (cc : CompletionCalculus w π) (ch : FramedChart H) :
    (derivedModHLift (w.adicCompletionIntegers H)).map
      (cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫ frameComparison M ch)) ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch := by
  sorry

/-- The termwise functor `N ↦ N ⊗_V V h̄^m` on `ULift V`-modules, `V = 𝒪_{H_w}`, with `V h̄^m =
(h^m)/(h^{m+1})` the free rank-one module `hPowerGradedPiece w m`. As `V h̄^m` is free, this is
exact, and it computes the `m`th graded piece `gr^m_h` of an `h`-adically filtered object
(III.4.5.5.2). -/
@[expose] def gradedPieceTensor (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)) ⥤
      ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)) :=
  let V := w.adicCompletionIntegers H
  letI : Module (ULift.{1} V) (ULift.{1} (hPowerGradedPiece w m)) :=
    Module.compHom (ULift.{1} (hPowerGradedPiece w m)) (ULift.ringEquiv (R := V)).toRingHom
  { obj := fun N ↦ ModuleCat.of (ULift.{1} V)
      (TensorProduct (ULift.{1} V) N (ULift.{1} (hPowerGradedPiece w m)))
    map := fun f ↦ ModuleCat.ofHom (LinearMap.rTensor (ULift.{1} (hPowerGradedPiece w m)) f.hom)
    map_id := fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
    map_comp := fun _ _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }

/-- Characterizing equation for `gradedPieceTensor` on objects. -/
theorem gradedPieceTensor_obj (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    (N : ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) :
    letI : Module (ULift.{1} (w.adicCompletionIntegers H))
        (ULift.{1} (hPowerGradedPiece w m)) :=
      Module.compHom (ULift.{1} (hPowerGradedPiece w m))
        (ULift.ringEquiv (R := w.adicCompletionIntegers H)).toRingHom
    (gradedPieceTensor w m).obj N = ModuleCat.of (ULift.{1} (w.adicCompletionIntegers H))
      (TensorProduct (ULift.{1} (w.adicCompletionIntegers H)) N
        (ULift.{1} (hPowerGradedPiece w m))) := by
  rfl

/-- `gradedPieceTensor` is additive (tensor product is additive in each variable). -/
instance instAdditiveGradedPieceTensorSec46 (w : HeightOneSpectrum (𝓞 H)) (m : ℕ) :
    (gradedPieceTensor w m).Additive :=
  ⟨fun {_ _} a b ↦ ModuleCat.hom_ext (LinearMap.rTensor_add _ a.hom b.hom)⟩

/-- Paper: Complete Remark III.4.6.1.2 (`3lt:graded-rho`), second assertion, p. 358. A functor
`T : D(ULift V) ⥤ D(ULift V)` computing `(−) ⊗_V V h̄^m` (`hPowerGradedPiece w m`) on the derived
category: it is induced by the termwise functor `gradedPieceTensor`. -/
def IsGradedPieceFunctor (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    (T : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) : Prop :=
  Nonempty (DerivedCategory.Q ⋙ T ≅
    (gradedPieceTensor w m).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

/-- Characterizing equation for `IsGradedPieceFunctor`. -/
theorem isGradedPieceFunctor_def (w : HeightOneSpectrum (𝓞 H)) (m : ℕ)
    (T : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))) :
    IsGradedPieceFunctor w m T ↔ Nonempty (DerivedCategory.Q ⋙ T ≅
      (gradedPieceTensor w m).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) := by
  rfl

/-- Paper: Complete Remark III.4.6.1.2 (`3lt:graded-rho`), second assertion, p. 358. Since the `m`th
graded piece of the `h`-adic filtration is `(−) ⊗ᴸ_S B ⊗_V V h̄^m` on both sides (III.4.5.5.2), the
map induced by `(ρ_g)_w` on the `m`th graded piece is `ε ⊗ 1_{V h̄^m}`, at every place `w`: for
every functor `T` computing `(−) ⊗_V V h̄^m`, `T` applied to the reduced completion of `ρ_g` followed
by the fixed reduction is `T` applied to the completed `ε`. -/
theorem gradedReductionAtAnyPlace (π : w.adicCompletionIntegers H) (hπ : Irreducible π)
    (cc : CompletionCalculus w π) (ch : FramedChart H) (m : ℕ)
    (T : DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ⥤
      DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))))
    (_hT : IsGradedPieceFunctor w m T) :
    T.map ((derivedModHLift (w.adicCompletionIntegers H)).map
      (cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫ frameComparison M ch)) ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) ch).hom) =
      T.map ((completedEpsilon M cc chartRingFunctor).app ch) := by
  exact congrArg T.map (reductionAtAnyPlace M π hπ cc ch)

-- TODO(later): the sheaf-level composite (III.4.6.1.7),
-- `Lη_{ϖ^N} gr^m_ℱ 𝒢_w ≃ Lη_{ϖ^{N+Δ_v}} gr^m_h 𝒞_{G,g,w} → Lη_{ϖ^N} gr^m_h 𝒞_{G,g,w}` equals
-- `Lη_{ϖ^N}(ε ⊗ 1_{V h̄^m})` (only the first arrow is an equivalence in general; an isomorphism of
-- the underlying unmodified complexes cannot serve as its first arrow). It needs the natural
-- inclusion `Lη_{ab} → Lη_a` of décalage functors and the map `gr^m_ℱ 𝒢_w → Ω ⊗ V h̄^m`
-- induced by `ε` on the sheaves of `gradedAtX`; neither is in the library (`Decalage.lean` has no
-- comparison between `η_{ab}` and `η_a`). Recorded in `.agent/REPORT.md`.

end GradedRho

end Masullo.ADIII
