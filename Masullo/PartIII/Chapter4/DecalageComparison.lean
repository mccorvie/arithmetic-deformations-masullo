module

public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration
public import Masullo.PartIII.Chapter4.FormalGroupDerivative
public import Masullo.PartIII.Chapter4.DecalageComparison.CompletionAtPlace
public import Masullo.PartIII.Chapter4.DecalageComparison.GeneralComparison
public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition
public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibre
public import Masullo.PartIII.Chapter4.DecalageComparison.SpecialFibreEpsilon
public import Masullo.PartIII.Chapter4.DecalageComparison.Decalage
public import Masullo.PartIII.Chapter4.DecalageComparison.PlaceParameters
public import Masullo.PartIII.Chapter4.DecalageComparison.Parameters
public import Masullo.PartIII.Chapter4.DecalageComparison.WeightCohomology
import Masullo.PartIII.Chapter4.DecalageComparison_Imports

/-! Complete, Part III, Chapter 4, §III.4.5 ("Higher derivatives and décalage"), pp. 344–355.

This file covers §III.4.5.1 ("Which primes should we retain?", pp. 344–345), i.e.

* the two families of series and the two complexes of (III.4.5.1.2)–(III.4.5.1.3) (reusing
  `IntegralModel.framedDerivedComplex` for `C_{G,g}(R)` and `deformedDeRham` for `GΩ_R`),
* the comparison `ε_R : C_0(R) → Ω•_{R/B}` of (III.4.5.1.5) with ordinary differential forms,
  obtained from the ordinary crystalline comparison over general bases,
* the completion `M_w = LΛ_{(w,h)} M` at a place and
* **Theorem III.4.5.1.1** (`3lt:main`, "The local criterion for a functorial comparison",
  p. 344): the comparison morphisms `ρ_g : GΩ_R ⟶ C_{G,g}(R)` in `D(S)` inducing `ε_R` at
  `h = 0`, and the equivalence of the three conditions `F_v = ℚ_p`, "all completed comparisons
  are equivalences", "the completed framed complexes admit functorial pullbacks together with a
  natural morphism from the completed site theory".

Companion files carry the layers this one rests on and the remaining theorems of §III.4.5:

* `…DecalageComparison.SpecialFibre` — the special fibre `C_0(R)`, the de Rham complex `Ω•_{R/B}`
  and the smooth framed charts `(R, g)` (split off from this file so that the later submodules can
  use them);
* `…DecalageComparison.SpecialFibreEpsilon` — the comparison `ε_R` of (III.4.5.1.5) with the
  independently fixed identifications `δ` of the divided diagonal with `C_0(R)`;
* `…DecalageComparison.Parameters` — the numerical parameters `u_j, c, J, s, N, Δ_v` of
  §§III.4.5.2–III.4.5.5 and the minimal order `a_t` of Proposition III.4.5.5.2 as functions of
  `(p, e, f)`;
* `…DecalageComparison.PlaceParameters` — the same parameters indexed by a place, with the table
  of §III.4.5.3.2 and Examples III.4.5.2.2, III.4.5.5.3 and III.4.5.5.4;
* `…DecalageComparison.Decalage` — the décalage `η_a` and `Lη_a` of §III.4.5.3, stated in any
  `Λ`-linear abelian category with pullbacks, hence available for complexes of sheaves;
* `…DecalageComparison.CompletionAtPlace` — the completion `M_w = LΛ_{(w,h)} M` at a place and
  the notion of a morphism that becomes an equivalence after it;
* `…DecalageComparison.IntegralDecomposition` — the completion `R_0 = R̂_w`, the formally étale
  Frobenius-twist lifts `R_J`, **Theorem III.4.5.2.1** (p. 346) and **Example III.4.5.2.2**
  (p. 347);
* `…DecalageComparison.GeneralComparison` — the **affine lemmas** for **Theorem III.4.5.3.1**
  (p. 348), stated on smooth framed charts in `D(V)`, and the sheaf-level shapes `atX`
  (Theorem III.4.5.3.1) and `gradedAtX` (Theorem III.4.5.5.1, p. 354) on the small étale site of
  `formalSiteFibre w X`, with the actual sheaves `completedRamifiedCrisComplex`,
  `gradedLubinTatePiece` and the actual `h̄`-action; the global sheaves `Y, Y', Ω` and `𝒞_{G,g,w}`
  are not in the library (see that file's header and the task report);
* `…DecalageComparison.WeightCohomology` — **Proposition III.4.5.5.2** (pp. 354–355): the weight-`n`
  cycles, boundaries and `H¹` of the divided diagonal of the affine line and the map induced by the
  fixed `ε` (`placeWeightComparison_line`).

All standing hypotheses of §III.4.5 (`g : Ground F H`, `c : CoherentGenerators g`,
`M : IntegralModel c`, `s : LocalGround g v w`, `hw : w.asIdeal.LiesOver v.asIdeal`,
`hϖ : Irreducible ϖ_w`, the étale frame `t : FrameTaylor f`) are passed as explicit arguments,
never as proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

/-! ### §III.4.5.1: the two complexes, the comparison `ε_R`, and completion at a place -/

section LocalCriterion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

/-! #### Smooth framed charts and the comparison `ρ_g` of Theorem III.4.5.1.1 (charts: `SpecialFibre`) -/

/-- Paper: Complete Theorem III.4.5.1.1, (III.4.5.1.6), p. 344. There is a comparison morphism
`ρ_g : GΩ_R ⟶ C_{G,g}(R)` in `D(S)` for every smooth framed chart `(R, g)`, inducing `ε_R` of
(III.4.5.1.5) at `h = 0`: derived reduction modulo `h` followed by the identification
`C_{G,g}(R) ⊗ᴸ_S B ≃ Ω•_{R/B}` of Theorem III.4.1.2.1 recovers the crystalline comparison.

Forward proof: §III.4.6 (the construction of `ρ_g` from the integral decompositions of
Theorem III.4.5.2.1; not yet digested). -/
theorem exists_frameComparison :
    ∃ ρ : ∀ ch : FramedChart H, chartDeformedDeRham M ch ⟶ chartFramedComplex M ch,
      ∀ ch : FramedChart H,
        (derivedModHLift (𝓞 H)).map (ρ ch) ≫ liftedFramedReductionHom M ch.frame =
          specialFibreDeRhamComparison M ch.ring := by
  sorry

/-- Paper: Complete Theorem III.4.5.1.1, (III.4.5.1.6), p. 344. The chosen comparison `ρ_g`. -/
@[expose] def frameComparison (ch : FramedChart H) :
    chartDeformedDeRham M ch ⟶ chartFramedComplex M ch :=
  (exists_frameComparison M).choose ch

/-- Paper: Complete Theorem III.4.5.1.1, (III.4.5.1.6), p. 344. `ρ_g` induces `ε_R` at `h = 0`. -/
theorem frameComparison_reduction (ch : FramedChart H) :
    (derivedModHLift (𝓞 H)).map (frameComparison M ch) ≫ liftedFramedReductionHom M ch.frame =
      specialFibreDeRhamComparison M ch.ring :=
  (exists_frameComparison M).choose_spec ch

/-! #### Completion at a place `w ∣ v` and Theorem III.4.5.1.1 -/

section Completion

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {π : w.adicCompletionIntegers H}

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The local comparison
`localComparison G C r Ω red ε`: for a functor `G : J ⥤ D` (the completed site theory), objects
`C X ∈ D` (the completed framed complexes), a reduction functor `r : D ⥤ E`, a functor
`Ω : J ⥤ E` (completed ordinary forms), identifications `red X : r(C X) ≅ Ω X` (the fixed
reductions) and a natural transformation `ε : G ⋙ r ⟶ Ω` (the completed `ε`), there are
* functorial pullbacks `P : J ⥤ D` on the framed complexes (`i X : P X ≅ C X`),
* a natural morphism `θ : G ⟶ P` from the completed site theory,
such that the pullbacks `(i X)⁻¹ ≫ P u ≫ i Y` reduce to the **ordinary pullback of forms**
`Ω u` under `red`, and `θ` reduces to the completed `ε`. All data sit in the *fixed*
reductions `red` and `ε`. Conjugating `P` and `θ` by objectwise automorphisms of `C X` which reduce
to the identity (for example the scalar unit `1 + h`) gives another valid choice; only conjugations
which change the reductions are excluded. -/
def localComparison {J D E : Type*} [Category* J] [Category* D] [Category* E] (G : J ⥤ D)
    (C : J → D) (r : D ⥤ E) (Ω : J ⥤ E) (red : ∀ X, r.obj (C X) ≅ Ω.obj X)
    (ε : G ⋙ r ⟶ Ω) : Prop :=
  ∃ (P : J ⥤ D) (i : ∀ X, P.obj X ≅ C X) (θ : G ⟶ P),
    (∀ {X Y : J} (u : X ⟶ Y),
      r.map ((i X).inv ≫ P.map u ≫ (i Y).hom) ≫ (red Y).hom = (red X).hom ≫ Ω.map u) ∧
    ∀ X, r.map (θ.app X ≫ (i X).hom) ≫ (red X).hom = ε.app X

/-- Characterizing equation for `localComparison`. -/
theorem localComparison_def {J D E : Type*} [Category* J] [Category* D] [Category* E]
    (G : J ⥤ D) (C : J → D) (r : D ⥤ E) (Ω : J ⥤ E) (red : ∀ X, r.obj (C X) ≅ Ω.obj X)
    (ε : G ⋙ r ⟶ Ω) :
    localComparison G C r Ω red ε ↔
      ∃ (P : J ⥤ D) (i : ∀ X, P.obj X ≅ C X) (θ : G ⟶ P),
        (∀ {X Y : J} (u : X ⟶ Y),
          r.map ((i X).inv ≫ P.map u ≫ (i Y).hom) ≫ (red Y).hom = (red X).hom ≫ Ω.map u) ∧
        ∀ X, r.map (θ.app X ≫ (i X).hom) ≫ (red X).hom = ε.app X := by
  rfl

/-! #### Cochain-level change of scalars used by the completion calculus -/

/-- Paper: Complete §III.4.5.1.1, p. 344. Termwise extension of scalars `S = B⟦h⟧ → D = V⟦h⟧` on
cochain complexes (flat, by `formalSite_scalarChange_exact`). -/
@[expose] def discCochain (w : HeightOneSpectrum (𝓞 H)) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H)))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) ℤ :=
  (scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Characterizing equation for `discCochain`. -/
theorem discCochain_def (w : HeightOneSpectrum (𝓞 H)) :
    discCochain w = (scalarChangeToDisc w).mapHomologicalComplex (ComplexShape.up ℤ) := by rfl

/-- Paper: Complete §III.4.5.2.1, p. 345. Termwise extension of scalars `B → V = 𝒪_{H_w}` on cochain
complexes, the flat change of rings used by `completedAtPlaceB`. -/
@[expose] def scalarChangeBToV (w : HeightOneSpectrum (𝓞 H)) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ ⥤
      CochainComplex (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) ℤ :=
  (ModuleCat.extendScalars.{1, 1, 1}
    (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
      (ComplexShape.up ℤ)

/-- Characterizing equation for `scalarChangeBToV`. -/
theorem scalarChangeBToV_def (w : HeightOneSpectrum (𝓞 H)) :
    scalarChangeBToV w = (ModuleCat.extendScalars.{1, 1, 1}
      (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
        (ComplexShape.up ℤ) := by rfl

/-- Paper: Complete §III.4.5.1.1, p. 344. The two routes `S → D → V` and `S → B → V` from
`S = B⟦h⟧` to `V = 𝒪_{H_w}` (reduce `h` after completing the coefficients, or complete the
coefficients after reducing `h`) are the same ring homomorphism. -/
theorem uliftModH_comp_disc (w : HeightOneSpectrum (𝓞 H)) :
    (uliftRingHom (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H))).comp
        (uliftRingHom (localDiscMap w)) =
      (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H))).comp
        (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H))) := by
  refine RingHom.ext fun x => ?_
  apply ULift.ext
  show PowerSeries.constantCoeff (PowerSeries.map (algebraMap (𝓞 H)
      (w.adicCompletionIntegers H)) x.down) =
    algebraMap (𝓞 H) (w.adicCompletionIntegers H) (PowerSeries.constantCoeff x.down)
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

/-- Paper: Complete §III.4.5.1.1, p. 344 (the completion convention). The completion calculus at a place `w`: the derived
completions `LΛ_{(w,h)} : D(S) ⥤ D(V⟦h⟧)` and `LΛ_w : D(B) ⥤ D(V)` as functors, determined on
the images of cochain maps (`Λ_map`: the functor `Λ` agrees with the termwise completion
`completedAtPlace` of cochain models), and the base change of completion, i.e. the identification
`(LΛ_{(w,h)} Z) ⊗ᴸ_{V⟦h⟧} V ≅ LΛ_w (Z ⊗ᴸ_S B)` (`reduce`), natural in `Z`. The library has the
completions only on cochain models, so the derived functors are recorded as data. -/
structure CompletionCalculus (w : HeightOneSpectrum (𝓞 H)) (ϖ_w : w.adicCompletionIntegers H) where
  /-- `LΛ_{(w,h)} : D(S) ⥤ D(V⟦h⟧)`. -/
  Λ : DerivedCategory (ModuleCat.{1} (ULift.{1} S)) ⥤
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H))))
  /-- `LΛ_w : D(B) ⥤ D(V)`. -/
  ΛB : DerivedCategory (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
    DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H)))
  /-- On a cochain model `K` the object `Λ(Q K)` is the termwise completion. -/
  Λ_obj : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ,
    Λ.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (completedAtPlace w ϖ_w K)
  /-- On the image of a cochain map `ψ` the functor `Λ` is the completed map. -/
  Λ_map : ∀ {K L : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ} (ψ : K ⟶ L),
    Λ.map (DerivedCategory.Q.map ψ) ≫ (Λ_obj L).hom =
      (Λ_obj K).hom ≫ DerivedCategory.Q.map (completedAtPlaceMap w ϖ_w ψ)
  /-- On a cochain model `K` of `B`-modules the object `ΛB(Q K)` is the completion at `w`. -/
  ΛB_obj : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ,
    ΛB.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (completedAtPlaceB w ϖ_w K)
  /-- On the image of a cochain map `ψ` of `B`-modules the functor `ΛB` is the completed map
  (`derivedElemCompletionMapF` of the base change of `ψ` to `V`): only `Λ` had a map equation, and
  without this one the identifications `ΛB_obj` of different models could differ by a sign. -/
  ΛB_map : ∀ {K L : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ} (ψ : K ⟶ L),
    ΛB.map (DerivedCategory.Q.map ψ) ≫ (ΛB_obj L).hom =
      (ΛB_obj K).hom ≫ DerivedCategory.Q.map (derivedElemCompletionMapF (ULift.up ϖ_w)
        (((ModuleCat.extendScalars.{1, 1, 1}
          (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ψ))
  /-- Derived reduction modulo `h` of the completion is the completion of the reduction. It is
  **normalized** by `reduce_unit` below: naturality alone would leave `−reduce` (which changes the
  canonical identification `V → V` on `K = S` in degree `0` from `+1` to `−1`). -/
  reduce : Λ ⋙ derivedModHLift (w.adicCompletionIntegers H) ≅ derivedModHLift (𝓞 H) ⋙ ΛB
  /-- The ordinary tensor identification `(K ⊗_S D) ⊗_D V ≅ (K ⊗_S B) ⊗_B V` of the two routes
  from `S = B⟦h⟧` to `V` (`uliftModH_comp_disc`), termwise on cochain models. -/
  discModH : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ,
    (modHCochain (w.adicCompletionIntegers H)).obj ((discCochain w).obj K) ≅
      (scalarChangeBToV w).obj ((modHCochain (𝓞 H)).obj K)
  /-- `discModH` is the *canonical* identification: in each degree it carries `(x ⊗ 1) ⊗ 1` to
  `(x ⊗ 1) ⊗ 1`, i.e. it commutes with the two composites of adjunction units out of `K^n`. Without
  this, `−discModH` would be allowed and the normalization `reduce_unit` would carry no sign
  information. -/
  discModH_unit : ∀ (K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ) (n : ℤ),
    (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1}
          (uliftRingHom (localDiscMap w))).unit.app (K.X n) ≫
        (ModuleCat.restrictScalars (uliftRingHom (localDiscMap w))).map
          ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom
            (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H)))).unit.app
              (((scalarChangeToDisc w).obj (K.X n)))) ≫
        (ModuleCat.restrictScalarsComp'App (uliftRingHom (localDiscMap w))
          (uliftRingHom (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H)))
          ((uliftRingHom (PowerSeries.constantCoeff
              (R := w.adicCompletionIntegers H))).comp (uliftRingHom (localDiscMap w)))
          rfl _).inv ≫
        (ModuleCat.restrictScalars ((uliftRingHom (PowerSeries.constantCoeff
          (R := w.adicCompletionIntegers H))).comp
            (uliftRingHom (localDiscMap w)))).map ((discModH K).hom.f n) =
      (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1}
          (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).unit.app (K.X n) ≫
        (ModuleCat.restrictScalars
          (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).map
            ((ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom
              (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))).unit.app
                ((ModuleCat.extendScalars.{1, 1, 1}
                  (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))).obj (K.X n))) ≫
        (ModuleCat.restrictScalarsComp'App
          (uliftRingHom (PowerSeries.constantCoeff (R := 𝓞 H)))
          (uliftRingHom (algebraMap (𝓞 H) (w.adicCompletionIntegers H)))
          ((uliftRingHom (PowerSeries.constantCoeff
              (R := w.adicCompletionIntegers H))).comp (uliftRingHom (localDiscMap w)))
          (uliftModH_comp_disc w) _).inv
  /-- **Normalization of `reduce`.** Both sides are maps from the derived reduction modulo `h` of
  `K ⊗_S D` to the completion at `w` of the ordinary reduction `K ⊗_S B`. The first route completes
  first (the completion unit `derivedPairCompletionMap` of the `(ϖ_w, h)`-completion, transported
  along `Λ_obj`), then reduces and applies `reduce`, then reads `ΛB` on the cochain model along
  `ΛB_obj`. The second route reduces first (the comparison of `derivedModHLift` with the ordinary
  reduction), identifies the two tensor routes (`discModH`) and then completes (the completion unit
  `derivedElemCompletionMap` of the `ϖ_w`-completion). Requiring the two to agree pins `reduce` to
  *the* base-change comparison of completion; naturality of `reduce` alone does not imply it. -/
  reduce_unit : ∀ K : CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ,
    (derivedModHLift (w.adicCompletionIntegers H)).map
          (DerivedCategory.Q.map (derivedPairCompletionMap (ULift.up (PowerSeries.C ϖ_w))
            (ULift.up PowerSeries.X) ((discCochain w).obj K)) ≫ (Λ_obj K).inv) ≫
        reduce.hom.app (DerivedCategory.Q.obj K) ≫
        ΛB.map ((derivedModHData (𝓞 H)).comparison.app K) ≫
        (ΛB_obj ((modHCochain (𝓞 H)).obj K)).hom =
      (derivedModHData (w.adicCompletionIntegers H)).comparison.app ((discCochain w).obj K) ≫
        DerivedCategory.Q.map ((discModH K).hom ≫
          derivedElemCompletionMap (ULift.up ϖ_w)
            ((scalarChangeBToV w).obj ((modHCochain (𝓞 H)).obj K)))

/-- Paper: Complete §III.4.5.1.1, p. 344. The completion calculus exists: derived completion
preserves quasi-isomorphisms, hence descends to `D(S)` and `D(B)`, and commutes with derived base
change along `S → B`. -/
theorem exists_completionCalculus (w : HeightOneSpectrum (𝓞 H))
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) :
    Nonempty (CompletionCalculus w ϖ_w) := by
  sorry

/-- Paper: Complete §III.4.5.1, p. 344. The category of smooth framed charts, with arbitrary
algebra homomorphisms `R → R'` between the underlying algebras as morphisms (also between
different frames of the same algebra and the identity of an algebra between two frames). -/
instance instCategoryFramedChart : Category.{0, 1} (FramedChart H) where
  Hom X Y := X.ring ⟶ Y.ring
  id X := 𝟙 X.ring
  comp f g := f ≫ g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- The underlying smooth algebra of a framed chart, as a functor. -/
@[expose] def chartRingFunctor : FramedChart H ⥤ (smoothBAlgebras H).FullSubcategory where
  obj ch := ch.ring
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial algebras `P_d = B[x_1, …, x_d]` as smooth `B`-algebras. -/
@[expose] def polynomialAlgebraFunctor :
    PolynomialAlg (𝓞 H) ⥤ (smoothBAlgebras H).FullSubcategory where
  obj P := (polynomialChart H P.dim).ring
  map f := ObjectProperty.homMk (CommAlgCat.ofHom f)
  map_id _ := by rfl
  map_comp _ _ := by rfl

section CompletedData

variable {J : Type*} [Category* J] {w : HeightOneSpectrum (𝓞 H)}
  {ϖ_w : w.adicCompletionIntegers H}

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed site functor
`X ↦ LΛ_{(w,h)} GΩ_X` on a category of smooth algebras `ι`. -/
@[expose] def completedSiteFunctor (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) :
    J ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) :=
  ι ⋙ siteOnAffines M (chosenSiteModel M) ⋙ cc.Λ

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed framed complexes
`LΛ_{(w,h)} C_{G,g}(R)` of the charts. -/
@[expose] def completedFramedObj (cc : CompletionCalculus w ϖ_w) (chart : J → FramedChart H)
    (j : J) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) :=
  cc.Λ.obj (chartFramedComplex M (chart j))

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed ordinary forms
`X ↦ LΛ_w Ω•_{X/B}` with the ordinary pullback of differential forms. -/
@[expose] def completedFormsFunctor (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) :
    J ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} (w.adicCompletionIntegers H))) :=
  ι ⋙ formsOnAffines ⋙ cc.ΛB

/-- The reduction modulo `h` of the completed framed complex is an isomorphism with the completed
ordinary forms: Theorem III.4.1.2.1 (`liftedFramedReductionHom`) for the frame, completed. -/
theorem liftedFramedReductionHom_isIso {d : ℕ} {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    [Algebra.Smooth (𝓞 H) R] {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f) :
    IsIso (liftedFramedReductionHom M t) := by
  rw [liftedFramedReductionHom_def]
  have h := M.framedDerivedReductionHom_isIso t
  exact IsIso.comp_isIso' (Iso.isIso_hom (derivedModHLiftIso (𝓞 H) (M.framedDerivedComplex t)))
    ((moduleCatLift (𝓞 H)).mapDerivedCategory.map_isIso (M.framedDerivedReductionHom t))

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The fixed reductions
`(LΛ_{(w,h)} C_{G,g}(R)) ⊗ᴸ_V ≅ LΛ_w Ω•_{R/B}`: the base change of completion followed by the
completion of the reduction `C_{G,g}(R) ⊗ᴸ B ≅ Ω•_{R/B}` of Theorem III.4.1.2.1. -/
@[expose] def completedReduction (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) (chart : J → FramedChart H)
    (hι : ∀ j, (chart j).ring = ι.obj j) (j : J) :
    (derivedModHLift (w.adicCompletionIntegers H)).obj (completedFramedObj M cc chart j) ≅
      (completedFormsFunctor cc ι).obj j :=
  cc.reduce.app (chartFramedComplex M (chart j)) ≪≫
    cc.ΛB.mapIso (@asIso _ _ _ _ (liftedFramedReductionHom M (chart j).frame)
      (liftedFramedReductionHom_isIso M (chart j).frame) ≪≫
      eqToIso (congrArg (formsOnAffines (H := H)).obj (hι j)))

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed `ε`: the completion of
the comparison `ε` of (III.4.5.1.5) (`exists_specialFibre_deRham_comparison`), transported along
the base change of completion `reduce`. -/
@[expose] def completedEpsilon (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) :
    completedSiteFunctor M cc ι ⋙ derivedModHLift (w.adicCompletionIntegers H) ⟶
      completedFormsFunctor cc ι :=
  Functor.whiskerLeft ι
    (Functor.whiskerLeft (siteOnAffines M (chosenSiteModel M)) cc.reduce.hom ≫
      Functor.whiskerRight
        (exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose cc.ΛB)

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed framed complexes
admit functorial pullbacks together with a natural morphism from the completed site theory, with
the fixed reductions (`localComparison`): over the category `J` of smooth algebras `ι` with their
frames `chart`. -/
def FunctorialCompletedComparison (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) (chart : J → FramedChart H)
    (hι : ∀ j, (chart j).ring = ι.obj j) : Prop :=
  localComparison (completedSiteFunctor M cc ι) (completedFramedObj M cc chart)
    (derivedModHLift (w.adicCompletionIntegers H)) (completedFormsFunctor cc ι)
    (completedReduction M cc ι chart hι) (completedEpsilon M cc ι)

/-- Characterizing equation for `FunctorialCompletedComparison`. -/
theorem functorialCompletedComparison_def (cc : CompletionCalculus w ϖ_w)
    (ι : J ⥤ (smoothBAlgebras H).FullSubcategory) (chart : J → FramedChart H)
    (hι : ∀ j, (chart j).ring = ι.obj j) :
    FunctorialCompletedComparison M cc ι chart hι ↔
      localComparison (completedSiteFunctor M cc ι) (completedFramedObj M cc chart)
        (derivedModHLift (w.adicCompletionIntegers H)) (completedFormsFunctor cc ι)
        (completedReduction M cc ι chart hι) (completedEpsilon M cc ι) := by
  rfl

end CompletedData

/-! #### Theorem III.4.5.1.1: the local criterion -/

/-- Paper: Complete Theorem III.4.5.1.1, clause (3), p. 344. The completed framed complexes admit
functorial pullbacks together with a natural morphism from the completed site theory, with the
fixed reductions of (III.4.5.1.5)–(III.4.5.1.6), for **polynomial algebras** (it suffices to ask
for these): `FunctorialCompletedComparison` on the category `PolynomialAlg B` with its standard
frames. -/
def HasFunctorialCompletedComparison {ϖ_w : w.adicCompletionIntegers H}
    (cc : CompletionCalculus w ϖ_w) : Prop :=
  FunctorialCompletedComparison M cc polynomialAlgebraFunctor
    (fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim) (fun _ ↦ rfl)

/-- Characterizing equation for `HasFunctorialCompletedComparison`. -/
theorem hasFunctorialCompletedComparison_def {ϖ_w : w.adicCompletionIntegers H}
    (cc : CompletionCalculus w ϖ_w) :
    HasFunctorialCompletedComparison M cc ↔
      FunctorialCompletedComparison M cc polynomialAlgebraFunctor
        (fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim) (fun _ ↦ rfl) := by
  rfl

/-- Paper: Complete Theorem III.4.5.1.1 ("The local criterion for a functorial comparison"),
p. 344. For `w ∣ v` the following three conditions are equivalent:

1. `F_v = ℚ_p`, i.e. `e_v = f_v = 1`;
2. the completed comparisons `(ρ_g)_w = LΛ_{(w,h)} ρ_g` are equivalences for every smooth framed
   chart `(R, g)`;
3. the completed framed complexes admit functorial pullbacks and a natural morphism from the
   completed site theory with the fixed reductions (`HasFunctorialCompletedComparison`, for which
   polynomial algebras suffice).

The completion calculus `cc` (the functors `LΛ_{(w,h)}`, `LΛ_w` and the base change) is an
argument of clause (3). The theorem holds for every calculus (`exists_completionCalculus`).

Forward proof: §III.4.6 (`3lt:fun`, `3lt:set`, `3lt:inert`, p. 356 ff.; not yet digested). -/
theorem completedFrameComparison_criterion (sg : LocalGround g v w)
    (ϖ_w : w.adicCompletionIntegers H) (hϖ : Irreducible ϖ_w) (cc : CompletionCalculus w ϖ_w) :
    ((v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1) ↔
        ∀ ch : FramedChart H, IsCompletedEquivalenceAtPlace w ϖ_w (frameComparison M ch)) ∧
      ((v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1) ↔
        HasFunctorialCompletedComparison M cc) := by
  sorry

/-- Paper: Complete Theorem III.4.5.1.1 (positive case), p. 344. The pullbacks of the completed
framed complexes **given by the specified comparisons** `ρ_g = frameComparison M ch`: there are
identifications `i ch : LΛ_{(w,h)} GΩ_R ≅ LΛ_{(w,h)} C_{G,g}(R)` which are the completions of
`ρ_g` (transported along `siteOnAffinesIso`), compatible with the fixed reductions and the completed
`ε`, and for which the transported maps `(i X)⁻¹ ≫ G u ≫ i Y` reduce, for **every** algebra map `u`
of smooth framed charts (also between two frames of the same algebra), to the ordinary pullback of
forms `Ω u`. Merely asserting *some* functorial pullbacks `P`, `i`, `θ` (`FunctorialCompletedComparison`)
does not mention `frameComparison`: conjugating by the scalar unit `1 + h` at one chart keeps both
reductions, yet changes the change-of-frame maps by that unit. -/
@[expose] def fixedRho (cc : CompletionCalculus w π) : Prop :=
  let G := completedSiteFunctor M cc chartRingFunctor
  let C := completedFramedObj M cc (fun ch : FramedChart H ↦ ch)
  let r := derivedModHLift (w.adicCompletionIntegers H)
  let red := completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl)
  let Ω := completedFormsFunctor cc chartRingFunctor
  ∃ i : ∀ ch, G.obj ch ≅ C ch,
    (∀ ch, (i ch).hom = cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫
      frameComparison M ch)) ∧
    (∀ ch, r.map (i ch).hom ≫ (red ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch) ∧
    ∀ {X Y : FramedChart H} (u : X ⟶ Y),
      r.map ((i X).inv ≫ G.map u ≫ (i Y).hom) ≫ (red Y).hom =
        (red X).hom ≫ Ω.map u

section CompletedPullbacks

private theorem sw340_n00_map_isIso (cc : CompletionCalculus w π)
    {X Y : DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H))))} {φ : X ⟶ Y}
    (h : IsCompletedEquivalenceAtPlace w π φ) : IsIso (cc.Λ.map φ) := by
  obtain ⟨K, L, ψ, eK, eL, hψ, hi⟩ := h
  have hQ : IsIso (cc.Λ.map (DerivedCategory.Q.map ψ)) := by
    rw [← isIso_comp_right_iff _ (cc.Λ_obj L).hom, cc.Λ_map]
    exact IsIso.comp_isIso' (Iso.isIso_hom _) hi
  rw [← isIso_comp_left_iff (cc.Λ.map eK.hom), ← cc.Λ.map_comp, ← hψ, cc.Λ.map_comp]
  exact IsIso.comp_isIso' hQ (cc.Λ.map_isIso _)

private theorem sw340_n00_transport {J D E : Type*} [Category* J] [Category* D] [Category* E]
    (G : J ⥤ D) (C : J → D) (r : D ⥤ E) (Ω : J ⥤ E) (red : ∀ X, r.obj (C X) ≅ Ω.obj X)
    (ε : G ⋙ r ⟶ Ω) (i : ∀ X, G.obj X ≅ C X)
    (h : ∀ X, r.map (i X).hom ≫ (red X).hom = ε.app X) {X Y : J} (u : X ⟶ Y) :
    r.map ((i X).inv ≫ G.map u ≫ (i Y).hom) ≫ (red Y).hom = (red X).hom ≫ Ω.map u := by
  have hn := ε.naturality u
  rw [Functor.comp_map] at hn
  rw [r.map_comp, r.map_comp, Category.assoc, Category.assoc, h Y, hn, ← h X,
    Category.assoc, ← Category.assoc, ← r.map_comp, Iso.inv_hom_id, r.map_id, Category.id_comp]

private theorem sw340_n00_cancel_site {D E : Type*} [Category* D] [Category* E]
    (r : D ⥤ E) {A B C : D} {T : E} (e : A ≅ B) (ρ : B ⟶ C)
    (d : r.obj C ⟶ T) (ε : r.obj A ⟶ T) (h : r.map ρ ≫ d = r.map e.inv ≫ ε) :
    r.map (e.hom ≫ ρ) ≫ (d ≫ 𝟙 T) = ε := by
  rw [Category.comp_id, r.map_comp, Category.assoc, h, ← Category.assoc, ← r.map_comp,
    Iso.hom_inv_id, r.map_id, Category.id_comp]

private theorem sw340_n00_base_change {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    (L : A ⥤ D) (N : B ⥤ E) (r : A ⥤ B) (s : D ⥤ E) (a : L ⋙ s ≅ r ⋙ N)
    {X Y : A} {Z : B} (f : X ⟶ Y) (d : r.obj Y ⟶ Z) (ε : r.obj X ⟶ Z)
    (h : r.map f ≫ d = ε) :
    s.map (L.map f) ≫ a.hom.app Y ≫ N.map d = a.hom.app X ≫ N.map ε := by
  have hn := a.hom.naturality f
  rw [Functor.comp_map, Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc, ← N.map_comp, h]

private theorem sw340_n00_reduction (cc : CompletionCalculus w π) (ch : FramedChart H) :
    (derivedModHLift (w.adicCompletionIntegers H)).map
      (cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫ frameComparison M ch)) ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch := by
  exact sw340_n00_base_change cc.Λ cc.ΛB (derivedModHLift (𝓞 H))
    (derivedModHLift (w.adicCompletionIntegers H)) cc.reduce _ _ _
    (sw340_n00_cancel_site (derivedModHLift (𝓞 H))
      (siteOnAffinesIso M (chosenSiteModel M) ch.ring) (frameComparison M ch)
      (liftedFramedReductionHom M ch.frame)
      ((exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose.app ch.ring)
      (frameComparison_reduction M ch))

end CompletedPullbacks

/-- Paper: Complete Theorem III.4.5.1.1 (positive case), p. 344. If `F_v = ℚ_p`, the completed
equivalences `ρ_g` give pullbacks compatible with composition and with **changes of frame**: on
the category of *all* smooth framed charts, with arbitrary algebra homomorphisms (including the
identity of an algebra between two frames) as morphisms, the pullbacks `(ρ X)⁻¹ ≫ G u ≫ ρ Y` given
by the specified comparisons `frameComparison` reduce to the ordinary pullback of forms
(`fixedRho`).

Forward proof: §III.4.6 (`3lt:fun`), not yet digested. -/
theorem completedFrameComparison_pullbacks (sg : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    fixedRho M cc := by
  have h := (completedFrameComparison_criterion M sg π hπ cc).1.mp ⟨he, hf⟩
  let i (ch : FramedChart H) :=
    cc.Λ.mapIso (siteOnAffinesIso M (chosenSiteModel M) ch.ring) ≪≫
      @asIso _ _ _ _ (cc.Λ.map (frameComparison M ch)) (sw340_n00_map_isIso cc (h ch))
  have hi (ch : FramedChart H) : (i ch).hom =
      cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) ch.ring).hom ≫ frameComparison M ch) :=
    (cc.Λ.map_comp _ _).symm
  have hr (ch : FramedChart H) :
      (derivedModHLift (w.adicCompletionIntegers H)).map (i ch).hom ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) ch).hom =
      (completedEpsilon M cc chartRingFunctor).app ch := by
    rw [hi]
    exact sw340_n00_reduction M cc ch
  exact ⟨i, hi, hr, fun u ↦ sw340_n00_transport (completedSiteFunctor M cc chartRingFunctor)
    (completedFramedObj M cc (fun ch ↦ ch)) _ (completedFormsFunctor cc chartRingFunctor)
    (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl))
    (completedEpsilon M cc chartRingFunctor) i hr u⟩

/-- Paper: Complete Theorem III.4.5.1.1 (final assertion), p. 344. The same assertion holds
simultaneously at any set `T` of places of local degree one: for **all** pairs `(v, w)` with
`v ∈ T` and `w ∣ v` (not a chosen `w` per `v`), one and the same family of comparisons `ρ_g`
becomes an equivalence after completion at every pair at once. The uniformizers `ϖ_{(v,w)}` of
the `V = 𝒪_{H_w}` are one per pair.

Forward proof: §III.4.6 (`3lt:set`), not yet digested. -/
theorem completedFrameComparison_simultaneous (T : Set (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1)
    (sg : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      LocalGround g pr.1.val pr.2.val)
    (ϖ : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      pr.2.val.adicCompletionIntegers H)
    (hϖ : ∀ pr, Irreducible (ϖ pr)) (ch : FramedChart H) :
    ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      IsCompletedEquivalenceAtPlace pr.2.val (ϖ pr) (frameComparison M ch) := by
  intro pr
  obtain ⟨cc⟩ := exists_completionCalculus pr.2.val (ϖ pr) (hϖ pr)
  exact (completedFrameComparison_criterion M (sg pr) (ϖ pr) (hϖ pr) cc).1.mp
    (hT pr.1.val pr.1.property) ch

/-- Paper: Complete Theorem III.4.5.1.1 (final assertion), p. 344. The simultaneous version of the
pullbacks at all pairs `(v, w)`, `v ∈ T`, `w ∣ v`: for every pair the pullbacks are given by the
same specified comparisons `ρ_g = frameComparison` (`fixedRho M (cc pr)`), so that the family over
all pairs is the product action on the simultaneous completion (the formula used in `3lt:set`).

Forward proof: §III.4.6 (`3lt:set`), not yet digested. -/
theorem completedFrameComparison_simultaneous_pullbacks (T : Set (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1)
    (sg : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      LocalGround g pr.1.val pr.2.val)
    (ϖ : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      pr.2.val.adicCompletionIntegers H)
    (hϖ : ∀ pr, Irreducible (ϖ pr))
    (cc : ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      CompletionCalculus pr.2.val (ϖ pr)) :
    ∀ pr : (Σ v : T, {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.val.asIdeal}),
      fixedRho M (cc pr) := by
  intro pr
  obtain ⟨he, hf⟩ := hT pr.1.val pr.1.property
  exact completedFrameComparison_pullbacks M (sg pr) (ϖ pr) (hϖ pr) (cc pr) he hf

end Completion

end LocalCriterion

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

section WitnessHelpers

private theorem sw340_n00_zero_cone {D : Type*} [Category* D] [Abelian D]
    {K : CochainComplex D ℤ} (f : K ⟶ K) (h : IsZero K) :
    IsZero (CochainComplex.mappingCone f) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have hX (j : ℤ) : IsZero (K.X j) := (HomologicalComplex.eval _ _ j).map_isZero h
  exact ((CochainComplex.mappingCone.isZero_X_iff f i).mpr ⟨hX _, hX _⟩).eq_of_src _ _

private theorem sw340_n00_zero_completion {R : Type*} [CommRing R] {D : Type*}
    [Category* D] [Abelian D] [Linear R D] [HasProductsOfShape ℕ D]
    (t : R) {K : CochainComplex D ℤ} (h : IsZero K) : IsZero (derivedElemCompletion t K) := by
  have hs (n : ℕ) : IsZero (derivedElemStage t K n) :=
    sw340_n00_zero_cone ((t ^ (n + 1)) • 𝟙 K) h
  have hp : IsZero (∏ᶜ derivedElemStage t K) := by
    rw [IsZero.iff_id_eq_zero]
    exact Limits.Pi.hom_ext _ _ fun n ↦ (hs n).eq_of_tgt _ _
  exact (shiftFunctor (CochainComplex D ℤ) (-1 : ℤ)).map_isZero
    (sw340_n00_zero_cone (derivedElemOneMinusShift t K) hp)

variable {H : Type} [Field H] [NumberField H] {w : HeightOneSpectrum (𝓞 H)}
    {π : w.adicCompletionIntegers H}

open scoped ZeroObject in
private theorem sw340_n00_preserves_zero (cc : CompletionCalculus w π) :
    cc.ΛB.PreservesZeroMorphisms := by
  let K : CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ := 0
  have hK : IsZero K := isZero_zero _
  have hz : IsZero (completedAtPlaceB w π K) := by
    rw [completedAtPlaceB_def]
    exact sw340_n00_zero_completion _ (Functor.map_isZero _ hK)
  exact Functor.preservesZeroMorphisms_of_map_zero_object
    (cc.ΛB.mapIso (DerivedCategory.Q.map_isZero hK).isoZero.symm ≪≫
      cc.ΛB_obj K ≪≫ (DerivedCategory.Q.map_isZero hz).isoZero)

private theorem sw340_n00_nonzero_of_iso {A B D E : Type*}
    [Category* A] [Category* B] [Category* D] [Category* E]
    [HasZeroMorphisms B] [HasZeroMorphisms E]
    (L : A ⥤ D) (N : B ⥤ E) (r : A ⥤ B) (s : D ⥤ E) (a : L ⋙ s ≅ r ⋙ N)
    [N.PreservesZeroMorphisms] {X Y : A} {Z : B} (f : X ⟶ Y) (d : r.obj Y ⟶ Z)
    (ε : r.obj X ⟶ Z) (h : r.map f ≫ d = ε) (hf : IsIso (L.map f)) (hd : IsIso d)
    {W : E} (e : N.obj Z ≅ W) (hne : 𝟙 W ≠ 0) : ε ≠ 0 := by
  have hi : IsIso (N.map ε) :=
    IsIso.of_isIso_fac_left (sw340_n00_base_change L N r s a f d ε h).symm
  intro hε
  apply hne
  apply (cancel_epi (N.map ε ≫ e.hom)).mp
  rw [hε, N.map_zero, zero_comp, zero_comp, zero_comp]

private theorem sw340_n00_self_lies_over (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.LiesOver v.asIdeal := by
  constructor
  rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]

-- Nonvanishing can be tested at any degree-one completion where the ordinary forms
-- are nonzero. Only the forms, independent of the integral model, enter from the witness.
private theorem sw340_n00_epsilon_ne_zero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (p : ℕ) (hp : Nat.Prime p) :
    specialFibreDeRhamComparison M (polynomialChart ℚ 1).ring ≠ 0 := by
  obtain ⟨_, _, _, v, _, ϖ, _, _, _, _, _, _, _, _, _, _, _, _, Ωw, hϖ, _, he, hf,
      _, _, _, _, _, hΩ, _, _, hne, _⟩ := generalComparison_nonvacuity_witness p hp
  obtain ⟨K, ⟨eK⟩, ⟨eΩ⟩⟩ := (isCompletedAtPlace_def _ _ _ _).mp hΩ
  obtain ⟨cc⟩ := exists_completionCalculus v ϖ hϖ
  have hz := sw340_n00_preserves_zero cc
  let sg := (localGround_nonempty g (sw340_n00_self_lies_over v)).some
  have hρ := (completedFrameComparison_criterion M sg ϖ hϖ cc).1.mp ⟨he, hf⟩ (polynomialChart ℚ 1)
  exact sw340_n00_nonzero_of_iso cc.Λ cc.ΛB (derivedModHLift (𝓞 ℚ))
    (derivedModHLift (v.adicCompletionIntegers ℚ)) cc.reduce _ _ _
    (frameComparison_reduction M (polynomialChart ℚ 1)) (sw340_n00_map_isIso cc hρ)
    (liftedFramedReductionHom_isIso M (polynomialChart ℚ 1).frame)
    (cc.ΛB.mapIso eK.symm ≪≫ cc.ΛB_obj K ≪≫ eΩ) hne

end WitnessHelpers

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.5.1: over `F = H = ℚ` at
any rational prime `p` we jointly construct the canonical multiplicative model `M`, the place
`v = w` above `p` with uniformizer `ϖ_w ∈ ℤ_p`, and the standard framed chart of the affine line
`P_1 = (𝓞 ℚ)[x]`. There `e_v = f_v = 1`, so all four parameters `(J, s, N, Δ_v)` of
§§III.4.5.2–III.4.5.5 vanish, the comparison `ρ_g` of Theorem III.4.5.1.1 is non-zero, it is a
completed equivalence at `w`, the functorial criterion of clause (3) holds, and the pullbacks are
those given by `frameComparison` on **all** smooth framed charts (`fixedRho`), also for the
simultaneous specialization at the nonempty singleton set `{v}` of places. The comparison
`ε_R` of (III.4.5.1.5) is non-zero on this chart as well, so none of the hypotheses is vacuous
and none of the conclusions is trivially satisfied by zero objects. -/
theorem decalageComparison_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : LocalGround g v v)
      (ϖ_w : v.adicCompletionIntegers ℚ),
      Irreducible ϖ_w ∧
      residueChar v = p ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.asIdeal.inertiaDeg ℤ = 1 ∧
      (placeIndexJ v, placeExponentS v, placeExponentN v, placeDeltaV v) = (0, 0, 0, 0) ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      frameComparison M (polynomialChart ℚ 1) ≠ 0 ∧
      specialFibreDeRhamComparison M (polynomialChart ℚ 1).ring ≠ 0 ∧
      IsCompletedEquivalenceAtPlace v ϖ_w (frameComparison M (polynomialChart ℚ 1)) ∧
      (∃ cc : CompletionCalculus v ϖ_w, HasFunctorialCompletedComparison M cc ∧ fixedRho M cc) ∧
      Nonempty (Σ u : ({v} : Set (HeightOneSpectrum (𝓞 ℚ))),
        {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}) ∧
      ∃ (ϖ' : ∀ pr : (Σ u : ({v} : Set (HeightOneSpectrum (𝓞 ℚ))),
          {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}),
          pr.2.val.adicCompletionIntegers ℚ)
        (cc' : ∀ pr : (Σ u : ({v} : Set (HeightOneSpectrum (𝓞 ℚ))),
          {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}),
          CompletionCalculus pr.2.val (ϖ' pr)),
        (∀ pr, Irreducible (ϖ' pr)) ∧ ∀ pr, fixedRho M (cc' pr) := by
  obtain ⟨g, c, v, sg, M, ϖ, hϖ, _, hv, hn, he, _, hd, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := by
    have h := absNorm_eq_residueChar_pow_inertiaDeg v
    rw [hn, hv] at h
    exact Nat.pow_right_injective hp.two_le (h.symm.trans (pow_one p).symm)
  obtain ⟨cc⟩ := exists_completionCalculus v ϖ hϖ
  have hc := completedFrameComparison_criterion M sg ϖ hϖ cc
  have hε := sw340_n00_epsilon_ne_zero M p hp
  refine ⟨g, c, M, v, sg, ϖ, hϖ, hv, he, hf, placeParameters_of_localDegree_one v he hf,
    hd, ?_, hε, hc.1.mp ⟨he, hf⟩ _, ⟨cc, hc.2.mp ⟨he, hf⟩,
      completedFrameComparison_pullbacks M sg ϖ hϖ cc he hf⟩,
    ⟨⟨⟨v, Set.mem_singleton v⟩, ⟨v, sw340_n00_self_lies_over v⟩⟩⟩, ?_⟩
  · intro hρ
    have ha : (derivedModHLift (𝓞 ℚ)).Additive := (derivedModHData (𝓞 ℚ)).additive
    have h := frameComparison_reduction M (polynomialChart ℚ 1)
    rw [hρ, Functor.map_zero] at h
    exact hε (h.symm.trans Limits.zero_comp)
  · let T : Set (HeightOneSpectrum (𝓞 ℚ)) := {v}
    let P := Σ u : T, {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver u.val.asIdeal}
    let π (pr : P) := algebraMap (𝓞 ℚ) (pr.2.val.adicCompletionIntegers ℚ) (c.pi pr.1.val)
    have hπ (pr : P) : Irreducible (π pr) := primeGenerator_uniformizer c pr.2.property
    let C (pr : P) := (exists_completionCalculus pr.2.val (π pr) (hπ pr)).some
    refine ⟨π, C, hπ, completedFrameComparison_simultaneous_pullbacks M T ?_
      (fun pr ↦ (localGround_nonempty g pr.2.property).some) π hπ C⟩
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨he, hf⟩

end NonVacuityWitness


end Masullo.ADIII
