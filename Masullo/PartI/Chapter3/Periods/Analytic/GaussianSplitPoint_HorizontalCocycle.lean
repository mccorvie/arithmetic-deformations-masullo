module

public import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_TaylorQEval
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HabiroEval
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HorizontalCocycle_Imports

/-!
# Gaussian c5: the horizontal degree-0 Gaussian cocycle

Paper: Complete, Theorems I.3.5.3.1 and I.3.5.3.2 c5, pp. 102–104; BS Remark 16.16 and
Theorem 17.2. Task 2508 (Release Wave 5n-1).

* `EtaleSection`: a toric presentation `U` of an étale `ℤ[h]`-algebra `R` has a unique section
  `etaleSection : R →ₐ (finiteCech U)⦋0⦌` lifting `R → R/h` through the `(h, J)`-adically
  separated completed coefficients (formal étaleness, `etale_ext`), compatible with every block
  substitution (`blockMap_comp_etaleSection`). For an étale `ℤ`-algebra `A` this gives the
  horizontal constant lift `stageSection` / `etaleCommonSection` and the degree-0 Taylor cocycle
  `etaleZeroCocycle A hA V x` of any `x : A`, with `etaleZeroCocycle_one`.
* `gaussianZeroZ`: the genuine horizontal degree-0 Taylor cocycle of `z ∈ ℤ[1/2][i]`, built from
  the étale lift (not by inverting `taylorQ`); `gaussianZeroZ_sq : z² + 1 = 0`.
* `gaussianToricZ`: the same root on the labelled toric presentation `gaussianToric`, horizontal
  (`gaussianToricZ_horizontal`), with `liftMap_gaussianToricZ : liftMap(ζ) = gaussianZeroZ`.
* `toricZeroClass U x hx`: the derived class of a horizontal toric element;
  `taylorCocycleClass_eq_toricZeroClass` / `taylorCocycleClass_gaussianZeroZ` /
  `taylorCocycleClass_gaussianOne`: the Taylor classes of `z` and `1` are the toric classes
  followed by `liftIso gaussianToric`.
* `taylorDegZeroMorph_commonPeriodComparison`: through `commonPeriodComparison` the `liftIso`
  cancels, so `taylorDegZeroMorph y ≫ commonPeriodComparison` is the toric class pushed through the
  unit comparison, derived extension of scalars, completion unit and `finitePeriodComparison`.

The evaluation of `finitePeriodComparison` on `toricZeroClass` (through `toPrime`, the block
nerve and `qTestLift_unique`) and the common scalar `w` are not proved here (see the task report).
-/

public section
noncomputable section

namespace Masullo.ADII.EtaleSection

open CategoryTheory

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {R : Type} [CommRing R] [Algebra S R]

/-- The empty étale frame of an étale `S`-algebra. -/
@[expose] def emptyFrame (hR : Algebra.Etale S R) : EtaleFrame 0 R where
  g := (Algebra.ofId S R).comp (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).toAlgHom
  etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).bijective)
    (RingHom.etale_algebraMap.mpr hR)

/-- A toric presentation of an étale `S`-algebra, framed by the empty frame. -/
@[expose] def emptyFramed (hR : Algebra.Etale S R) {k : ℕ} (U : ToricPresentation (0 + k) R) :
    FramedPresentation 0 k R where
  toEtaleFrame := emptyFrame hR
  presentation := U
  coord := fun i => i.elim0

/-- The reduction ideal `(h, J)` of a toric presentation, inside its completed coefficients. -/
@[expose] def redIdeal {n : ℕ} (U : ToricPresentation n R) : Ideal U.coeff :=
  U.a.map U.polynomial

/-- A ring map from `R` to the completed coefficients is a *section* if it reduces to the
identity modulo `(h, J)`. -/
@[expose] def IsSection {n : ℕ} (U : ToricPresentation n R) (s : R →ₐ[S] U.coeff) : Prop :=
  ∀ p : P[n], Ideal.Quotient.mk (redIdeal U) (s (U.ε p)) =
    Ideal.Quotient.mk (redIdeal U) (U.polynomial p)

section Framed

local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

variable {d k : ℕ} (F : FramedPresentation d k R)

/-- The section reduces to the identity modulo `(h, J)` (after any map `m`). -/
private theorem framed_section_mod {T : Type} [CommRing T] (m : F.presentation.coeff →+* T)
    (I : Ideal T) (hm : ∀ p ∈ F.presentation.a, m (F.presentation.polynomial p) ∈ I)
    (p : P[d+k]) :
    Ideal.Quotient.mk I (m (F.fromAdic (F.sectionMap (F.presentation.ε p)))) =
      Ideal.Quotient.mk I (m (F.presentation.polynomial p)) := by
  let U := F.presentation
  let A := AdicCompletion U.a P[d+k]
  let f := m.comp F.fromAdic.toRingHom
  have hle : U.a.map (algebraMap P[d+k] A) ≤ I.comap f := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change m (F.fromAdic (algebraMap P[d+k] A b)) ∈ I
    erw [F.exists_fromAdic.exists.choose_spec.1]
    exact hm b hb
  have hx : F.sectionMap (U.ε p) - algebraMap P[d+k] A p ∈
      RingHom.ker (AdicCompletion.evalOneₐ U.a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [RingHom.map_sub]
    exact sub_eq_zero.mpr ((F.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map U.a U.a.fg_of_isNoetherianRing] at hx
  erw [← F.exists_fromAdic.exists.choose_spec.1 p, Ideal.Quotient.eq, ← map_sub, ← map_sub]
  exact hle hx

/-- The image of `(h, J)` is separated on the completed coefficient ring. -/
private theorem framed_separated :
    (⨅ n : ℕ, (F.presentation.a.map F.presentation.polynomial) ^ n) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro z hz
  apply Ideal.mem_bot.mpr
  let U := F.presentation
  let c := CompletionPair.localPolynomial U.toPresentation poly
  let X := OrderRing.localB U.toPresentation poly
  let B := U.toAmbient.Bf U.J
  apply c.mixedEquiv.injective
  erw [map_zero]
  apply Subtype.ext
  funext ar
  let q : U.coeff →+* B ⧸ X.mixedIdeal ar :=
    ((Pi.evalRingHom _ ar).comp X.mixedLimit.val.toRingHom).comp c.mixedEquiv.toRingEquiv.toRingHom
  obtain ⟨m, hm⟩ := F.exists_fromAdic.exists.choose_spec.2 ar
  have hker : (U.a.map U.polynomial)^m ≤ RingHom.ker q := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro p hp
    change U.polynomial p ∈ RingHom.ker q
    apply RingHom.mem_ker.mpr
    erw [← F.exists_fromAdic.exists.choose_spec.1 p]
    apply hm
    exact (AdicCompletion.evalₐ_of _ _ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  exact RingHom.mem_ker.mp (hker ((Ideal.mem_iInf.mp hz) m))

private theorem framed_isSection : IsSection F.presentation (F.fromAdic.comp F.sectionMap) :=
  fun p => framed_section_mod F (RingHom.id _) (redIdeal F.presentation)
    (fun _ hp => Ideal.mem_map_of_mem _ hp) p

end Framed

/-- Every toric presentation of an étale `S`-algebra admits a section (the formally étale
lift through the empty frame). -/
theorem exists_isSection (hR : Algebra.Etale S R) {n : ℕ} (U : ToricPresentation n R) :
    ∃ s : R →ₐ[S] U.coeff, IsSection U s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 0 + k := ⟨n, (Nat.zero_add n).symm⟩
  exact ⟨_, framed_isSection (emptyFramed hR U)⟩

/-- The completed coefficients of a toric presentation of an étale `S`-algebra are separated
for the reduction ideal. -/
theorem redIdeal_separated (hR : Algebra.Etale S R) {n : ℕ} (U : ToricPresentation n R) :
    (⨅ m : ℕ, redIdeal U ^ m) = ⊥ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 0 + k := ⟨n, (Nat.zero_add n).symm⟩
  exact framed_separated (emptyFramed hR U)

/-- Two `S`-algebra maps from an étale `S`-algebra to the completed coefficients that agree
modulo the reduction ideal are equal. -/
theorem etale_ext (hR : Algebra.Etale S R) {n : ℕ} (U : ToricPresentation n R)
    {g₁ g₂ : R →ₐ[S] U.coeff}
    (h : ∀ r, Ideal.Quotient.mk (redIdeal U) (g₁ r) = Ideal.Quotient.mk (redIdeal U) (g₂ r)) :
    g₁ = g₂ :=
  Algebra.FormallyUnramified.ext_of_iInf _ (redIdeal_separated hR U) h

/-- Sections are unique. -/
theorem IsSection.eq (hR : Algebra.Etale S R) {n : ℕ} {U : ToricPresentation n R}
    {s t : R →ₐ[S] U.coeff} (hs : IsSection U s) (ht : IsSection U t) : s = t := by
  apply etale_ext hR U
  intro r
  obtain ⟨p, rfl⟩ := U.onto r
  exact (hs p).trans (ht p).symm

/-- The section of a toric presentation of an étale `S`-algebra. -/
@[expose] def etaleSection (hR : Algebra.Etale S R) {n : ℕ} (U : ToricPresentation n R) :
    R →ₐ[S] U.coeff :=
  (exists_isSection hR U).choose

/-- The chosen section of a toric presentation of an étale algebra is a section. -/
theorem etaleSection_isSection (hR : Algebra.Etale S R) {n : ℕ} (U : ToricPresentation n R) :
    IsSection U (etaleSection hR U) :=
  (exists_isSection hR U).choose_spec

section Blocks

variable {e : ℕ} (U : ToricPresentation e R)

/-- On polynomials the block substitution is the renaming of variables. -/
theorem blockMap_polynomial {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (x : P[(a + 1) * e]) :
    U.blockMap f ((U.blocks a).polynomial x) =
      (U.blocks b).polynomial (MvPolynomial.rename (ToricPresentation.blockIndex f) x) := by
  have h : (U.blockMap f).toRingHom.comp (U.blocks a).polynomial =
      (U.blocks b).polynomial.comp
        (MvPolynomial.rename (ToricPresentation.blockIndex f) (R := S)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C]
      exact (U.blockMap f).commutes c
    · intro t
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective t
      change U.blockMap f ((U.blocks a).polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))) =
        (U.blocks b).polynomial (MvPolynomial.rename (ToricPresentation.blockIndex f)
          (MvPolynomial.X (finProdFinEquiv (j, i))))
      rw [U.blockMap_X, MvPolynomial.rename_X]
      simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply]
  exact RingHom.congr_fun h x

/-- Renaming the variables along a block map is compatible with the evaluations. -/
theorem blocks_eval_rename {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (x : P[(a + 1) * e]) :
    (U.blocks b).ε (MvPolynomial.rename (ToricPresentation.blockIndex f) x) = (U.blocks a).ε x := by
  have h : (U.blocks b).ε.comp (MvPolynomial.rename (ToricPresentation.blockIndex f)) =
      (U.blocks a).ε := by
    apply MvPolynomial.algHom_ext
    intro t
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact U.blockIndex_eval f t
  exact AlgHom.congr_fun h x

/-- Renaming along a block map carries `(h, J)` into `(h, J)`. -/
theorem rename_mem_a {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) {x : P[(a + 1) * e]}
    (hx : x ∈ (U.blocks a).a) :
    MvPolynomial.rename (ToricPresentation.blockIndex f) x ∈ (U.blocks b).a := by
  have hle : (U.blocks a).a ≤ ((U.blocks b).a).comap
      (MvPolynomial.rename (ToricPresentation.blockIndex f) (R := S)).toRingHom := by
    refine sup_le ?_ ?_
    · intro y hy
      apply Ideal.mem_sup_left
      change (U.blocks b).ε (MvPolynomial.rename _ y) = 0
      rw [blocks_eval_rename]
      exact hy
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply Ideal.mem_sup_right
      change MvPolynomial.rename _ (algebraMap S _ h) ∈ _
      rw [AlgHom.commutes]
      exact Ideal.mem_span_singleton_self _
  exact hle hx

/-- The block substitution carries the reduction ideal into the reduction ideal. -/
theorem blockMap_mem_redIdeal {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) {y : (U.blocks a).coeff}
    (hy : y ∈ redIdeal (U.blocks a)) : U.blockMap f y ∈ redIdeal (U.blocks b) := by
  have hle : redIdeal (U.blocks a) ≤ (redIdeal (U.blocks b)).comap (U.blockMap f).toRingHom := by
    rw [redIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    change U.blockMap f ((U.blocks a).polynomial x) ∈ redIdeal (U.blocks b)
    rw [blockMap_polynomial]
    exact Ideal.mem_map_of_mem _ (rename_mem_a U f hx)
  exact hle hy

/-- A block substitution carries a section to a section. -/
theorem IsSection.blockMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    {s : R →ₐ[S] (U.blocks a).coeff} (hs : IsSection (U.blocks a) s) :
    IsSection (U.blocks b) ((U.blockMap f).comp s) := by
  intro p
  obtain ⟨p', hp'⟩ := (U.blocks a).onto ((U.blocks b).ε p)
  rw [AlgHom.comp_apply, ← hp']
  have h1 : U.blockMap f (s ((U.blocks a).ε p')) - U.blockMap f ((U.blocks a).polynomial p') ∈
      redIdeal (U.blocks b) := by
    rw [← map_sub]
    exact blockMap_mem_redIdeal U f (Ideal.Quotient.eq.mp (hs p'))
  have h2 : (U.blocks b).polynomial (MvPolynomial.rename (ToricPresentation.blockIndex f) p') -
      (U.blocks b).polynomial p ∈ redIdeal (U.blocks b) := by
    rw [← map_sub]
    apply Ideal.mem_map_of_mem
    apply Ideal.mem_sup_left
    change (U.blocks b).ε _ = 0
    rw [map_sub, blocks_eval_rename, hp', sub_self]
  rw [blockMap_polynomial] at h1
  have h3 := add_mem h1 h2
  rw [sub_add_sub_cancel] at h3
  exact Ideal.Quotient.eq.mpr h3

/-- Paper: Complete Definition I.1.6.4.1 and Theorem I.3.5.3.1, pp. 45 and 102. The étale
sections of the blocks are compatible with every block substitution; in particular the
section of the `0`-th block is horizontal. -/
theorem blockMap_comp_etaleSection (hR : Algebra.Etale S R) {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) :
    (U.blockMap f).comp (etaleSection hR (U.blocks a)) = etaleSection hR (U.blocks b) :=
  IsSection.eq hR ((etaleSection_isSection hR _).blockMap U f) (etaleSection_isSection hR _)

end Blocks

section Stage

open _root_.Masullo.ADII.Affine SimplexCategory Limits
open scoped TensorProduct Simplicial

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

variable (A : smoothRings.FullSubcategory)

/-- The constant lift `S ⊗ A` of an étale `ℤ`-algebra is étale over `S`. -/
theorem constantLift_etale (hA : Algebra.Etale ℤ A.obj) : Algebra.Etale S (S ⊗[ℤ] A.obj) := by
  have := hA
  infer_instance

/-- The étale constant lift of `A` into degree `0` of the completed Taylor algebra of a stage:
`a ↦ s(1 ⊗ a)`, with `s` the section of the `0`-th block. -/
@[expose] def stageSection (hA : Algebra.Etale ℤ A.obj) (V : generatingSets A.obj) :
    A.obj →+* (finiteCech (stage A V)).obj ⦋0⦌ :=
  (etaleSection (constantLift_etale A hA) ((stage A V).blocks 0)).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := S) (B := A.obj)).toRingHom

/-- Simplex operators of `finiteCech` on elements (definitional unfolding). -/
theorem finiteCech_map_apply {e : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation e T) {a b : SimplexCategory} (g : a ⟶ b)
    (x : (finiteCech U).obj a) :
    ((finiteCech U).map g).hom x = U.blockMap g.toOrderHom x := rfl

/-- The constant lift is horizontal: both cofaces `⦋0⦌ ⟶ ⦋1⦌` agree on it. -/
theorem stageSection_horizontal (hA : Algebra.Etale ℤ A.obj) (V : generatingSets A.obj) (i j : Fin 2) (x : A.obj) :
    ((finiteCech (stage A V)).map (δ i)).hom (stageSection A hA V x) =
      ((finiteCech (stage A V)).map (δ j)).hom (stageSection A hA V x) := by
  rw [finiteCech_map_apply, finiteCech_map_apply]
  have hi := blockMap_comp_etaleSection (stage A V) (constantLift_etale A hA) (a := 0) (b := 1)
    (δ i).toOrderHom
  have hj := blockMap_comp_etaleSection (stage A V) (constantLift_etale A hA) (a := 0) (b := 1)
    (δ j).toOrderHom
  exact (AlgHom.congr_fun hi _).trans (AlgHom.congr_fun hj _).symm

/-- A degree-`0` element with equal cofaces is a normalized `0`-cocycle. -/
theorem differential_zero_eq_zero (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (x : normalizedTerm D 0) (hx : (D.map (δ 0)).hom x.val = (D.map (δ 1)).hom x.val) :
    differential D 0 x = 0 := by
  apply Subtype.ext
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • (D.map (δ i)).hom.toLinearMap) x.val = 0
  rw [LinearMap.sum_apply, Fin.sum_univ_two]
  simp only [AlgHom.toLinearMap_apply, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_smul, hx]
  rw [LinearMap.neg_apply, AlgHom.toLinearMap_apply, add_neg_cancel]

/-- The étale constant lift into degree `0` of the common cosimplicial algebra, through the
stage `V`. -/
@[expose] def etaleCommonSection (hA : Algebra.Etale ℤ A.obj) (V : generatingSets A.obj) :
    A.obj →+* (common A).obj ⦋0⦌ :=
  ((colimit.ι (stages A) V).app ⦋0⦌).hom.toRingHom.comp (stageSection A hA V)

/-- The colimit injection of a stage commutes with simplex operators on elements. -/
theorem common_map_ι_apply (V : generatingSets A.obj) {a b : SimplexCategory} (g : a ⟶ b)
    (x : ((stages A).obj V).obj a) :
    ((common A).map g).hom (((colimit.ι (stages A) V).app a).hom x) =
      ((colimit.ι (stages A) V).app b).hom ((((stages A).obj V).map g).hom x) := by
  have hn := congrArg (fun φ => φ.hom x) ((colimit.ι (stages A) V).naturality g)
  simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at hn
  exact hn.symm

/-- The étale constant lift is horizontal in the common cosimplicial algebra. -/
theorem etaleCommonSection_horizontal (hA : Algebra.Etale ℤ A.obj) (V : generatingSets A.obj)
    (x : A.obj) :
    ((common A).map (δ 0)).hom (etaleCommonSection A hA V x) =
      ((common A).map (δ 1)).hom (etaleCommonSection A hA V x) := by
  change ((common A).map (δ 0)).hom (((colimit.ι (stages A) V).app ⦋0⦌).hom
      (stageSection A hA V x)) = ((common A).map (δ 1)).hom (((colimit.ι (stages A) V).app ⦋0⦌).hom
      (stageSection A hA V x))
  exact (common_map_ι_apply A V (δ 0) (stageSection A hA V x)).trans
    ((congrArg ((colimit.ι (stages A) V).app ⦋1⦌).hom (stageSection_horizontal A hA V 0 1 x)).trans
      (common_map_ι_apply A V (δ 1) (stageSection A hA V x)).symm)

end Stage

section Cocycle

open _root_.Masullo.ADII.Affine SimplexCategory Limits
open Masullo.Foundations.PrismaticSite

/-- Paper: Complete Definition I.1.6.4.1 and Theorem I.3.5.3.1, pp. 45 and 102. The horizontal
degree-`0` Taylor cocycle of an element `x` of an étale `ℤ`-algebra `E`: the étale constant lift
`s(1 ⊗ x)` in the stage `V`, pushed into the common cosimplicial algebra. -/
@[expose] def etaleZeroCocycle (E : smoothZ.FullSubcategory) (hE : Algebra.Etale ℤ E.obj)
    (V : generatingSets E.obj) (x : E.obj) : PeriodLabels.taylorZeroCocycles E :=
  ⟨⟨etaleCommonSection E hE V x, Submodule.mem_top⟩, by
    rw [PeriodLabels.mem_taylorZeroCocycles_iff]
    exact differential_zero_eq_zero _ _ (etaleCommonSection_horizontal E hE V x)⟩

/-- The underlying degree-`0` element of `etaleZeroCocycle`. -/
theorem etaleZeroCocycle_val (E : smoothZ.FullSubcategory) (hE : Algebra.Etale ℤ E.obj)
    (V : generatingSets E.obj) (x : E.obj) :
    (etaleZeroCocycle E hE V x).val.val = etaleCommonSection E hE V x := rfl

/-- The cocycle of `1` is the unit cocycle. -/
theorem etaleZeroCocycle_one (E : smoothZ.FullSubcategory) (hE : Algebra.Etale ℤ E.obj)
    (V : generatingSets E.obj) :
    etaleZeroCocycle E hE V 1 =
      ⟨PeriodLabels.taylorZeroOne E, PeriodLabels.taylorZeroOne_mem E⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  exact map_one (etaleCommonSection E hE V)

end Cocycle


end Masullo.ADII.EtaleSection

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits SimplexCategory
open Masullo.Foundations.PrismaticSite Masullo.ADII Masullo.ADII.EtaleSection
open _root_.Masullo.ADII.Affine
open AOmega
open scoped TensorProduct Simplicial

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)

section SqAddOne

/-- A ring map carries a square root of `-1` to a square root of `-1`. -/
theorem map_sq_add_one {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {x : A}
    (hx : x ^ 2 + 1 = 0) : f x ^ 2 + 1 = 0 := by
  rw [← map_pow, ← map_one f, ← map_add, hx, map_zero]

end SqAddOne

section HorizontalCocycle

/-- Paper: Complete I.3.5.3.2, p. 104. The Gaussian algebra `ℤ[1/2][i]` is étale over `ℤ`. -/
theorem gaussianAlgebra_etale : Algebra.Etale ℤ Gaussian.algebra.obj := by
  have h1 : (algebraMap ℤ B₂).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (((2 : ℕ+) : ℕ) : ℤ))
  have h2 : (algebraMap B₂ GaussA).Etale := RingHom.etale_algebraMap.mpr gaussian_etale_algebra
  have h : (algebraMap ℤ Gaussian.algebra.obj).Etale := by
    rw [RingHom.ext_int (algebraMap ℤ Gaussian.algebra.obj)
      ((algebraMap B₂ GaussA).comp (algebraMap ℤ B₂))]
    exact RingHom.Etale.stableUnderComposition _ _ h1 h2
  exact RingHom.etale_algebraMap.mp h

open scoped Classical in
/-- The generating set of `ℤ[1/2][i]` formed by the units `2, 1/2, z` of `Gaussian.frame`. -/
@[expose] def gaussianUnitStage : generatingSets Gaussian.algebra.obj :=
  ⟨Gaussian.frame.units.image (fun u => u.val), by
    change Algebra.adjoin ℤ ((Gaussian.frame.units.image (fun u => u.val) : Finset _) :
      Set Gaussian.algebra.obj) = ⊤
    rw [Finset.coe_image]
    exact Gaussian.frame.generate⟩

/-- `z² + 1 = 0` in `ℤ[1/2][i]`. -/
theorem gaussZ_sq : (gaussZ : GaussA) ^ 2 + 1 = 0 := by
  have e := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial B₂))
  rwa [map_add, map_pow, AdjoinRoot.mk_X, map_one] at e

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The horizontal degree-`0`
Taylor cocycle of the Gaussian root `z`: the étale constant lift `s(1 ⊗ z)` in the stage of the
frame units `2, 1/2, z`, pushed into the common cosimplicial algebra. It is a genuine square root
of `-1` (`gaussianZeroZ_sq`), built by formal étaleness and not from `taylorQ`. -/
@[expose] def gaussianZeroZ : PeriodLabels.taylorZeroCocycles Gaussian.algebra :=
  etaleZeroCocycle Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage gaussZ

/-- The Gaussian cocycle squares to `-1` in the common degree-`0` algebra. -/
theorem gaussianZeroZ_sq :
    gaussianZeroZ.val.val ^ 2 + 1 = 0 := by
  exact map_sq_add_one _ gaussZ_sq

end HorizontalCocycle

section ToricCocycle

local notation "kU" => Gaussian.frame.units.card
local notation "Stg" => _root_.Masullo.ADII.Affine.stage
local notation "Stgs" => _root_.Masullo.ADII.Affine.stages
local notation "fib" => _root_.Masullo.ADII.Affine.fiberEquiv Gaussian.algebra

/-- Every element of the unit stage is a frame unit. -/
theorem gaussianUnitStage_mem (w : Fin gaussianUnitStage.val.card) :
    ∃ u ∈ Gaussian.frame.units, u.val = (gaussianUnitStage.val.equivFin.symm w).val := by
  classical
  have hw := (gaussianUnitStage.val.equivFin.symm w).property
  change (gaussianUnitStage.val.equivFin.symm w).val ∈
    Gaussian.frame.units.image (fun u => u.val) at hw
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hw
  exact ⟨u, hu, he⟩

/-- The index of the frame unit at a label of the unit stage. -/
@[expose] def gaussianUnitIndex (w : Fin gaussianUnitStage.val.card) : Fin kU :=
  Gaussian.frame.units.equivFin
    ⟨(gaussianUnitStage_mem w).choose, (gaussianUnitStage_mem w).choose_spec.1⟩

/-- The frame unit indexed by `gaussianUnitIndex` is the label of the unit stage. -/
theorem gaussianUnitIndex_val (w : Fin gaussianUnitStage.val.card) :
    (Gaussian.frame.units.equivFin.symm (gaussianUnitIndex w)).val.val =
      (gaussianUnitStage.val.equivFin.symm w).val := by
  rw [gaussianUnitIndex, Equiv.symm_apply_apply]
  exact (gaussianUnitStage_mem w).choose_spec.2

/-- The special-fibre labels of `gaussianToric`. -/
@[expose] def gaussianToricLabel (j : Fin (kU + gaussianBaseBasis.l)) : Gaussian.algebra.obj :=
  gaussianBaseEquiv (Ideal.Quotient.mk _ (gaussianToric.ε (MvPolynomial.X j)))

/-- The first labels of `gaussianToric` are the frame units. -/
theorem gaussianToricLabel_castAdd (i : Fin kU) :
    gaussianToricLabel (Fin.castAdd gaussianBaseBasis.l i) =
      (Gaussian.frame.units.equivFin.symm i).val.val :=
  gaussianPeriodBasis_label i

/-- The special-fibre labels of a stage of `ℤ[1/2][i]` are its generators. -/
theorem stage_label_gaussian (V : generatingSets Gaussian.algebra.obj) (i : Fin V.val.card) :
    fib (Ideal.Quotient.mk _ ((Stg Gaussian.algebra V).ε (MvPolynomial.X i))) =
      (V.val.equivFin.symm i).val :=
  _root_.Masullo.ADII.Affine.stage_label Gaussian.algebra V i

/-- The labels of the unit stage are carried to the frame-unit labels of `gaussianToric`. -/
theorem gaussianUnitSubst_labels (w : Fin gaussianUnitStage.val.card) :
    (gaussianBaseEquiv.symm.toRingHom.comp (fib).toRingHom)
        (Ideal.Quotient.mk _ ((Stg Gaussian.algebra gaussianUnitStage).ε (MvPolynomial.X w))) =
      Ideal.Quotient.mk _ (gaussianToric.ε
        (MvPolynomial.X (Fin.castAdd gaussianBaseBasis.l (gaussianUnitIndex w)))) := by
  apply gaussianBaseEquiv.injective
  change gaussianBaseEquiv (gaussianBaseEquiv.symm (fib (Ideal.Quotient.mk _
    ((Stg Gaussian.algebra gaussianUnitStage).ε (MvPolynomial.X w))))) = gaussianToricLabel _
  rw [RingEquiv.apply_symm_apply, gaussianToricLabel_castAdd, gaussianUnitIndex_val]
  exact stage_label_gaussian gaussianUnitStage w

/-- The substitution from the unit stage into `gaussianToric`: the label `u` goes to the first
label of `gaussianToric` carrying the frame unit `u`. -/
@[expose] def gaussianUnitSubst : finiteCech (Stg Gaussian.algebra gaussianUnitStage) ⟶
    finiteCech gaussianToric :=
  substitution (Stg Gaussian.algebra gaussianUnitStage) gaussianToric
    (gaussianBaseEquiv.symm.toRingHom.comp (fib).toRingHom)
    (fun w => Fin.castAdd gaussianBaseBasis.l (gaussianUnitIndex w)) gaussianUnitSubst_labels

open scoped Classical in
/-- The unit stage enlarged by all labels of `gaussianToric`. -/
@[expose] def gaussianToricStage : generatingSets Gaussian.algebra.obj :=
  ⟨gaussianUnitStage.val ∪ Finset.univ.image gaussianToricLabel, by
    have h₀ : Algebra.adjoin ℤ (gaussianUnitStage.val : Set Gaussian.algebra.obj) = ⊤ :=
      gaussianUnitStage.property
    refine eq_top_iff.mpr (h₀.symm.le.trans (Algebra.adjoin_mono ?_))
    exact Finset.coe_subset.mpr Finset.subset_union_left⟩

/-- The unit stage is contained in the enlarged toric stage. -/
theorem gaussianToricStage_le : gaussianUnitStage ≤ gaussianToricStage := by
  classical
  exact Finset.subset_union_left

/-- Every label of `gaussianToric` lies in the enlarged toric stage. -/
theorem gaussianToricLabel_mem (j : Fin (kU + gaussianBaseBasis.l)) :
    gaussianToricLabel j ∈ gaussianToricStage.val := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The label map from `gaussianToric` to the enlarged stage. -/
@[expose] def gaussianToricStageLabel (j : Fin (kU + gaussianBaseBasis.l)) :
    Fin gaussianToricStage.val.card :=
  gaussianToricStage.val.equivFin ⟨gaussianToricLabel j, gaussianToricLabel_mem j⟩

/-- The labels of `gaussianToric` are carried to the matching labels of the enlarged stage. -/
theorem gaussianToricStageLabel_spec (j : Fin (kU + gaussianBaseBasis.l)) :
    ((fib).symm.toRingHom.comp ((𝟙 Gaussian.algebra : Gaussian.algebra ⟶ Gaussian.algebra).hom.hom.comp
        gaussianBaseEquiv.toRingHom))
        (Ideal.Quotient.mk _ (gaussianToric.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ ((Stg Gaussian.algebra gaussianToricStage).ε
        (MvPolynomial.X (gaussianToricStageLabel j))) := by
  apply (fib).injective
  change fib ((fib).symm (gaussianToricLabel j)) = _
  rw [RingEquiv.apply_symm_apply, stage_label_gaussian, gaussianToricStageLabel,
    Equiv.symm_apply_apply]

/-- The substitution from `gaussianToric` into the enlarged stage. -/
@[expose] def gaussianToricStageSubst : finiteCech gaussianToric ⟶
    finiteCech (Stg Gaussian.algebra gaussianToricStage) :=
  substitution gaussianToric (Stg Gaussian.algebra gaussianToricStage) _ gaussianToricStageLabel
    gaussianToricStageLabel_spec

/-- `liftMap` of `gaussianToric` through the enlarged stage. -/
theorem gaussianToric_liftMap :
    liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv =
      gaussianToricStageSubst ≫ colimit.ι (Stgs Gaussian.algebra) gaussianToricStage := by
  have h := Hab.TaylorNatural.liftMap_naturality (𝟙 Gaussian.algebra) gaussianToric
    (Stg Gaussian.algebra gaussianToricStage) gaussianBaseEquiv fib gaussianToricStageLabel
    gaussianToricStageLabel_spec
  exact (Category.comp_id _).symm.trans ((congrArg (liftMap gaussianToric Gaussian.algebra
    gaussianBaseEquiv ≫ ·) (commonMap_id Gaussian.algebra).symm).trans (h.trans
      (congrArg (gaussianToricStageSubst ≫ ·)
        (Hab.TaylorNatural.liftMap_stage Gaussian.algebra gaussianToricStage))))

/-- The unit-stage substitution followed by the substitution into the enlarged stage is the
stage inclusion. -/
theorem gaussianUnitSubst_comp_stageSubst :
    gaussianUnitSubst ≫ gaussianToricStageSubst =
      stageMap (𝟙 Gaussian.algebra) gaussianUnitStage gaussianToricStage
        (fun _ hx => gaussianToricStage_le hx) := by
  refine substitution_comp_of_labels _ _ _ _ _ _ _ _ _ _ _
    (labelMap_eval (𝟙 Gaussian.algebra) gaussianUnitStage gaussianToricStage
      (fun _ hx => gaussianToricStage_le hx)) ?_
  intro w
  change gaussianToricStage.val.equivFin ⟨gaussianToricLabel _, _⟩ =
    gaussianToricStage.val.equivFin ⟨(gaussianUnitStage.val.equivFin.symm w).val, _⟩
  congr 2
  rw [gaussianToricLabel_castAdd, gaussianUnitIndex_val]

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The unit-stage substitution followed by the lift
comparison of `gaussianToric` is the colimit inclusion of the unit stage. -/
theorem gaussianUnitSubst_liftMap :
    gaussianUnitSubst ≫ liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv =
      colimit.ι (Stgs Gaussian.algebra) gaussianUnitStage := by
  rw [gaussianToric_liftMap]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [gaussianUnitSubst_comp_stageSubst]
  exact colimit.w (Stgs Gaussian.algebra) (homOfLE gaussianToricStage_le)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The horizontal Gaussian root
in degree `0` of the completed Taylor algebra of `gaussianToric` (the presentation of
`gaussianPeriodBasis`): the étale constant lift of `z` on the unit stage, substituted into
`gaussianToric`. -/
@[expose] def gaussianToricZ : (finiteCech gaussianToric).obj ⦋0⦌ :=
  (gaussianUnitSubst.app ⦋0⦌).hom
    (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage gaussZ)

/-- The Gaussian toric root squares to `-1`. -/
theorem gaussianToricZ_sq : gaussianToricZ ^ 2 + 1 = 0 :=
  map_sq_add_one ((gaussianUnitSubst.app ⦋0⦌).hom.toRingHom.comp
    (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage)) gaussZ_sq

/-- The Gaussian toric root is horizontal: its two cofaces agree. -/
theorem gaussianToricZ_horizontal :
    ((finiteCech gaussianToric).map (δ 0)).hom gaussianToricZ =
      ((finiteCech gaussianToric).map (δ 1)).hom gaussianToricZ := by
  have hn (i : Fin 2) : ((finiteCech gaussianToric).map (δ i)).hom gaussianToricZ =
      (gaussianUnitSubst.app ⦋1⦌).hom (((finiteCech (Stg Gaussian.algebra gaussianUnitStage)).map
        (δ i)).hom (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage
          gaussZ)) := by
    have h := congrArg (fun φ => φ.hom (EtaleSection.stageSection Gaussian.algebra gaussianAlgebra_etale
      gaussianUnitStage gaussZ)) (gaussianUnitSubst.naturality (δ i))
    simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at h
    exact h.symm
  exact (hn 0).trans ((congrArg (gaussianUnitSubst.app ⦋1⦌).hom
    (EtaleSection.stageSection_horizontal Gaussian.algebra gaussianAlgebra_etale gaussianUnitStage 0 1
      gaussZ)).trans (hn 1).symm)

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The lift comparison of `gaussianToric` carries the
toric Gaussian root to the Gaussian Taylor cocycle `gaussianZeroZ`. -/
theorem liftMap_gaussianToricZ :
    ((liftMap gaussianToric Gaussian.algebra gaussianBaseEquiv).app ⦋0⦌).hom gaussianToricZ =
      gaussianZeroZ.val.val := by
  have h := congrArg (fun φ => (φ.app ⦋0⦌).hom (EtaleSection.stageSection Gaussian.algebra
    gaussianAlgebra_etale gaussianUnitStage gaussZ)) gaussianUnitSubst_liftMap
  simp only [NatTrans.comp_app, CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply] at h
  exact h

end ToricCocycle

section Paste

/-- Abstract pasting for derived classes of cocycles. -/
private theorem class_paste {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {T : D} {X Y Z W : C}
    (s : T ⟶ G.obj X) (a : X ⟶ Y) (c : Y ⟶ Z) (n : Z ⟶ W) {c' : Y ⟶ W}
    (h : c ≫ n = c') : (s ≫ G.map (a ≫ c)) ≫ G.map n = s ≫ G.map (a ≫ c') := by
  rw [← h, Category.assoc, ← G.map_comp, Category.assoc]

end Paste

section ToricClass

attribute [local instance] HasDerivedCategory.standard

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] (U : ToricPresentation k T)

/-- The cochain map `Ŝ[0] ⟶ normalize (finiteCech U)` sending `1` to a horizontal degree-`0`
element `x`. -/
@[expose] def toricZeroChain (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (δ 0)).hom x = ((finiteCech U).map (δ 1)).hom x) :
    (CochainComplex.single₀ (ModuleCat.{0} Sh)).obj (ModuleCat.of Sh Sh) ⟶
      normalize (finiteCech U) :=
  (CochainComplex.fromSingle₀Equiv _ (ModuleCat.of Sh Sh)).symm
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton Sh (normalizedTerm (finiteCech U) 0)
      ⟨x, Submodule.mem_top⟩), by
      rw [PeriodLabels.affineNormalize_d_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change differential (finiteCech U) 0 ((1 : Sh) • ⟨x, Submodule.mem_top⟩) = 0
      rw [one_smul]
      exact EtaleSection.differential_zero_eq_zero _ _ hx⟩

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The derived degree-`0` class
`Ŝ[0] ⟶ normalize (finiteCech U)` of a horizontal degree-`0` element. -/
@[expose] def toricZeroClass (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (δ 0)).hom x = ((finiteCech U).map (δ 1)).hom x) :
    CoherentChange.unitSingle Sh ⟶ (Qh).obj (normalize (finiteCech U)) :=
  (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).hom.app (ModuleCat.of Sh Sh) ≫
    DerivedCategory.Q.map ((HomologicalComplex.extendSingleIso emb (ModuleCat.of Sh Sh) 0 0
      rfl).inv ≫ HomologicalComplex.extendMap (toricZeroChain U x hx) emb)

/-- The toric chain followed by the normalized lift comparison is the Taylor chain of the image
cocycle. -/
theorem toricZeroChain_liftMap (A : smoothZ.FullSubcategory)
    (φ : (T ⧸ Ideal.span {algebraMap (Polynomial ℤ) T h}) ≃+* A.obj)
    (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (δ 0)).hom x = ((finiteCech U).map (δ 1)).hom x)
    (y : PeriodLabels.taylorZeroCocycles A) (hy : ((liftMap U A φ).app ⦋0⦌).hom x = y.val.val) :
    toricZeroChain U x hx ≫ normalizeMap (liftMap U A φ) =
      PeriodLabels.taylorCocycleChain A y := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, PeriodLabels.taylorCocycleChain_f_zero]
  erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  apply Subtype.ext
  change (((normalizeMap (liftMap U A φ)).f 0).hom
    (LinearMap.toSpanSingleton Sh _ ⟨x, Submodule.mem_top⟩ 1)).val =
      (LinearMap.toSpanSingleton Sh _ y.val 1).val
  erw [LinearMap.toSpanSingleton_apply_one, LinearMap.toSpanSingleton_apply_one,
    normalizeMap_apply_val]
  exact hy

/-- Paper: Complete Lemma I.1.6.4.2 and Theorem I.3.5.3.1, pp. 45 and 102. If the lift
comparison carries a horizontal toric element `x` to the Taylor cocycle `y`, the derived class of
`y` is the class of `x` followed by the lift isomorphism `liftIso` (the isomorphism inverted
inside `commonPeriodComparison`). -/
theorem taylorCocycleClass_eq_toricZeroClass (A : smoothZ.FullSubcategory)
    (φ : (T ⧸ Ideal.span {algebraMap (Polynomial ℤ) T h}) ≃+* A.obj)
    (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (δ 0)).hom x = ((finiteCech U).map (δ 1)).hom x)
    (y : PeriodLabels.taylorZeroCocycles A) (hy : ((liftMap U A φ).app ⦋0⦌).hom x = y.val.val) :
    PeriodLabels.taylorCocycleClass A y =
      toricZeroClass U x hx ≫ (Hab.TaylorNatural.liftIso U A φ).hom := by
  refine Eq.trans ?_ (congrArg (toricZeroClass U x hx ≫ ·)
    (Hab.TaylorNatural.liftIso_hom U A φ)).symm
  exact (class_paste (DerivedCategory.Q) _ _ _ _
    ((HomologicalComplex.extendMap_comp _ _ _).symm.trans
      (congrArg (fun c => HomologicalComplex.extendMap c emb)
        (toricZeroChain_liftMap U A φ x hx y hy)))).symm

/-- The unit is horizontal in every completed Taylor algebra. -/
theorem one_horizontal :
    ((finiteCech U).map (δ 0)).hom (1 : (finiteCech U).obj ⦋0⦌) =
      ((finiteCech U).map (δ 1)).hom (1 : (finiteCech U).obj ⦋0⦌) := by
  rw [map_one, map_one]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The derived class of the
Gaussian Taylor cocycle `gaussianZeroZ` is the class of the toric Gaussian root `gaussianToricZ`
followed by `liftIso` of `gaussianToric`. -/
theorem taylorCocycleClass_gaussianZeroZ :
    PeriodLabels.taylorCocycleClass Gaussian.algebra gaussianZeroZ =
      toricZeroClass gaussianToric gaussianToricZ gaussianToricZ_horizontal ≫
        (Hab.TaylorNatural.liftIso gaussianToric Gaussian.algebra gaussianBaseEquiv).hom :=
  taylorCocycleClass_eq_toricZeroClass gaussianToric Gaussian.algebra gaussianBaseEquiv _ _ _
    liftMap_gaussianToricZ

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; I.3.5.3.2 c5, p. 104. The derived class of the
unit Taylor cocycle is the class of `1` on `gaussianToric` followed by `liftIso`. -/
theorem taylorCocycleClass_gaussianOne :
    PeriodLabels.taylorCocycleClass Gaussian.algebra
        ⟨PeriodLabels.taylorZeroOne Gaussian.algebra,
          PeriodLabels.taylorZeroOne_mem Gaussian.algebra⟩ =
      toricZeroClass gaussianToric 1 (one_horizontal gaussianToric) ≫
        (Hab.TaylorNatural.liftIso gaussianToric Gaussian.algebra gaussianBaseEquiv).hom :=
  taylorCocycleClass_eq_toricZeroClass gaussianToric Gaussian.algebra gaussianBaseEquiv _ _ _
    (map_one _)

end ToricClass

section PeriodCancel

open Masullo.ADII.Scholze ToricNerve

attribute [local instance] HasDerivedCategory.standard

/-- Abstract pasting: a section followed by an inverse cancels through a natural unit. -/
private theorem cancel_paste {𝒞 : Type*} [Category* 𝒞] {A P X Y Y' X' Z : 𝒞} (u : A ⟶ P) (a : P ⟶ X)
    (b : X ⟶ Y) (b' : Y ⟶ X) (ηY : Y ⟶ Y') (ηX : X ⟶ X') (m : Y' ⟶ X') (f : X' ⟶ Z)
    (hab : b ≫ b' = 𝟙 X) (hη : ηY ≫ m = b' ≫ ηX) :
    (u ≫ (a ≫ b) ≫ ηY) ≫ m ≫ f = u ≫ a ≫ ηX ≫ f := by
  simp only [Category.assoc]
  rw [reassoc_of% hη, reassoc_of% hab]

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

local instance horizontalCocycleNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance horizontalCocycleComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] {U : ToricPresentation k T}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, lines 7921–7950. If the lift comparison of `U`
carries a horizontal toric element `x` to the Taylor cocycle `y`, then the degree-`0` morphism of
`y` followed by `commonPeriodComparison` is the toric class of `x` pushed through the unit
comparison, derived extension of scalars, completion unit and `finitePeriodComparison`: the
`liftIso` inverted inside `commonPeriodComparison` cancels. -/
theorem taylorDegZeroMorph_commonPeriodComparison (q : Equations U)
    (A : smoothZ.FullSubcategory) (φ : (T ⧸ Ideal.span {algebraMap (Polynomial ℤ) T h}) ≃+* A.obj)
    (x : (finiteCech U).obj ⦋0⦌)
    (hx : ((finiteCech U).map (δ 0)).hom x = ((finiteCech U).map (δ 1)).hom x)
    (y : PeriodLabels.taylorZeroCocycles A) (hy : ((liftMap U A φ).app ⦋0⦌).hom x = y.val.val) :
    PeriodLabels.taylorDegZeroMorph c A y ≫
        (commonPeriodComparison p c.C c.ε q c.roots A φ).hom =
      PeriodLabels.taylorUnitExtension c ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} PB).functor.map
          (toricZeroClass U x hx) ≫
        (DerivedCompletion.derivedCompletionUnit W PJ).app _ ≫
        (finitePeriodComparison p c.C c.ε q c.roots).hom := by
  have hcl := taylorCocycleClass_eq_toricZeroClass U A φ x hx y hy
  let G := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} PB).functor
  let L := Hab.TaylorNatural.liftIso U A φ
  refine (congrArg (PeriodLabels.taylorDegZeroMorph c A y ≫ ·)
    (commonPeriodComparison_hom p c.C c.ε q c.roots A φ)).trans ?_
  have h1 : PeriodLabels.taylorDegZeroMorph c A y =
      PeriodLabels.taylorUnitExtension c ≫ (G.map (toricZeroClass U x hx) ≫ G.map L.hom) ≫
        (DerivedCompletion.derivedCompletionUnit W PJ).app _ :=
    congrArg (fun t => PeriodLabels.taylorUnitExtension c ≫ t ≫
        (DerivedCompletion.derivedCompletionUnit W PJ).app _)
      ((congrArg G.map hcl).trans (G.map_comp _ _))
  refine (congrArg (· ≫ _) h1).trans ?_
  exact cancel_paste _ _ _ (G.map L.inv) _ _ _ _
    ((G.map_comp _ _).symm.trans ((congrArg G.map L.hom_inv_id).trans (G.map_id _)))
    ((DerivedCompletion.derivedCompletionUnit W PJ).naturality (G.map L.inv)).symm

end PeriodCancel

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
