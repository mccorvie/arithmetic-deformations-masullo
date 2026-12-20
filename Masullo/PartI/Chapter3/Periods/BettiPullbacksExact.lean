module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact
public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Subfunctor.Basic
import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Imports

/-!
# Pullbacks and compatible Betti comparisons

Complete, Theorem I.3.5.3.2 and Proposition I.3.5.3.3(3), pp. 103–105.
We take cohomology of the completed structure sheaf before inverting `h`.
All morphisms are over `B = ℤ[1/N]`. The two comparisons for a single arrow may
be chosen independently, whereas a diagram has one comparison per object.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u v

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {X Y Z : Over Base(N)}

/-! ### Pullback before localization -/

section Linearity

open PowerSeries
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

/-- An additive map commuting with the parameter commutes with every power series
when the recurrence defining the action has unique solutions in the target. -/
private theorem bpb347_linear {M P : Type} [AddCommGroup M] [AddCommGroup P]
    [Module D(N) M] [Module D(N) P] (f : M →+ P)
    (hc : Function.Injective (fun a : ℕ → P => fun n => a n - (PowerSeries.X : D(N)) • a (n + 1)))
    (hf : ∀ x, f ((PowerSeries.X : D(N)) • x) = (PowerSeries.X : D(N)) • f x)
    (r : D(N)) (x : M) : f (r • x) = r • f x := by
  have hC (b : B(N)) : f (C b • x) = C b • f x := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (N : ℤ) b
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)).pow n
    apply (hu.map (C : B(N) →+* D(N))).smul_left_cancel.mp
    have hh (z : M) : f (C (algebraMap ℤ B(N) N ^ n) • z) =
        C (algebraMap ℤ B(N) N ^ n) • f z := by
      rw [map_pow, map_natCast (algebraMap ℤ B(N)), map_natCast, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [← hh, ← mul_smul, ← mul_smul, ← map_mul, mul_comm, ha, eq_intCast (algebraMap ℤ B(N)),
      map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  let shift (t : D(N)) := PowerSeries.mk fun n => coeff (n + 1) t
  let a (n : ℕ) := shift^[n] r
  have e : (fun n => f (a n • x)) = fun n => a n • f x := by
    apply hc
    funext n
    have ha : a n - PowerSeries.X * a (n + 1) = C (constantCoeff (a n)) := by
      rw [show a (n + 1) = shift (a n) from Function.iterate_succ_apply' shift n r]
      exact sub_eq_iff_eq_add'.mpr (eq_X_mul_shift_add_const (a n))
    dsimp only
    rw [← hf, ← mul_smul, ← mul_smul, ← map_sub, ← sub_smul, ← sub_smul, ha, hC]
  exact congrFun e 0

private theorem bpb347_X (s : Smooth X.hom) (i : ℤ) (x : cohomologyD X.hom s i) :
    (PowerSeries.X : D(N)) • x = H • (show cohomologyHabiro X.hom s i from x) := by
  have hX : habiroToD N H = PowerSeries.X := by
    rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]
  rw [← hX]
  exact habiroToD_smul _ s i H x

private theorem bpb347_recurrence (s : Smooth X.hom) (i : ℤ) :
    Function.Injective (fun a : ℕ → cohomologyD X.hom s i =>
      fun n => a n - (PowerSeries.X : D(N)) • a (n + 1)) := by
  let K := DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme X.hom s))
  have : IsIso (oneSubSmulShift K H) :=
    (completedSiteCohomology_isCompletion (smoothScheme X.hom s)).1
  have hi := ((isIso_oneSubSmulShift_moduleCat_iff _ H).mp
    ((isIso_homology_map_oneSubSmulShift_iff Habiro K H i).mp inferInstance)).1
  intro a b e
  apply hi
  funext n
  have h' := congrFun e n
  dsimp only at h'
  rw [bpb347_X s i, bpb347_X s i] at h'
  exact h'

end Linearity

section Pullbacks

open PairedSite

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The integral pullback on
`Hⁱ(C)` is induced by the pullback on the completed structure sheaf. -/
def qPullback (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    cohomologyD Y.hom t i →ₗ[D(N)] cohomologyD X.hom s i :=
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  let p : cohomologyHabiro Y.hom t i →ₗ[Habiro] cohomologyHabiro X.hom s i :=
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map (completedPullback a)).hom
  { toFun := p
    map_add' := p.map_add
    map_smul' := bpb347_linear (N := N) (M := cohomologyD Y.hom t i)
      (P := cohomologyD X.hom s i) p.toAddMonoidHom
      (bpb347_recurrence s i) (fun x => by
        rw [bpb347_X t i, bpb347_X s i]
        exact p.map_smul _ _) }

/-- On the underlying group this is exactly the cohomology map of the paired sites. -/
theorem qPullback_apply (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (x : cohomologyD Y.hom t i) :
    qPullback s t i f x =
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map (completedPullback
        (ObjectProperty.homMk f.left : smoothScheme X.hom s ⟶ smoothScheme Y.hom t))).hom x := by rfl

/-- The identity induces the identity before inverting `h`. -/
theorem qPullback_id (s : Smooth X.hom) (i : ℤ) : qPullback s s i (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map
    (completedPullback (𝟙 (smoothScheme X.hom s)))).hom x = x
  rw [completedPullback_id, CategoryTheory.Functor.map_id]
  rfl

/-- Pullback on completed cohomology is contravariant. -/
theorem qPullback_comp (s : Smooth X.hom) (t : Smooth Y.hom) (v : Smooth Z.hom) (i : ℤ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    qPullback s v i (f ≫ g) = qPullback s t i f ∘ₗ qPullback t v i g := by
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  let b : smoothScheme Y.hom t ⟶ smoothScheme Z.hom v := ObjectProperty.homMk g.left
  apply LinearMap.ext
  intro x
  change ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map
    (completedPullback (a ≫ b))).hom x = _
  rw [completedPullback_comp, CategoryTheory.Functor.map_comp]
  rfl

end Pullbacks

/-! ### Continuity in the classical chart topology -/

section Charts

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "loc(" r ")" => CommRingCat.of (Localization.Away r)
local notation "away(" A ", " r ")" =>
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))

variable {A : CommRingCat.{0}} {W : Scheme.{0}}

/-- A principal neighborhood of any complex point maps into an affine open of the target. -/
private theorem bpb347_chart (a : Spec A ⟶ W) (x : pt ⟶ Spec A) :
    ∃ (R : CommRingCat.{0}) (j : Spec R ⟶ W) (_ : IsOpenImmersion j)
      (r : A), (Scheme.Spec.preimage x).unop.hom r ≠ 0 ∧
      ∃ d : Spec loc(r) ⟶ Spec R, d ≫ j = away(A, r) ≫ a := by
  let y : PrimeSpectrum A := PrimeSpectrum.comap (Scheme.Spec.preimage x).unop.hom
    (⟨⊥, inferInstance⟩ : PrimeSpectrum ℂ)
  let U := W.affineCover
  let k := U.idx (a y)
  let j := U.f k
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (U.f k))
  have hy : y ∈ a ⁻¹ᵁ j.opensRange := U.covers (a y)
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    ((a ⁻¹ᵁ j.opensRange).isOpen.mem_nhds hy)
  have hi : Set.range ⇑(away(A, r) ≫ a) ⊆ Set.range ⇑j := by
    rintro _ ⟨z, rfl⟩
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨z, rfl⟩
  have hl := IsOpenImmersion.lift_fac j (away(A, r) ≫ a) hi
  exact ⟨_, j, hj, r, hr, _, hl⟩

/-- Evaluation on a principal open is continuous, since the denominator is nonzero there. -/
private theorem bpb347_eval {T : Type} [TopologicalSpace T] (r : A)
    (e : T → (A →+* ℂ)) (he : ∀ t, IsUnit (e t r)) (hc : ∀ a, Continuous fun t => e t a)
    (z : Localization.Away r) :
    Continuous fun t => IsLocalization.Away.lift r (he t) z := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r z
  refine ((hc a).div ((hc r).pow n) (fun t => pow_ne_zero _ (he t).ne_zero)).congr ?_
  intro t
  apply (div_eq_iff (pow_ne_zero n (he t).ne_zero)).mpr
  have h := congrArg (IsLocalization.Away.lift (S := Localization.Away r) r (he t)) ha
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  exact h.symm

/-- A continuous family in affine coordinates stays continuous in the chart topology. -/
private theorem bpb347_intoChart {T : Type} [TopologicalSpace T] (g : W ⟶ pt)
    (j : Spec A ⟶ W) [hj : IsOpenImmersion j] (u : T → (pt ⟶ Spec A))
    (hu : ∀ t, (u t ≫ j) ≫ g = 𝟙 pt)
    (hc : ∀ a : A, Continuous fun t => (Scheme.Spec.preimage (u t)).unop.hom a) :
    @Continuous _ _ _ (complexPointTopology g)
      (fun t => (⟨u t ≫ j, hu t⟩ : ComplexPointSet g)) := by
  let β := (Scheme.Spec.preimage (j ≫ g)).unop
  have hβ : j ≫ g = Spec.map β := (Scheme.Spec.map_preimage (j ≫ g)).symm
  let v (t : T) : ComplexPointSet (Spec.map β) :=
    ⟨u t, by rw [← hβ, ← Category.assoc, hu]⟩
  have hv : @Continuous T _ _ (TopologicalSpace.induced (affineComplexEval β) Pi.topologicalSpace)
      v := continuous_induced_rng.mpr (continuous_pi hc)
  let := TopologicalSpace.induced (affineComplexEval β) Pi.topologicalSpace
  let := complexPointTopology g
  let w (p : ComplexPointSet (Spec.map β)) : ComplexPointSet g :=
    ⟨p.1 ≫ j, by rw [Category.assoc, hβ, p.2]⟩
  have hw : Continuous w := continuous_iff_coinduced_le.mpr
    (le_iSup_of_le A (le_iSup_of_le β (le_iSup_of_le j
      (le_iSup_of_le hβ (le_iSup_of_le hj le_rfl)))))
  exact hw.comp hv

/-- On the part of the source where `r` does not vanish, lift each point to the
principal open and apply the morphism there. -/
private theorem bpb347_local {T : Type} [TopologicalSpace T] (g : W ⟶ pt)
    (a : Spec A ⟶ W) (r : A) (R : CommRingCat.{0}) (j : Spec R ⟶ W) [IsOpenImmersion j]
    (d : Spec loc(r) ⟶ Spec R) (hd : d ≫ j = away(A, r) ≫ a)
    (u : T → (pt ⟶ Spec A)) (hu : ∀ t, (u t ≫ a) ≫ g = 𝟙 pt)
    (hr : ∀ t, (Scheme.Spec.preimage (u t)).unop.hom r ≠ 0)
    (hc : ∀ b : A, Continuous fun t => (Scheme.Spec.preimage (u t)).unop.hom b) :
    @Continuous _ _ _ (complexPointTopology g)
      (fun t => (⟨u t ≫ a, hu t⟩ : ComplexPointSet g)) := by
  let e (t : T) := (Scheme.Spec.preimage (u t)).unop.hom
  have he (t : T) : IsUnit (e t r) := isUnit_iff_ne_zero.mpr (hr t)
  let p (t : T) : pt ⟶ Spec loc(r) :=
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift r (he t)))
  have hp (t : T) : p t ≫ away(A, r) = u t := by
    dsimp only [p]
    rw [← Spec.map_comp]
    refine Eq.trans ?_ (Scheme.Spec.map_preimage (u t))
    exact congrArg (Spec.map (R := A) (S := CommRingCat.of ℂ))
      (CommRingCat.hom_ext (IsLocalization.Away.lift_comp r (he t)) :
        _ = (Scheme.Spec.preimage (u t)).unop)
  have hw (t : T) : (p t ≫ d) ≫ j = u t ≫ a := by
    rw [Category.assoc, hd, ← Category.assoc, hp]
  have hp' (t : T) : Scheme.Spec.preimage (p t) =
      (CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away r) r (he t))).op :=
    Scheme.Spec.preimage_map _
  let := complexPointTopology g
  have h := bpb347_intoChart g j (fun t => p t ≫ d)
    (fun t => by rw [hw, hu]) (fun b => by
      simp only [CategoryTheory.Functor.preimage_comp, hp']
      exact bpb347_eval r e he hc ((Scheme.Spec.preimage d).unop.hom b))
  exact h.congr fun t => Subtype.ext (hw t)

/-- Postcomposition on complex points is continuous for arbitrary scheme morphisms. -/
private theorem bpb347_continuous {V : Scheme.{0}} {f : V ⟶ pt} {g : W ⟶ pt}
    (m : V ⟶ W) (hm : m ≫ g = f) :
    @Continuous _ _ (complexPointTopology f) (complexPointTopology g)
      (fun x => (⟨x.val ≫ m, by rw [Category.assoc, hm, x.property]⟩ : ComplexPointSet g)) := by
  refine continuous_iSup_dom.mpr fun A => continuous_iSup_dom.mpr fun α =>
    continuous_iSup_dom.mpr fun j => continuous_iSup_dom.mpr fun hj =>
    continuous_iSup_dom.mpr fun _ => continuous_coinduced_dom.mpr ?_
  let := TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace
  let := complexPointTopology g
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨R, k, hk, r, hr, d, hd⟩ := bpb347_chart (j ≫ m) x.val
  have hc (b : A) : Continuous fun y => affineComplexEval α y b :=
    (continuous_apply b).comp (continuous_induced_dom (f := affineComplexEval α))
  let S := {y | affineComplexEval α y r ≠ 0}
  have hs : IsOpen S := isOpen_ne_fun (hc r) continuous_const
  apply (continuousWithinAt_iff_continuousAt (hs.mem_nhds (show x ∈ S from hr))).mp
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ (show x ∈ S from hr)).mpr
  have he (y : S) : (y.val.val ≫ j ≫ m) ≫ g = 𝟙 pt := by
    rw [Category.assoc, Category.assoc, hm, hj, y.val.property]
  have h := bpb347_local g (j ≫ m) r R k d hd (fun y : S => y.val.val) he
    (fun y => y.property) (fun b => (hc b).comp continuous_subtypeVal)
  exact (h.congr fun y => Subtype.ext (Category.assoc y.val.val j m).symm).continuousAt

end Charts

section Betti

local notation "bc(" N ")" => Over.pullback (Spec.map (CommRingCat.ofHom (bettiToComplex N)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The map of complex points
induced by the base change of the morphism to `ℂ`. -/
def complexPointsMap (f : X ⟶ Y) : complexPoints X.hom ⟶ complexPoints Y.hom :=
  letI bpb347_sourceTopology := complexPointTopology ((bc(N)).obj X).hom
  letI bpb347_targetTopology := complexPointTopology ((bc(N)).obj Y).hom
  @TopCat.ofHom _ _ bpb347_sourceTopology bpb347_targetTopology
    ⟨_, bpb347_continuous _ (Over.w ((bc(N)).map f))⟩

/-- Evaluation on a point is postcomposition by the base-changed morphism. -/
theorem complexPointsMap_apply (f : X ⟶ Y) (x : complexPoints X.hom) :
    (complexPointsMap f x).val = x.val ≫ ((bc(N)).map f).left := by rfl

theorem complexPointsMap_id : complexPointsMap (𝟙 X) = 𝟙 _ := by
  refine TopCat.ext fun x => Subtype.ext ?_
  rw [complexPointsMap_apply, CategoryTheory.Functor.map_id, Over.id_left]
  exact Category.comp_id _

theorem complexPointsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    complexPointsMap (f ≫ g) = complexPointsMap f ≫ complexPointsMap g := by
  refine TopCat.ext fun x => Subtype.ext ?_
  change (complexPointsMap (f ≫ g) x).val = (complexPointsMap g (complexPointsMap f x)).val
  rw [complexPointsMap_apply, complexPointsMap_apply, complexPointsMap_apply,
    CategoryTheory.Functor.map_comp, Over.comp_left, Category.assoc]

local notation "Sing" => CategoryTheory.Functor.obj
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)) (ModuleCat.of ℤ ℤ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Singular cochains pull back
by precomposition with the induced map of integral singular chains. -/
@[expose] def singularPullback {U V : TopCat.{0}} (f : U ⟶ V) :
    singularCochainComplexInt V ⟶ singularCochainComplexInt U :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (((Sing).map f).f n).hom.dualMap) (by
    intro n
    dsimp only [singularCochainComplexInt, CochainComplex.of]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun p => LinearMap.ext fun x => ?_)
    exact congrArg p (congrArg (fun m => m.hom x) (((Sing).map f).comm (n + 1) n)))

theorem singularPullback_id {U : TopCat.{0}} : singularPullback (𝟙 U) = 𝟙 _ := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  change ModuleCat.ofHom (((Sing).map (𝟙 U)).f n).hom.dualMap = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem singularPullback_comp {U V W : TopCat.{0}} (f : U ⟶ V) (g : V ⟶ W) :
    singularPullback (f ≫ g) = singularPullback g ≫ singularPullback f := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  change ModuleCat.ofHom (((Sing).map (f ≫ g)).f n).hom.dualMap = _
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Integral Betti pullback
`Hⁱ(Y(ℂ), ℤ) → Hⁱ(X(ℂ), ℤ)`, including the zero groups in negative degrees. -/
@[expose] def bettiPullback (i : ℤ) (f : X ⟶ Y) :
    bettiCoh Y.hom i →ₗ[ℤ] bettiCoh X.hom i :=
  match i with
  | .ofNat n => (HomologicalComplex.homologyMap (singularPullback (complexPointsMap f)) n).hom
  | .negSucc _ => 0

theorem bettiPullback_id (i : ℤ) : bettiPullback i (𝟙 X) = LinearMap.id := by
  cases i with
  | ofNat n =>
    rw [bettiPullback, complexPointsMap_id, singularPullback_id, HomologicalComplex.homologyMap_id]
    rfl
  | negSucc n => exact LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _

theorem bettiPullback_comp (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    bettiPullback i (f ≫ g) = bettiPullback i f ∘ₗ bettiPullback i g := by
  cases i with
  | ofNat n =>
    rw [bettiPullback, complexPointsMap_comp, singularPullback_comp, HomologicalComplex.homologyMap_comp]
    rfl
  | negSucc n => exact LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _

end Betti

/-! ### The single-arrow comparison -/

section Comparison

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The arrow `f_q^* : Q_Y → Q_X`
after inverting `h` in cohomology. -/
@[expose] def fQStar (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    QY Y.hom t i →ₗ[L(N)] QY X.hom s i :=
  (qPullback s t i f).baseChange L(N)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The arrow `f_B^* : V_Y → V_X`
after extending coefficients from `ℤ` to `L`. -/
@[expose] def fBStar (i : ℤ) (f : X ⟶ Y) : VY Y.hom i →ₗ[L(N)] VY X.hom i :=
  show (L(N) ⊗[ℤ] bettiCoh Y.hom i) →ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh X.hom i) from
  let p := (bettiPullback i f).lTensor L(N)
  { toFun := p
    map_add' := p.map_add
    map_smul' := fun k x => by
      change p (k • x) = k • p x
      induction x using TensorProduct.inductionOn with
      | tmul l y => rfl
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }

/-- The map on `Q` is the localization of the map on `Hⁱ(C)`. -/
theorem fQStar_toQY (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (x : cohomologyD Y.hom t i) :
    fQStar s t i f (toQY Y.hom t i x) = toQY X.hom s i (qPullback s t i f x) := by rfl

/-- The map on `V` sends `l ⊗ y` to `l ⊗ f^*(y)` for integral Betti classes `y`. -/
theorem fBStar_tmul (i : ℤ) (f : X ⟶ Y) (l : L(N)) (y : bettiCoh Y.hom i) :
    fBStar i f (l ⊗ₜ[ℤ] y) = l ⊗ₜ[ℤ] bettiPullback i f y := by rfl

end Comparison

/-- The two localized maps for an identity. -/
theorem pullbacks_id (s : Smooth X.hom) (i : ℤ) :
    fQStar s s i (𝟙 X) = LinearMap.id ∧ fBStar i (𝟙 X) = LinearMap.id := by
  constructor
  · rw [fQStar, qPullback_id]
    exact LinearMap.baseChange_id
  · apply LinearMap.ext
    intro x
    change (bettiPullback i (𝟙 X)).lTensor L(N) x = x
    rw [bettiPullback_id, LinearMap.lTensor_id]
    rfl

/-- Both localized pullbacks compose in reverse order. -/
theorem pullbacks_comp (s : Smooth X.hom) (t : Smooth Y.hom) (v : Smooth Z.hom)
    (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    fQStar s v i (f ≫ g) = fQStar s t i f ∘ₗ fQStar t v i g ∧
    fBStar i (f ≫ g) = fBStar i f ∘ₗ fBStar i g := by
  constructor
  · rw [fQStar, qPullback_comp s t v]
    exact LinearMap.baseChange_comp _ _
  · apply LinearMap.ext
    intro x
    change (bettiPullback i (f ≫ g)).lTensor L(N) x = _
    rw [bettiPullback_comp, LinearMap.lTensor_comp]
    rfl

/-! ### A morphism admitting a section -/

section Split

/-- Tensoring a finite free Betti group with `L` preserves its rank.
Allow all the integral module instances used in the two tensor products. -/
private theorem bpb347_tensor {B L H : Type} [CommRing B] [IsDomain B] [CommRing L]
    [IsDomain L] [Algebra B L] [mB : Module ℤ B] [@SMulCommClass ℤ B B mB.toSMul _]
    [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _] [AddCommGroup H] [mH : Module ℤ H]
    {n : ℕ} (e : (B ⊗[ℤ] H) ≃ₗ[B] (Fin n → B)) :
    Module.Free L (L ⊗[ℤ] H) ∧ Module.Finite L (L ⊗[ℤ] H) ∧
      Module.finrank L (L ⊗[ℤ] H) = n := by
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain rfl : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  let a := (e.symm.baseChange B L _ _) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ B L L H
  exact ⟨Module.Free.of_equiv a, Module.Finite.equiv a, a.finrank_eq.symm.trans
    (Module.finrank_baseChange.trans ((Module.finrank_pi B).trans (Fintype.card_fin n)))⟩

private theorem bpb347_free (s : Smooth X.hom) (p : IsProper X.hom) (i : ℤ)
    (h : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i)) :
    Module.Free L(N) (VY X.hom i) ∧ Module.Finite L(N) (VY X.hom i) := by
  have : IsDomain B(N) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Int.natCast_ne_zero.mpr N.ne_zero))
  have : IsDomain L(N) := (bettiL_pid N).1
  obtain ⟨b⟩ := nonempty_basis_bettiFree X.hom s i p
  let a : bettiFree X.hom i ≃ₗ[B(N)] (B(N) ⊗[ℤ] bettiCoh X.hom i) :=
    Submodule.quotEquivOfEqBot _ (Submodule.isTorsionFree_iff_torsion_eq_bot.mp h)
  obtain ⟨hf, hfin, -⟩ := bpb347_tensor (L := L(N)) (a.symm ≪≫ₗ b.equivFun)
  exact ⟨hf, hfin⟩

/-- The chosen retraction gives coordinates in which the injection is the first summand. -/
private theorem bpb347_decompose {L M P : Type} [CommRing L] [AddCommGroup M] [Module L M]
    [AddCommGroup P] [Module L P] (a : M →ₗ[L] P) (r : P →ₗ[L] M) (hr : r ∘ₗ a = LinearMap.id) :
    ∃ e : (M × LinearMap.ker r) ≃ₗ[L] P, (∀ x, e (x, 0) = a x) ∧ ∀ y, r (e y) = y.1 := by
  have h (x : M) : r (a x) = x := LinearMap.congr_fun hr x
  refine ⟨LinearEquiv.ofBijective (a.coprod (LinearMap.ker r).subtype) ⟨?_, ?_⟩, ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, y⟩ he
    change a x + y.val = 0 at he
    have hy : r y.val = 0 := y.property
    have hx := congrArg r he
    rw [map_add, h, hy, add_zero, map_zero] at hx
    rw [hx, map_zero, zero_add] at he
    exact Prod.ext hx (Subtype.ext he)
  · intro y
    refine ⟨(r y, ⟨y - a (r y), LinearMap.mem_ker.mpr ?_⟩), ?_⟩
    · rw [map_sub, h, sub_self]
    · exact add_sub_cancel _ _
  · intro x
    exact add_zero _
  · rintro ⟨x, y⟩
    change r (a x + y.val) = x
    rw [map_add, h, show r y.val = 0 from y.property, add_zero]

private theorem bpb347_match {L Q₁ Q₂ V₁ V₂ : Type} [CommRing L] [IsDomain L]
    [IsPrincipalIdealRing L] [AddCommGroup Q₁] [Module L Q₁] [AddCommGroup Q₂] [Module L Q₂]
    [AddCommGroup V₁] [Module L V₁] [AddCommGroup V₂] [Module L V₂]
    [Module.Free L V₁] [Module.Free L V₂] [Module.Finite L V₁] [Module.Finite L V₂]
    (e₁ : Q₁ ≃ₗ[L] V₁) (e₂ : Q₂ ≃ₗ[L] V₂) (a : Q₁ →ₗ[L] Q₂) (b : V₁ →ₗ[L] V₂)
    (r : Q₂ →ₗ[L] Q₁) (t : V₂ →ₗ[L] V₁) (hr : r ∘ₗ a = LinearMap.id)
    (ht : t ∘ₗ b = LinearMap.id) :
    ∃ u : Q₂ ≃ₗ[L] V₂, u.toLinearMap ∘ₗ a = b ∘ₗ e₁.toLinearMap ∧
      e₁.toLinearMap ∘ₗ r = t ∘ₗ u.toLinearMap := by
  have := Module.Free.of_equiv e₁.symm
  have := Module.Free.of_equiv e₂.symm
  have := Module.Finite.equiv e₁.symm
  have := Module.Finite.equiv e₂.symm
  obtain ⟨q, hq, hqr⟩ := bpb347_decompose a r hr
  obtain ⟨v, hv, hvt⟩ := bpb347_decompose b t ht
  have hk := (q ≪≫ₗ e₂ ≪≫ₗ v.symm).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, e₁.finrank_eq] at hk
  let k := LinearEquiv.ofFinrankEq _ _ (Nat.add_left_cancel hk)
  refine ⟨q.symm ≪≫ₗ e₁.prodCongr k ≪≫ₗ v, LinearMap.ext fun x => ?_, LinearMap.ext fun y => ?_⟩
  · change v (e₁.prodCongr k (q.symm (a x))) = b (e₁ x)
    rw [← hq, q.symm_apply_apply, LinearEquiv.prodCongr_apply, map_zero, hv]
  · change e₁ (r y) = t (v (e₁.prodCongr k (q.symm y)))
    have e := hqr (q.symm y)
    rw [q.apply_symm_apply] at e
    rw [hvt, LinearEquiv.prodCongr_apply, e]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Special case of clause c4 for
a morphism with a section. A comparison at the target extends to the source
by matching the complements of the two split injections over the PID `L`.
The same comparisons also commute with pullback along the section. -/
theorem comparison_of_section (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ)
    (f : X ⟶ Y) (r : Y ⟶ X) (hr : r ≫ f = 𝟙 Y) (pX : IsProper X.hom) (pY : IsProper Y.hom)
    (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i))
    (hY : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh Y.hom i))
    (gY : QY Y.hom t i ≃ₗ[L(N)] VY Y.hom i) :
    ∃ gX : QY X.hom s i ≃ₗ[L(N)] VY X.hom i,
      gX.toLinearMap ∘ₗ fQStar s t i f = fBStar i f ∘ₗ gY.toLinearMap ∧
      gY.toLinearMap ∘ₗ fQStar t s i r = fBStar i r ∘ₗ gX.toLinearMap := by
  obtain ⟨_, _⟩ := bettiL_pid N
  obtain ⟨_, _⟩ := bpb347_free s pX i hX
  obtain ⟨_, _⟩ := bpb347_free t pY i hY
  obtain ⟨e⟩ := exists_comparison X.hom s i pX
  have h := pullbacks_comp t s t i r f
  rw [hr, (pullbacks_id t i).1, (pullbacks_id t i).2] at h
  exact bpb347_match gY e _ _ _ _ h.1.symm h.2.symm

end Split

/-! ### Matching the images by Smith normal form

We use the determinantal ideals of the two image submodules. At each step
we divide out their common content and split off a free line. This constructs
compatible coordinates even for rectangular maps of deficient rank. -/

section Smith

open Module Submodule.IsPrincipal
open scoped Pointwise

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Scaling a submodule by `a` multiplies the ideal of `n`-minors by `(aⁿ)`. -/
private theorem minors_smul (S : Submodule R M) (a : R) (n : ℕ) :
    (a • S).minorsIdeal n = Ideal.span {a ^ n} * S.minorsIdeal n := by
  have scale (f : Fin n → Dual R M) (v : Fin n → M) :
      (Matrix.of fun i j => f j (a • v i)).det =
        a ^ n * (Matrix.of fun i j => f j (v i)).det := by
    simpa only [map_smul, smul_eq_mul, Matrix.of_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using Matrix.det_mul_column (fun _ : Fin n => a)
        (Matrix.of fun i j => f j (v i))
  apply le_antisymm
  · refine Submodule.minorsIdeal_le_iff.mpr fun f v hv => ?_
    choose w hw hwv using fun i => (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hv i)
    obtain rfl : v = fun i => a • w i := funext fun i => (hwv i).symm
    rw [scale]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
      (Submodule.det_mem_minorsIdeal f hw)
  · rw [Ideal.span_singleton_mul_le_iff]
    suffices S.minorsIdeal n ≤ ((a • S).minorsIdeal n).colon {a ^ n} from
      fun z hz => by
        rw [mul_comm]
        exact Submodule.mem_colon_singleton.mp (this hz)
    refine Submodule.minorsIdeal_le_iff.mpr fun f v hv => ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← scale]
    exact Submodule.det_mem_minorsIdeal f fun i => Submodule.smul_mem_pointwise_smul _ _ _ (hv i)

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R M] [Module.Finite R M]

/-- Maximize the ideal obtained by projecting `S` to `R`. The generator divides
every coordinate on `S`, since one may add any vector in the kernel to a lift
of the generator and apply the same maximality lemma again. -/
private theorem smithPivot (S : Submodule R M) (hS : S ≠ ⊥) :
    ∃ (a : R) (φ : M →ₗ[R] R) (v : M), φ v = 1 ∧ a • v ∈ S ∧
      ∀ x ∈ S, ∀ ψ : M →ₗ[R] R, a ∣ ψ x := by
  let O : Submodule R M := ⊤
  have hSO : S ≤ O := le_top
  obtain ⟨I, ⟨f, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) _
      (show (Set.range fun g : O →ₗ[R] R => g.submoduleImage S).Nonempty from ⟨_, 0, rfl⟩)
  have hf : ∀ g : O →ₗ[R] R, ¬ f.submoduleImage S < g.submoduleImage S :=
    fun g => hmax _ ⟨g, rfl⟩
  let a := generator (f.submoduleImage S)
  let φ : M →ₗ[R] R := f ∘ₗ (LinearEquiv.ofTop O rfl).symm.toLinearMap
  let b := finBasis R M
  have ha : a ≠ 0 := fun h => hS (eq_bot_of_generator_maximal_submoduleImage_eq_zero
    (b.map (LinearEquiv.ofTop O rfl).symm) hSO hf h)
  obtain ⟨y, hy, hφy⟩ :=
    (LinearMap.mem_submoduleImage_of_le hSO).mp (generator_mem (f.submoduleImage S))
  change φ y = a at hφy
  have lift (z : M) (hz : z ∈ S) (he : φ z = a) (ψ : M →ₗ[R] R) : a ∣ ψ z :=
    generator_maximal_submoduleImage_dvd hSO hf z hz he (ψ ∘ₗ O.subtype)
  choose c hc using fun i => lift y hy hφy (b.coord i)
  let v := b.equivFun.symm c
  have hv : a • v = y := by
    apply b.equivFun.injective
    rw [map_smul, b.equivFun.apply_symm_apply]
    exact funext fun i => (hc i).symm
  refine ⟨a, φ, v, mul_left_cancel₀ ha ?_, hv.symm ▸ hy, ?_⟩
  · rw [mul_one, ← smul_eq_mul, ← map_smul, hv, hφy]
  · intro x hx ψ
    obtain ⟨r, hr⟩ : a ∣ φ x := generator_submoduleImage_dvd_of_mem hSO f hx
    have h := lift (x + (1 - r) • y) (S.add_mem hx (S.smul_mem _ hy)) (by
      rw [map_add, map_smul, hr, hφy, smul_eq_mul, sub_mul, one_mul, mul_comm r, add_sub_cancel]) ψ
    rw [map_add, map_smul, smul_eq_mul] at h
    exact (dvd_add_left (dvd_mul_of_dvd_right (lift y hy hφy ψ) _)).mp h

/-- Split off a Smith pivot. Dividing by the common factor of the entries
leaves a submodule containing a direct summand of rank one. -/
private theorem smithStep (S : Submodule R M) (a : R)
    (h : S.minorsIdeal 1 = Ideal.span {a}) (ha : a ≠ 0) :
    ∃ (K : Submodule R M) (e : (K × R) ≃ₗ[R] M) (T : Submodule R K),
      S = a • (T.prod ⊤).map e.toLinearMap := by
  have hs : S ≠ ⊥ := by
    rintro rfl
    exact ha (Ideal.span_singleton_eq_bot.mp (h.symm.trans (Submodule.minorsIdeal_bot 0)))
  obtain ⟨b, φ, v, hv, hmem, hd⟩ := smithPivot S hs
  have hba : b ∣ a := by
    rw [← Ideal.span_singleton_le_span_singleton, ← h]
    exact Submodule.minorsIdeal_one_le_iff.mpr fun ψ x hx =>
      Ideal.mem_span_singleton.mpr (hd x hx ψ)
  have hmem' : a • v ∈ S := by
    obtain ⟨c, hc⟩ := hba
    rw [hc, mul_comm, mul_smul]
    exact S.smul_mem c hmem
  let u := LinearMap.toSpanSingleton R M v
  have hu : φ ∘ₗ u = LinearMap.id := by
    refine LinearMap.ext fun r => ?_
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, hv, smul_eq_mul, mul_one]
    rfl
  obtain ⟨e, he, -⟩ := bpb347_decompose u φ hu
  let E := LinearEquiv.prodComm R (LinearMap.ker φ) R ≪≫ₗ e
  let T := S.comap (a • (E.toLinearMap ∘ₗ LinearMap.inl R _ R))
  have hT (z : LinearMap.ker φ) (r : R) : a • E (z, r) ∈ S ↔ z ∈ T := by
    have h₁ : a • E (0, r) ∈ S := by
      change a • e (r, 0) ∈ S
      rw [he, LinearMap.toSpanSingleton_apply, smul_comm]
      exact S.smul_mem r hmem'
    rw [← Prod.fst_add_snd (z, r), map_add, smul_add, S.add_mem_iff_left h₁]
    rfl
  refine ⟨_, E, T, le_antisymm ?_ ?_⟩
  · intro x hx
    have hx' := S.le_minorsIdeal_one_smul_top hx
    rw [h, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx'
    obtain ⟨y, -, rfl⟩ := hx'
    obtain ⟨⟨z, r⟩, rfl⟩ := E.surjective y
    exact Submodule.smul_mem_pointwise_smul _ _ _ ⟨(z, r), ⟨(hT z r).mp hx, trivial⟩, rfl⟩
  · intro x hx
    obtain ⟨_, ⟨⟨z, r⟩, hz, rfl⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (hT z r).mpr hz.1

/-- A normalized pivot generates a free summand and shifts the size of minors by one. -/
private theorem minors_smithStep (a : R) (K : Submodule R M)
    (e : (K × R) ≃ₗ[R] M) (T : Submodule R K) (n : ℕ) :
    (a • (T.prod ⊤).map e.toLinearMap).minorsIdeal (n + 1) =
      Ideal.span {a ^ (n + 1)} * T.minorsIdeal n := by
  rw [minors_smul, Submodule.minorsIdeal_map_equiv]
  have h := Submodule.minorsIdeal_prod_top (G := R) T n
  rw [finrank_self] at h
  rw [h]

variable {P : Type} [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]

/-- Extend a match on the complements across the two copies of the pivot line. -/
private theorem smithCongr (a : R) (K : Submodule R M) (J : Submodule R P)
    (e : (K × R) ≃ₗ[R] M) (f : (J × R) ≃ₗ[R] P) (T : Submodule R K) (U : Submodule R J)
    (g : K ≃ₗ[R] J) (hg : T.map g.toLinearMap = U) :
    ∃ h : M ≃ₗ[R] P, (a • (T.prod ⊤).map e.toLinearMap).map h.toLinearMap =
      a • (U.prod ⊤).map f.toLinearMap := by
  let w := g.prodCongr (LinearEquiv.refl R R)
  have hw : (T.prod ⊤).map w.toLinearMap = U.prod ⊤ := by
    ext y
    rw [Submodule.mem_map_equiv, Submodule.mem_prod, Submodule.mem_prod, ← hg,
      Submodule.mem_map_equiv]
    rfl
  let h := e.symm ≪≫ₗ w ≪≫ₗ f
  have eq : h.toLinearMap ∘ₗ e.toLinearMap = f.toLinearMap ∘ₗ w.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    exact congrArg (fun z => f (w z)) (e.symm_apply_apply x)
  exact ⟨h, by rw [Submodule.map_pointwise_smul, ← Submodule.map_comp, eq, Submodule.map_comp, hw]⟩

/-- Induction on the ambient rank in Smith normal form. The first minor ideal
gives a common pivot. After dividing it out, adjoining the free summand shifts
the remaining determinantal ideals by one. -/
private theorem smithClassify {m : ℕ} (S : Submodule R M) (T : Submodule R P)
    (hm : finrank R M = m) (hp : finrank R P = m)
    (h : ∀ n ≤ m, S.minorsIdeal n = T.minorsIdeal n) :
    ∃ g : M ≃ₗ[R] P, S.map g.toLinearMap = T := by
  induction m generalizing M P with
  | zero =>
    have : Subsingleton P := finrank_zero_iff.mp hp
    exact ⟨LinearEquiv.ofFinrankEq _ _ (hm.trans hp.symm), Subsingleton.elim _ _⟩
  | succ m ih =>
    let a := generator (S.minorsIdeal 1)
    have hs : S.minorsIdeal 1 = Ideal.span {a} := (Ideal.span_singleton_generator _).symm
    have ht : T.minorsIdeal 1 = Ideal.span {a} := (h 1 (Nat.succ_pos m)).symm.trans hs
    by_cases ha : a = 0
    · have h₁ := S.le_minorsIdeal_one_smul_top
      have h₂ := T.le_minorsIdeal_one_smul_top
      rw [hs, Submodule.ideal_span_singleton_smul, ha, zero_smul, Submodule.zero_eq_bot] at h₁
      rw [ht, Submodule.ideal_span_singleton_smul, ha, zero_smul, Submodule.zero_eq_bot] at h₂
      refine ⟨LinearEquiv.ofFinrankEq _ _ (hm.trans hp.symm), ?_⟩
      rw [le_bot_iff.mp h₁, le_bot_iff.mp h₂, Submodule.map_bot]
    obtain ⟨K, e, U, hU⟩ := smithStep S a hs ha
    obtain ⟨J, f, V, hV⟩ := smithStep T a ht ha
    rw [hU, hV] at h ⊢
    have hk := e.finrank_eq.trans hm
    have hj := f.finrank_eq.trans hp
    rw [finrank_prod, finrank_self] at hk hj
    have hh (n : ℕ) (hn : n ≤ m) : U.minorsIdeal n = V.minorsIdeal n := by
      have H := h (n + 1) (Nat.succ_le_succ hn)
      rw [minors_smithStep, minors_smithStep] at H
      exact Ideal.span_singleton_mul_right_injective (pow_ne_zero _ ha) H
    obtain ⟨g, hg⟩ := ih U V (Nat.succ.inj hk) (Nat.succ.inj hj) hh
    exact smithCongr a K J e f U V g hg

end Smith

section Cokernels

open TauCeti Module

variable {R : Type} [CommRing R]

/-- Isomorphic scalar extensions give the same Fitting ideals over the
intermediate algebra if the last coefficient map is faithfully flat. -/
private theorem descendFitting {D T : Type} [CommRing D] [CommRing T]
    (l : R →+* D) (t : D →+* T)
    (ht : letI : Algebra D T := t.toAlgebra
          Module.FaithfullyFlat D T)
    {M P : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup P] [Module R P] [Module.Finite R P]
    (h : letI : Algebra R T := (t.comp l).toAlgebra
         Nonempty ((T ⊗[R] M) ≃ₗ[T] (T ⊗[R] P))) (n : ℕ) :
    (fittingIdeal R M n).map l = (fittingIdeal R P n).map l := by
  let : Algebra D T := t.toAlgebra
  let : Algebra R T := (t.comp l).toAlgebra
  have : Module.FaithfullyFlat D T := ht
  apply (show Function.Injective (Ideal.map t) from
    Ideal.map_injective_of_faithfullyFlat (A := D) (B := T))
  rw [Ideal.map_map, Ideal.map_map]
  exact (fittingIdeal_baseChange (R := R) (M := M) (S := T) n).symm.trans
    ((fittingIdeal_congr h.some n).trans (fittingIdeal_baseChange (R := R) (M := P) (S := T) n))

/-- Flat base change kills the cyclic submodule of the class of `x` in `R/I`
as soon as `x` belongs to the extended ideal. -/
private theorem cyclic_vanish {D : Type} [CommRing D] [Algebra R D] [Module.Flat R D]
    (I : Ideal R) (x : R) (hx : algebraMap R D x ∈ I.map (algebraMap R D)) :
    Subsingleton (D ⊗[R] (Submodule.span R {Ideal.Quotient.mk I x})) := by
  let K := Submodule.span R {Ideal.Quotient.mk I x}
  have hinj : Function.Injective (K.subtype.lTensor D) :=
    Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
  refine subsingleton_of_forall_eq 0 fun z => hinj ?_
  rw [map_zero]
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | tmul a y =>
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.property
    rw [← hr, ← TensorProduct.smul_tmul]
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D I).symm.injective
    rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
      Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ hx

variable [IsDomain R] [IsPrincipalIdealRing R]
  {M P U V : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [Module.Free R U] [Module.Finite R U] [Module.Free R V] [Module.Finite R V]

/-- Fitting ideals of the two cokernels give precisely the determinantal
ideals needed for the Smith argument. Match the surjections onto the images
by splitting them and identifying their kernels. -/
private theorem matchOfFitting [Module.Free R P] [Module.Finite R P]
    (e : M ≃ₗ[R] U) (f : P ≃ₗ[R] V) (a : M →ₗ[R] P) (b : U →ₗ[R] V)
    (h : ∀ n, fittingIdeal R (P ⧸ a.range) n = fittingIdeal R (V ⧸ b.range) n) :
    ∃ (g : P ≃ₗ[R] V) (u : M ≃ₗ[R] U), g.toLinearMap ∘ₗ a = b ∘ₗ u.toLinearMap := by
  have hm (n : ℕ) (hn : n ≤ finrank R V) : a.range.minorsIdeal n = b.range.minorsIdeal n := by
    have H := h (finrank R V - n)
    rw [fittingIdeal_eq_minorsIdeal_ker a.range.mkQ_surjective,
      fittingIdeal_eq_minorsIdeal_ker b.range.mkQ_surjective, Submodule.ker_mkQ,
      Submodule.ker_mkQ, f.finrank_eq, Nat.sub_sub_self hn] at H
    exact H
  obtain ⟨g, hg⟩ := smithClassify a.range b.range f.finrank_eq rfl hm
  obtain ⟨r, hr⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨t, ht⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  let w := g.ofSubmodules _ _ hg
  obtain ⟨u, -, hu⟩ := bpb347_match w e r t a.rangeRestrict b.rangeRestrict hr ht
  refine ⟨g, u, LinearMap.ext fun x => ?_⟩
  exact congrArg (fun y : b.range => y.val) (LinearMap.congr_fun hu x)

end Cokernels

section TensorCokernel

open TensorProduct.AlgebraTensorModule

/-- Taking the cokernel commutes with extension of scalars, by right exactness. -/
private def cokernelBaseChange {R : Type} (L : Type) [CommRing R] [CommRing L] [Algebra R L]
    {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] (a : M →ₗ[R] P) :
    ((L ⊗[R] P) ⧸ (a.baseChange L).range) ≃ₗ[L] (L ⊗[R] (P ⧸ a.range)) :=
  Submodule.quotEquivOfEq _ _ (LinearMap.range_baseChange a) ≪≫ₗ
    (tensorQuotientEquiv (R := R) L R L a.range).symm

/-- The integral Betti map is specified on pure tensors. Identify all the
`ℤ`-actions before applying right exactness. -/
private def cokernelBaseChangeInt {L : Type} [CommRing L]
    [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _]
    {M P : Type} [AddCommGroup M] [mM : Module ℤ M] [AddCommGroup P] [mP : Module ℤ P]
    (a : M →ₗ[ℤ] P) (b : (L ⊗[ℤ] M) →ₗ[L] (L ⊗[ℤ] P))
    (hb : ∀ l x, b (l ⊗ₜ[ℤ] x) = l ⊗ₜ[ℤ] a x) :
    ((L ⊗[ℤ] P) ⧸ b.range) ≃ₗ[L] (L ⊗[ℤ] (P ⧸ a.range)) := by
  obtain rfl : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  obtain rfl : mM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain rfl : mP = AddCommGroup.toIntModule P := Subsingleton.elim _ _
  obtain rfl : b = a.baseChange L := TensorProduct.AlgebraTensorModule.ext hb
  exact cokernelBaseChange L a

private def cancelInt {L T H : Type} [CommRing L] [CommRing T] [Algebra L T]
    [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _]
    [mT : Module ℤ T] [@SMulCommClass ℤ T T mT.toSMul _] [AddCommGroup H] [mH : Module ℤ H] :
    (T ⊗[L] (L ⊗[ℤ] H)) ≃ₗ[T] (T ⊗[ℤ] H) := by
  obtain rfl : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  obtain rfl : mT = AddCommGroup.toIntModule T := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have : IsScalarTower ℤ L T := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact cancelBaseChange ℤ L T T H

/-- Pass from the integral cokernels over `D` and `ℤ` to those of the two
maps over `L`. Both routes to the period ring induce the same `D`-action. -/
private theorem tensorCokernels {D L T : Type} [CommRing D] [CommRing L] [CommRing T] [Algebra D L]
    [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _]
    [mT : Module ℤ T] [@SMulCommClass ℤ T T mT.toSMul _]
    {M P : Type} [AddCommGroup M] [Module D M] [AddCommGroup P] [Module D P]
    {U V : Type} [AddCommGroup U] [Module ℤ U] [AddCommGroup V] [Module ℤ V]
    (a : M →ₗ[D] P) (b : U →ₗ[ℤ] V) (b' : (L ⊗[ℤ] U) →ₗ[L] (L ⊗[ℤ] V))
    (hb : ∀ l x, b' (l ⊗ₜ[ℤ] x) = l ⊗ₜ[ℤ] b x)
    (d : D →+* T) (t : L →+* T) (ht : d = t.comp (algebraMap D L))
    (h : letI : Algebra D T := d.toAlgebra
         Nonempty ((T ⊗[D] (P ⧸ a.range)) ≃ₗ[T] (T ⊗[ℤ] (V ⧸ b.range)))) :
    letI : Algebra L T := t.toAlgebra
    Nonempty ((T ⊗[L] ((L ⊗[D] P) ⧸ (a.baseChange L).range)) ≃ₗ[T]
      (T ⊗[L] ((L ⊗[ℤ] V) ⧸ b'.range))) := by
  let : Algebra L T := t.toAlgebra
  let : Algebra D T := d.toAlgebra
  have : IsScalarTower D L T := IsScalarTower.of_algebraMap_eq' ht
  let c := (cokernelBaseChange L a).baseChange L T _ _
  let e := (cokernelBaseChangeInt b b' hb).baseChange L T _ _
  exact ⟨c ≪≫ₗ cancelBaseChange D L T T (P ⧸ a.range) ≪≫ₗ h.some ≪≫ₗ
    (e ≪≫ₗ cancelInt (H := V ⧸ b.range)).symm⟩

end TensorCokernel

/-! ### Passage through integral étale cohomology -/

section EtalePullback

open Stacks.EtaleCohomology CategoryTheory.Abelian
attribute [local instance] HasExt.standard

/-- Inverse image identifies constant sheaves, by the adjunction with sections
at the terminal objects of the two small étale sites. -/
private def pullbackConstant {U V : Scheme.{0}} (f : U ⟶ V) :
    constantSheaf V.smallEtaleTopology AddCommGrpCat.{1} ⋙ smallEtalePullbackAb f ≅
      constantSheaf U.smallEtaleTopology AddCommGrpCat.{1} := by
  have : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{0}) :=
    ⟨fun _ => inferInstance⟩
  let t (W : Scheme.{0}) : IsTerminal (Scheme.Etale.mk (𝟙 W)) :=
    MorphismProperty.Over.mkIdTerminal _ _
  exact Adjunction.leftAdjointCompIso (constantSheafAdj _ _ (t V)) (smallEtaleAdjunctionAb f)
    (constantSheafAdj _ _ (t U)) ((sheafSections U.smallEtaleTopology AddCommGrpCat.{1}).mapIso
      ((t U).uniqueUpToIso ((t V).isTerminalObj (smallEtaleBaseChange f) _)).op)

private def finiteEtaleFunctor (U : Scheme.{0}) (i : ℕ) :
    AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2} :=
  constantSheaf U.smallEtaleTopology _ ⋙ Sheaf.functorH.{2,1} U.smallEtaleTopology i

/-- Apply the exact inverse image to an Ext class and identify both constant
sheaves. This uses the Ext universe of `etaleCohomology_spec`. -/
private def finiteEtaleMap {U V : Scheme.{0}} (f : U ⟶ V) (i : ℕ) :
    finiteEtaleFunctor V i ⟶ finiteEtaleFunctor U i where
  app A := AddCommGrpCat.ofHom {
    toFun := fun x => (Ext.mk₀ ((pullbackConstant f).inv.app
      (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        ((Ext.mapExactFunctor.{2,2} (smallEtalePullbackAb f) x).comp
          (Ext.mk₀ ((pullbackConstant f).hom.app A)) (add_zero i)) (zero_add i)
    map_zero' := by simp only [Ext.mapExactFunctor_zero, Ext.zero_comp, Ext.comp_zero]
    map_add' := by
      intros
      simp only [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add] }
  naturality := by
    intro A B r
    apply AddCommGrpCat.ext
    intro x
    let e := pullbackConstant f
    let d := Ext.mk₀.{2} (e.inv.app (AddCommGrpCat.of (ULift.{1} ℤ)))
    let F := smallEtalePullbackAb f
    let a := (constantSheaf V.smallEtaleTopology AddCommGrpCat.{1}).map r
    let b := (constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}).map r
    let y : Sheaf.H.{2} ((constantSheaf V.smallEtaleTopology _).obj A) i := x
    change d.comp (((y.comp (Ext.mk₀ a) (add_zero i)).mapExactFunctor F).comp
      (Ext.mk₀ (e.hom.app B)) (add_zero i)) (zero_add i) =
        (d.comp ((y.mapExactFunctor F).comp (Ext.mk₀ (e.hom.app A))
          (add_zero i)) (zero_add i)).comp (Ext.mk₀ b) (add_zero i)
    have h : F.map a ≫ e.hom.app B = e.hom.app A ≫ b := e.hom.naturality r
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, h, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]

variable (p : Nat.Primes) [Fact p.val.Prime]

private def coeff (k : ℕ) : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift.{1} (ZMod (p.val ^ k)))

private def reduce (k : ℕ) : coeff p (k + 1) ⟶ coeff p k :=
  AddCommGrpCat.ofHom ((ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p.val k.le_succ) _).comp
      ULift.ringEquiv.toRingHom)).toAddMonoidHom)

private def scale (k : ℕ) (a : ℤ_[p.val]) : coeff p k ⟶ coeff p k :=
  AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (ULift.up (PadicInt.toZModPow k a) :
    ULift.{1} (ZMod (p.val ^ k))))

/-- Projections and the universal property supplied by `etaleCohomology_spec`. -/
private structure Projections (F : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2})
    (E : Type 2) [AddCommGroup E] [Module ℤ_[p.val] E] where
  π : ∀ k, E →+ F.obj (coeff p k)
  compat : ∀ k x, F.map (reduce p k) (π (k + 1) x) = π k x
  smul : ∀ k a x, π k (a • x) = F.map (scale p k a) (π k x)
  lift : ∀ y : ∀ k, F.obj (coeff p k), (∀ k, F.map (reduce p k) (y (k + 1)) = y k) →
    ∃! x, ∀ k, π k x = y k

local notation "padicSpec(" p "," N ")" => Spec.map (CommRingCat.ofHom
  (RingHom.comp (algebraMap ℚ ℂ_[p]) (bettiToRat N)))
local notation "complexSpec(" N ")" => Spec.map (CommRingCat.ofHom (bettiToComplex N))

private def fiberFunctor (X : Over Base(N)) (i : ℕ) : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2} :=
  finiteEtaleFunctor ((Over.pullback padicSpec(p.val,N)).obj X).left i

private def fiberMap (f : X ⟶ Y) (i : ℕ) : fiberFunctor p Y i ⟶ fiberFunctor p X i :=
  finiteEtaleMap ((Over.pullback padicSpec(p.val,N)).map f).left i

private def projections (X : Over Base(N)) (i : ℕ) :
    Projections p (fiberFunctor p X i) (etaleCohomology p X.hom i) :=
  let h := etaleCohomology_spec p X.hom i
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

variable {p} {F G : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2}}
  {E E' : Type 2} [AddCommGroup E] [Module ℤ_[p.val] E] [AddCommGroup E'] [Module ℤ_[p.val] E']

private theorem Projections.ext (P : Projections p F E) {x y : E}
    (h : ∀ k, P.π k x = P.π k y) : x = y :=
  (P.lift (fun k => P.π k y) (fun k => P.compat k y)).unique h (fun _ => rfl)

private theorem Projections.liftAdd (P : Projections p F E) {H : Type*} [AddCommGroup H]
    (r : ∀ k, H →+ F.obj (coeff p k)) (hr : ∀ k x, F.map (reduce p k) (r (k + 1) x) = r k x) :
    ∃ a : H →+ E, ∀ k x, P.π k (a x) = r k x := by
  choose a ha using fun x => (P.lift (fun k => r k x) (fun k => hr k x)).exists
  refine ⟨⟨⟨a, P.ext fun k => ?_⟩, fun x y => P.ext fun k => ?_⟩, fun k x => ha x k⟩
  · rw [ha, map_zero, map_zero]
  · rw [map_add, ha, ha, ha, map_add]

/-- Naturality on the coefficient category gives both reduction compatibility
and linearity over the p-adic integers. -/
private theorem Projections.map (P : Projections p F E) (Q : Projections p G E') (u : F ⟶ G) :
    ∃ a : E →ₗ[ℤ_[p.val]] E', ∀ k x, Q.π k (a x) = u.app (coeff p k) (P.π k x) := by
  have hn {A B : AddCommGrpCat.{1}} (r : A ⟶ B) (x : F.obj A) :
      G.map r (u.app A x) = u.app B (F.map r x) :=
    congrArg (fun g => (g : F.obj A ⟶ G.obj B) x) (u.naturality r).symm
  obtain ⟨a, ha⟩ := Q.liftAdd (fun k => (u.app (coeff p k)).hom.comp (P.π k))
    (fun k x => (hn _ _).trans (congrArg _ (P.compat k x)))
  refine ⟨{ toAddHom := a, map_smul' := fun b x => Q.ext fun k => ?_ }, ha⟩
  change Q.π k (a (b • x)) = Q.π k (b • a x)
  rw [ha, Q.smul, ha, AddMonoidHom.comp_apply, P.smul]
  exact (hn _ _).symm

variable (p)

/-- Pullback of integral étale classes is defined at every finite coefficient level. -/
private def etalePullback (i : ℕ) (f : X ⟶ Y) :
    etaleCohomology p Y.hom i →ₗ[ℤ_[p.val]] etaleCohomology p X.hom i :=
  ((projections p Y i).map (projections p X i) (fiberMap p f i)).choose

private theorem etalePullback_π (i : ℕ) (f : X ⟶ Y) (k : ℕ) (x : etaleCohomology p Y.hom i) :
    (projections p X i).π k (etalePullback p i f x) =
      (fiberMap p f i).app (coeff p k) ((projections p Y i).π k x) :=
  ((projections p Y i).map (projections p X i) (fiberMap p f i)).choose_spec k x

private theorem fiberFunctor_additive (X : Over Base(N)) (i : ℕ) :
    (fiberFunctor p X i).Additive := by
  unfold fiberFunctor finiteEtaleFunctor
  infer_instance

private theorem Projections.kill {p : Nat.Primes} [Fact p.val.Prime]
    {M : Type 2} [AddCommGroup M] [Module ℤ_[p.val] M] [F.Additive]
    (P : Projections p F M) (k : ℕ) (x : M) :
    P.π k ((p.val : ℤ_[p.val]) ^ k • x) = 0 := by
  have he : scale p k ((p.val : ℤ_[p.val]) ^ k) = 0 := by
    apply AddCommGrpCat.ext
    intro a
    apply ULift.ext
    change PadicInt.toZModPow k ((p.val : ℤ_[p.val]) ^ k) * a.down = 0
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rw [P.smul, he, F.map_zero]
  rfl

open Cardinal Filter Topology in
private theorem completion_bound {K : Type} [MetricSpace K] (h : #K ≤ 𝔠) :
    #(UniformSpace.Completion K) ≤ 𝔠 := by
  have hd (z : UniformSpace.Completion K) : ∃ a : ℕ → K,
      Tendsto (fun n => (a n : UniformSpace.Completion K)) atTop (𝓝 z) := by
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp (UniformSpace.Completion.denseRange_coe z)
    choose a ha using hu
    exact ⟨a, hl.congr (fun n => (ha n).symm)⟩
  choose a ha using hd
  refine (Cardinal.mk_le_of_injective (f := a) fun x y hxy =>
    tendsto_nhds_unique (ha x) (hxy.symm ▸ ha y)).trans ?_
  rw [← power_def, mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

open Cardinal in
/-- Only an abstract field isomorphism is needed for algebraic base change. -/
private theorem complex_equiv : Nonempty (ℂ ≃+* ℂ_[p.val]) := by
  have hq : #ℚ_[p.val] ≤ 𝔠 := calc
    #ℚ_[p.val] ≤ #(PadicSeq p.val) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by rw [← power_def, Cardinal.mkRat, mk_nat, aleph0_power_aleph0]
  have ha := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p.val] (PadicAlgCl p.val)).trans
    (max_le hq aleph0_le_continuum)
  have h : #ℂ_[p.val] = 𝔠 := (completion_bound ha).antisymm
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.mp (mk_complex.trans h.symm))

private theorem spec_equiv (N : ℕ+) :
    ∃ e : Spec (CommRingCat.of ℂ_[p.val]) ≅ Spec (CommRingCat.of ℂ),
      padicSpec(p.val,N) = e.hom ≫ complexSpec(N) := by
  obtain ⟨a⟩ := complex_equiv p
  refine ⟨Scheme.Spec.mapIso a.toCommRingCatIso.op, ?_⟩
  change _ = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ _
  rw [← Spec.map_comp]
  apply congrArg (Spec.map (R := CommRingCat.of B(N)) (S := CommRingCat.of ℂ_[p.val]))
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (N.val : ℤ))
  exact Subsingleton.elim _ _

/-- A single choice of field isomorphism identifies the two algebraic
fibres compatibly with the given morphism, since it fixes the image of ℤ[1/N]. -/
private theorem fiber_equiv (f : X ⟶ Y) :
    ∃ (a : ((Over.pullback padicSpec(p.val,N)).obj X).left ≅ ((Over.pullback complexSpec(N)).obj X).left)
      (b : ((Over.pullback padicSpec(p.val,N)).obj Y).left ≅ ((Over.pullback complexSpec(N)).obj Y).left),
      ((Over.pullback padicSpec(p.val,N)).map f).left ≫ b.hom =
        a.hom ≫ ((Over.pullback complexSpec(N)).map f).left := by
  obtain ⟨e, he⟩ := spec_equiv p N
  let u (Z : Over Base(N)) := asIso (pullback.map Z.hom padicSpec(p.val,N) Z.hom complexSpec(N)
    (𝟙 _) e.hom (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) ((Category.comp_id _).trans he))
  refine ⟨u X, u Y, ?_⟩
  apply pullback.hom_ext
  · simp only [u, Category.assoc, Over.pullback_map_left, asIso_hom, pullback.map,
      pullback.lift_fst, Category.comp_id, pullback.lift_fst_assoc]
  · simp only [u, Category.assoc, Over.pullback_map_left, asIso_hom, pullback.map,
      pullback.lift_snd, pullback.lift_snd_assoc]

local notation "Chains(" Z ")" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.obj (AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ))
    (ModuleCat.of ℤ ℤ)) (complexPoints (Over.hom Z))
local notation "Singular(" Z ")" => Coefficients.cochains Chains(Z) ℤ

/-- Compare cohomology with finite coefficients compatibly with the
transition maps. Reduction takes place on cochains, before cohomology. -/
private structure FiniteComparison (X : Over Base(N)) (i : ℕ) (U : Scheme.{0}) where
  e : ∀ k : ℕ, (Coefficients.cochains Chains(X) (ZMod (p.val ^ k))).homology i ≃+
    (finiteEtaleFunctor U i).obj (coeff p k)
  compat : ∀ k y, (finiteEtaleFunctor U i).map (reduce p k) (e (k + 1) y) =
    e k (HomologicalComplex.homologyMap (Coefficients.transition Chains(X) p k) i y)

/-- The étale image of an integral class reduced modulo `p^k`. -/
private def FiniteComparison.image {p : Nat.Primes} [Fact p.val.Prime] {i : ℕ}
    {U : Scheme.{0}} (r : FiniteComparison p X i U) (k : ℕ) (x : bettiCoh X.hom i) :
    (finiteEtaleFunctor U i).obj (coeff p k) :=
  r.e k (HomologicalComplex.homologyMap (Coefficients.reduction Chains(X) p k) i x)

open scoped Simplicial in
private theorem chains_projective (X : Over Base(N)) (j : ℕ) :
    Module.Projective ℤ (Chains(X).X j) := by
  have : Projective (Chains(X).X j) :=
    inferInstanceAs (Projective (∐ fun _ : (TopCat.toSSet.obj (complexPoints X.hom)) _⦋j⦌ =>
      ModuleCat.of ℤ ℤ))
  exact ModuleCat.projective_of_module_projective _

private theorem noetherian_betti (i : ℕ) (s : Smooth X.hom) (pX : IsProper X.hom) :
    IsNoetherian L(N) (L(N) ⊗[ℤ] bettiCoh X.hom i) := by
  obtain ⟨_, _⟩ := bettiL_pid N
  have := finite_cohomologyD X.hom s i pX
  have : Module.Finite L(N) (QY X.hom s i) :=
    inferInstanceAs (Module.Finite L(N) (L(N) ⊗[D(N)] cohomologyD X.hom s i))
  obtain ⟨e⟩ := exists_comparison X.hom s i pX
  have : Module.Finite L(N) (VY X.hom i) := Module.Finite.equiv e
  exact inferInstanceAs (IsNoetherian L(N) (VY X.hom i))

private theorem finite_padic (hpN : ¬ p.val ∣ N.val) (i : ℕ)
    (s : Smooth X.hom) (pX : IsProper X.hom)
    (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i)) :
    Module.Finite ℤ_[p.val] (ℤ_[p.val] ⊗[ℤ] bettiCoh X.hom i) := by
  have : IsDomain B(N) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Int.natCast_ne_zero.mpr N.ne_zero))
  have hu : IsUnit (algebraMap ℤ ℤ_[p.val] (N.val : ℤ)) := by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr hpN
  let : Algebra B(N) ℤ_[p.val] := (IsLocalization.Away.lift (N.val : ℤ) hu).toAlgebra
  obtain ⟨b⟩ := nonempty_basis_bettiFree X.hom s i pX
  let a : bettiFree X.hom i ≃ₗ[B(N)] (B(N) ⊗[ℤ] bettiCoh X.hom i) :=
    Submodule.quotEquivOfEqBot _ (Submodule.isTorsionFree_iff_torsion_eq_bot.mp hX)
  exact (bpb347_tensor (L := ℤ_[p.val]) (a.symm ≪≫ₗ b.equivFun)).2.1

/-- Extend the finite comparisons to a p-adic comparison, keeping the
formula on integral generators to check the pullback square. -/
private theorem reduction_equiv (hpN : ¬ p.val ∣ N.val) (i : ℕ) (s : Smooth X.hom)
    (pX : IsProper X.hom) (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i))
    (r : FiniteComparison p X i ((Over.pullback padicSpec(p.val,N)).obj X).left) :
    ∃ e : (ℤ_[p.val] ⊗[ℤ] bettiCoh X.hom i) ≃ₗ[ℤ_[p.val]] etaleCohomology p X.hom i,
      ∀ k x, (projections p X i).π k (e (1 ⊗ₜ[ℤ] x)) = r.image k x := by
  let P := projections p X i
  have := fiberFunctor_additive p X i
  have : Module.Finite ℤ_[p.val] (ℤ_[p.val] ⊗[ℤ] Singular(X).homology i) :=
    finite_padic p hpN i s pX hX
  have : IsNoetherian L(N) (L(N) ⊗[ℤ] Singular(X).homology (i + 1)) :=
    noetherian_betti (i + 1) s pX
  exact Coefficients.compare Chains(X) p i hpN (chains_projective X) P.π
    (fun k => ((fiberFunctor p X i).map (reduce p k)).hom) P.compat (fun _ _ => P.ext)
    P.kill P.liftAdd r.e r.compat

/-- Passing to quotients in the square on p-adic generators. -/
private theorem cokernelOfGenerators {H H' : Type} [AddCommGroup H] [mH : Module ℤ H]
    [AddCommGroup H'] [mH' : Module ℤ H'] {R : Type} [CommRing R]
    [mR : Module ℤ R] [@SMulCommClass ℤ R R mR.toSMul _]
    {U V : Type 2} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (a : H →ₗ[ℤ] H') (b : U →ₗ[R] V)
    (e : (R ⊗[ℤ] H) ≃ₗ[R] U) (g : (R ⊗[ℤ] H') ≃ₗ[R] V)
    (h : ∀ x, g (1 ⊗ₜ[ℤ] a x) = b (e (1 ⊗ₜ[ℤ] x))) :
    Nonempty ((V ⧸ b.range) ≃ₗ[R] (R ⊗[ℤ] (H' ⧸ a.range))) := by
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain rfl : mH' = AddCommGroup.toIntModule H' := Subsingleton.elim _ _
  obtain rfl : mR = AddCommGroup.toIntModule R := Subsingleton.elim _ _
  have hs : g.toLinearMap ∘ₗ a.baseChange R = b ∘ₗ e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    have hr : r ⊗ₜ[ℤ] x = r • ((1 : R) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul]
    exact congrArg (r • ·) (h x)
  have he := congrArg LinearMap.range hs
  rw [LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_comp] at he
  exact ⟨(Submodule.Quotient.equiv _ _ g he).symm ≪≫ₗ cokernelBaseChange R a⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Finite coefficient
comparisons for the complex fibres, presented by the isomorphisms `a` and `b`.
This requires identifying Artin comparison with the project's singular
cochains and checking naturality on reductions of integral classes. -/
private theorem finite_complex_reductions
    (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℕ) (f : X ⟶ Y)
    (pX : IsProper X.hom) (pY : IsProper Y.hom) {U V : Scheme.{0}} (g : U ⟶ V)
    (a : U ≅ ((Over.pullback complexSpec(N)).obj X).left)
    (b : V ≅ ((Over.pullback complexSpec(N)).obj Y).left)
    (hg : g ≫ b.hom = a.hom ≫ ((Over.pullback complexSpec(N)).map f).left) :
    ∃ (r : FiniteComparison p X i U) (u : FiniteComparison p Y i V),
      ∀ k x, r.image k (bettiPullback i f x) = (finiteEtaleMap g i).app (coeff p k) (u.image k x) := by
  sorry

/-- From the finite coefficient comparisons, take inverse limits and pass
to cokernels only after obtaining the commuting square over `ℤ_p`. -/
private theorem etale_betti_cokernel (hpN : ¬ p.val ∣ N.val)
    (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℕ) (f : X ⟶ Y)
    (pX : IsProper X.hom) (pY : IsProper Y.hom)
    (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i))
    (hY : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh Y.hom i)) :
    Nonempty ((etaleCohomology p X.hom i ⧸ (etalePullback p i f).range) ≃ₗ[ℤ_[p.val]]
      (ℤ_[p.val] ⊗[ℤ] (bettiCoh X.hom i ⧸ (bettiPullback i f).range))) := by
  obtain ⟨a, b, hf⟩ := fiber_equiv p f
  obtain ⟨r, u, h⟩ := finite_complex_reductions p s t i f pX pY _ a b hf
  obtain ⟨g, hg⟩ := reduction_equiv p hpN i s pX hX r
  obtain ⟨e, he⟩ := reduction_equiv p hpN i t pY hY u
  refine cokernelOfGenerators (bettiPullback i f) (etalePullback p i f) e g fun x =>
    (projections p X i).ext fun k => ?_
  rw [hg, etalePullback_π, he]
  exact h k x

end EtalePullback

section PeriodDescent

open TauCeti
open Masullo.ADI.Primewise
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu)

local notation "Dp[" p "]" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
local notation "DpH[" p "]" => Localization.Away (algebraMap (Polynomial ℤ) Dp[p] h)

/-- Test ideal membership on the cyclic module generated by the residue class.
The completions away from `N` detect its vanishing. -/
private theorem ideal_le_of_dp (I J : Ideal L(N))
    (hIJ : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      I.map (bettiLToDpH N p hpN) ≤ J.map (bettiLToDpH N p hpN)) : I ≤ J := by
  intro x hx
  let K := Submodule.span L(N) {Ideal.Quotient.mk J x}
  have : Subsingleton K := by
    refine (bettiL_jointly_faithfully_flat N).2 K fun p hpN => ?_
    let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
    have : Module.Flat L(N) DpH[p] := (bettiL_jointly_faithfully_flat N).1 p hpN
    exact cyclic_vanish (D := DpH[p]) J x (hIJ p hpN (Ideal.mem_map_of_mem _ hx))
  have hxK : Ideal.Quotient.mk J x ∈ K := Submodule.subset_span (Set.mem_singleton _)
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (congrArg Subtype.val (Subsingleton.elim (⟨_, hxK⟩ : K) 0))

private theorem ideal_eq_of_dp (I J : Ideal L(N))
    (hIJ : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      I.map (bettiLToDpH N p hpN) = J.map (bettiLToDpH N p hpN)) : I = J :=
  le_antisymm (ideal_le_of_dp I J fun p hpN => (hIJ p hpN).le)
    (ideal_le_of_dp J I fun p hpN => (hIJ p hpN).ge)

local notation "Ainf(" p ")" => WittVector p (PreTilt (valuationRing ℂ_[p]) p)
local notation "Tp(" p "," ε ")" => Localization.Away (mu p ℂ_[p] ε)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. At one prime the
coefficient-nerve comparison (I.3.5.3.5), étale specialization and passage
to the algebraic generic fibre identify the two pullback cokernels after
inverting μ. This step precedes change of algebraically closed field. -/
private theorem crystalline_etale_cokernel (p : Nat.Primes) [Fact p.val.Prime]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing ℂ_[p.val])]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing ℂ_[p.val])})
      (valuationRing ℂ_[p.val])]
    (hpN : ¬ p.val ∣ N.val)
    (ε : PreTilt (valuationRing ℂ_[p.val]) p.val) (hε : IsRootSystem p.val ℂ_[p.val] ε)
    (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℕ) (f : X ⟶ Y)
    (pX : IsProper X.hom) (pY : IsProper Y.hom) :
    letI : Algebra D(N) Tp(p.val, ε) := ((algebraMap Ainf(p.val) Tp(p.val, ε)).comp
      ((periodMapDp p ℂ_[p.val] ε hε).comp (bettiDToDp N p hpN))).toAlgebra
    letI : Algebra ℤ_[p.val] Tp(p.val, ε) := ((algebraMap Ainf(p.val) Tp(p.val, ε)).comp
      ((Masullo.ADII.Scholze.periodBaseDp p.val ℂ_[p.val] ε hε).comp PowerSeries.C)).toAlgebra
    Nonempty
      ((Tp(p.val, ε) ⊗[D(N)] (cohomologyD X.hom s i ⧸ (qPullback s t i f).range)) ≃ₗ[Tp(p.val, ε)]
        (Tp(p.val, ε) ⊗[ℤ_[p.val]] (etaleCohomology p X.hom i ⧸ (etalePullback p i f).range))) := by
  sorry

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Cokernel consequence of
(I.3.5.3.6) at one prime in a nonnegative degree. After extending the integral
pullbacks to the period ring, their cokernels are isomorphic. The naturality
square gives this by taking quotients by the images. -/
private theorem period_cokernel (p : Nat.Primes) [Fact p.val.Prime]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing ℂ_[p.val])]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing ℂ_[p.val])})
      (valuationRing ℂ_[p.val])]
    (hpN : ¬ p.val ∣ N.val)
    (ε : PreTilt (valuationRing ℂ_[p.val]) p.val) (hε : IsRootSystem p.val ℂ_[p.val] ε)
    (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℕ) (f : X ⟶ Y)
    (pX : IsProper X.hom) (pY : IsProper Y.hom)
    (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i))
    (hY : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh Y.hom i)) :
    letI : Algebra D(N) Tp(p.val, ε) := ((algebraMap Ainf(p.val) Tp(p.val, ε)).comp
      ((periodMapDp p ℂ_[p.val] ε hε).comp (bettiDToDp N p hpN))).toAlgebra
    Nonempty
      ((Tp(p.val, ε) ⊗[D(N)] (cohomologyD X.hom s i ⧸ (qPullback s t i f).range)) ≃ₗ[Tp(p.val, ε)]
        (Tp(p.val, ε) ⊗[ℤ] (bettiCoh X.hom i ⧸ (bettiPullback i f).range))) := by
  let : Algebra ℤ_[p.val] Tp(p.val, ε) := ((algebraMap Ainf(p.val) Tp(p.val, ε)).comp
    ((Masullo.ADII.Scholze.periodBaseDp p.val ℂ_[p.val] ε hε).comp PowerSeries.C)).toAlgebra
  obtain ⟨a⟩ := crystalline_etale_cokernel p hpN ε hε s t i f pX pY
  obtain ⟨b⟩ := etale_betti_cokernel p hpN s t i f pX pY hX hY
  exact ⟨a ≪≫ₗ b.baseChange ℤ_[p.val] Tp(p.val, ε) _ _ ≪≫ₗ
    cancelInt (H := bettiCoh X.hom i ⧸ (bettiPullback i f).range)⟩

/-- The period comparison on cokernels identifies the determinantal ideals
after extension to `D_p[1/h]`, by faithful flatness of the localized period map. -/
private theorem period_fitting (p : Nat.Primes) [Fact p.val.Prime]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing ℂ_[p.val])]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing ℂ_[p.val])})
      (valuationRing ℂ_[p.val])]
    (hpN : ¬ p.val ∣ N.val)
    (ε : PreTilt (valuationRing ℂ_[p.val]) p.val) (hε : IsRootSystem p.val ℂ_[p.val] ε)
    (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℕ) (f : X ⟶ Y)
    (pX : IsProper X.hom) (pY : IsProper Y.hom)
    (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i))
    (hY : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh Y.hom i))
    [Module.Finite L(N) (QY X.hom s i)] [Module.Finite L(N) (VY X.hom i)] (n : ℕ) :
    (fittingIdeal L(N) (QY X.hom s i ⧸ (fQStar s t i f).range) n).map (bettiLToDpH N p hpN) =
      (fittingIdeal L(N) (VY X.hom i ⧸ (fBStar i f).range) n).map (bettiLToDpH N p hpN) := by
  let b := periodMapDpH p ℂ_[p.val] ε hε
  let l := bettiLToDpH N p hpN
  let d := bettiDToDp N p hpN
  let u := (algebraMap Ainf(p.val) Tp(p.val, ε)).comp ((periodMapDp p ℂ_[p.val] ε hε).comp d)
  have hsq : u = (b.comp l).comp (algebraMap D(N) L(N)) :=
    (congrArg (fun z : Dp[p] →+* Tp(p.val, ε) => z.comp d)
      (periodMapDpH_spec p ℂ_[p.val] ε hε).symm).trans
      (congrArg (fun z : D(N) →+* DpH[p] => b.comp z) (bettiLToDpH_spec N p hpN).symm)
  refine descendFitting l b (periodMapDp_faithfullyFlat p ℂ_[p.val] ε hε).2 ?_ n
  exact tensorCokernels (qPullback s t i f) (bettiPullback i f) (fBStar i f)
    (fBStar_tmul i f) u (b.comp l) hsq (period_cokernel p hpN ε hε s t i f pX pY hX hY)

end PeriodDescent

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Clause c4. For a single
morphism, if both degree-`i` Betti groups with coefficients in `B` are torsion-free,
there are independently chosen comparisons making the square over `L` commute. -/
theorem exists_comparison_single (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    (pX : IsProper X.hom) (pY : IsProper Y.hom)
    (hX : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh X.hom i))
    (hY : Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh Y.hom i)) :
    ∃ (gX : QY X.hom s i ≃ₗ[L(N)] VY X.hom i)
      (gY : QY Y.hom t i ≃ₗ[L(N)] VY Y.hom i),
      gX.toLinearMap ∘ₗ fQStar s t i f = fBStar i f ∘ₗ gY.toLinearMap := by
  obtain ⟨eX⟩ := exists_comparison X.hom s i pX
  obtain ⟨eY⟩ := exists_comparison Y.hom t i pY
  cases i with
  | negSucc i =>
    have : Subsingleton (VY X.hom (.negSucc i)) :=
      inferInstanceAs (Subsingleton (L(N) ⊗[ℤ] PUnit))
    exact ⟨eX, eY, Subsingleton.elim _ _⟩
  | ofNat i =>
    obtain ⟨_, _⟩ := bettiL_pid N
    obtain ⟨_, _⟩ := bpb347_free s pX i hX
    obtain ⟨_, _⟩ := bpb347_free t pY i hY
    have := Module.Free.of_equiv eX.symm
    have := Module.Finite.equiv eX.symm
    refine matchOfFitting eY eX (fQStar s t i f) (fBStar i f) fun n =>
      ideal_eq_of_dp _ _ fun p hpN => ?_
    let : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨_, _, ε, hε, -, -⟩ := Masullo.ADII.Scholze.periodRing_witness p.val
    exact period_fitting p hpN ε hε s t i f pX pY hX hY n

/-! ### Extension of a commuting square -/

section Extension

variable {L K K' : Type*} [CommRing L] [CommRing K] [CommRing K'] [Algebra L K] [Algebra L K']
  {Q₁ Q₂ V₁ V₂ : Type*} [AddCommGroup Q₁] [Module L Q₁] [AddCommGroup Q₂] [Module L Q₂]
  [AddCommGroup V₁] [Module L V₁] [AddCommGroup V₂] [Module L V₂]

private theorem bpb347_scalar (φ : K →ₐ[L] K') (a : Q₁ →ₗ[L] Q₂) (x : K ⊗[L] Q₁) :
    a.baseChange K' (scalarMap L Q₁ φ x) = scalarMap L Q₂ φ (a.baseChange K x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k x => rw [scalarMap_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, scalarMap_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Paper: Complete Proposition I.3.5.3.3, p. 105. The naturality square is
preserved by arbitrary extension of scalars, including nonflat maps. -/
theorem extendEquiv_square (φ : K →ₐ[L] K') (a : Q₁ →ₗ[L] Q₂) (b : V₁ →ₗ[L] V₂)
    (g₁ : (K ⊗[L] Q₁) ≃ₗ[K] (K ⊗[L] V₁)) (g₂ : (K ⊗[L] Q₂) ≃ₗ[K] (K ⊗[L] V₂))
    (h : g₂.toLinearMap ∘ₗ a.baseChange K = b.baseChange K ∘ₗ g₁.toLinearMap) :
    (extendEquiv φ g₂).toLinearMap ∘ₗ a.baseChange K' =
      b.baseChange K' ∘ₗ (extendEquiv φ g₁).toLinearMap := by
  have he (x : K ⊗[L] Q₁) : extendEquiv φ g₂ (a.baseChange K' (scalarMap L Q₁ φ x)) =
      b.baseChange K' (extendEquiv φ g₁ (scalarMap L Q₁ φ x)) := by
    rw [bpb347_scalar, extendEquiv_scalarMap, extendEquiv_scalarMap, bpb347_scalar]
    exact congrArg (scalarMap L V₂ φ) (LinearMap.congr_fun h x)
  apply TensorProduct.AlgebraTensorModule.ext
  intro k x
  have h1 := he (1 ⊗ₜ[L] x)
  rw [scalarMap_tmul, map_one] at h1
  rw [show k ⊗ₜ[L] x = k • ((1 : K') ⊗ₜ[L] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul]
  exact congrArg (k • ·) h1

end Extension

section Diagram

/-- Paper: Complete Proposition I.3.5.3.3, p. 105. Clause c6, part (3).
For every small diagram of smooth proper `B`-schemes, the product of full
comparison torsors has a unique subfunctor cut out by the pullback equations.
The projections pick the same comparison for every occurrence of an object. -/
theorem compatibleComparisons {J : Type v} [SmallCategory J] [Small.{u} J]
    (F : J ⥤ Over Base(N)) (s : ∀ j, Smooth (F.obj j).hom) (i : ℤ)
    (p : ∀ j, IsProper (F.obj j).hom) :
    let T := fun j => isomFunctor.{u} N L(N) L(N)
      (QY (F.obj j).hom (s j) i) (VY (F.obj j).hom i)
    (∀ j, IsTorsorUnder (autFunctor.{u} N L(N) (VY (F.obj j).hom i)) (T j)
      fun _ a β => β ≪≫ₗ a) ∧
    ∃! S : Subfunctor (∏ᶜ T), ∀ (R : CommAlgCat.{u} B(N)) (g : (∏ᶜ T).obj R),
      g ∈ S.obj R ↔ ∀ (j k : J) (a : j ⟶ k),
        ((Pi.π T j).app R g).toLinearMap ∘ₗ
            (fQStar (s j) (s k) i (F.map a)).baseChange (loopRing N R) =
          (fBStar i (F.map a)).baseChange (loopRing N R) ∘ₗ
            ((Pi.π T k).app R g).toLinearMap := by
  intro T
  refine ⟨fun j => comparisons_isTorsorUnder _ (s j) i (p j), ?_⟩
  let P (R : CommAlgCat.{u} B(N)) (g : (∏ᶜ T).obj R) :=
    ∀ (j k : J) (a : j ⟶ k),
      ((Pi.π T j).app R g).toLinearMap ∘ₗ
          (fQStar (s j) (s k) i (F.map a)).baseChange (loopRing N R) =
        (fBStar i (F.map a)).baseChange (loopRing N R) ∘ₗ
          ((Pi.π T k).app R g).toLinearMap
  have stable {R R' : CommAlgCat.{u} B(N)} (φ : R ⟶ R') (g : (∏ᶜ T).obj R)
      (hg : P R g) : P R' ((∏ᶜ T).map φ g) := by
    intro j k a
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact extendEquiv_square (loopMap φ) (fQStar (s j) (s k) i (F.map a)) (fBStar i (F.map a))
      ((Pi.π T k).app R g) ((Pi.π T j).app R g) (hg j k a)
  refine ⟨⟨fun R => {g | P R g}, fun φ _ hg => stable φ _ hg⟩, fun _ _ => Iff.rfl, ?_⟩
  intro S hS
  exact Subfunctor.ext (funext fun R => Set.ext fun g => hS R g)

end Diagram

/-! ### A nonzero square in unequal ranks -/

section Witness

private theorem bpb347_lines (N : ℕ+) (d : ℕ) :
    Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh (projLineBPow N d).hom 2) ∧
    Module.finrank L(N) (VY (projLineBPow N d).hom 2) = d := by
  have : IsDomain B(N) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Int.natCast_ne_zero.mpr N.ne_zero))
  have : IsDomain L(N) := (bettiL_pid N).1
  obtain ⟨e⟩ := (betti_lines N d 2).2
  have := Module.Free.of_equiv e.symm
  refine ⟨inferInstance, (bpb347_tensor (L := L(N)) e).2.2.trans ?_⟩
  exact Nat.choose_one_right d

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, and Proposition I.3.5.3.3, p. 105.
The projection from two projective lines to one and its diagonal section
give a comparison square in degree two with injective pullbacks from rank
one to rank two. The same comparisons work for the section in the reverse direction. -/
theorem projectiveLines_pullbacks (N : ℕ+) :
    let A := projLineBPow N 2
    let C := projLineBPow N 1
    ∃ (s : Smooth A.hom) (t : Smooth C.hom) (f : A ⟶ C) (r : C ⟶ A),
      r ≫ f = 𝟙 C ∧ (∀ j, Smooth ((ComposableArrows.mk₁ f).obj j).hom ∧
        IsProper ((ComposableArrows.mk₁ f).obj j).hom) ∧
      Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh A.hom 2) ∧
      Module.IsTorsionFree B(N) (B(N) ⊗[ℤ] bettiCoh C.hom 2) ∧
      Module.finrank L(N) (VY C.hom 2) = 1 ∧ Module.finrank L(N) (VY A.hom 2) = 2 ∧
      Function.Injective (qPullback s t 2 f) ∧ Function.Injective (bettiPullback 2 f) ∧
      Function.Injective (fQStar s t 2 f) ∧ Function.Injective (fBStar 2 f) ∧
      ∃ (gA : QY A.hom s 2 ≃ₗ[L(N)] VY A.hom 2) (gC : QY C.hom t 2 ≃ₗ[L(N)] VY C.hom 2),
        gA.toLinearMap ∘ₗ fQStar s t 2 f = fBStar 2 f ∘ₗ gC.toLinearMap ∧
        gC.toLinearMap ∘ₗ fQStar t s 2 r = fBStar 2 r ∘ₗ gA.toLinearMap := by
  intro A C
  let π (d : ℕ) := Pi.π (fun _ : Fin d => projLineB N)
  let f : A ⟶ C := Pi.lift (f := fun _ : Fin 1 => projLineB N) (fun _ => π 2 0)
  let r : C ⟶ A := Pi.lift (f := fun _ : Fin 2 => projLineB N) (fun _ => π 1 0)
  have hr : r ≫ f = 𝟙 C := by
    apply Pi.hom_ext (f := fun _ : Fin 1 => projLineB N)
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    dsimp only [f, r, π, A, C, projLineBPow]
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
  obtain ⟨s, pA, -⟩ := projLineBPow_geometry N 2
  obtain ⟨t, pC, -⟩ := projLineBPow_geometry N 1
  obtain ⟨hA, nA⟩ := bpb347_lines N 2
  obtain ⟨hC, nC⟩ := bpb347_lines N 1
  obtain ⟨gC⟩ := exists_comparison C.hom t 2 pC
  obtain ⟨gA, h⟩ := comparison_of_section s t 2 f r hr pA pC hA hC gC
  have e := pullbacks_comp t s t 2 r f
  rw [hr, (pullbacks_id t 2).1, (pullbacks_id t 2).2] at e
  refine ⟨s, t, f, r, hr, ?_, hA, hC, nC, nA, ?_, ?_, ?_, ?_, gA, gC, h⟩
  · intro j
    match j with
    | 0 => exact ⟨s, pA⟩
    | 1 => exact ⟨t, pC⟩
  · have hq := qPullback_comp t s t 2 r f
    rw [hr, qPullback_id] at hq
    exact Function.LeftInverse.injective (g := qPullback t s 2 r) fun x =>
      LinearMap.congr_fun hq.symm x
  · have hb := bettiPullback_comp 2 r f
    rw [hr, bettiPullback_id] at hb
    exact Function.LeftInverse.injective (g := bettiPullback 2 r) fun x =>
      LinearMap.congr_fun hb.symm x
  · exact Function.LeftInverse.injective (g := fQStar t s 2 r) fun x => LinearMap.congr_fun e.1.symm x
  · exact Function.LeftInverse.injective (g := fBStar 2 r) fun x => LinearMap.congr_fun e.2.symm x

end Witness

end Masullo.Complete.BettiLattices
