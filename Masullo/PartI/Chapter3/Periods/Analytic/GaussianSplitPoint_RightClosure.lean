module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightMod3
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightClosure_Stage
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightClosure_Imports

/-!
# The level-`1` point evaluation on the Gaussian fibre at 3

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104. This file supplies the canonical level-`1`
functional on the first finite stage of the point model that `no_gaussian_descent_of_point_values`
(`GaussianSplitPoint_RightMod3`) takes as input.

* `pointRigidIso`: the formal generic fibre of the one-chart model of `Spf 𝒪[C]` is the ground
  affinoid `Spa(C, 𝒪[C])`. The proof compares both with the chart of a zero-variable
  presentation of `C`, using the universal property of the chart.
* `point_sieve`: on the rigid site of the point, every covering sieve contains every arrow out of
  the terminal object. Covers are jointly surjective, and every étale space over the point with a
  point has a section (`stage_existsUnique_lift`).
* `pointSectionsEquiv`: hence the sheafification unit is an isomorphism at the terminal object,
  and the sections of the constant sheaf `ℤ/p^k` are `ℤ/p^k`.
* `chartSectionEquiv`: for every model, degree-zero classes of the derived evaluation at level `k`
  are exactly the ordinary sections of the constant sheaf.
* `pointStageOneEquiv`, `pointStageOneLinear`: the first finite stage of the point is `ℤ/3`, and
  the resulting map to `T₃ ⧸ (3)` is `ℤ₃`-linear. `pointSplitEvalPlus` and `pointSplitEvalMinus`
  are the two canonical mod-`3` split-point evaluations.
* `pointStageOneEquiv_projection_bettiSection`: at a point of the integral model, the canonical
  level-`1` value of the integral étale class of a Betti class is the value of the attached rigid
  section (`splitSectionValue`).
* `no_gaussian_descent_of_mod3_q_ratios` and `no_gaussian_descent_of_section_values`: the c5
  obstruction for the canonical functional. In the second form the right-hand hypotheses are
  values in `ℤ/3` of ordinary constant-sheaf sections at the two split points.

The values themselves are not computed here. That needs the Artin comparison and the `ℚ̄ → ℂ₃`
field change at the actual `ℂ`- and `ℂ₃`-points of the Gaussian scheme.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification TauCeti TauCeti.Huber
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section ZeroPresentation

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The presentation of `K` over itself by zero variables. -/
private def zeroPresentation (π : K) (hπ : TauCeti.Huber.IsPseudoUniformizer π) :
    Presentation K K where
  π := π
  pseudo := hπ
  d := 0
  q := MvPolynomial.aeval fun _ => 0
  onto x := ⟨MvPolynomial.C x, by rw [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]⟩

/-- The zero-variable model of the presentation over the valuation ring. -/
private def zeroModel (π : 𝒪[K]) (hπ : TauCeti.Huber.IsPseudoUniformizer (π : K)) :
    Model (zeroPresentation K (π : K) hπ) π where
  q := MvPolynomial.aeval fun _ => 0
  onto x := ⟨MvPolynomial.C x, by rw [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]⟩
  scalar a := by rw [Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]; rfl
  gen i := Fin.elim0 i
  param := by rw [Algebra.algebraMap_self_apply]; rfl

/-- The one-chart model open of `Spec 𝒪[K]` over itself, with generic ring `K`. -/
private def zeroOpen (π : 𝒪[K]) (hπ : TauCeti.Huber.IsPseudoUniformizer (π : K)) :
    ModelOpen (𝟙 (Spec (CommRingCat.of 𝒪[K]))) where
  R := 𝒪[K]
  j := 𝟙 _
  base_eq := by
    rw [Category.id_comp]
    exact (AlgebraicGeometry.Spec.map_id _).symm
  π := π
  hπ := hπ
  A := K
  loc := by
    rw [Algebra.algebraMap_self_apply]
    exact field_localization π hπ
  P := zeroPresentation K (π : K) hπ
  M := zeroModel K π hπ

/-- The one-chart model cover of `Spec 𝒪[K]` built from `zeroOpen`. -/
private def zeroCover (π : 𝒪[K]) (hπ : TauCeti.Huber.IsPseudoUniformizer (π : K)) :
    ModelCover (𝟙 (Spec (CommRingCat.of 𝒪[K]))) where
  I := Unit
  U _ := zeroOpen K π hπ
  cover y := ⟨(), y, rfl⟩

end ZeroPresentation

section ChartGround

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem ground_overField : OverField (K := K) (ground K) (RingHom.id K) :=
  ⟨Pair.Hom.id _, fun _ => by rw [Pair.Hom.toRingHom_id]; rfl⟩

/-- The structure map of the zero-variable chart to the ground affinoid. -/
private def chartToGround (π : K) (hπ : TauCeti.Huber.IsPseudoUniformizer π) :
    ((zeroPresentation K π hπ).chart 0).space ⟶ (ground K).space :=
  Test.map ((zeroPresentation K π hπ).point_over 0).choose

/-- The point of the zero-variable chart given by the ground field itself. -/
private def groundToChart (π : K) (hπ : TauCeti.Huber.IsPseudoUniformizer π) :
    (ground K).space ⟶ ((zeroPresentation K π hπ).chart 0).space :=
  ((zeroPresentation K π hπ).represents 0 (B := ground K) (RingHom.id K) (ground_overField K)
    (fun i => by exact Fin.elim0 i)).exists.choose

private theorem eval_groundToChart (π : K) (hπ : TauCeti.Huber.IsPseudoUniformizer π) :
    (zeroPresentation K π hπ).eval 0 (groundToChart K π hπ) = RingHom.id K :=
  ((zeroPresentation K π hπ).represents 0 (B := ground K) (RingHom.id K) (ground_overField K)
    (fun i => by exact Fin.elim0 i)).exists.choose_spec

private theorem pull_chartToGround (π : K) (hπ : TauCeti.Huber.IsPseudoUniformizer π) (k : K) :
    (Test.pull (chartToGround K π hπ)).toRingHom k = (zeroPresentation K π hπ).point 0 k := by
  exact (congrArg (fun u => Pair.Hom.toRingHom u k)
    (Test.pull_map (B := (zeroPresentation K π hπ).chart 0) (C := ground K)
      ((zeroPresentation K π hπ).point_over 0).choose)).trans
    (((zeroPresentation K π hπ).point_over 0).choose_spec k).symm

/-- The zero-variable chart of `K` is the ground affinoid `Spa(K, 𝒪[K])`. -/
private def chartGroundIso (π : K) (hπ : TauCeti.Huber.IsPseudoUniformizer π) :
    ((zeroPresentation K π hπ).chart 0).space ≅ (ground K).space where
  hom := chartToGround K π hπ
  inv := groundToChart K π hπ
  hom_inv_id := by
    apply (zeroPresentation K π hπ).eval_injective 0
    rw [Presentation.eval_comp, eval_groundToChart, Presentation.eval_id]
    ext k
    exact pull_chartToGround K π hπ k
  inv_hom_id := by
    apply Test.pull_injective
    apply Pair.Hom.ext
    rw [Test.pull_comp, Pair.Hom.toRingHom_comp, Test.pull_id]
    ext k
    exact (congrArg _ (pull_chartToGround K π hπ k)).trans
      (RingHom.congr_fun (eval_groundToChart K π hπ) k)

end ChartGround

section PointRigid

open TauCeti.PreAdicSpace

/-- A surjective open immersion of adic spaces is an isomorphism. -/
private def openIso {X Y : TauCeti.AdicSpace.{0}} (f : X.obj ⟶ Y.obj)
    (hf : IsOpenImmersion f) (h : Function.Surjective f.base) : X ≅ Y := by
  let e : Y.obj ⟶ Y.obj := 𝟙 _
  have he : Set.range e.base ⊆ Set.range f.base := fun y _ => h y
  let g := IsOpenImmersion.lift f (𝟙 Y.obj) he
  have hg : g ≫ f = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨ObjectProperty.homMk f, ObjectProperty.homMk g,
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ hg⟩
  change f ≫ g = 𝟙 _
  rw [← cancel_mono f, Category.assoc, hg, Category.comp_id, Category.id_comp]

/-- The formal generic fibre of the zero-variable model is the ground affinoid. -/
private def zeroRigidIso (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (π : 𝒪[K]) (hπ : TauCeti.Huber.IsPseudoUniformizer (π : K)) :
    (zeroCover K π hπ).rigid ≅ (ground K).space :=
  (openIso (X := ((zeroOpen K π hπ).domain .formal).space) (Y := (zeroCover K π hπ).rigid)
    (AOmega.Specialization.inclusion (zeroCover K π hπ) ()) (AOmega.Specialization.inclusion_open _ _) (fun y => by
      obtain ⟨⟨⟩, hy⟩ := ((zeroCover K π hπ).atlas .formal).cover y
      exact hy)).symm ≪≫ (zeroOpen K π hπ).chartIso.symm ≪≫ chartGroundIso K (π : K) hπ

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

private theorem pseudo_l : TauCeti.Huber.IsPseudoUniformizer ((l.val : 𝒪[c.C]) : c.C) := by
  rw [Subring.coe_natCast]
  exact Period.pseudo c

/-- The formal generic fibre of the one-chart model `pointModel c` of `Spf 𝒪[C]` is the ground
affinoid `Spa(C, 𝒪[C])`. -/
def pointRigidIso : (pointModel c).rigid ≅ (ground c.C).space :=
  AOmega.GlobalComparison.rigidChange c (pointModel c) (zeroCover c.C _ (pseudo_l c)) ≪≫
    zeroRigidIso c.C _ (pseudo_l c)

end PointRigid

section PointSieve

open AnalyticSite AnalyticEtale AOmega.GaussianSplit ProEtale

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

/-- Every étale space over the ground affinoid with a point has a section. -/
private theorem ground_section (W : AnalyticEtale (ground c.C).space) (w : ((toAdic (ground c.C).space).obj W).obj) :
    Nonempty (AnalyticEtale.base (ground_isLocallyNoetherianAnalytic c.C) ⟶ W) := by
  let hG := ground_isLocallyNoetherianAnalytic c.C
  let Q : AnalyticEtale (AdicSpace.ofPair (Analytification.base c.C) (ground c.C).sheaf) := AnalyticEtale.base hG
  let eQ : Q.obj.left ≅ (ground c.C).space := Iso.refl _
  have hid : eQ.inv ≫ Q.π = 𝟙 (ground c.C).space := Category.id_comp _
  have hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf (eQ.inv ≫ Q.π)).toRingHom := by
    have h2 (y : c.C) : (AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom y = y := by
      erw [hid]
      exact RingHom.congr_fun (Test.pull_id (ground c.C)) y
    exact fun y => ⟨y, h2 y⟩
  obtain ⟨t, -, -⟩ := stage_existsUnique_lift c (ground c.C).sheaf Q eQ hsurj W w
    (((groundUnique c.C).uniq _).trans ((groundUnique c.C).uniq _).symm)
  exact ⟨t⟩

/-- Every étale space over the formal generic fibre of the point with a point has a section. -/
private theorem point_section (V : AnalyticEtale (pointModel c).rigid) (v : ((toAdic (pointModel c).rigid).obj V).obj) :
    Nonempty (AnalyticEtale.base (rigid_analytic (pointModel c)) ⟶ V) := by
  let φ := pointRigidIso c
  have hW : AdicSpace.IsEtaleLocalDescription (V.π ≫ φ.hom) :=
    MorphismProperty.RespectsIso.postcomp _ φ.hom _ V.etale
  let W : AnalyticEtale (ground c.C).space := mk (V.π ≫ φ.hom) hW
  obtain ⟨t⟩ := ground_section c W v
  let m : (ground c.C).space ⟶ (toAdic (pointModel c).rigid).obj V := (toAdic (ground c.C).space).map t
  have hm : m ≫ V.π ≫ φ.hom = 𝟙 (ground c.C).space := w t
  have hm' : (φ.hom ≫ m) ≫ V.π = 𝟙 (pointModel c).rigid := by
    rw [← cancel_mono φ.hom, Category.assoc, Category.assoc, hm,
      Category.comp_id, Category.id_comp]
  exact ⟨homMk (U := AnalyticEtale.base (rigid_analytic (pointModel c))) (φ.hom ≫ m) hm'⟩

/-- Paper: Complete I.3.5.3.2 c5, p. 104. On the rigid analytic étale site of the point (in any
presentation of its topology), every covering sieve contains every arrow out of the terminal
object. Covering families are jointly surjective, and every étale space over the point with a
point has a section. -/
theorem point_sieve (A : FiniteStage.Chart (pointModel c).rigid) :
    ∀ (U : AnalyticEtale (pointModel c).rigid) (R : Sieve U), R ∈ A.J U → ∀ u : A.T ⟶ U, R u := by
  intro U R hR u
  rw [A.eq] at hR
  have hX := rigid_analytic (pointModel c)
  have hT : R.pullback u ∈ topology (pointModel c).rigid A.T :=
    (topology (pointModel c).rigid).pullback_stable u hR
  let b := AnalyticEtale.base hX
  let x : ((toAdic (pointModel c).rigid).obj A.T).obj :=
    ((toAdic (pointModel c).rigid).map (A.terminal.from b)).hom.base
      ((pointRigidIso c).inv.hom.base (groundPt c.C))
  obtain ⟨V, f, hf, ⟨v, -⟩⟩ := (mem_topology hX).mp hT x
  obtain ⟨σ⟩ := point_section c V v
  have hg : ((baseIsTerminal hX).from A.T ≫ σ) ≫ f = 𝟙 A.T := A.terminal.hom_ext _ _
  have h := (R.pullback u).downward_closed hf ((baseIsTerminal hX).from A.T ≫ σ)
  rw [hg, Sieve.pullback_apply, Category.id_comp] at h
  exact h

end PointSieve

section PointSections

open AnalyticSite AnalyticEtale AOmega.GaussianSplit

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

local notation "AbP" => (AddCommGrpCat : Type 2)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. On the rigid site of the point, the global sections of
the constant sheaf with value `Z` are `Z`, through the sheafification unit at the terminal
object. -/
def pointSectionsIso (A : FiniteStage.Chart (pointModel c).rigid) (Z : AbP) :
    Z ≅ ((sheafSections A.J AbP).obj (op A.T)).obj ((constantSheaf A.J AbP).obj Z) :=
  haveI := isIso_toSheafify_app_of_point A.J A.T (point_sieve c A) ((Functor.const _).obj Z)
  asIso ((toSheafify A.J ((Functor.const _).obj Z)).app (op A.T))

end PointSections

section ChartSections

open CategoryTheory.Abelian
open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Y : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])} (D : ModelCover a)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "S(" D ")" => ProEtale.analyticData (ModelCover.rigid D) (rigid_analytic D)
local notation "I(" D ")" => InjectiveResolution.of (constantTower S(D) p.val)
local notation "Sec(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart d D)) Ab₁) (op (Chart.T (rigidChart d D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k))
local notation "Cst(" D "," k ")" =>
  Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The level-`k` stage of the point model in degree zero is
`ℤ/p^k`: degree-zero classes are ordinary sections of the constant sheaf (`chartSectionEquiv`),
and on the rigid site of the point these are the constant values (`pointSectionsIso`). -/
def pointStageEquiv (k : ℕ) :
    stage d (pointModel (cyclo d)) 0 k ≃+ ZMod (p.val ^ k) :=
  (chartSectionEquiv d (pointModel (cyclo d)) k).symm.trans
    (((pointSectionsIso (cyclo d) (rigidChart d (pointModel (cyclo d)))
      (coefficients p k)).symm.addCommGroupIsoToAddEquiv).trans AddEquiv.ulift)

/-- The inverse of `pointStageEquiv` is the class of the constant section. -/
theorem pointStageEquiv_symm_apply (k : ℕ) (z : ZMod (p.val ^ k)) :
    (pointStageEquiv d k).symm z = chartSection d (pointModel (cyclo d)) k
      ((pointSectionsIso (cyclo d) (rigidChart d (pointModel (cyclo d)))
        (coefficients p k)).hom (ULift.up z)) := by
  rw [pointStageEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm, chartSectionEquiv_apply]
  rfl

/-- The first finite stage of the point model is `ℤ/p`. -/
def pointStageOneEquiv : stage d (pointModel (cyclo d)) 0 1 ≃+ ZMod p.val :=
  (pointStageEquiv d 1).trans (ZMod.ringEquivCongr (pow_one p.val)).toAddEquiv

/-- `p` kills the first finite stage of the point model. -/
theorem pointStageOne_nsmul (x : stage d (pointModel (cyclo d)) 0 1) : p.val • x = 0 := by
  apply (pointStageOneEquiv d).injective
  rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end ChartSections

section Linear

variable {q : ℕ} [Fact q.Prime] {M M' : Type*} [AddCommGroup M] [Module ℤ_[q] M]
  [AddCommGroup M'] [Module ℤ_[q] M']

/-- On a `ℤ_[q]`-module killed by `q`, a scalar acts through its residue modulo `q`. -/
private theorem smul_eq_appr (hM : ∀ x : M, q • x = 0) (r : ℤ_[q]) (x : M) :
    r • x = r.appr 1 • x := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec 1 r)
  rw [pow_one] at hs
  have hr : r = ((r.appr 1 : ℕ) : ℤ_[q]) + s * (q : ℤ_[q]) := by rw [hs]; ring
  calc r • x = (((r.appr 1 : ℕ) : ℤ_[q]) + s * (q : ℤ_[q])) • x := congrArg (· • x) hr
    _ = r.appr 1 • x := by
      rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hM, smul_zero,
        add_zero]

/-- An additive map between `ℤ_[q]`-modules killed by `q` is `ℤ_[q]`-linear. -/
private def linearOfKilled (f : M →+ M') (hM : ∀ x : M, q • x = 0)
    (hM' : ∀ y : M', q • y = 0) : M →ₗ[ℤ_[q]] M' where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [RingHom.id_apply, smul_eq_appr hM, smul_eq_appr hM' r (f x)]
    exact map_nsmul f _ x

end Linear

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance closurePrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section PointLinear

open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage EtaleComparison

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable (d : PeriodData 2 three)

local instance closureW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local instance closurePadicT : Algebra ℤ_[3] T₃ := (ProperBeta.padicScalars d).toAlgebra
local notation "St₃" => stage d (pointModel (cyclo d)) 0 1

/-- `3 = 0` in `T₃ ⧸ (3)`. -/
private theorem three_eq_zero_mod3 : (3 : M₃) = 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span {(3 : T₃)})) 3]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- The inclusion `ℤ/3 → T₃ ⧸ (3)`. -/
def toMod3 : ZMod 3 →+ M₃ :=
  ZMod.lift 3 ⟨Int.castAddHom M₃, by
    show ((3 : ℤ) : M₃) = 0
    rw [Int.cast_ofNat]
    exact three_eq_zero_mod3 d⟩

theorem toMod3_natCast (n : ℕ) : toMod3 d (n : ZMod 3) = (n : M₃) := by
  rw [← Int.cast_natCast, toMod3, ZMod.lift_coe]
  show ((n : ℤ) : M₃) = n
  rw [Int.cast_natCast]

private theorem mod3_nsmul (y : M₃) : 3 • y = 0 := by
  rw [nsmul_eq_mul, Nat.cast_ofNat, three_eq_zero_mod3, zero_mul]

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The canonical level-`1` functional on the first finite
stage of the point model: the identification of the stage with `ℤ/3` (`pointStageOneEquiv`),
followed by `ℤ/3 → T₃ ⧸ (3)`. It is `ℤ₃`-linear because `3` kills both sides. -/
def pointStageOneLinear : St₃ →ₗ[ℤ_[3]] M₃ :=
  linearOfKilled ((toMod3 d).comp (pointStageOneEquiv d).toAddMonoidHom)
    (fun x => pointStageOne_nsmul d x) (mod3_nsmul d)

theorem pointStageOneLinear_apply (x : St₃) :
    pointStageOneLinear d x = toMod3 d (pointStageOneEquiv d x) := by rfl

variable (e : Embeddings three)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The canonical mod-`3` evaluation at the first split
point (coordinate `integralRoot e`, matching the first Betti coordinate). -/
def pointSplitEvalPlus : formalH d gaussian.hom gs gp 0 →ₗ[T₃] M₃ :=
  splitEvalMod3 d (pointStageOneLinear d) (integralRoot e) (integralRoot_sq e)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The canonical mod-`3` evaluation at the second split
point (coordinate `-integralRoot e`, matching the second Betti coordinate). -/
def pointSplitEvalMinus : formalH d gaussian.hom gs gp 0 →ₗ[T₃] M₃ :=
  splitEvalMod3 d (pointStageOneLinear d) (-integralRoot e) (neg_integralRoot_sq e)

/-- `pointSplitEvalPlus`, unfolded. -/
theorem pointSplitEvalPlus_def :
    pointSplitEvalPlus d e =
      splitEvalMod3 d (pointStageOneLinear d) (integralRoot e) (integralRoot_sq e) := by
  rfl

/-- `pointSplitEvalMinus`, unfolded. -/
theorem pointSplitEvalMinus_def :
    pointSplitEvalMinus d e =
      splitEvalMod3 d (pointStageOneLinear d) (-integralRoot e) (neg_integralRoot_sq e) := by
  rfl

end PointLinear

section SectionValues

open CategoryTheory.Abelian
open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage EtaleComparison

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Sec(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart d D)) Ab₁) (op (Chart.T (rigidChart d D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients p k))

/-- The value in `ℤ/p` of a level-`1` constant-sheaf section on the rigid site of the point. -/
def pointValue : (Sec(pointModel (cyclo d),1) : Ab₁) ≃+ ZMod p.val :=
  (((pointSectionsIso (cyclo d) (rigidChart d (pointModel (cyclo d)))
      (coefficients p 1)).symm.addCommGroupIsoToAddEquiv).trans AddEquiv.ulift).trans
    (ZMod.ringEquivCongr (pow_one p.val)).toAddEquiv

/-- On the class of an ordinary section, `pointStageOneEquiv` is its value. -/
theorem pointStageOneEquiv_chartSection (x : (Sec(pointModel (cyclo d),1) : Ab₁)) :
    pointStageOneEquiv d (chartSection d (pointModel (cyclo d)) 1 x) = pointValue d x := by
  rw [← chartSectionEquiv_apply]
  change (ZMod.ringEquivCongr (pow_one p.val)).toAddEquiv
      ((((pointSectionsIso (cyclo d) (rigidChart d (pointModel (cyclo d)))
        (coefficients p 1)).symm.addCommGroupIsoToAddEquiv).trans AddEquiv.ulift)
        ((chartSectionEquiv d (pointModel (cyclo d)) 1).symm
          (chartSectionEquiv d (pointModel (cyclo d)) 1 x))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

end SectionValues

section SplitValues

open CategoryTheory.Abelian
open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage EtaleComparison
open Masullo.ADI.Scholze

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

variable {p : Nat.Primes} [Fact p.val.Prime] (dp : PeriodData 2 p)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Sec(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart dp D)) Ab₁) (op (Chart.T (rigidChart dp D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart dp D)) Ab₁) (coefficients p k))

/-- The value in `ℤ/p` at a point `f` of the integral model of the Gaussian scheme of a level-`1`
rigid section `x` of its model: pull `x` back along the rigid chart map of `f` and read off the
constant value on the point. -/
def splitSectionValue
    (f : Spec (CommRingCat.of 𝒪[(cyclo dp).C]) ⟶ Limits.pullback gaussian.hom (base dp))
    (hf : f ≫ structureMap dp gaussian.hom = 𝟙 _)
    (x : (Sec(model dp gaussian.hom gs,1) : Ab₁)) : ZMod p.val :=
  letI := properStructure dp gaussian.hom gp
  pointValue dp ((rigidChart dp (model dp gaussian.hom gs)).pullSection
    (rigidChart dp (pointModel (cyclo dp)))
    ((pointModel (cyclo dp)).map (model dp gaussian.hom gs) Side.formal f hf) (coefficients p 1) x)

/-- Paper: Complete I.3.5.3.2 c5, p. 104. At a point `f` of the integral model, the canonical
level-`1` value of the analytic pullback of the integral étale class of a Betti class `b` is the
value at `f` of the attached rigid section. -/
theorem pointStageOneEquiv_projection_bettiSection
    (f : Spec (CommRingCat.of 𝒪[(cyclo dp).C]) ⟶ Limits.pullback gaussian.hom (base dp))
    (hf : f ≫ structureMap dp gaussian.hom = 𝟙 _) (e : Embeddings p)
    (b : bettiCoh gaussian.hom 0) (x : (Sec(model dp gaussian.hom gs,1) : Ab₁))
    (hx : IsBettiSection dp e 1 b x) :
    letI := properStructure dp gaussian.hom gp
    pointStageOneEquiv dp (projection dp (pointModel (cyclo dp)) 0 1
        (analyticMap dp (pointModel (cyclo dp)) (model dp gaussian.hom gs) f hf 0
          (etaleToIntegral dp gaussian.hom gs (unconditionalRealization dp) gp 0
            ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))) =
      splitSectionValue dp f hf x := by
  have := properStructure dp gaussian.hom gp
  rw [projection_analyticMap_bettiSection dp (pointModel (cyclo dp)) f hf e 1 b x hx,
    pointStageOneEquiv_chartSection]
  rfl

/-- `splitSectionValue`, unfolded: the point value of the pullback along the rigid chart map. -/
theorem splitSectionValue_def
    (f : Spec (CommRingCat.of 𝒪[(cyclo dp).C]) ⟶ Limits.pullback gaussian.hom (base dp))
    (hf : f ≫ structureMap dp gaussian.hom = 𝟙 _)
    (x : (Sec(model dp gaussian.hom gs,1) : Ab₁)) :
    letI := properStructure dp gaussian.hom gp
    splitSectionValue dp f hf x = pointValue dp ((rigidChart dp (model dp gaussian.hom gs)).pullSection
      (rigidChart dp (pointModel (cyclo dp)))
      ((pointModel (cyclo dp)).map (model dp gaussian.hom gs) Side.formal f hf) (coefficients p 1) x) := by
  rfl

end SplitValues

section Assembly

open CategoryTheory.Abelian
open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage EtaleComparison
open Masullo.ADI.Scholze

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

variable (d : PeriodData 2 three)

local instance closureWAssembly : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "M₃" => T₃ ⧸ Ideal.span {(3 : T₃)}
local notation "red(" x ")" => Ideal.Quotient.mk (Ideal.span {(3 : T₃)}) (d.toTp x)
local instance closurePeriod : Algebra L₂ T₃ := d.toTp.toAlgebra
local instance closurePadicTAssembly : Algebra ℤ_[3] T₃ := (ProperBeta.padicScalars d).toAlgebra
local notation "P₃" => pointModel (cyclo d)
local notation "M(" g ")" => model d g gs
local notation "βQ(" q ")" => qToFormal d gaussian.hom gs q gp 0

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The descent obstruction for the canonical level-`1`
functional `pointStageOneLinear`. The right-hand hypotheses `hval₁`, `hval₂` are the two
level-`1` point values (up to arbitrary units) of the integral étale classes of Betti classes at
the two split points. The q-side hypotheses concern the canonical evaluations
`pointSplitEvalPlus` and `pointSplitEvalMinus`. -/
theorem no_gaussian_descent_of_mod3_q_ratios (e : Embeddings three) (q : LocalizedQ d)
    (hval₁ : have := properStructure d gaussian.hom gp
      ∃ u₁ : M₃ˣ, ∀ b : bettiCoh gaussian.hom 0,
        pointStageOneLinear d (projection d P₃ 0 1 (analyticMap d P₃ M(gaussian.hom)
          (splitPoint d (integralRoot e) (integralRoot_sq e)) (splitPoint_over d _ _) 0
          (etaleToIntegral d gaussian.hom gs (unconditionalRealization d) gp 0
            ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))) =
          (u₁ : M₃) * red((gaussianV (1 ⊗ₜ[ℤ] b)).1))
    (hval₂ : have := properStructure d gaussian.hom gp
      ∃ u₂ : M₃ˣ, ∀ b : bettiCoh gaussian.hom 0,
        pointStageOneLinear d (projection d P₃ 0 1 (analyticMap d P₃ M(gaussian.hom)
          (splitPoint d (-integralRoot e) (neg_integralRoot_sq e)) (splitPoint_over d _ _) 0
          (etaleToIntegral d gaussian.hom gs (unconditionalRealization d) gp 0
            ((etaleBetti_unconditional e gs gp 0).symm (1 ⊗ₜ[ℤ] b))))) =
          (u₂ : M₃) * red((gaussianV (1 ⊗ₜ[ℤ] b)).2))
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₁ * pointSplitEvalPlus d e (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₂ * pointSplitEvalMinus d e (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) = βQ(q) (1 ⊗ₜ x) :=
  no_gaussian_descent_of_point_values d e q _ _ hval₁ hval₂ hq₁ hq₂

/-- Paper: Complete I.3.5.3.2 c5, p. 104; SGA 4 XVI Thm. 4.1, Sch1 Thm. 9.3, BMS Thm. 5.7. The
descent obstruction with the right-hand leg reduced to ordinary constant-sheaf values. For each
Betti class `b` and each level-`1` rigid section `x` attached to it (`IsBettiSection`), the
hypothesis `hsec₁` (resp. `hsec₂`) asks that the value in `ℤ/3` of `x` at the first (resp.
second) split point be a fixed unit times the reduction of the first (resp. second) Betti
coordinate of `b`. No derived category appears in these hypotheses. -/
theorem no_gaussian_descent_of_section_values (e : Embeddings three) (q : LocalizedQ d)
    (hsec₁ : ∃ u₁ : M₃ˣ, ∀ (b : bettiCoh gaussian.hom 0) x, IsBettiSection d e 1 b x →
      toMod3 d (splitSectionValue d (splitPoint d (integralRoot e) (integralRoot_sq e))
        (splitPoint_over d _ _) x) = (u₁ : M₃) * red((gaussianV (1 ⊗ₜ[ℤ] b)).1))
    (hsec₂ : ∃ u₂ : M₃ˣ, ∀ (b : bettiCoh gaussian.hom 0) x, IsBettiSection d e 1 b x →
      toMod3 d (splitSectionValue d (splitPoint d (-integralRoot e) (neg_integralRoot_sq e))
        (splitPoint_over d _ _) x) = (u₂ : M₃) * red((gaussianV (1 ⊗ₜ[ℤ] b)).2))
    (hq₁ : ∃ I₁ : M₃, I₁ * I₁ = -1 ∧
      pointSplitEvalPlus d e (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₁ * pointSplitEvalPlus d e (βQ(q) (1 ⊗ₜ gaussianQOne)))
    (hq₂ : ∃ I₂ : M₃, I₂ * I₂ = -1 ∧
      pointSplitEvalMinus d e (βQ(q) (1 ⊗ₜ gaussianZ)) =
        I₂ * pointSplitEvalMinus d e (βQ(q) (1 ⊗ₜ gaussianQOne))) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) = βQ(q) (1 ⊗ₜ x) := by
  obtain ⟨u₁, h₁⟩ := hsec₁
  obtain ⟨u₂, h₂⟩ := hsec₂
  refine no_gaussian_descent_of_mod3_q_ratios d e q ⟨u₁, fun b => ?_⟩ ⟨u₂, fun b => ?_⟩ hq₁ hq₂
  · obtain ⟨x, hx⟩ := exists_isBettiSection d e 1 b
    rw [pointStageOneLinear_apply]
    erw [pointStageOneEquiv_projection_bettiSection d _ _ e b x hx]
    exact h₁ b x hx
  · obtain ⟨x, hx⟩ := exists_isBettiSection d e 1 b
    rw [pointStageOneLinear_apply]
    erw [pointStageOneEquiv_projection_bettiSection d _ _ e b x hx]
    exact h₂ b x hx

end Assembly

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
