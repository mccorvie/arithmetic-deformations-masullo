module

public import Masullo.AppendixA.CanonicalFunctor.GraphOperations
public import Masullo.PartI.Chapter3.Absolute.ParameterChange
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import Masullo.AppendixA.CanonicalFunctor.TateGenerator_Imports

/-! Complete, Appendix A.

ADI v1, §7.2 "Frobenius, change of parameter and the Tate generator", second half, pp. 89–90
(TeX lines 6333–6456): Proposition 7.2.4 (`prop:scholze-operations`) with its proof (display (7.2.5)
`eq:i7-parameter-taylor`), Definition 7.2.5 (`def:i7-tate`, display (7.2.6)
`eq:i7-tate-generator`), Lemma 7.2.6 (`lem:i7-tate`, display (7.2.7) `eq:i7-tate-operations`) and
Lemma 7.2.7 (`lem:i7-tate-taylor`, display (7.2.8)). Conventions are in the header of `Sec7a`.

Conventions and deviations (whole file).
* A semilinear endomorphism of an `E∞`-algebra is modelled on the strict model (`ChainAlgebra`) as a
  levelwise semilinear cochain map preserving renamings, unit and external products
  (`ChainAlgebra.SemilinearEnd`); a semilinear algebra map between strict models over different
  rings is `PreservesAlgebra`.
* The operations of Proposition 7.2.4 are tied to the degree-zero actions of Conjectures 6.1 and
  6.2 through one family of chart comparisons `c` (the Aomoto–Jackson complex of the lifted frame
  `F.lift` of ADII §9.4), by `OnChart`: under `c` the operation is realized by an endomorphism of the
  chart complex acting on degree zero by `constantAction` (resp. by `framedFrobenius` after
  `p`-completion, `framedDeg0ToCompleted`), as in ADII §§9.1–9.2.
* The Tate class `e` is the Mayer–Vietoris connecting image of the class of `ω = x⁻¹dx` for an
  ordered cover `(U, V)` of `ℙ¹` with `U ∩ V = W` (`TateCover`, `IsTateClass`). The operations of
  Lemma 7.2.6 on `H_q²(ℙ¹)` and the inverse Taylor comparison of Lemma 7.2.7 need the operations of
  Proposition 7.2.4 descended to the nonaffine `ℙ¹`, which the upstream interfaces do not provide;
  `tate_operations` therefore quantifies the two operations and the comparison existentially, but
  over the actual formal bases `D_p = ℤ_p⟦h⟧`, `ℤ[1/a]⟦h⟧` and `ℚ⟦h⟧`, each target being
  pinned as the genuine base change of `H_q²(ℙ¹)` by a semilinear map carrying `e` to a free
  generator (`TateIdentities`, `tate_operations_base_witness`; see `REPORT`).
* The chart comparisons `c` of Proposition 7.2.4 are those of Theorem 7.1.6 and are natural in the
  chart (`ChartsNatural`): the Aomoto–Jackson complex `chartCx F` of the lifted frame is the complex
  of the affine chart `constChart F` of the constant family (`lift_L_eq`, `chartObj`), so `c` can be
  compared with the chart identifications (A.5.6.2) of `𝒦` and with the affine pullbacks. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame qPow constantAction framedFrobenius framedDeg0ToCompleted
  modulePrimeCompletion modulePrimeCompletionUnit)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Hh" => ADII.ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

/-! ### Proposition 7.2.4: the operations on the `E∞`-algebra -/

section Semilinear

variable {R : CommRingCat.{0}}

/-- Paper: Complete Proposition A.7.2.4, p. 574. A `σ`-semilinear endomorphism of a strict `E∞`-algebra over a
ring `R`, for a ring endomorphism `σ` of `R`: in every level a `σ`-semilinear additive map of each
term, commuting with the differentials and the renamings, preserving the unit and the external
products. -/
structure ChainAlgebra.SemilinearEnd (σ : R →+* R) (A : ChainAlgebra R) where
  /-- The levelwise maps. -/
  app (I : FintypeCat.{0}) (n : ℤ) : (A.level I).X n →+ (A.level I).X n
  /-- Semilinearity. -/
  semilinear (I : FintypeCat.{0}) (n : ℤ) (r : R) (x : (A.level I).X n) :
    app I n (r • x) = σ r • app I n x
  /-- Cochain maps. -/
  comm_d (I : FintypeCat.{0}) (n n' : ℤ) (x : (A.level I).X n) :
    ((A.level I).d n n').hom (app I n x) = app I n' (((A.level I).d n n').hom x)
  /-- Naturality for the injections of indexing sets. -/
  natural {I J : FintypeCat.{0}} (u : I ↪ J) (n : ℤ) (x : (A.level I).X n) :
    ((A.rename u).f n).hom (app I n x) = app J n (((A.rename u).f n).hom x)
  /-- The unit is preserved. -/
  unit : app (FintypeCat.of (Fin 0)) 0 A.unit = A.unit
  /-- The external products are preserved. -/
  mul (I J : FintypeCat.{0}) (a b : ℤ) (x : (A.level I).X a) (y : (A.level J).X b) :
    app (FintypeCat.of (I ⊕ J)) (a + b) (A.mul I J a b x y) = A.mul I J a b (app I a x) (app J b y)

/-- Paper: Complete Proposition A.7.2.4, p. 574 ("natural"). A family of semilinear endomorphisms of the values
of a functor to strict `E∞`-algebras commuting with the maps of the functor. -/
@[expose] def SemilinearNatural {C : Type*} [Category C] {σ : R →+* R} {Φ : C ⥤ ChainAlgebra R}
    (E : ∀ X, ChainAlgebra.SemilinearEnd σ (Φ.obj X)) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y) (I : FintypeCat.{0}) (n : ℤ) (x : ((Φ.obj X).level I).X n),
    (((Φ.map f).app I).f n).hom ((E X).app I n x) = (E Y).app I n ((((Φ.map f).app I).f n).hom x)

/-- Paper: Complete Proposition A.7.2.4, p. 574 ("the adjoint of the completion map is a map of
`E∞`-algebras"). A family of levelwise additive maps `u` from a strict `E∞`-algebra over `B` to one
over `C` is a `σ`-semilinear map of strict `E∞`-algebras, for a ring map `σ : B → C`: semilinear,
commuting with differentials and renamings, preserving the unit and the external products. -/
@[expose] def PreservesAlgebra {B C : CommRingCat.{0}} (σ : B →+* C)
    (X : ChainAlgebra B) (Y : ChainAlgebra C)
    (u : ∀ (I : FintypeCat.{0}) (n : ℤ), (X.level I).X n →+ (Y.level I).X n) : Prop :=
  (∀ I n (r : B) x, u I n (r • x) = σ r • u I n x) ∧
  (∀ I n m x, ((Y.level I).d n m).hom (u I n x) = u I m (((X.level I).d n m).hom x)) ∧
  (∀ {I J : FintypeCat.{0}} (v : I ↪ J) n x, ((Y.rename v).f n).hom (u I n x) =
      u J n (((X.rename v).f n).hom x)) ∧
  u (FintypeCat.of (Fin 0)) 0 X.unit = Y.unit ∧
  ∀ (I J : FintypeCat.{0}) (a b : ℤ) x y,
    u (FintypeCat.of (I ⊕ J)) (a + b) (X.mul I J a b x y) = Y.mul I J a b (u I a x) (u J b y)

end Semilinear

section Chart

/-- Paper: Complete Proposition A.7.2.4, p. 574, with Conjectures 6.1–6.2 ("on degree zero the operation is
`s`"). An additive endomorphism `α` of a complex `X` of `Ŝ`-modules is realized on a chart complex
`L`, through an identification `e : X ≃ L` in `D(Ŝ)`, by an operation acting on degree zero of `L`
by `s` (through `ι`): both are `σ`-semilinear cochain maps (into the restriction of scalars along
`σ`), `α` is the levelwise map of the first, the second is `s` on the image of `ι`, and `e`
intertwines them. -/
@[expose] def OnChart (σ : Sh →+* Sh) (X L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (e : DerivedCategory.Q.obj X ≅ DerivedCategory.Q.obj L)
    (α : ∀ n, X.X n → X.X n) {A : Type} (ι : A → L.X 0) (s : A → A) : Prop :=
  let U := ModuleCat.restrictScalars.{0} σ
  let V := U.mapHomologicalComplex (.up ℤ)
  ∃ (f : X ⟶ V.obj X) (g : L ⟶ V.obj L),
    (∀ n x, (f.f n).hom x = α n x) ∧
    (∀ x, (g.f 0).hom (ι x) = ι (s x)) ∧
    DerivedCategory.Q.map f ≫ U.mapDerivedCategoryFactors.inv.app X ≫ U.mapDerivedCategory.map e.hom =
      e.hom ≫ DerivedCategory.Q.map g ≫ U.mapDerivedCategoryFactors.inv.app L

/-- Paper: Complete Proposition A.7.2.4, p. 574 (Conjecture 6.1). `OnChart` for an additive endomorphism `α` of
a complex `Y` of `D_p`-modules, after restriction of scalars along `Ŝ → D_p`, for `σ = q ↦ qᵖ`. -/
@[expose] def OnChartP (p : Nat.Primes) (Y : CochainComplex (ModuleCat.{0} Dp[p]) ℤ)
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (e : DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{0} (shToDp p)).mapHomologicalComplex (.up ℤ)).obj Y) ≅
      DerivedCategory.Q.obj L)
    (α : ∀ n, Y.X n → Y.X n) {A : Type} (ι : A → L.X 0) (s : A → A) : Prop :=
  OnChart (qPow p) _ L e α ι s

/-- Paper: Complete Proposition A.7.2.4, p. 574 (ADII Theorem 9.1.1). The Aomoto–Jackson chart complex of a
system of étale coordinates `F` of `R`, in the lifted frame `F.lift` of `S ⊗ R` (ADII §9.4), after
`h`-completion, extended by zero to `ℤ`. -/
@[expose] def chartCx {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor _).obj ((Hh).obj F.lift.L)

/-- Paper: Complete Proposition A.7.2.4, p. 574 (ADII Proposition 9.1.2). The `p`-completed chart complex
`L(q-Ω_{R,F})` (termwise `p`-adic completion), extended by zero to `ℤ`. -/
@[expose] def chartCxP (p : Nat.Primes) {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor _).obj
    (((modulePrimeCompletion p).mapHomologicalComplex _).obj ((Hh).obj F.lift.L))

/-- Paper: Complete Proposition A.7.2.4, p. 574. The degree-zero inclusion `(S ⊗ R)^∧_h → q-Ω⁰_{R,F}` of the
completed constant lift into the chart complex. -/
@[expose] def chartDeg0 {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (x : Ah(R)) :
    (chartCx F).X 0 :=
  (HomologicalComplex.extendXIso ((Hh).obj F.lift.L) ComplexShape.embeddingUpNat
    (i := 0) rfl).inv.hom
    (AdicCompletion.of (Ideal.span (Set.singleton h)) (F.lift.L.X 0) (fun _ ↦ x))

/-- Paper: Complete Proposition A.7.2.4, p. 574 (ADII Proposition 9.1.2). The degree-zero inclusion of the
`p`-completed lift into the `p`-completed chart complex (`framedDeg0ToCompleted`). -/
@[expose] def chartDeg0P (p : Nat.Primes) {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
    (x : AdicCompletion (Ideal.span {((p : ℕ) : Ah(R))}) Ah(R)) : (chartCxP p F).X 0 :=
  (HomologicalComplex.extendXIso
    (((modulePrimeCompletion p).mapHomologicalComplex _).obj ((Hh).obj F.lift.L))
    ComplexShape.embeddingUpNat (i := 0) rfl).inv.hom (framedDeg0ToCompleted p F.lift x)

/-- Paper: Complete Proposition A.7.2.4, p. 574. The `p`-completion map of the chart complex. -/
@[expose] def chartCompletion (p : Nat.Primes) {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    chartCx F ⟶ chartCxP p F :=
  (ComplexShape.embeddingUpNat.extendFunctor _).map
    ((NatTrans.mapHomologicalComplex (modulePrimeCompletionUnit p) _).app ((Hh).obj F.lift.L))

end Chart

section ChartObjects

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

private theorem rf1_shift_eq (i : Fin d) (x : Ah(R)) :
    F.lift.shift i x = (constChart F).scaling i x := by
  have hs := (constChart F).scaling_spec i
  have h1 := (F.lift.exists_shift i).unique
    (y₁ := F.lift.shift i) (y₂ := ((constChart F).scaling i).toAlgHom)
    ⟨F.lift.shift_t i, F.lift.shift_mod_h i⟩ ⟨fun j ↦ by
      have := hs.2.2.2 j
      exact this.trans (by congr), fun x ↦ hs.2.2.1 x⟩
  exact DFunLike.congr_fun h1 x

private theorem rf1_partial_eq (i : Fin d) :
    F.lift.partialOp i = (constChart F).jackson i := by
  refine LinearMap.ext fun x ↦ F.lift.ht_regular i ?_
  have h1 := F.lift.partial_difference i x
  have h2 := (constChart F).jackson_spec i x
  rw [← rf1_shift_eq] at h2
  exact h1.trans h2.symm

private theorem rf1_differential_eq (r : ℕ) :
    ADII.jacksonDifferential F.lift.partialOp r = (constChart F).differential r := by
  refine LinearMap.ext fun ω ↦ funext fun J ↦ ?_
  refine Eq.trans ?_ ((constChart F).differential_apply r ω J).symm
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := LinearMap.congr_fun (rf1_partial_eq F (J a)) (ω (a.succAboveOrderEmb.trans J))
  rcases Nat.even_or_odd a.val with ha | ha
  · rw [ha.neg_one_pow, ha.neg_one_pow, one_smul]
    exact h.trans (one_smul S _).symm
  · rw [ha.neg_one_pow, ha.neg_one_pow, neg_one_smul]
    exact (congrArg Neg.neg h).trans (neg_one_smul S _).symm

/-- Paper: Complete Theorem A.7.1.6, p. 572, with its proof ("precisely the differential in Scholze's
formulation"). The Aomoto–Jackson complex `F.lift.L` of the lifted frame, used for the operations, is
the complex of the chart `constChart F` of the constant family, used for `qΩ_R`. -/
theorem lift_L_eq : F.lift.L = (constChart F).complex := by
  rw [ADII.EtaleFrame.L, ADII.jacksonComplex, Chart.complex]
  congr 1
  funext r
  exact congrArg ModuleCat.ofHom (rf1_differential_eq F r)

/-- Paper: Complete Theorem A.7.1.6, p. 572. The affine chart `(R_S, g)` over `S` of a system of étale
coordinates `F` of `R`. -/
@[expose] def constAffine : AffineChart := ⟨CommAlgCat.of S (S ⊗[ℤ] R), d, constChart F⟩

/-- Paper: Complete Theorem A.7.1.6, p. 572. The chart complex `chartCx F` represents the object
`q-Ω_{R,F}` of the affine chart of `F` (by the equality `lift_L_eq` of complexes). -/
@[expose] def chartObj : DerivedCategory.Q.obj (chartCx F) ≅ (constAffine F).object :=
  overHat.mapIso (eqToIso (lift_L_eq F))

/-- Paper: Complete Definition A.7.1.1 and Proposition A.5.6.2, pp. 569, 544. An étale map
`j : Spec R_S → X` over `S`, with the coordinates `F` of `R`, as an étale chart of `X`. -/
@[expose] def constEtaleChart {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (j : Spec (CommRingCat.of (S ⊗[ℤ] R)) ⟶ X) (hj : Etale j)
    (hover : j ≫ f = constMap (CommRingCat.of R)) : EtaleChartOver f :=
  ⟨CommAlgCat.of S (S ⊗[ℤ] R), d, constChart F, j, hj, hover⟩

end ChartObjects

section ChartNaturality

/-- Paper: Complete Theorem A.7.1.6, p. 572, and Proposition A.7.2.4, p. 574. The chart comparisons `c` are those of
Theorem A.7.1.6: for a sheaf pullback `D` as in that theorem (`IsScholzeFunctor`) and a natural
identification `e : Φ(R) ≃ C_q(X_R)`, the map `c R F` is `e` followed by the restriction to the chart
`Spec R_S = X_R` and the chart identification (A.5.6.2) of `𝒦` in the coordinates `F`. Moreover `c` is
natural for all ring maps `R → R'` and all coordinates on both sides: it carries `Φ(R → R')` to the
affine pullback `AffineChart.map` (for `R = R'`, to the change of étale coordinates). -/
@[expose] def ChartsNatural (Φ : SmoothZ ⥤ IAlgebra)
    (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx F)) :
    Prop :=
  (∃ (D : Action) (e : ∀ R : SmoothZ, DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
        DerivedCategory.Q.obj (Cq (D.M (constMap R.obj) (constMap_smooth R.obj R.property)))),
    IsScholzeFunctor Φ D ∧
    (∀ {R R' : SmoothZ} (f : R ⟶ R'),
      DerivedCategory.Q.map (IAlgebra.underlying.map (Φ.map f)) ≫ (e R').hom =
        (e R).hom ≫ DerivedCategory.Q.map (pb D (Spec.map (constHom f.hom)) (constHom_over f.hom)
          (constMap_smooth R'.obj R'.property) (constMap_smooth R.obj R.property))) ∧
    ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      let M := D.M (constMap R.obj) (constMap_smooth R.obj R.property)
      let ch := constEtaleChart F (f := constMap R.obj) (𝟙 _) inferInstance (Category.id_comp _)
      (c R F).hom ≫ (chartObj F).hom =
        (e R).hom ≫ sectionsMap M.I (toTop ch.fibreObj) ≫ (M.chartIso ch).hom) ∧
  ∀ {R R' : SmoothZ} (f : R ⟶ R') {d d' : ℕ} (F : ZFrame d R.obj) (F' : ZFrame d' R'.obj),
    DerivedCategory.Q.map (IAlgebra.underlying.map (Φ.map f)) ≫ (c R' F').hom ≫ (chartObj F').hom =
      ((c R F).hom ≫ (chartObj F).hom) ≫ AffineChart.map (X := constAffine F) (Y := constAffine F')
        (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)

end ChartNaturality

section Operations

/-- Paper: Complete Proposition A.7.2.4, p. 574, Frobenius part (Conjecture 6.1). For an algebra-valued functor
`Φ` with chart comparisons `c`, a prime `p` and the derived `p`-completion `L` with its `D_p`-action:
a functor `Φp` to strict `E∞`-`D_p`-algebras with underlying complexes `L(Φ(R))` (`e`), a natural
`φ`-semilinear endomorphism `Fr` (`φ = frobDp`), and a natural semilinear map of algebras
`u : Φ(R) → Φp(R)` realizing the adjoint of the completion unit `L.u` under `e`, such that on every
chart, through a `p`-completed comparison `cp` compatible with `c` and the completion maps, `Fr` is
the chart operation which is `framedFrobenius` in degree zero. -/
@[expose] def FrobeniusPart (Φ : SmoothZ ⥤ IAlgebra)
    (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx F))
    (p : Nat.Primes) (L : DPCompletion p) : Prop :=
  let U := ModuleCat.restrictScalars.{0} (shToDp p)
  let V := U.mapHomologicalComplex (.up ℤ)
  ∃ (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
    (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
      Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ L.F)
    (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (Φp.obj R))
    (u : ∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ),
      (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n →+ ((Φp.obj R).level I).X n),
    SemilinearNatural Fr ∧
    (∀ R, PreservesAlgebra (shToDp p) ((Φ ⋙ IAlgebra.presentation.functor).obj R) (Φp.obj R) (u R)) ∧
    (∀ {R R' : SmoothZ} (f : R ⟶ R') (I : FintypeCat.{0}) (n : ℤ)
        (x : (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n),
      (((Φp.map f).app I).f n).hom (u R I n x) =
        u R' I n (((((Φ ⋙ IAlgebra.presentation.functor).map f).app I).f n).hom x)) ∧
    ∀ R : SmoothZ, ∃ uC : IAlgebra.underlying.obj (Φ.obj R) ⟶ V.obj ((Φp.obj R).level oneI),
      (∀ n x, (uC.f n).hom x = u R oneI n x) ∧
      (totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).adjunction.homEquiv _ _
          (L.u.app _ ≫ e.inv.app R) =
        DerivedCategory.Q.map uC ≫ U.mapDerivedCategoryFactors.inv.app _ ∧
      ∀ {d : ℕ} (F : ZFrame d R.obj),
        ∃ cp : DerivedCategory.Q.obj (V.obj ((Φp.obj R).level oneI)) ≅
            DerivedCategory.Q.obj (chartCxP p F),
          DerivedCategory.Q.map uC ≫ cp.hom =
            (c R F).hom ≫ DerivedCategory.Q.map (chartCompletion p F) ∧
          OnChartP p ((Φp.obj R).level oneI) (chartCxP p F) cp
            (fun n ↦ ⇑((Fr R).app oneI n)) (chartDeg0P p F) (framedFrobenius p F.lift)

/-- Paper: Complete Proposition A.7.2.4, p. 574, change-of-parameter part (Conjecture 6.2). For a nonzero
integer `a`, on the smooth `ℤ`-algebras `R` in which `a` is invertible, a natural automorphism `G`
of the strict algebra `Φ(R)` semilinear for `q ↦ qᵃ` (`qPow a`), bijective in every level and
degree, which on every chart, through the same comparisons `c`, is the chart operation acting on
degree zero by the substitution `s_a = constantAction R a`. -/
@[expose] def ParameterPart (Φ : SmoothZ ⥤ IAlgebra)
    (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx F))
    (a : ℤ) : Prop :=
  ∃ G : ∀ R : SmoothZ, IsUnit (a : R.obj) →
      ChainAlgebra.SemilinearEnd (R := CommRingCat.of Sh) (qPow a)
        ((Φ ⋙ IAlgebra.presentation.functor).obj R),
    (∀ R hR I n, Function.Bijective ((G R hR).app I n)) ∧
    (∀ {R R' : SmoothZ} (hR : IsUnit (a : R.obj)) (hR' : IsUnit (a : R'.obj)) (f : R ⟶ R')
        (I : FintypeCat.{0}) (n : ℤ)
        (x : (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n),
      ((((Φ ⋙ IAlgebra.presentation.functor).map f).app I).f n).hom ((G R hR).app I n x) =
        (G R' hR').app I n
          (((((Φ ⋙ IAlgebra.presentation.functor).map f).app I).f n).hom x)) ∧
    ∀ (R : SmoothZ) (hR : IsUnit (a : R.obj)) {d : ℕ} (F : ZFrame d R.obj),
      OnChart (qPow a) (IAlgebra.underlying.obj (Φ.obj R)) (chartCx F) (c R F)
        (fun n ↦ ⇑((G R hR).app oneI n)) (chartDeg0 F) (constantAction R a hR)

/-- Paper: Complete Proposition A.7.2.4, p. 574, `prop:scholze-operations`, with its proof, pp. 89–90
(Conjectures 6.1 and 6.2 of [S2]). There are an algebra-valued functor `Φ` as in Theorem 7.1.6 and
chart comparisons `c : Φ(R) ≃ q-Ω_{R,F}` in every system of étale coordinates `F`, such that
1. (Frobenius, `FrobeniusPart`) for every prime `p` and the derived `p`-completion `L`, the
   `p`-completions carry natural `E∞`-`D_p`-algebra structures with a natural Frobenius `φ`
   (`q ↦ qᵖ`), the completion map is a map of algebras, and on charts `φ` is the framed Frobenius;
2. (change of parameter, `ParameterPart`) for every nonzero integer `a`, on the smooth algebras in
   which `a` is invertible, there is a natural automorphism semilinear for `q ↦ qᵃ` which on charts
   is the substitution `s_a`.
The chart comparisons `c` are the ones of Theorem A.7.1.6 and are natural: they come from the
identification of the underlying complex with `C_q(X_R)` followed by the chart identifications
(A.5.6.2) of `𝒦`, and they carry the maps of `Φ` to the affine pullbacks on charts, hence also to
the changes of étale coordinates (`ChartsNatural`).
Deviation: the operations are characterized on the singleton level of the strict model through the
chart comparisons; the identification of the higher graph terms with the formulas (7.2.2–7.2.3)
through the Kan extension and the fold maps is not part of the statement (see `REPORT`). The
simultaneous degreewise bijectivity of `G` is a strict-model strengthening of "automorphism". -/
theorem scholze_operations :
    ∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action), IsScholzeFunctor Φ D ∧
      ∃ c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
          DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
            DerivedCategory.Q.obj (chartCx F),
        ChartsNatural Φ c ∧
        (∀ (p : Nat.Primes) (L : DPCompletion p), FrobeniusPart Φ c p L) ∧
        ∀ a : ℤ, a ≠ 0 → ParameterPart Φ c a := by
  sorry

section Sec7c2QInt

private theorem sec7c2_qIntOp_nat {M : Type*} [Ring M] (n : ℕ) (u : Mˣ) :
    qIntOp (n : ℤ) u = ∑ k ∈ Finset.range n, ((u ^ k : Mˣ) : M) := by
  simp only [qIntOp, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

private theorem sec7c2_qIntOp_nat_mul {M : Type*} [CommRing M] (m n : ℕ) (u : Mˣ) :
    qIntOp (m : ℤ) (u ^ n) * qIntOp (n : ℤ) u =
      ∑ t ∈ Finset.range (m * n), ((u ^ t : Mˣ) : M) := by
  rw [sec7c2_qIntOp_nat, sec7c2_qIntOp_nat]
  induction m with
  | zero =>
    simp only [zero_mul, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.succ_mul, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Units.val_mul, ← pow_mul, ← pow_add, Nat.mul_comm n m]

private theorem sec7c2_qIntOp_neg_nat {M : Type*} [CommRing M] (m : ℕ) (u : Mˣ) :
    qIntOp (-(m : ℤ)) u = -((u ^ (-(m : ℤ)) : Mˣ) : M) * qIntOp (m : ℤ) u := by
  rcases m with _ | m
  · rw [Nat.cast_zero, neg_zero, zpow_zero, Units.val_one]
    have hz : qIntOp (0 : ℤ) u = 0 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, sec7c2_qIntOp_nat, Finset.range_zero,
        Finset.sum_empty]
    rw [hz, mul_zero]
  · have hlt : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
    rw [qIntOp, ite_eq_right hlt, neg_neg, Int.toNat_natCast, sec7c2_qIntOp_nat, neg_mul,
      Finset.mul_sum]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← Units.val_mul, ← zpow_natCast u k, ← zpow_add]
    congr 2
    omega

private theorem sec7c2_qIntOp_nat_inv {M : Type*} [CommRing M] (n : ℕ) (u : Mˣ) :
    qIntOp (n : ℤ) (u⁻¹) =
      ((u ^ (-((n : ℤ) - 1)) : Mˣ) : M) * qIntOp (n : ℤ) u := by
  rcases n with _ | n
  · simp only [sec7c2_qIntOp_nat, Finset.range_zero, Finset.sum_empty, mul_zero]
  · rw [sec7c2_qIntOp_nat, sec7c2_qIntOp_nat, Finset.mul_sum]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← Units.val_mul, ← zpow_natCast u⁻¹, inv_zpow', ← zpow_natCast u, ← zpow_add]
    congr 2
    omega

end Sec7c2QInt

/-- Paper: Complete proof of Proposition A.7.2.4, p. 574, display (A.7.2.5) (`T_i(qᵃ) = B_{i,a} T_i(q)`; "On
`x_iᵏ` the two sides multiply by `[k+1]_{qᵃ}/(k+1)`, since `[a]_{q^{k+1}}[k+1]_q = [a]_q[k+1]_{qᵃ}`").
The `q`-integer identity behind (7.2.5), for every integer `a` and every unit `u` of a commutative
ring (with `q = u`): `[a]_{u^{k+1}} [k+1]_u = [a]_u [k+1]_{uᵃ}` (`qIntOp`). -/
theorem qInt_param_identity {M : Type*} [CommRing M] (a : ℤ) (k : ℕ) (u : Mˣ) :
    qIntOp a (u ^ (k + 1)) * qIntOp ((k + 1 : ℕ) : ℤ) u =
      qIntOp a u * qIntOp ((k + 1 : ℕ) : ℤ) (u ^ a) := by
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, sec7c2_qIntOp_nat_mul, mul_comm (qIntOp (m : ℤ) u),
      sec7c2_qIntOp_nat_mul, Nat.mul_comm]
  · rw [zpow_neg, zpow_natCast, sec7c2_qIntOp_neg_nat, sec7c2_qIntOp_neg_nat,
      sec7c2_qIntOp_nat_inv]
    have hpow : (u ^ (k + 1)) ^ (-(m : ℤ)) =
        u ^ (-(m : ℤ)) * (u ^ m) ^ (-(((k + 1 : ℕ) : ℤ) - 1)) := by
      rw [← zpow_natCast u (k + 1), ← zpow_mul, ← zpow_natCast u m, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    have hnat : qIntOp (m : ℤ) (u ^ (k + 1)) * qIntOp ((k + 1 : ℕ) : ℤ) u =
        qIntOp (m : ℤ) u * qIntOp ((k + 1 : ℕ) : ℤ) (u ^ m) := by
      rw [sec7c2_qIntOp_nat_mul, mul_comm (qIntOp (m : ℤ) u), sec7c2_qIntOp_nat_mul,
        Nat.mul_comm]
    calc -(((u ^ (k + 1)) ^ (-(m : ℤ)) : Mˣ) : M) * qIntOp (m : ℤ) (u ^ (k + 1)) *
          qIntOp ((k + 1 : ℕ) : ℤ) u
        = -(((u ^ (k + 1)) ^ (-(m : ℤ)) : Mˣ) : M) *
          (qIntOp (m : ℤ) (u ^ (k + 1)) * qIntOp ((k + 1 : ℕ) : ℤ) u) := by ring
      _ = -(((u ^ (-(m : ℤ)) * (u ^ m) ^ (-(((k + 1 : ℕ) : ℤ) - 1)) : Mˣ) : M)) *
          (qIntOp (m : ℤ) u * qIntOp ((k + 1 : ℕ) : ℤ) (u ^ m)) := by
            rw [hpow, hnat]
      _ = (-((u ^ (-(m : ℤ)) : Mˣ) : M) * qIntOp (m : ℤ) u) *
          ((((u ^ m) ^ (-(((k + 1 : ℕ) : ℤ) - 1)) : Mˣ) : M) *
            qIntOp ((k + 1 : ℕ) : ℤ) (u ^ m)) := by
            rw [Units.val_mul]; ring

end Operations

/-! ### Definition 7.2.5 and Lemmas 7.2.6–7.2.7: the Tate generator -/

section Tate

/-- Paper: Complete Definition A.7.2.5, p. 575. The coordinate `x` on the intersection `W = U ∩ V` of the two
standard charts of `ℙ¹_ℤ`, `W = Spec ℤ[x, x^{−1}]`, is a system of étale coordinates. -/
theorem laurent_etale :
    (LaurentPolynomial.T (R := ℤ) 1 |> fun t ↦
      (MvPolynomial.aeval fun _ : Fin 1 ↦ t : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] LaurentPolynomial ℤ)).toRingHom.Etale := by
  let e : MvPolynomial (Fin 1) ℤ ≃ₐ[ℤ] Polynomial ℤ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℤ))
      (Polynomial.aeval (MvPolynomial.X 0))
      (Polynomial.algHom_ext (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, MvPolynomial.aeval_X]))
      (MvPolynomial.algHom_ext fun i ↦ by
        fin_cases i
        change Polynomial.aeval (MvPolynomial.X 0)
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℤ)) (MvPolynomial.X 0)) =
          MvPolynomial.X 0
        rw [MvPolynomial.aeval_X, Polynomial.aeval_X])
  have hcomp :
      ((LaurentPolynomial.T (R := ℤ) 1 |> fun t ↦
        (MvPolynomial.aeval fun _ : Fin 1 ↦ t : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] LaurentPolynomial ℤ)).toRingHom) =
      (algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ)).comp e.toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.aeval (fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) 1) (MvPolynomial.C r) =
        algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ) (e (MvPolynomial.C r))
      rw [MvPolynomial.aeval_C, show MvPolynomial.C r = algebraMap ℤ (MvPolynomial (Fin 1) ℤ) r from rfl,
        AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply ℤ (Polynomial ℤ) (LaurentPolynomial ℤ)]
    · intro i
      fin_cases i
      change MvPolynomial.aeval (fun _ : Fin 1 ↦ LaurentPolynomial.T (R := ℤ) 1) (MvPolynomial.X 0) =
        algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ) (e (MvPolynomial.X 0))
      rw [MvPolynomial.aeval_X]
      change LaurentPolynomial.T 1 =
        algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ)
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℤ)) (MvPolynomial.X 0))
      rw [MvPolynomial.aeval_X, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  rw [hcomp]
  have het : Algebra.Etale (Polynomial ℤ) (LaurentPolynomial ℤ) :=
    Algebra.Etale.of_isLocalizationAway (Polynomial.X : Polynomial ℤ)
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) (RingHom.etale_algebraMap.mpr het)

/-- Paper: Complete Definition A.7.2.5, p. 575 ("On the intersection use `x` as the étale coordinate"). The
étale coordinate `x` on `W = Spec ℤ[x, x^{−1}]`. -/
@[expose] def laurentFrame : ZFrame 1 (LaurentPolynomial ℤ) :=
  ⟨MvPolynomial.aeval fun _ ↦ LaurentPolynomial.T 1, laurent_etale⟩

/-- Paper: Complete Definition A.7.2.5, p. 575. The affine line `U = Spec ℤ[x]` (and `V = Spec ℤ[x⁻¹]`) with its
coordinate, as an affine chart over `S` (constant family). -/
@[expose] def lineChart : AffineChart :=
  ⟨CommAlgCat.of S (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ), 1, constChart (ZFrame.polynomial 1)⟩

/-- Paper: Complete Definition A.7.2.5, p. 575. The torus `W = Spec ℤ[x, x⁻¹]` with the coordinate `x`, as an
affine chart over `S` (constant family). -/
@[expose] def laurentChart : AffineChart :=
  ⟨CommAlgCat.of S (S ⊗[ℤ] LaurentPolynomial ℤ), 1, constChart laurentFrame⟩

/-- Paper: Complete Definition A.7.2.5, p. 575, display (A.7.2.6). The form `ω = x^{−1} dx` in degree one of the
completed Aomoto–Jackson complex of `W` in the coordinate `x`: the coefficient of the single
symbol `dx` is `x^{−1}`. -/
@[expose] def tateForm :
    (HomologicalComplex.extend ((Hh).obj laurentChart.chart.complex) ComplexShape.embeddingUpNat).X 1 :=
  (HomologicalComplex.extendXIso ((Hh).obj laurentChart.chart.complex) ComplexShape.embeddingUpNat
    (i := 1) rfl).inv.hom
    (AdicCompletion.of (Ideal.span (Set.singleton h)) _
      (fun _ ↦ algebraMap laurentChart.ring _
        (show laurentChart.ring from (1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T (-1))))

/-- Paper: Complete Definition A.7.2.5, p. 575. The ordered cover `(U, V)` of `ℙ¹` by the two standard charts
`U = Spec ℤ[x]`, `V = Spec ℤ[x⁻¹]`, with intersection `W = Spec ℤ[x, x⁻¹]` carrying the coordinate
`x`: étale charts of `ℙ¹_S` whose special fibres form a pullback square over `ℙ¹₀` and cover it.
Deviation: the open-immersion maps are not identified with the standard localizations; the
orientation of `e` is fixed by the order `(U, V)` of the cover. -/
structure TateCover where
  /-- The chart `U`. -/
  U : EtaleChartOver (projLinePow 1).hom
  /-- The chart `V`. -/
  V : EtaleChartOver (projLinePow 1).hom
  /-- The intersection `W = U ∩ V`. -/
  W : EtaleChartOver (projLinePow 1).hom
  /-- `U` is the affine line. -/
  hU : U.toAffineChart = lineChart
  /-- `V` is the affine line. -/
  hV : V.toAffineChart = lineChart
  /-- `W` is the torus with coordinate `x`. -/
  hW : W.toAffineChart = laurentChart
  /-- The inclusion `W → U`. -/
  wU : W.fibreObj ⟶ U.fibreObj
  /-- The inclusion `W → V`. -/
  wV : W.fibreObj ⟶ V.fibreObj
  /-- `W = U ×_{ℙ¹} V` on special fibres. -/
  pullback : IsPullback wU wV (toTop U.fibreObj) (toTop V.fibreObj)
  /-- `U` and `V` cover `ℙ¹`. -/
  cover : ∀ z, z ∈ Set.range U.fibreObj.hom.base ∨ z ∈ Set.range V.fibreObj.hom.base

section Sec7c2TateCover

open HomogeneousLocalization Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

private def sec7c2_lineEquiv (i : Fin 2) (j₀ : {j : Fin 2 // j ≠ i})
    (hj₀ : ∀ j : {j : Fin 2 // j ≠ i}, j = j₀) :
    (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) ≃+* MvPolynomial {j : Fin 2 // j ≠ i} S :=
  let fwdAlg : S ⊗[ℤ] MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial {j : Fin 2 // j ≠ i} S :=
    Algebra.TensorProduct.lift
      (MvPolynomial.C : S →+* MvPolynomial {j : Fin 2 // j ≠ i} S).toIntAlgHom
      (MvPolynomial.aeval fun _ : Fin 1 ↦ (MvPolynomial.X j₀ : MvPolynomial {j : Fin 2 // j ≠ i} S))
      (fun _ _ ↦ Commute.all _ _)
  let fwd : S ⊗[ℤ] MvPolynomial (Fin 1) ℤ →+* MvPolynomial {j : Fin 2 // j ≠ i} S := fwdAlg.toRingHom
  let bwd : MvPolynomial {j : Fin 2 // j ≠ i} S →+* S ⊗[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeLeft : S →ₐ[ℤ] _).toRingHom
      (fun _ ↦ (1 : S) ⊗ₜ[ℤ] MvPolynomial.X 0)
  have hfwd_tmul : ∀ s p, fwd (s ⊗ₜ[ℤ] p) =
      MvPolynomial.C s * MvPolynomial.aeval
        (fun _ : Fin 1 ↦ (MvPolynomial.X j₀ : MvPolynomial {j : Fin 2 // j ≠ i} S)) p :=
    fun s p ↦ Algebra.TensorProduct.lift_tmul _ _ _ s p
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul s p =>
        induction p using MvPolynomial.induction_on with
        | C n =>
          have hC : (MvPolynomial.C n : MvPolynomial (Fin 1) ℤ) = (n : MvPolynomial (Fin 1) ℤ) :=
            (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 1) ℤ) n).symm
          have htmul : s ⊗ₜ[ℤ] (n : MvPolynomial (Fin 1) ℤ) =
              (n : ℤ) • (s ⊗ₜ[ℤ] (1 : MvPolynomial (Fin 1) ℤ)) := by
            rw [← TensorProduct.tmul_smul, zsmul_eq_mul, mul_one]
          rw [hC, htmul, map_zsmul, map_zsmul]
          congr 1
          rw [hfwd_tmul, map_one, mul_one]
          exact MvPolynomial.eval₂Hom_C _ _ s
        | add p q hp hq =>
          rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
        | mul_X p k hp =>
          have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          have hmul : s ⊗ₜ[ℤ] (p * MvPolynomial.X 0) =
              (s ⊗ₜ[ℤ] p) * ((1 : S) ⊗ₜ[ℤ] MvPolynomial.X 0) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          rw [hmul, map_mul, map_mul, hp]
          congr 1
          rw [hfwd_tmul, map_one, one_mul, MvPolynomial.aeval_X]
          exact MvPolynomial.eval₂Hom_X' _ _ j₀
    right_inv := fun y ↦ by
      have hcomp : fwd.comp bwd = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro s
          rw [RingHom.comp_apply, RingHom.id_apply, MvPolynomial.eval₂Hom_C]
          change fwd (s ⊗ₜ[ℤ] (1 : MvPolynomial (Fin 1) ℤ)) = MvPolynomial.C s
          rw [hfwd_tmul, map_one, mul_one]
        · intro j
          rw [hj₀ j, RingHom.comp_apply, RingHom.id_apply, MvPolynomial.eval₂Hom_X',
            hfwd_tmul, map_one, one_mul, MvPolynomial.aeval_X]
      exact RingHom.congr_fun hcomp y
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

private theorem sec7c2_lineEquiv_algebraMap (i : Fin 2) (j₀ : {j : Fin 2 // j ≠ i})
    (hj₀ : ∀ j : {j : Fin 2 // j ≠ i}, j = j₀) (s : S) :
    sec7c2_lineEquiv i j₀ hj₀ (algebraMap S _ s) = MvPolynomial.C s := by
  change (Algebra.TensorProduct.lift
    (MvPolynomial.C : S →+* MvPolynomial {j : Fin 2 // j ≠ i} S).toIntAlgHom
    (MvPolynomial.aeval fun _ : Fin 1 ↦ (MvPolynomial.X j₀ : MvPolynomial {j : Fin 2 // j ≠ i} S))
    (fun _ _ ↦ Commute.all _ _) (s ⊗ₜ[ℤ] (1 : MvPolynomial (Fin 1) ℤ))) = MvPolynomial.C s
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

private theorem sec7c2_x01_mem :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ∈ polyGrading S 1 2 :=
  SetLike.mul_mem_graded (X_mem_one S 1 0) (X_mem_one S 1 1)

private def sec7c2_tElem : Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  HomogeneousLocalization.awayMap (polyGrading S 1) (X_mem_one S 1 1) rfl
    (chartCoord S 1 0 ⟨1, by decide⟩)

private def sec7c2_tInvElem : Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  HomogeneousLocalization.awayMap (polyGrading S 1) (X_mem_one S 1 0) (mul_comm _ _)
    (chartCoord S 1 1 ⟨0, by decide⟩)

private theorem sec7c2_t_mul_tInv : sec7c2_tElem * sec7c2_tInvElem = 1 := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one]
  simp only [sec7c2_tElem, sec7c2_tInvElem, chartCoord, Away.mk]
  rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.mk_mul_mk, mul_one, pow_one]
  ring

private def sec7c2_tUnit : (Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1))ˣ :=
  ⟨sec7c2_tElem, sec7c2_tInvElem, sec7c2_t_mul_tInv,
    (mul_comm sec7c2_tInvElem sec7c2_tElem).trans sec7c2_t_mul_tInv⟩

private def sec7c2_coeffToW : S →+* Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  (HomogeneousLocalization.fromZeroRingHom (polyGrading S 1) _).comp
    (algebraMap S (polyGrading S 1 0))

private def sec7c2_wFwdLaur :
    LaurentPolynomial ℤ →+* Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial ℤ)
    (g := Polynomial.eval₂RingHom (Int.castRingHom _) sec7c2_tElem) (by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact ⟨sec7c2_tUnit, rfl⟩)

private def sec7c2_wFwd :
    S ⊗[ℤ] LaurentPolynomial ℤ →+* Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  (Algebra.TensorProduct.lift sec7c2_coeffToW.toIntAlgHom sec7c2_wFwdLaur.toIntAlgHom
    (fun _ _ ↦ Commute.all _ _)).toRingHom

private def sec7c2_setW : MvPolynomial (Fin 2) S →+* S ⊗[ℤ] LaurentPolynomial ℤ :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeLeft : S →ₐ[ℤ] _).toRingHom
    (fun j ↦ if j = 0 then (1 : S) ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ)
      else (1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T 1)

private theorem sec7c2_setW_X0 :
    sec7c2_setW (MvPolynomial.X 0) = (1 : S) ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ) := by
  rw [sec7c2_setW, MvPolynomial.eval₂Hom_X', ite_eq_left rfl]

private theorem sec7c2_setW_X1 :
    sec7c2_setW (MvPolynomial.X 1) = (1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T 1 := by
  rw [sec7c2_setW, MvPolynomial.eval₂Hom_X', ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private theorem sec7c2_isUnit_setW_x01 :
    IsUnit (sec7c2_setW (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  rw [map_mul, sec7c2_setW_X0, sec7c2_setW_X1, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  refine ⟨⟨(1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T 1, (1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T (-1), ?_, ?_⟩, rfl⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero]; rfl
  · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero]; rfl

private def sec7c2_wBwd :
    Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) →+* S ⊗[ℤ] LaurentPolynomial ℤ :=
  (Localization.awayLift sec7c2_setW (MvPolynomial.X 0 * MvPolynomial.X 1) sec7c2_isUnit_setW_x01).comp
    (algebraMap (Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S)))

private theorem sec7c2_wBwd_mk (k : ℕ) (a : MvPolynomial (Fin 2) S)
    (ha : a ∈ polyGrading S 1 (k • 2)) :
    sec7c2_wBwd (Away.mk (polyGrading S 1) sec7c2_x01_mem k a ha) *
      ((1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T (k : ℤ)) = sec7c2_setW a := by
  set θ := Localization.awayLift sec7c2_setW (MvPolynomial.X 0 * MvPolynomial.X 1) sec7c2_isUnit_setW_x01
  have key : (Away.mk (polyGrading S 1) sec7c2_x01_mem k a ha).val *
      algebraMap (MvPolynomial (Fin 2) S) _ ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ k) =
      algebraMap (MvPolynomial (Fin 2) S) _ a := by
    rw [Away.val_mk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, mul_comm]⟩
  have h2 := congrArg θ key
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at h2
  have hset : sec7c2_setW (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k =
      (1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T (k : ℤ) := by
    rw [map_mul, sec7c2_setW_X0, sec7c2_setW_X1, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      one_mul, Algebra.TensorProduct.tmul_pow, one_pow, LaurentPolynomial.T_pow, mul_one]
  rw [hset] at h2
  exact h2

private theorem sec7c2_wFwd_tmul (s : S) (p : LaurentPolynomial ℤ) :
    sec7c2_wFwd (s ⊗ₜ[ℤ] p) = sec7c2_coeffToW s * sec7c2_wFwdLaur p :=
  Algebra.TensorProduct.lift_tmul _ _ _ s p

private theorem sec7c2_wFwd_T1 :
    sec7c2_wFwd ((1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T 1) = sec7c2_tElem := by
  rw [sec7c2_wFwd_tmul, map_one, one_mul]
  have hT : LaurentPolynomial.T (1 : ℤ) =
      algebraMap (Polynomial ℤ) (LaurentPolynomial ℤ) Polynomial.X := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  rw [hT, sec7c2_wFwdLaur, IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]

private theorem sec7c2_wBwd_comp_wFwd : sec7c2_wBwd.comp sec7c2_wFwd = RingHom.id _ := by
  apply RingHom.ext
  intro x
  change sec7c2_wBwd (sec7c2_wFwd x) = x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s p =>
    have hmul : s ⊗ₜ[ℤ] p = (s ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ)) * ((1 : S) ⊗ₜ[ℤ] p) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hmul, map_mul, map_mul]
    congr 1
    · rw [sec7c2_wFwd_tmul, map_one, mul_one]
      have hCs : MvPolynomial.C s ∈ polyGrading S 1 (0 • 2) := by
        rw [zero_smul]
        exact (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
      have hmk : sec7c2_coeffToW s =
          Away.mk (polyGrading S 1) sec7c2_x01_mem 0 (MvPolynomial.C s) hCs := by
        rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
        change Localization.mk ((algebraMap S (polyGrading S 1 0) s : MvPolynomial (Fin 2) S)) 1 =
          Localization.mk (MvPolynomial.C s) ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ 0, _⟩
        have hc : ((algebraMap S (polyGrading S 1 0) s : MvPolynomial (Fin 2) S)) = MvPolynomial.C s := by
          rw [SetLike.GradeZero.coe_algebraMap]; rfl
        rw [hc]
        congr 1
      have h0 := sec7c2_wBwd_mk 0 (MvPolynomial.C s) hCs
      rw [← hmk, Nat.cast_zero, LaurentPolynomial.T_zero] at h0
      have hone : (1 : S) ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ) = 1 := rfl
      rw [hone, mul_one] at h0
      exact h0.trans (MvPolynomial.eval₂Hom_C _ _ s)
    · have hring : (sec7c2_wBwd.comp (sec7c2_wFwd.comp
          (Algebra.TensorProduct.includeRight : LaurentPolynomial ℤ →ₐ[ℤ] _).toRingHom)) =
          (Algebra.TensorProduct.includeRight : LaurentPolynomial ℤ →ₐ[ℤ] _).toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ))
        refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
          Polynomial.toLaurent_X]
        rw [sec7c2_wFwd_T1]
        have ht : sec7c2_tElem = Away.mk (polyGrading S 1) sec7c2_x01_mem 1
            (MvPolynomial.X 1 * MvPolynomial.X 1)
            (SetLike.mul_mem_graded (X_mem_one S 1 1) (X_mem_one S 1 1)) := by
          rw [HomogeneousLocalization.ext_iff_val, Away.val_mk]
          simp only [sec7c2_tElem, chartCoord, Away.mk]
          rw [HomogeneousLocalization.val_awayMap_mk]
          simp only [pow_one]
        have hmk := sec7c2_wBwd_mk 1 (MvPolynomial.X 1 * MvPolynomial.X 1)
          (SetLike.mul_mem_graded (X_mem_one S 1 1) (X_mem_one S 1 1))
        rw [← ht, Nat.cast_one, map_mul, sec7c2_setW_X1] at hmk
        have hmul_inv := congrArg (· * ((1 : S) ⊗ₜ[ℤ] (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ))) hmk
        have hcancel : ((1 : S) ⊗ₜ[ℤ] (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)) *
            ((1 : S) ⊗ₜ[ℤ] (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)) = 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← LaurentPolynomial.T_add,
            add_neg_cancel, LaurentPolynomial.T_zero]; rfl
        rw [mul_assoc, mul_assoc, hcancel, mul_one, mul_one] at hmul_inv
        exact hmul_inv
      exact RingHom.congr_fun hring p

private theorem sec7c2_wFwd_comp_wBwd : sec7c2_wFwd.comp sec7c2_wBwd = RingHom.id _ := by
  apply RingHom.ext
  intro z
  change sec7c2_wFwd (sec7c2_wBwd z) = z
  obtain ⟨⟨n, ⟨a, ha⟩, ⟨b, hb⟩, hden⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff b _).mp hden
  have hn : n = k • 2 := by
    have hmem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ k ∈
        polyGrading S 1 (k • 2) :=
      SetLike.pow_mem_graded (A := polyGrading S 1) k sec7c2_x01_mem
    have hne : ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ k) ≠ 0 := by
      apply pow_ne_zero
      exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
    exact DirectSum.degree_eq_of_mem_mem (polyGrading S 1) hb hmem hne
  subst hn
  have hmk : HomogeneousLocalization.mk
      ⟨k • 2, ⟨a, ha⟩, ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ k, hb⟩, hden⟩ =
      Away.mk (polyGrading S 1) sec7c2_x01_mem k a ha := by
    rw [HomogeneousLocalization.ext_iff_val, Away.val_mk, HomogeneousLocalization.val_mk]
  rw [hmk]
  have htk : sec7c2_wFwd ((1 : S) ⊗ₜ[ℤ] LaurentPolynomial.T (k : ℤ)) = sec7c2_tElem ^ k := by
    have hpow : ((1 : S) ⊗ₜ[ℤ] (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ)) ^ k =
        (1 : S) ⊗ₜ[ℤ] (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial ℤ) := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, LaurentPolynomial.T_pow, mul_one]
    rw [← hpow, map_pow, sec7c2_wFwd_T1]
  have hcancel : sec7c2_tElem ^ k * sec7c2_tInvElem ^ k = 1 := by
    rw [← mul_pow, sec7c2_t_mul_tInv, one_pow]
  suffices hmul : sec7c2_wFwd (sec7c2_setW a) =
      Away.mk (polyGrading S 1) sec7c2_x01_mem k a ha * sec7c2_tElem ^ k by
    have h1 := congrArg sec7c2_wFwd (sec7c2_wBwd_mk k a ha)
    rw [map_mul, htk, hmul] at h1
    have h2 := congrArg (· * sec7c2_tInvElem ^ k) h1
    rw [mul_assoc, mul_assoc, hcancel, mul_one, mul_one] at h2
    exact h2
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul, Away.val_mk]
  have ha_hom : a.IsHomogeneous (2 * k) := by
    rw [← MvPolynomial.mem_homogeneousSubmodule, show 2 * k = k • 2 by rw [smul_eq_mul, mul_comm]]
    exact ha
  have hsum : a = ∑ d ∈ a.support, MvPolynomial.monomial d (a.coeff d) :=
    MvPolynomial.as_sum a
  have hval_t : sec7c2_tElem.val = Localization.mk (MvPolynomial.X 1 * MvPolynomial.X 1)
      ⟨MvPolynomial.X 0 * MvPolynomial.X 1, (Submonoid.mem_powers_iff _ _).mpr ⟨1, pow_one _⟩⟩ := by
    simp only [sec7c2_tElem, chartCoord, Away.mk]
    rw [HomogeneousLocalization.val_awayMap_mk]
    simp only [pow_one]
  have hval_tpow : (sec7c2_tElem ^ k).val = Localization.mk ((MvPolynomial.X 1 * MvPolynomial.X 1) ^ k)
      ⟨(MvPolynomial.X 0 * MvPolynomial.X 1) ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩ := by
    rw [HomogeneousLocalization.val_pow, hval_t, Localization.mk_pow]
    rfl
  rw [hval_tpow, Localization.mk_mul, hsum, map_sum, map_sum,
    show (∑ x ∈ a.support, sec7c2_wFwd (sec7c2_setW (MvPolynomial.monomial x (a.coeff x)))).val =
      ∑ x ∈ a.support, (sec7c2_wFwd (sec7c2_setW (MvPolynomial.monomial x (a.coeff x)))).val from
      map_sum (algebraMap (Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1))
        (Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S))) _ _,
    Finset.sum_mul, Localization.mk_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d 0 + d 1 = 2 * k := by
    have hmem : a.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have htot := ha_hom hmem
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp only [zero_smul])] at htot
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at htot
    rwa [Fin.sum_univ_two] at htot
  have hmon : MvPolynomial.monomial d (a.coeff d) =
      MvPolynomial.C (a.coeff d) *
        (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [hmon, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    sec7c2_setW_X0, sec7c2_setW_X1, sec7c2_setW, MvPolynomial.eval₂Hom_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply,
    sec7c2_wFwd_tmul, map_one, mul_one,
    sec7c2_wFwd_tmul, map_one, one_mul, map_one, one_pow, one_mul,
    sec7c2_wFwd_T1]
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, hval_t,
    Localization.mk_pow]
  have hcval : (sec7c2_coeffToW (a.coeff d)).val =
      Localization.mk (MvPolynomial.C (a.coeff d)) 1 := by
    change Localization.mk ((algebraMap S (polyGrading S 1 0) (a.coeff d) :
      MvPolynomial (Fin 2) S)) 1 = _
    rw [SetLike.GradeZero.coe_algebraMap]; rfl
  rw [hcval, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.mk_mul_mk, SubmonoidClass.coe_pow]
  have hexp0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) ^ d 0 *
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) ^ d 1 =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) S) ^ (2 * k) := by
    rw [← pow_add, hdeg]
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ k *
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k =
      MvPolynomial.X 0 ^ (2 * k) * MvPolynomial.X 1 ^ (2 * k) := by
    rw [← pow_add, show k + k = 2 * k by omega, mul_pow]
  have h2 : ((MvPolynomial.X 1 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ d 1) =
      MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 1 ^ d 1 := by
    rw [mul_pow]
  have h3 : ((MvPolynomial.X 1 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ k) =
      MvPolynomial.X 1 ^ (2 * k) := by
    rw [← pow_two, ← pow_mul, mul_comm]
  have h4 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ d 1 =
      MvPolynomial.X 0 ^ d 1 * MvPolynomial.X 1 ^ d 1 := mul_pow _ _ _
  rw [h1, h2, h3, h4]
  linear_combination -MvPolynomial.C (a.coeff d) *
    MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 1 ^ (2 * k) * hexp0

private def sec7c2_wEquiv :
    (S ⊗[ℤ] LaurentPolynomial ℤ) ≃+*
      Away (polyGrading S 1) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  { toFun := sec7c2_wFwd
    invFun := sec7c2_wBwd
    left_inv := RingHom.congr_fun sec7c2_wBwd_comp_wFwd
    right_inv := RingHom.congr_fun sec7c2_wFwd_comp_wBwd
    map_mul' := sec7c2_wFwd.map_mul
    map_add' := sec7c2_wFwd.map_add }

private def sec7c2_projLineIso : projLine ≅ projLinePow 1 where
  hom := Pi.lift fun _ : Fin 1 ↦ 𝟙 projLine
  inv := Pi.π (fun _ : Fin 1 ↦ projLine) 0
  hom_inv_id := Limits.limit.lift_π (Fan.mk projLine (fun _ : Fin 1 ↦ 𝟙 projLine)) ⟨0⟩
  inv_hom_id := by
    change Pi.π (fun _ : Fin 1 ↦ projLine) 0 ≫ Pi.lift (fun _ : Fin 1 ↦ 𝟙 projLine) =
      𝟙 (∏ᶜ fun _ : Fin 1 ↦ projLine)
    apply Limits.Pi.hom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Category.assoc, Limits.limit.lift_π (Fan.mk projLine (fun _ : Fin 1 ↦ 𝟙 projLine)) ⟨0⟩,
      Fan.mk_π_app, Category.comp_id, Category.id_comp]

private theorem sec7c2_etale_isPullback {Z : Scheme.{0}} {W U V : Z.Etale}
    (wU : W ⟶ U) (wV : W ⟶ V)
    (hpb : IsPullback wU.left wV.left U.hom V.hom) :
    IsPullback wU wV (toTop U) (toTop V) := by
  have hw : wU ≫ toTop U = wV ≫ toTop V :=
    MorphismProperty.Over.Hom.ext (by
      change wU.left ≫ U.hom = wV.left ≫ V.hom
      exact hpb.w)
  let liftFn (s : PullbackCone (toTop U) (toTop V)) : s.pt ⟶ W :=
    have hs : s.fst.left ≫ U.hom = s.snd.left ≫ V.hom :=
      congrArg (fun t ↦ t.left) s.condition
    MorphismProperty.Over.homMk
      (hpb.lift s.fst.left s.snd.left hs)
      (by
        have h1 : hpb.lift s.fst.left s.snd.left hs ≫ wU.left = s.fst.left :=
          hpb.lift_fst _ _ _
        calc hpb.lift s.fst.left s.snd.left hs ≫ W.hom
            = hpb.lift s.fst.left s.snd.left hs ≫ (wU.left ≫ U.hom) := by
                rw [MorphismProperty.Over.w wU]
          _ = (hpb.lift s.fst.left s.snd.left hs ≫ wU.left) ≫ U.hom := (Category.assoc _ _ _).symm
          _ = s.fst.left ≫ U.hom := by rw [h1]
          _ = s.pt.hom := MorphismProperty.Over.w s.fst)
      trivial
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw liftFn
    (fun s ↦ MorphismProperty.Over.Hom.ext (hpb.lift_fst _ _ _))
    (fun s ↦ MorphismProperty.Over.Hom.ext (hpb.lift_snd _ _ _))
    (fun s m hm1 hm2 ↦ MorphismProperty.Over.Hom.ext (hpb.hom_ext
      ((congrArg (fun t ↦ t.left) hm1).trans (hpb.lift_fst _ _ _).symm)
      ((congrArg (fun t ↦ t.left) hm2).trans (hpb.lift_snd _ _ _).symm)))⟩⟩

private theorem sec7c2_baseChange_pullback {X X0 U V W U0 V0 W0 : Scheme.{0}}
    {i : X0 ⟶ X} {u : U ⟶ X} {v : V ⟶ X} {w : W ⟶ X}
    {fU : W ⟶ U} {fV : W ⟶ V}
    {qU : U0 ⟶ U} {u0 : U0 ⟶ X0} {qV : V0 ⟶ V} {v0 : V0 ⟶ X0}
    {qW : W0 ⟶ W} {w0 : W0 ⟶ X0}
    {gU : W0 ⟶ U0} {gV : W0 ⟶ V0}
    (hUV : IsPullback fU fV u v)
    (hpU : IsPullback qU u0 u i) (hpV : IsPullback qV v0 v i) (hpW : IsPullback qW w0 w i)
    (hwU : fU ≫ u = w)
    (hgU1 : gU ≫ qU = qW ≫ fU) (hgU2 : gU ≫ u0 = w0)
    (hgV1 : gV ≫ qV = qW ≫ fV) (hgV2 : gV ≫ v0 = w0) :
    IsPullback gU gV u0 v0 := by
  have hcond : gU ≫ u0 = gV ≫ v0 := hgU2.trans hgV2.symm
  refine ⟨⟨hcond⟩, ⟨PullbackCone.IsLimit.mk hcond
    (fun s ↦ hpW.lift
      (hUV.lift (s.fst ≫ qU) (s.snd ≫ qV) (by
        rw [Category.assoc, hpU.w, Category.assoc, hpV.w, ← Category.assoc, ← Category.assoc,
          s.condition]))
      (s.fst ≫ u0)
      (by
        rw [← hwU, ← Category.assoc, hUV.lift_fst, Category.assoc, hpU.w, Category.assoc]))
    (fun s ↦ hpU.hom_ext
      (by
        rw [Category.assoc, hgU1, ← Category.assoc, hpW.lift_fst, hUV.lift_fst])
      (by
        rw [Category.assoc, hgU2, hpW.lift_snd]))
    (fun s ↦ hpV.hom_ext
      (by
        rw [Category.assoc, hgV1, ← Category.assoc, hpW.lift_fst, hUV.lift_snd])
      (by
        rw [Category.assoc, hgV2, hpW.lift_snd, s.condition]))
    (fun s m hm1 hm2 ↦ hpW.hom_ext
      (hUV.hom_ext
        (by
          rw [Category.assoc, ← hgU1, ← Category.assoc, hm1, hpW.lift_fst, hUV.lift_fst])
        (by
          rw [Category.assoc, ← hgV1, ← Category.assoc, hm2, hpW.lift_fst, hUV.lift_snd]))
      (by
        calc m ≫ w0 = m ≫ (gU ≫ u0) := by rw [hgU2]
          _ = (m ≫ gU) ≫ u0 := (Category.assoc _ _ _).symm
          _ = s.fst ≫ u0 := by rw [hm1]
          _ = hpW.lift _ (s.fst ≫ u0) _ ≫ w0 := (hpW.lift_snd _ _ _).symm))⟩⟩

private theorem sec7c2_isIso_specMap_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) := by
  refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom), ?_, ?_⟩
  · rw [← Spec.map_comp]
    have hid : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact e.symm_apply_apply x
    rw [hid, Spec.map_id]
  · rw [← Spec.map_comp]
    have hid : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact e.apply_symm_apply x
    rw [hid, Spec.map_id]

private def sec7c2_eU :
    (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) ≃+*
      Away (MvPolynomial.homogeneousSubmodule (Fin 2) S) (MvPolynomial.X 0) :=
  (sec7c2_lineEquiv 0 ⟨1, by decide⟩ (fun ⟨j, hj⟩ ↦ by
    fin_cases j
    · exact (hj rfl).elim
    · rfl)).trans (chartEquiv S 1 0)

private def sec7c2_eV :
    (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) ≃+*
      Away (MvPolynomial.homogeneousSubmodule (Fin 2) S) (MvPolynomial.X 1) :=
  (sec7c2_lineEquiv 1 ⟨0, by decide⟩ (fun ⟨j, hj⟩ ↦ by
    fin_cases j
    · rfl
    · exact (hj rfl).elim)).trans (chartEquiv S 1 1)

private theorem sec7c2_eU_alg (s : S) :
    sec7c2_eU (algebraMap S _ s) =
      HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 2) S) _
        (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0) s) := by
  dsimp only [sec7c2_eU]
  rw [RingEquiv.trans_apply, sec7c2_lineEquiv_algebraMap, chartEquiv_apply, chartHom_C]
  rfl

private theorem sec7c2_eV_alg (s : S) :
    sec7c2_eV (algebraMap S _ s) =
      HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 2) S) _
        (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0) s) := by
  dsimp only [sec7c2_eV]
  rw [RingEquiv.trans_apply, sec7c2_lineEquiv_algebraMap, chartEquiv_apply, chartHom_C]
  rfl

private theorem sec7c2_eW_alg (s : S) :
    sec7c2_wEquiv (algebraMap S _ s) =
      HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 2) S) _
        (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0) s) := by
  change sec7c2_wFwd (s ⊗ₜ[ℤ] (1 : LaurentPolynomial ℤ)) = _
  rw [sec7c2_wFwd_tmul, map_one, mul_one]
  rfl

private def sec7c2_pIso :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) S) ≅ (projLinePow 1).left where
  hom := sec7c2_projLineIso.hom.left
  inv := sec7c2_projLineIso.inv.left
  hom_inv_id := congrArg (fun f ↦ f.left) sec7c2_projLineIso.hom_inv_id
  inv_hom_id := congrArg (fun f ↦ f.left) sec7c2_projLineIso.inv_hom_id

private def sec7c2_chartMap {R : Type} [CommRing R] [Algebra S R] {m : ℕ}
    {f : MvPolynomial (Fin 2) S} (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) S m)
    (hm : 0 < m)
    (e : R ≃+* Away (MvPolynomial.homogeneousSubmodule (Fin 2) S) f) :
    Spec (CommRingCat.of R) ⟶ (projLinePow 1).left :=
  Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Proj.awayι _ f hf hm ≫ sec7c2_pIso.hom

private theorem sec7c2_chartMap_open {R : Type} [CommRing R] [Algebra S R] {m : ℕ}
    {f : MvPolynomial (Fin 2) S} (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) S m)
    (hm : 0 < m)
    (e : R ≃+* Away (MvPolynomial.homogeneousSubmodule (Fin 2) S) f) :
    IsOpenImmersion (sec7c2_chartMap hf hm e) := by
  have : IsIso (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) := sec7c2_isIso_specMap_equiv e
  dsimp only [sec7c2_chartMap]
  infer_instance

private theorem sec7c2_chartMap_over {R : Type} [CommRing R] [Algebra S R] {m : ℕ}
    {f : MvPolynomial (Fin 2) S} (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) S m)
    (hm : 0 < m)
    (e : R ≃+* Away (MvPolynomial.homogeneousSubmodule (Fin 2) S) f)
    (he : ∀ s : S, e (algebraMap S R s) =
      HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 2) S) _
        (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0) s)) :
    sec7c2_chartMap hf hm e ≫ (projLinePow 1).hom =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
  dsimp only [sec7c2_chartMap]
  have hw : sec7c2_pIso.hom ≫ (projLinePow 1).hom =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) S) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0))) :=
    sec7c2_projLineIso.hom.w
  rw [Category.assoc, Category.assoc, hw,
    ← Category.assoc (Proj.awayι _ f hf hm), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← he s, e.symm_apply_apply]

private theorem sec7c2_fibre_hom_of_algHom {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (U W : EtaleChartOver f) (φ : U.R →ₐ[S] W.R)
    (hSpec : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.map = W.map) :
    ∃ wU : W.fibreObj ⟶ U.fibreObj,
      wU.left ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal U.R))) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal W.R))) ≫
          Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  let wU_left : Spec (CommRingCat.of (W.R ⧸ hIdeal W.R)) ⟶
      Spec (CommRingCat.of (U.R ⧸ hIdeal U.R)) :=
    Spec.map (CommRingCat.ofHom (fibreHom φ))
  have hq : wU_left ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal U.R))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal W.R))) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    dsimp only [wU_left]
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  have hhom : (wU_left : W.fibreObj.left ⟶ U.fibreObj.left) ≫ U.fibreTo = W.fibreTo := by
    let uF : Spec (CommRingCat.of (U.R ⧸ hIdeal U.R)) ⟶ pullback f (EtaleSite.base 0) := U.fibreTo
    let wF : Spec (CommRingCat.of (W.R ⧸ hIdeal W.R)) ⟶ pullback f (EtaleSite.base 0) := W.fibreTo
    change wU_left ≫ uF = wF
    apply pullback.hom_ext
    · rw [Category.assoc]
      have h1 : uF ≫ pullback.fst f (EtaleSite.base 0) =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal U.R))) ≫ U.map :=
        pullback.lift_fst _ _ _
      have h2 : wF ≫ pullback.fst f (EtaleSite.base 0) =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal W.R))) ≫ W.map :=
        pullback.lift_fst _ _ _
      rw [h1, h2, ← Category.assoc, hq, Category.assoc, hSpec]
    · rw [Category.assoc]
      have h1 : uF ≫ pullback.snd f (EtaleSite.base 0) =
          Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal U.R) (algebraMap S U.R)
            (Ideal.le_comap_of_map_le (by
              rw [hIdeal, hIdeal, pow_one, Ideal.map_span, Set.image_singleton,
                Ideal.span_singleton_le_iff_mem]
              exact Ideal.subset_span rfl)))) :=
        pullback.lift_snd _ _ _
      have h2 : wF ≫ pullback.snd f (EtaleSite.base 0) =
          Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal W.R) (algebraMap S W.R)
            (Ideal.le_comap_of_map_le (by
              rw [hIdeal, hIdeal, pow_one, Ideal.map_span, Set.image_singleton,
                Ideal.span_singleton_le_iff_mem]
              exact Ideal.subset_span rfl)))) :=
        pullback.lift_snd _ _ _
      rw [h1, h2]
      dsimp only [wU_left]
      rw [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; apply RingHom.ext
      intro s
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, fibreHom,
        Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact ⟨MorphismProperty.Over.homMk wU_left hhom trivial, hq⟩

private theorem sec7c2_chart_cover_point
    (U : EtaleChartOver (projLinePow 1).hom)
    {m : ℕ} {f : MvPolynomial (Fin 2) S}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) S m) (hm : 0 < m)
    (hmap : ∀ (t : Spec (CommRingCat.of (Away (MvPolynomial.homogeneousSubmodule (Fin 2) S) f))),
      ∃ t' : Spec (CommRingCat.of U.R),
        U.map t' = sec7c2_pIso.hom (Proj.awayι _ f hf hm t))
    (z : EtaleSite.thickening (projLinePow 1).hom 0)
    (hz : sec7c2_pIso.inv (pullback.fst (projLinePow 1).hom (EtaleSite.base 0) z) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) S) f) :
    z ∈ Set.range U.fibreObj.hom.base := by
  rw [← Proj.opensRange_awayι _ f hf hm] at hz
  obtain ⟨t, ht⟩ := hz
  obtain ⟨t', ht'⟩ := hmap t
  have hxy : sec7c2_pIso.hom (sec7c2_pIso.inv
      (pullback.fst (projLinePow 1).hom (EtaleSite.base 0) z)) =
      pullback.fst (projLinePow 1).hom (EtaleSite.base 0) z := by
    change (sec7c2_pIso.inv ≫ sec7c2_pIso.hom) _ = _
    rw [sec7c2_pIso.inv_hom_id]; rfl
  have hut' : U.map t' = pullback.fst (projLinePow 1).hom (EtaleSite.base 0) z := by
    rw [ht', ht, hxy]
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.map)
    (g := pullback.fst (projLinePow 1).hom (EtaleSite.base 0)) t' z hut'
  refine ⟨U.isPullback_fibreTo.isoPullback.inv w, ?_⟩
  exact (Scheme.Hom.comp_apply U.isPullback_fibreTo.isoPullback.inv _ w).symm.trans
    ((congrArg (fun g ↦ g w) U.isPullback_fibreTo.isoPullback_inv_snd).trans hw)

private theorem sec7c2_exists_tateCover : Nonempty TateCover := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) S
  have : IsOpenImmersion (sec7c2_chartMap (X_mem_one S 1 0) zero_lt_one sec7c2_eU) :=
    sec7c2_chartMap_open _ _ _
  have : IsOpenImmersion (sec7c2_chartMap (X_mem_one S 1 1) zero_lt_one sec7c2_eV) :=
    sec7c2_chartMap_open _ _ _
  have : IsOpenImmersion (sec7c2_chartMap sec7c2_x01_mem two_pos sec7c2_wEquiv) :=
    sec7c2_chartMap_open _ _ _
  let U : EtaleChartOver (projLinePow 1).hom :=
    ⟨CommAlgCat.of S (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ), 1, lineChart.chart,
      sec7c2_chartMap (X_mem_one S 1 0) zero_lt_one sec7c2_eU, inferInstance,
      sec7c2_chartMap_over _ _ _ sec7c2_eU_alg⟩
  let V : EtaleChartOver (projLinePow 1).hom :=
    ⟨CommAlgCat.of S (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ), 1, lineChart.chart,
      sec7c2_chartMap (X_mem_one S 1 1) zero_lt_one sec7c2_eV, inferInstance,
      sec7c2_chartMap_over _ _ _ sec7c2_eV_alg⟩
  let W : EtaleChartOver (projLinePow 1).hom :=
    ⟨CommAlgCat.of S (S ⊗[ℤ] LaurentPolynomial ℤ), 1, laurentChart.chart,
      sec7c2_chartMap sec7c2_x01_mem two_pos sec7c2_wEquiv, inferInstance,
      sec7c2_chartMap_over _ _ _ sec7c2_eW_alg⟩
  let φU : U.R →ₐ[S] W.R :=
    { toRingHom := sec7c2_wEquiv.symm.toRingHom.comp
        ((HomogeneousLocalization.awayMap 𝒜 (X_mem_one S 1 1) rfl).comp sec7c2_eU.toRingHom)
      commutes' := fun s ↦ by
        simp only [RingHom.toFun_eq_coe, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom]
        rw [sec7c2_eU_alg s, HomogeneousLocalization.awayMap_fromZeroRingHom, ← sec7c2_eW_alg s,
          sec7c2_wEquiv.symm_apply_apply] }
  let φV : V.R →ₐ[S] W.R :=
    { toRingHom := sec7c2_wEquiv.symm.toRingHom.comp
        ((HomogeneousLocalization.awayMap 𝒜 (X_mem_one S 1 0) (mul_comm _ _)).comp sec7c2_eV.toRingHom)
      commutes' := fun s ↦ by
        simp only [RingHom.toFun_eq_coe, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom]
        rw [sec7c2_eV_alg s, HomogeneousLocalization.awayMap_fromZeroRingHom, ← sec7c2_eW_alg s,
          sec7c2_wEquiv.symm_apply_apply] }
  have hringU : CommRingCat.ofHom sec7c2_eU.symm.toRingHom ≫ CommRingCat.ofHom φU.toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 (X_mem_one S 1 1) rfl) ≫
        CommRingCat.ofHom sec7c2_wEquiv.symm.toRingHom := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, φU,
      RingHom.coe_coe, RingEquiv.toRingHom_eq_coe, sec7c2_eU.apply_symm_apply]
  have hringV : CommRingCat.ofHom sec7c2_eV.symm.toRingHom ≫ CommRingCat.ofHom φV.toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 (X_mem_one S 1 0) (mul_comm _ _)) ≫
        CommRingCat.ofHom sec7c2_wEquiv.symm.toRingHom := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, φV,
      RingHom.coe_coe, RingEquiv.toRingHom_eq_coe, sec7c2_eV.apply_symm_apply]
  have hSpecU : Spec.map (CommRingCat.ofHom φU.toRingHom) ≫ U.map = W.map := by
    change Spec.map (CommRingCat.ofHom φU.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom sec7c2_eU.symm.toRingHom) ≫
        Proj.awayι 𝒜 (MvPolynomial.X 0) (X_mem_one S 1 0) zero_lt_one ≫ sec7c2_pIso.hom) = _
    rw [← Category.assoc, ← Spec.map_comp, hringU, Spec.map_comp, Category.assoc,
      ← Category.assoc _ (Proj.awayι 𝒜 (MvPolynomial.X 0) _ _),
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one S 1 0) zero_lt_one (X_mem_one S 1 1) rfl]
    rfl
  have hSpecV : Spec.map (CommRingCat.ofHom φV.toRingHom) ≫ V.map = W.map := by
    change Spec.map (CommRingCat.ofHom φV.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom sec7c2_eV.symm.toRingHom) ≫
        Proj.awayι 𝒜 (MvPolynomial.X 1) (X_mem_one S 1 1) zero_lt_one ≫ sec7c2_pIso.hom) = _
    rw [← Category.assoc, ← Spec.map_comp, hringV, Spec.map_comp, Category.assoc,
      ← Category.assoc _ (Proj.awayι 𝒜 (MvPolynomial.X 1) _ _),
      Proj.SpecMap_awayMap_awayι 𝒜 (X_mem_one S 1 1) zero_lt_one (X_mem_one S 1 0) (mul_comm _ _)]
    rfl
  have : IsIso (Spec.map (CommRingCat.ofHom sec7c2_eU.symm.toRingHom)) :=
    sec7c2_isIso_specMap_equiv sec7c2_eU
  have : IsIso (Spec.map (CommRingCat.ofHom sec7c2_eV.symm.toRingHom)) :=
    sec7c2_isIso_specMap_equiv sec7c2_eV
  have : IsIso (Spec.map (CommRingCat.ofHom sec7c2_wEquiv.symm.toRingHom)) :=
    sec7c2_isIso_specMap_equiv sec7c2_wEquiv
  let ιU0 := Proj.awayι 𝒜 (MvPolynomial.X 0) (X_mem_one S 1 0) zero_lt_one
  let ιV0 := Proj.awayι 𝒜 (MvPolynomial.X 1) (X_mem_one S 1 1) zero_lt_one
  have hpb0 : IsPullback
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 (X_mem_one S 1 1) rfl)))
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 (X_mem_one S 1 0) (mul_comm _ _))))
      ιU0 ιV0 := by
    let iso := Proj.pullbackAwayιIso 𝒜 (X_mem_one S 1 0) zero_lt_one (X_mem_one S 1 1) zero_lt_one rfl
    exact (IsPullback.of_hasPullback ιU0 ιV0).of_iso iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        rw [Iso.refl_hom, Category.comp_id]
        exact (Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left 𝒜 (X_mem_one S 1 0) zero_lt_one
          (X_mem_one S 1 1) zero_lt_one rfl).symm)
      (by
        rw [Iso.refl_hom, Category.comp_id]
        exact (Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right 𝒜 (X_mem_one S 1 0) zero_lt_one
          (X_mem_one S 1 1) zero_lt_one rfl).symm)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hpbX : IsPullback (Spec.map (CommRingCat.ofHom φU.toRingHom))
      (Spec.map (CommRingCat.ofHom φV.toRingHom)) U.map V.map := by
    refine hpb0.of_iso
      (asIso (Spec.map (CommRingCat.ofHom sec7c2_wEquiv.symm.toRingHom))).symm
      (asIso (Spec.map (CommRingCat.ofHom sec7c2_eU.symm.toRingHom))).symm
      (asIso (Spec.map (CommRingCat.ofHom sec7c2_eV.symm.toRingHom))).symm
      sec7c2_pIso ?_ ?_ ?_ ?_
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq, Category.assoc,
        IsIso.eq_inv_comp, ← Spec.map_comp, ← Spec.map_comp, hringU]
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq, Category.assoc,
        IsIso.eq_inv_comp, ← Spec.map_comp, ← Spec.map_comp, hringV]
    · symm
      change (asIso (Spec.map (CommRingCat.ofHom sec7c2_eU.symm.toRingHom))).inv ≫
        (Spec.map (CommRingCat.ofHom sec7c2_eU.symm.toRingHom) ≫ ιU0 ≫ sec7c2_pIso.hom) = _
      rw [asIso_inv, IsIso.inv_hom_id_assoc]
    · symm
      change (asIso (Spec.map (CommRingCat.ofHom sec7c2_eV.symm.toRingHom))).inv ≫
        (Spec.map (CommRingCat.ofHom sec7c2_eV.symm.toRingHom) ≫ ιV0 ≫ sec7c2_pIso.hom) = _
      rw [asIso_inv, IsIso.inv_hom_id_assoc]
  obtain ⟨wU, hwU_q⟩ := sec7c2_fibre_hom_of_algHom U W φU hSpecU
  obtain ⟨wV, hwV_q⟩ := sec7c2_fibre_hom_of_algHom V W φV hSpecV
  have hpb_fib : IsPullback wU.left wV.left U.fibreObj.hom V.fibreObj.hom :=
    sec7c2_baseChange_pullback hpbX U.isPullback_fibreTo V.isPullback_fibreTo W.isPullback_fibreTo
      hSpecU hwU_q (MorphismProperty.Over.w wU) hwV_q (MorphismProperty.Over.w wV)
  refine ⟨{
    U := U
    V := V
    W := W
    hU := rfl
    hV := rfl
    hW := rfl
    wU := wU
    wV := wV
    pullback := sec7c2_etale_isPullback wU wV hpb_fib
    cover := fun z ↦ ?_ }⟩
  have htop : ⨆ i : Fin 2, Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 MvPolynomial.X (fun i ↦ ⟨1, X_mem_one S 1 i⟩)
      (adjoin_range_X_eq_top S 1)
  have hy : sec7c2_pIso.inv (pullback.fst (projLinePow 1).hom (EtaleSite.base 0) z) ∈
      ⨆ i : Fin 2, Proj.basicOpen 𝒜 (MvPolynomial.X i) := by rw [htop]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  fin_cases i
  · left
    refine sec7c2_chart_cover_point U (X_mem_one S 1 0) zero_lt_one (fun t ↦ ?_) z hi
    refine ⟨Spec.map (CommRingCat.ofHom sec7c2_eU.toRingHom) t, ?_⟩
    change (Spec.map (CommRingCat.ofHom sec7c2_eU.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom sec7c2_eU.symm.toRingHom) ≫ ιU0 ≫ sec7c2_pIso.hom)) t = _
    have hid : CommRingCat.ofHom sec7c2_eU.symm.toRingHom ≫
        CommRingCat.ofHom sec7c2_eU.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a; exact sec7c2_eU.apply_symm_apply a
    rw [← Category.assoc, ← Spec.map_comp, hid, Spec.map_id, Category.id_comp,
      Scheme.Hom.comp_apply]
  · right
    refine sec7c2_chart_cover_point V (X_mem_one S 1 1) zero_lt_one (fun t ↦ ?_) z hi
    refine ⟨Spec.map (CommRingCat.ofHom sec7c2_eV.toRingHom) t, ?_⟩
    change (Spec.map (CommRingCat.ofHom sec7c2_eV.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom sec7c2_eV.symm.toRingHom) ≫ ιV0 ≫ sec7c2_pIso.hom)) t = _
    have hid : CommRingCat.ofHom sec7c2_eV.symm.toRingHom ≫
        CommRingCat.ofHom sec7c2_eV.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a; exact sec7c2_eV.apply_symm_apply a
    rw [← Category.assoc, ← Spec.map_comp, hid, Spec.map_id, Category.id_comp,
      Scheme.Hom.comp_apply]

end Sec7c2TateCover

/-- Paper: Complete Definition A.7.2.5, p. 575. The standard cover of `ℙ¹` exists. -/
theorem exists_tateCover : Nonempty TateCover :=
  sec7c2_exists_tateCover

/-- Paper: Complete Definition A.7.2.5, p. 575 ("the boundary map of the cover"). The Mayer–Vietoris difference
`Γ(U) ⊕ Γ(V) → Γ(W)`, `(a, b) ↦ a|_W − b|_W`, on sections of the model `M.I`. -/
@[expose] def mvDiff (M : GlobalModel (projLinePow 1).hom) (T : TateCover) :
    sectionsCx M.I T.U.fibreObj ⊞ sectionsCx M.I T.V.fibreObj ⟶ sectionsCx M.I T.W.fibreObj :=
  biprod.desc (sectionsMapCx M.I T.wU) (-sectionsMapCx M.I T.wV)

/-- Paper: Complete Definition A.7.2.5, p. 575. A cohomology class `z ∈ Hⁿ(K)` is represented by the cochain
`x ∈ Kⁿ`. -/
@[expose] def IsClassOf {A : Type} [Ring A] {K : CochainComplex (ModuleCat.{0} A) ℤ} {n : ℤ}
    (z : K.homology n) (x : K.X n) : Prop :=
  ∃ y : K.cycles n, (K.iCycles n).hom y = x ∧ (K.homologyπ n).hom y = z

/-- Paper: Complete Definition A.7.2.5, p. 575, display (A.7.2.6), `def:i7-tate`. `e ∈ H_q²(ℙ¹)` is the Tate class
`e = ∂[ω]`: the Mayer–Vietoris map `ℓ : Γ(ℙ¹) → cocone(mvDiff)` (restrictions to `U`, `V` and zero
homotopy) sends `e` to the class of `inr(w)` for a cocycle `w ∈ Γ(W)¹` whose class corresponds,
under the chart identification (5.6.2) of `W` (with coordinate `x`), to the class of `ω = x⁻¹dx`. -/
@[expose] def IsTateClass (M : GlobalModel (projLinePow 1).hom) (T : TateCover) (e : Hq M 2) : Prop :=
  ∃ (ℓ : Cq M ⟶ CochainComplex.mappingCocone (mvDiff M T))
    (w : (sectionsCx M.I T.W.fibreObj).X 1) (cw : (sectionsCx M.I T.W.fibreObj).homology 1)
    (cω : (HomologicalComplex.extend ((Hh).obj laurentChart.chart.complex)
      ComplexShape.embeddingUpNat).homology 1)
    (cℓ : (CochainComplex.mappingCocone (mvDiff M T)).homology 2),
    ℓ ≫ CochainComplex.mappingCocone.fst (mvDiff M T) =
        biprod.lift (sectionsMapCx M.I (toTop T.U.fibreObj)) (sectionsMapCx M.I (toTop T.V.fibreObj)) ∧
      (CochainComplex.HomComplex.Cochain.ofHom ℓ).comp
          (CochainComplex.mappingCocone.snd (mvDiff M T)) (zero_add (-1)) = 0 ∧
      IsClassOf cw w ∧ IsClassOf cω tateForm ∧
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 1).inv.app _ ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 1).map
            ((M.chartIso T.W).hom ≫ eqToHom (congrArg AffineChart.object T.hW)) ≫
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 1).hom.app
            (HomologicalComplex.extend ((Hh).obj laurentChart.chart.complex)
              ComplexShape.embeddingUpNat)).hom cw = cω ∧
      IsClassOf cℓ ((CochainComplex.mappingCocone.inr (mvDiff M T)).1.v 1 2 (by norm_num) w) ∧
      (HomologicalComplex.homologyMap ℓ 2).hom e = cℓ

/-- Paper: Complete Definition A.7.2.5, p. 575. The Tate class exists and is unique for every model of `𝒦_{ℙ¹}`
and every ordered standard cover. -/
theorem exists_unique_tateClass (M : GlobalModel (projLinePow 1).hom) (T : TateCover) :
    ∃! e : Hq M 2, IsTateClass M T e := by
  sorry

/-- Paper: Complete Definition A.7.2.5, p. 575, display (A.7.2.6). The Tate class `e = ∂[x⁻¹dx] ∈ H_q²(ℙ¹)`. -/
def tateClass (M : GlobalModel (projLinePow 1).hom) (T : TateCover) : Hq M 2 :=
  (exists_unique_tateClass M T).exists.choose

/-- Paper: Complete Definition A.7.2.5, p. 575. Characterizing lemma: `tateClass` is the Tate class. -/
theorem tateClass_spec (M : GlobalModel (projLinePow 1).hom) (T : TateCover) :
    IsTateClass M T (tateClass M T) :=
  (exists_unique_tateClass M T).exists.choose_spec

/-- Paper: Complete Lemma A.7.2.6, p. 575, `lem:i7-tate` ("`H_q²(ℙ¹) = ℤ⟦h⟧ e`"), with Proposition 5.9.4. The Tate
class is a free generator: `b ↦ b e` is a bijection `Ŝ ≃ H_q²(ℙ¹)`. -/
theorem tate_generator (M : GlobalModel (projLinePow 1).hom) (T : TateCover) :
    Function.Bijective (fun b : Sh ↦ b • tateClass M T) := by
  sorry


/-- Paper: Complete Lemma A.7.2.6, p. 575, display (A.7.2.7), with Lemma A.7.2.7, p. 576. The identities of the
Tate class `e` on the genuine base changes of `H_q²(ℙ¹)`:
* `Ŝ e = H_q²(ℙ¹)` freely;
* after the base change `ip` to `D_p = ℤ_p⟦h⟧`, `φ_p(e) = [p]_q e`;
* after the base change `ia` to `Ŝ[1/a] = ℤ[1/a]⟦h⟧` (the `h`-adic completion of `Ŝ[1/a]`, i.e.
  `PowerSeries (Localization.Away a)`), where `q = 1 + h` is a unit, `γ_a` is
  `(q ↦ qᵃ)`-semilinear and `a γ_a(e) = [a]_q e` (the printed `γ_a(e) = ([a]_q/a) e`, written
  without division);
* the inverse Taylor comparison `cmp` to the rational completed base `ℚ⟦h⟧` carries `e` to
  `h/log(1+h)` times the ordinary Tate generator `red e`, written without division as
  `(log(1+h)/h) cmp(e) = jDR(red e)`. -/
@[expose] def TateIdentities (M : GlobalModel (projLinePow 1).hom) (p : Nat.Primes) (a : ℤ)
    {V W Z : Type} [AddCommGroup V] [Module Dp[p] V]
    [AddCommGroup W] [Module (PowerSeries (Localization.Away (a : ℤ))) W]
    [AddCommGroup Z] [Module (PowerSeries ℚ) Z]
    (e : Hq M 2) (ip : Hq M 2 →+ V) (ia : Hq M 2 →+ W) (cmp : Hq M 2 →+ Z)
    (red : Hq M 2 →+ (derivedRed 1 (Cq M)).homology 2)
    (jDR : (derivedRed 1 (Cq M)).homology 2 →+ Z)
    (Fr : V →+ V) (γ : W →+ W) : Prop :=
  Function.Bijective (fun b : Sh ↦ b • e) ∧
  Fr (ip e) = algebraMap S Dp[p] (qInt p.val) • ip e ∧
  (∃ hq : IsUnit (1 + PowerSeries.X : PowerSeries (Localization.Away (a : ℤ))),
    ((a : ℤ) : PowerSeries (Localization.Away (a : ℤ))) • γ (ia e) = qIntOp a hq.unit • ia e) ∧
  PowerSeries.mk (fun j : ℕ ↦ (-1 : ℚ) ^ j / (j + 1)) • cmp e = jDR (red e)

section TateReduction

private theorem tateOps_h_eq :
    (algebraMap S Sh h) = algebraMap S Sh Polynomial.X - 1 := by
  rw [show h = Polynomial.X - 1 by rfl, map_sub, map_one]

private theorem tateOps_aug_h : ADII.completedBaseAug (algebraMap S Sh h) = 0 := by
  dsimp only [ADII.completedBaseAug]
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (AdicCompletion.evalOneₐ (Ideal.span (Set.singleton h))).commutes h]
  have hz : (algebraMap S (S ⧸ Ideal.span {h})) h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  erw [hz, map_zero]

private theorem tateOps_aug_eq (e : Sh ≃+* PowerSeries ℤ)
    (he : e (algebraMap S Sh h) = PowerSeries.X) (b : Sh) :
    ADII.completedBaseAug b = PowerSeries.constantCoeff (e b) := by
  let z := PowerSeries.constantCoeff (e b)
  have hz : PowerSeries.constantCoeff (e b - PowerSeries.C z) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hz
  have hb : b - (z : Sh) = algebraMap S Sh h * e.symm g := by
    apply e.injective
    simpa only [map_sub, map_mul, map_intCast, he, RingEquiv.apply_symm_apply,
      eq_intCast PowerSeries.C] using hg
  have ha := congrArg ADII.completedBaseAug hb
  rw [map_sub, map_intCast, Int.cast_id, map_mul, tateOps_aug_h, zero_mul] at ha
  exact sub_eq_zero.mp ha

private theorem tateOps_reduction (L : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hvan : IsZero (L.homology 3)) :
    ∃ red : L.homology 2 →ₗ[Sh] (derivedRed 1 L).homology 2,
      Function.Surjective red ∧ ∀ x, red x = 0 ↔ ∃ y, (algebraMap S Sh h) • y = x := by
  let f : L ⟶ L := (hSh ^ ((1 : ℕ+) : ℕ)) • 𝟙 L
  let T := CochainComplex.mappingCone.triangle f
  have := ModuleCat.isZero_iff_subsingleton.mp hvan
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  have hex₁ := CochainComplex.homologyMap_exact₂_of_distTriang T hT 2
  have hex₂ := CochainComplex.homologyMap_exact₃_of_distTriang T hT 2 3 (by norm_num)
  let red : L.homology 2 →ₗ[Sh] (derivedRed 1 L).homology 2 :=
    (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr f) 2).hom
  have hs : HomologicalComplex.homologyMap f 2 =
      (algebraMap S Sh h) • 𝟙 (L.homology 2) := by
    have hf : f = (algebraMap S Sh h) • 𝟙 L := by
      simp only [f, PNat.val_ofNat, pow_one, hSh]
    rw [hf]
    change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 2).map
        ((algebraMap S Sh h) • 𝟙 L)) = _
    rw [show (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 2).map
      ((algebraMap S Sh h) • 𝟙 L) =
        (algebraMap S Sh h) • 𝟙 _ by rfl, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl
  refine ⟨red, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (ShortComplex.moduleCat_exact_iff _).mp hex₂ x
      (Subsingleton.elim (α := L.homology 3) _ _)
  · constructor
    · intro hx
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex₁ x hx
      change (HomologicalComplex.homologyMap f 2).hom y = x at hy
      refine ⟨y, ?_⟩
      simpa only [hs, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq] using hy
    · rintro ⟨y, rfl⟩
      have hy := ConcreteCategory.congr_hom
        (CochainComplex.homologyMap_comp_eq_zero_of_distTriang T hT 2) y
      change red ((HomologicalComplex.homologyMap f 2).hom y) = 0 at hy
      simpa only [hs, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq] using hy

end TateReduction

section TateParameters

open Masullo.ADII.Scholze (qPow_X)

private theorem tateOps_qIntOp_spec {B : Type} [CommRing B] (u : Bˣ) (a : ℤ) :
    ((u : B) - 1) * qIntOp a u = ((u ^ a : Bˣ) : B) - 1 := by
  let ev := LaurentPolynomial.eval₂ (Int.castRingHom B) u
  have he : ev (qIntLaurent a) = qIntOp a u := by
    rw [qIntLaurent, qIntOp]
    split_ifs
    · rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ LaurentPolynomial.eval₂_T_n _ _ k
    · rw [map_neg, map_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦
        LaurentPolynomial.eval₂_T _ _ _)
  have hq := congrArg ev (qIntLaurent_spec a)
  rw [map_mul, map_sub, map_sub, map_one, he] at hq
  simpa only [ev, LaurentPolynomial.eval₂_T, zpow_one] using hq

private theorem tateOps_qIntOp_aug {B : Type} [CommRing B] (u : (PowerSeries B)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries B) = 1) (a : ℤ) :
    PowerSeries.constantCoeff (qIntOp a u) = (a : B) := by
  let f : (PowerSeries B)ˣ →* Bˣ := Units.map (PowerSeries.constantCoeff (R := B)).toMonoidHom
  have hf : f u = 1 := Units.ext hu
  have hz (k : ℤ) : PowerSeries.constantCoeff (↑(u ^ k) : PowerSeries B) = 1 := by
    change (↑(f (u ^ k)) : B) = 1
    rw [map_zpow, hf, one_zpow, Units.val_one]
  rw [qIntOp]
  split_ifs with ha
  · simp only [map_sum, ← zpow_natCast u, hz, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha]
  · simp only [map_neg, map_sum, hz, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.toNat_of_nonneg (by omega), neg_neg]

private theorem tateOps_powerSeries_ext {B : Type} [CommRing B]
    (f g : PowerSeries ℤ →+* PowerSeries B) (hX : f PowerSeries.X = g PowerSeries.X)
    (hf : PowerSeries.constantCoeff (f PowerSeries.X) = 0) : f = g := by
  have hp : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
    simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using hX
  have hdiv : (PowerSeries.X : PowerSeries B) ∣ f PowerSeries.X :=
    PowerSeries.X_dvd_iff.mpr hf
  refine RingHom.ext fun x ↦ PowerSeries.ext fun n ↦ ?_
  have he := PowerSeries.eq_X_pow_mul_shift_add_trunc (n + 1) x
  conv_lhs => rw [he, map_add, map_mul, map_pow, map_add]
  conv_rhs => rw [he, map_add, map_mul, map_pow, map_add]
  have hz (y : PowerSeries B) : PowerSeries.coeff n (f PowerSeries.X ^ (n + 1) * y) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdiv _) _) n n.lt_succ_self
  rw [← hX, hz, hz, zero_add, zero_add]
  exact congrArg (PowerSeries.coeff n)
    (RingHom.congr_fun hp (x.trunc (n + 1)))

private theorem tateOps_parameter (a : ℤ) (e : Sh ≃+* PowerSeries ℤ)
    (he : e (algebraMap S Sh h) = PowerSeries.X) :
    let B := Localization.Away a
    let Ba := PowerSeries B
    let ι := (PowerSeries.map (algebraMap ℤ B)).comp e.toRingHom
    ∃ (hq : IsUnit (1 + PowerSeries.X : Ba)) (σ : Ba →+* Ba),
      ι (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X ∧
      σ.comp ι = ι.comp (qPow a) ∧ Function.Bijective σ ∧
      IsUnit (qIntOp a hq.unit) := by
  intro B Ba ι
  have hi : ι (algebraMap S Sh h) = PowerSeries.X := by
    simp only [ι, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      he, PowerSeries.map_X]
  have hq1 : ι (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X := by
    rw [tateOps_h_eq, map_sub, map_one, sub_eq_iff_eq_add, add_comm] at hi
    exact hi
  obtain ⟨hqS, hqPow⟩ := qPow_X a
  let hq : IsUnit (1 + PowerSeries.X : Ba) := hq1 ▸ hqS.map ι
  have hu : Units.map (ι : Sh →* Ba) hqS.unit = hq.unit := by
    apply Units.ext
    change ι (hqS.unit : Sh) = (hq.unit : Ba)
    rw [IsUnit.unit_spec, IsUnit.unit_spec, hq1]
  have hcc : PowerSeries.constantCoeff (hq.unit : Ba) = 1 := by
    rw [IsUnit.unit_spec, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  have hqa := tateOps_qIntOp_aug hq.unit hcc a
  have ha : IsUnit (a : B) := by
    have hunit : IsUnit (algebraMap ℤ B a) := IsLocalization.Away.algebraMap_isUnit a
    simpa only [eq_intCast] using hunit
  have hunit : IsUnit (qIntOp a hq.unit) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hqa.symm ▸ ha)
  let g : Ba := PowerSeries.X * qIntOp a hq.unit
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hg1 : IsUnit (PowerSeries.coeff 1 g) := by
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, hqa]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  let σ : Ba →+* Ba := (PowerSeries.substAlgHom hsub).toRingHom
  have hσX : σ PowerSeries.X = g := PowerSeries.substAlgHom_X hsub
  have hσ_apply (x : Ba) : σ x = PowerSeries.subst g x := by
    exact congrFun (PowerSeries.coe_substAlgHom (R := B) hsub) x
  have hsubinv := PowerSeries.HasSubst.substInvOfIsUnit g hg1
  have hbij : Function.Bijective σ := by
    refine ⟨?_, ?_⟩
    · refine Function.LeftInverse.injective (g := PowerSeries.subst (g.substInvOfIsUnit hg1))
        fun x ↦ ?_
      rw [hσ_apply, PowerSeries.subst_comp_subst_apply hsub hsubinv,
        PowerSeries.subst_substInvOfIsUnit_right g hg0 hg1, PowerSeries.X_subst]
    · refine Function.RightInverse.surjective (g := PowerSeries.subst (g.substInvOfIsUnit hg1))
        fun x ↦ ?_
      rw [hσ_apply, PowerSeries.subst_comp_subst_apply hsubinv hsub,
        PowerSeries.subst_substInvOfIsUnit_left g hg0 hg1, PowerSeries.X_subst]
  refine ⟨hq, σ, hq1, ?_, hbij, hunit⟩
  let f := (σ.comp ι).comp e.symm.toRingHom
  let k := (ι.comp (qPow a)).comp e.symm.toRingHom
  have hf : f PowerSeries.X = g := by
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← he, RingEquiv.symm_apply_apply, hi, hσX]
  have hk : k PowerSeries.X = g := by
    simp only [k, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← he, RingEquiv.symm_apply_apply]
    rw [tateOps_h_eq, map_sub, map_one, hqPow, map_sub, map_one]
    change (↑((Units.map (ι : Sh →* Ba)) (hqS.unit ^ a)) : Ba) - 1 = g
    rw [map_zpow, hu, ← tateOps_qIntOp_spec,
      IsUnit.unit_spec, add_sub_cancel_left]
  have heq := tateOps_powerSeries_ext f k (hf.trans hk.symm) (hf.symm ▸ hg0)
  apply RingHom.ext
  intro x
  simpa only [f, k, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] using RingHom.congr_fun heq (e x)

end TateParameters

section TateCoordinates

private theorem tateOps_reduction_basis
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ) (hvan : IsZero (L.homology 3))
    (z : L.homology 2) (b : Sh ≃ₗ[Sh] L.homology 2) (hb : b 1 = z)
    (e : Sh ≃+* PowerSeries ℤ) (he : e (algebraMap S Sh h) = PowerSeries.X) :
    ∃ red : L.homology 2 →ₗ[Sh] (derivedRed 1 L).homology 2,
      (∀ c x, red (c • x) = ((ADII.completedBaseAug c : ℤ) : Sh) • red x) ∧
        Function.Bijective (fun n : ℤ ↦ n • red z) := by
  obtain ⟨red, hsurj, hker⟩ := tateOps_reduction L hvan
  have hred0 (c : Sh) (hc : ADII.completedBaseAug c = 0) (x : L.homology 2) :
      red (c • x) = 0 := by
    rw [tateOps_aug_eq e he] at hc
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hc
    have hc' : c = algebraMap S Sh h * e.symm g := by
      apply e.injective
      rw [map_mul, he, RingEquiv.apply_symm_apply]
      exact hg
    exact (hker _).2 ⟨e.symm g • x, by rw [hc', mul_smul]⟩
  have hred (c : Sh) (x : L.homology 2) :
      red (c • x) = ((ADII.completedBaseAug c : ℤ) : Sh) • red x := by
    have hzero := hred0 (c - (ADII.completedBaseAug c : Sh)) (by
      rw [map_sub, map_intCast, Int.cast_id, sub_self]) x
    simpa only [sub_smul, map_sub, map_smul, sub_eq_zero] using hzero
  refine ⟨red, hred, ?_, ?_⟩
  · intro n m hnm
    change n • red z = m • red z at hnm
    have hbz (k : ℤ) : b (k : Sh) = k • z := by rw [← hb, ← map_zsmul, zsmul_one]
    have hzero : red (b ((n - m : ℤ) : Sh)) = 0 := by
      rw [hbz, sub_smul, map_sub, map_zsmul, map_zsmul, hnm, sub_self]
    obtain ⟨y, hy⟩ := (hker _).mp hzero
    have hcy := congrArg (fun x ↦ ADII.completedBaseAug (b.symm x)) hy
    rw [map_smul, smul_eq_mul, map_mul, tateOps_aug_h, zero_mul,
      LinearEquiv.symm_apply_apply, map_intCast, Int.cast_id] at hcy
    exact sub_eq_zero.mp hcy.symm
  · intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := b.surjective x
    have hbc : b c = c • z := by rw [← hb, ← map_smul, smul_eq_mul, mul_one]
    exact ⟨ADII.completedBaseAug c, by rw [hbc, hred, Int.cast_smul_eq_zsmul]⟩

private theorem tateOps_parameter_multiplier {B : Type} [CommRing B]
    (σ : B →+* B) (hσ : Function.Bijective σ) (u v : Bˣ) :
    let γ := (AddMonoidHom.mulLeft (↑(v * u⁻¹) : B)).comp σ.toAddMonoidHom
    Function.Bijective γ ∧ (u : B) * γ 1 = v := by
  intro γ
  refine ⟨(IsUnit.isUnit_iff_mulLeft_bijective.mp (v * u⁻¹).isUnit).comp hσ, ?_⟩
  change (u : B) * ((↑(v * u⁻¹) : B) * σ 1) = v
  rw [map_one, mul_one, mul_comm (u : B), ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]

end TateCoordinates

/-- Paper: Complete Lemma A.7.2.6 and Lemma A.7.2.7, pp. 575–576, display (A.7.2.7), `lem:i7-tate` and
`lem:i7-tate-taylor`. The Tate class `e = ∂[x⁻¹dx]` generates `H_q²(ℙ¹)` freely over `Ŝ` and
satisfies `φ_p(e) = [p]_q e` and `γ_a(e) = ([a]_q/a) e` for the operations of Proposition A.7.2.4,
and the inverse Taylor comparison carries it to `h/log(1+h)` times the ordinary Tate generator.
The statement is over the actual formal bases: `D_p = ℤ_p⟦h⟧` for the Frobenius,
`ℤ[1/a]⟦h⟧ = PowerSeries (Localization.Away a)` (the `h`-adic completion of `Ŝ[1/a]`, in which
`q = 1 + h` is a unit and `a` is invertible; note `[a]_q ≡ a (mod h)` is then a unit, which the
surjectivity of `γ_a` forces, whereas it is not a unit of the uncompleted `ℤ⟦h⟧[1/a]`) for the change of
parameter, and `ℚ⟦h⟧` for the rational comparison. Each base change `ip`, `ia`, `cmp` is semilinear
for the respective coefficient map and carries `e` to a free generator, so each target is the genuine
base change of `H_q²(ℙ¹)`; `γ_a` is a `(q ↦ qᵃ)`-semilinear automorphism, `φ_p` is Frobenius
semilinear, and the ordinary generator `red e` is the reduction of `e` at `q = 1`, a free generator
of the ordinary cohomology over `ℤ`.
Deviation: the two operations and the comparison are existentially quantified subject to their
semilinearity and these identities; their identification with the operations of Proposition A.7.2.4
and the inverse Taylor comparison descended from the affine charts to the nonaffine `ℙ¹` is not part
of the statement, since the upstream interfaces provide neither (see `REPORT`). -/
theorem tate_operations (M : GlobalModel (projLinePow 1).hom) (T : TateCover) (p : Nat.Primes)
    (a : ℤ) (_ha : a ≠ 0) :
    let Ba := PowerSeries (Localization.Away (a : ℤ))
    ∃ (V W Z : Type) (_ : AddCommGroup V) (_ : Module Dp[p] V)
      (_ : AddCommGroup W) (_ : Module Ba W) (_ : AddCommGroup Z) (_ : Module (PowerSeries ℚ) Z)
      (ratBase : Sh →+* PowerSeries ℚ) (shToBa : Sh →+* Ba) (σa : Ba →+* Ba)
      (ip : Hq M 2 →+ V) (ia : Hq M 2 →+ W) (cmp : Hq M 2 →+ Z)
      (red : Hq M 2 →+ (derivedRed 1 (Cq M)).homology 2)
      (jDR : (derivedRed 1 (Cq M)).homology 2 →+ Z) (Fr : V →+ V) (γ : W →+ W),
      -- the coefficient maps: `q ↦ 1 + h` rationally and into `ℤ[1/a]⟦h⟧`, `q ↦ qᵃ` on `ℤ[1/a]⟦h⟧`
      ratBase (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X ∧
      shToBa (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X ∧
      σa.comp shToBa = shToBa.comp (qPow a) ∧
      -- `ip`, `ia`, `cmp` are the base changes of `H_q²(ℙ¹)` along `Ŝ → D_p`, `Ŝ[1/a]`, `ℚ⟦h⟧`
      (∀ (b : Sh) x, ip (b • x) = shToDp p b • ip x) ∧
      Function.Bijective (fun b : Dp[p] ↦ b • ip (tateClass M T)) ∧
      (∀ (b : Sh) x, ia (b • x) = shToBa b • ia x) ∧
      Function.Bijective (fun b : Ba ↦ b • ia (tateClass M T)) ∧
      (∀ (b : Sh) x, cmp (b • x) = ratBase b • cmp x) ∧
      Function.Bijective (fun b : PowerSeries ℚ ↦ b • cmp (tateClass M T)) ∧
      -- `red` is the reduction at `q = 1`, with the ordinary Tate generator `red e`
      (∀ (b : Sh) x, red (b • x) = ((ADII.completedBaseAug b : ℤ) : Sh) • red x) ∧
      Function.Bijective (fun n : ℤ ↦ n • red (tateClass M T)) ∧
      Function.Injective jDR ∧
      -- `φ_p` is Frobenius semilinear, `γ_a` is a `(q ↦ qᵃ)`-semilinear automorphism
      (∀ (b : Dp[p]) v, Fr (b • v) = frobDp p b • Fr v) ∧
      (∀ (b : Ba) w, γ (b • w) = σa b • γ w) ∧ Function.Bijective γ ∧
      TateIdentities M p a (tateClass M T) ip ia cmp red jDR Fr γ := by
  intro Ba
  let z := tateClass M T
  let basis : Sh ≃ₗ[Sh] Hq M 2 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Sh (Hq M 2) z) (tate_generator M T)
  have hb (c : Sh) : basis c = c • z := rfl
  have hb1 : basis 1 = z := (hb 1).trans (one_smul _ _)
  have hvan : IsZero ((Cq M).homology 3) :=
    (properProducts 1 M).2 3 (fun r _ ↦ by omega)
  obtain ⟨e, he⟩ := Masullo.ADI.completion_base
  have hShEq : (Masullo.ADI.hIdeal S : Ideal S) = Ideal.span (Set.singleton h) := rfl
  let e' : Sh ≃+* PowerSeries ℤ := hShEq ▸ e
  have he' : e' (algebraMap S Sh h) = PowerSeries.X := he
  obtain ⟨red, hred, hredZ⟩ :=
    tateOps_reduction_basis (Cq M) hvan z basis hb1 e' he'
  let ι := (PowerSeries.map (algebraMap ℤ (Localization.Away a))).comp e'.toRingHom
  obtain ⟨hq, σ, hιq, hσι, hσ, hqInt⟩ := tateOps_parameter a e' he'
  let rat := (PowerSeries.map (algebraMap ℤ ℚ)).comp e'.toRingHom
  have hrat : rat (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X := by
    have hq' : e' (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X := by
      rwa [tateOps_h_eq, map_sub, map_one, sub_eq_iff_eq_add, add_comm] at he'
    simp only [rat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, hq', map_add, map_one, PowerSeries.map_X]
  let baseChange (B : Type) [CommRing B] (j : Sh →+* B) : Hq M 2 →+ B :=
    j.toAddMonoidHom.comp basis.symm.toAddEquiv.toAddMonoidHom
  have hbC (B : Type) [CommRing B] (j : Sh →+* B) (c : Sh) (x : Hq M 2) :
      baseChange B j (c • x) = j c • baseChange B j x := by
    change j (basis.symm (c • x)) = _
    rw [map_smul, smul_eq_mul, map_mul]
    rfl
  have hbCz (B : Type) [CommRing B] (j : Sh →+* B) : baseChange B j z = 1 := by
    change j (basis.symm z) = 1
    rw [← hb1, LinearEquiv.symm_apply_apply, map_one]
  have hbCbij (B : Type) [CommRing B] (j : Sh →+* B) :
      Function.Bijective (fun c : B ↦ c • baseChange B j z) := by
    have hh : Function.Bijective (fun c : B ↦ c) := Function.bijective_id
    simpa only [hbCz, smul_eq_mul, mul_one] using hh
  let Fr := (AddMonoidHom.mulLeft (algebraMap S Dp[p] (qInt p.val))).comp
    (frobDp p).toAddMonoidHom
  have haunit : IsUnit (a : Ba) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_intCast]
    have hunit : IsUnit (algebraMap ℤ (Localization.Away a) a) :=
      IsLocalization.Away.algebraMap_isUnit a
    simpa only [eq_intCast] using hunit
  let γ := (AddMonoidHom.mulLeft (↑(hqInt.unit * haunit.unit⁻¹) : Ba)).comp σ.toAddMonoidHom
  have hγ := tateOps_parameter_multiplier σ hσ haunit.unit hqInt.unit
  let cl : ℤ →+ (derivedRed 1 (Cq M)).homology 2 :=
    { toFun := fun n ↦ n • red z, map_zero' := zero_smul _ _, map_add' := fun n m ↦ add_smul n m _ }
  let jDR := (Int.castRingHom (PowerSeries ℚ)).toAddMonoidHom.comp (AddEquiv.ofBijective cl hredZ).symm.toAddMonoidHom
  have hj : jDR (red z) = 1 := by
    have hcl : (AddEquiv.ofBijective cl hredZ) 1 = red z := by
      change (1 : ℤ) • red z = red z
      exact one_smul ℤ _
    change ((AddEquiv.ofBijective cl hredZ).symm (red z) : PowerSeries ℚ) = 1
    rw [← hcl, AddEquiv.symm_apply_apply, Int.cast_one]
  have hlog : IsUnit (PowerSeries.mk fun j : ℕ ↦ ((-1 : ℚ) ^ j / (j + 1))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk]
    norm_num
  let c : (PowerSeries ℚ)ˣ := hlog.unit
  let cmp := (AddMonoidHom.mulLeft
    (↑c⁻¹ : PowerSeries ℚ)).comp (baseChange _ rat)
  refine ⟨Dp[p], Ba, PowerSeries ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, rat, ι, σ, baseChange _ (shToDp p), baseChange _ ι, cmp,
    red.toAddMonoidHom, jDR, Fr, γ, hrat, hιq, hσι, hbC _ _, hbCbij _ _, hbC _ _, hbCbij _ _,
    ?_, ?_, hred, hredZ, ?_, ?_, ?_, hγ.1, ?_⟩
  · intro b x
    change (↑c⁻¹ : PowerSeries ℚ) * baseChange _ rat (b • x) =
      rat b * ((↑c⁻¹ : PowerSeries ℚ) * baseChange _ rat x)
    rw [hbC, smul_eq_mul, mul_left_comm]
  · have hcmp : cmp z = (↑c⁻¹ : PowerSeries ℚ) := by
      change (↑c⁻¹ : PowerSeries ℚ) * baseChange _ rat z = _
      rw [hbCz, mul_one]
    change Function.Bijective (fun b : PowerSeries ℚ ↦ b * cmp z)
    rw [hcmp]
    exact (c⁻¹).mulRight_bijective
  · intro x y hxy
    apply (AddEquiv.ofBijective cl hredZ).symm.injective
    apply Int.cast_injective (α := ℚ)
    have hh := congrArg PowerSeries.constantCoeff hxy
    change PowerSeries.constantCoeff (((AddEquiv.ofBijective cl hredZ).symm x : ℤ) : PowerSeries ℚ) =
      PowerSeries.constantCoeff (((AddEquiv.ofBijective cl hredZ).symm y : ℤ) : PowerSeries ℚ) at hh
    simpa only [map_intCast] using hh
  · intro b x
    change algebraMap S Dp[p] (qInt p.val) * frobDp p (b * x) =
      frobDp p b * (algebraMap S Dp[p] (qInt p.val) * frobDp p x)
    rw [map_mul, mul_left_comm]
  · intro b x
    change (↑(hqInt.unit * haunit.unit⁻¹) : Ba) * σ (b * x) =
      σ b * ((↑(hqInt.unit * haunit.unit⁻¹) : Ba) * σ x)
    rw [map_mul, mul_left_comm]
  · refine ⟨tate_generator M T, ?_, ⟨hq, ?_⟩, ?_⟩
    · change Fr (baseChange _ (shToDp p) z) = _
      rw [hbCz]
      change algebraMap S Dp[p] (qInt p.val) * frobDp p 1 = algebraMap S Dp[p] (qInt p.val) * 1
      rw [map_one]
    · change (a : Ba) • γ (baseChange _ ι z) = qIntOp a hq.unit • baseChange _ ι z
      rw [hbCz, smul_eq_mul, smul_eq_mul, mul_one]
      exact hγ.2
    · change (c : PowerSeries ℚ) * ((↑c⁻¹ : PowerSeries ℚ) * baseChange _ rat z) = jDR (red z)
      rw [hbCz, mul_one, hj, ← Units.val_mul, mul_inv_cancel, Units.val_one]

section TateWitness

private theorem rf1_sh_domain : IsDomain Sh := by
  obtain ⟨e, _⟩ := Masullo.ADI.completion_base
  have hShEq : (hIdeal S : Ideal S) = Ideal.span (Set.singleton h) := rfl
  exact (hShEq ▸ e : Sh ≃+* PowerSeries ℤ).toMulEquiv.isDomain (PowerSeries ℤ)

private theorem rf1_h_ne_zero : algebraMap S Sh h ≠ 0 := by
  obtain ⟨e, he⟩ := Masullo.ADI.completion_base
  intro h0
  have hX : (PowerSeries.X : PowerSeries ℤ) = 0 := by
    have h1 : e (algebraMap S Sh h) = 0 := by
      rw [h0]
      exact map_zero e
    rw [← he]
    exact h1
  exact PowerSeries.X_ne_zero hX

private theorem rf1_intCast_ne_zero {a : ℤ} (ha : a ≠ 0) : ((a : ℤ) : Sh) ≠ 0 := by
  obtain ⟨e, he⟩ := Masullo.ADI.completion_base
  have hShEq : (hIdeal S : Ideal S) = Ideal.span (Set.singleton h) := rfl
  let e' : Sh ≃+* PowerSeries ℤ := hShEq ▸ e
  intro h0
  have h1 : ((a : ℤ) : PowerSeries ℤ) = 0 := by rw [← map_intCast e'.toRingHom a, h0, map_zero]
  have h2 := congrArg (PowerSeries.coeff 0) h1
  rw [map_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_intCast] at h2
  exact ha h2

private theorem tateBase_qIntOp_one {M : Type*} [Ring M] (n : ℤ) :
    qIntOp n (1 : Mˣ) = (n : M) := by
  unfold qIntOp
  split_ifs with hn
  · simp only [one_pow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  · simp only [one_zpow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp

private theorem tateBase_map_qIntOp {M N : Type*} [Ring M] [Ring N] (f : M →+* N) (n : ℤ)
    (u : Mˣ) (v : Nˣ) (hv : (v : N) = f u) :
    f (qIntOp n u) = qIntOp n v := by
  have hpow : ∀ k : ℤ, ((v ^ k : Nˣ) : N) = f ((u ^ k : Mˣ) : M) := by
    intro k
    have hmap : Units.map (f : M →* N) u = v := Units.ext hv.symm
    rw [← hmap]
    exact (congrArg Units.val (map_zpow (Units.map (f : M →* N)) u k)).symm
  unfold qIntOp
  split_ifs with hn
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := hpow k
    rw [zpow_natCast, zpow_natCast] at this
    exact this.symm
  · rw [map_neg, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (hpow _).symm

/-- Paper: Complete Lemma A.7.2.6, p. 575, display (A.7.2.7). Non-vacuity of the base of the change of
parameter in `tate_operations`: for `a ≠ 0` the ring `ℤ[1/a]⟦h⟧` is nontrivial, `q = 1 + h` is a unit
in it, `[a]_q ≡ a (mod h)` is a unit in it (as the surjectivity of `γ_a` forces), and `[2]_q = 1 + q`
differs there from `2`. Thus the identity `a γ_a(e) = [a]_q e` is not the degenerate one at `q = 1`,
where `[a]_q = a` would make `γ_a` the identity. -/
theorem tate_operations_base_witness (a : ℤ) (ha : a ≠ 0) :
    let Ba := PowerSeries (Localization.Away (a : ℤ))
    ∃ (_ : Nontrivial Ba) (hq : IsUnit (1 + PowerSeries.X : Ba)),
      IsUnit (qIntOp a hq.unit) ∧ qIntOp 2 hq.unit ≠ ((2 : ℤ) : Ba) := by
  intro Ba
  have hnt : Nontrivial (Localization.Away (a : ℤ)) :=
    (IsLocalization.injective (Localization.Away (a : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).nontrivial
  have hq : IsUnit (1 + PowerSeries.X : Ba) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine ⟨inferInstance, hq, ?_, fun hEq ↦ ?_⟩
  · have hu : (((1 : (Localization.Away (a : ℤ))ˣ)) : Localization.Away (a : ℤ)) =
        PowerSeries.constantCoeff (hq.unit : Ba) := by
      simp
    have hcc : PowerSeries.constantCoeff (qIntOp a hq.unit : Ba) =
        ((a : ℤ) : Localization.Away (a : ℤ)) := by
      rw [tateBase_map_qIntOp PowerSeries.constantCoeff a hq.unit 1 hu, tateBase_qIntOp_one]
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc]
    have : IsUnit (algebraMap ℤ (Localization.Away (a : ℤ)) a) :=
      IsLocalization.Away.algebraMap_isUnit a
    simpa using this
  · have h2 : qIntOp 2 hq.unit = 1 + (hq.unit : Ba) := by
      rw [qIntOp, ite_eq_left (by norm_num : (0 : ℤ) ≤ 2)]
      norm_num [Finset.sum_range_succ]
    rw [h2, hq.unit_spec] at hEq
    have h1 : ((2 : ℤ) : Ba) = 1 + 1 := by push_cast; ring
    rw [h1] at hEq
    have hX : (PowerSeries.X : Ba) = 0 := by linear_combination hEq
    exact PowerSeries.X_ne_zero hX

end TateWitness

section Sec7c2Unique

open Opposite CochainComplex Pretriangulated

private theorem sec7c2_pStep_inr (p : Nat.Primes) (n : ℕ)
    (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    (mappingCone.inr ((p.val : Sh) ^ (n + 1 + 1) • 𝟙 L) :
      L ⟶ (pStage p (n + 1)).obj L) ≫ (pStep p n).app L =
    (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 L) :
      L ⟶ (pStage p n).obj L) := by
  dsimp only [pStage, pStep]
  rw [mappingCone.map_eq_mapOfHomotopy, mappingCone.triangleMapOfHomotopy_comm₂, Category.id_comp]

private theorem sec7c2_milnor_lift {T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    {L : CochainComplex (ModuleCat.{0} Sh) ℤ} (ι : ∀ n : ℕ, L ⟶ T.obj (op n))
    (hι : ∀ n : ℕ, ι (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op = ι n) :
    ∃ i : L ⟶ milnor T, ∀ n, i ≫ milnorProj T n = ι n := by
  let l : L ⟶ towerProd T := Pi.lift ι
  have hl : l ≫ towerShift T = 0 := by
    dsimp only [l, towerShift, towerProd]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, Pi.lift_comp_π,
      ← Category.assoc, Pi.lift_comp_π, hι, sub_self]
    exact zero_comp.symm
  let i := mappingCocone.lift (towerShift T) l 0 (by
    simp only [hl, HomComplex.δ_zero, HomComplex.Cochain.ofHom_zero, add_zero])
  refine ⟨i, fun n ↦ ?_⟩
  let π : towerProd T ⟶ T.obj (op n) := Pi.π (fun m : ℕ ↦ T.obj (op m)) n
  calc
    _ = (i ≫ mappingCocone.fst (towerShift T)) ≫ π := (Category.assoc i _ π).symm
    _ = l ≫ π := congrArg (· ≫ π) (mappingCocone.lift_fst _ _ _ _)
    _ = ι n := Pi.lift_comp_π ι n

private theorem sec7c2_single_cone_h0 (a : Sh) :
    let S0 : CochainComplex (ModuleCat.{0} Sh) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
    let inr := mappingCone.inr (a • 𝟙 S0)
    (∀ x : (mappingCone (a • 𝟙 S0)).homology 0, a • x = 0) ∧
      ∀ r : Sh, (HomologicalComplex.homologyMap inr 0).hom
        ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Sh Sh)).inv.hom r) = 0 →
        a ∣ r := by
  intro S0 inr
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0
  let t := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle (a • 𝟙 S0))
  have ht : t ∈ distTriang _ :=
    DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 S0)
  have hEx1 : (ShortComplex.mk (H0.map t.mor₁) (H0.map t.mor₂) (by
      rw [← H0.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ t ht, H0.map_zero])).Exact :=
    H0.map_distinguished_exact t ht
  have hEx2 : (ShortComplex.mk (H0.map t.mor₂) (H0.map t.mor₃) (by
      rw [← H0.map_comp, Pretriangulated.comp_distTriang_mor_zero₂₃ t ht, H0.map_zero])).Exact :=
    H0.map_distinguished_exact _ (Pretriangulated.rot_of_distTriang t ht)
  have hH1zero : IsZero (H0.obj (t.obj₁⟦(1 : ℤ)⟧)) := by
    have h1 : IsZero (S0.homology 1) :=
      HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 (ModuleCat.of Sh Sh) 1 (by omega)
    let eShift : H0.obj (t.obj₁⟦(1 : ℤ)⟧) ≅
        (DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 1).obj t.obj₁ :=
      (H0.shiftIso 1 0 1 (add_zero (1 : ℤ))).app t.obj₁
    exact (h1.of_iso ((DerivedCategory.homologyFunctorFactors _ 1).app S0)).of_iso eShift
  have hmor3_zero : H0.map t.mor₃ = 0 := hH1zero.eq_of_tgt _ _
  have hepi : Epi (H0.map t.mor₂) := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    have hy : (H0.map t.mor₃).hom y = 0 := by rw [hmor3_zero]; rfl
    exact (ShortComplex.moduleCat_exact_iff _).mp hEx2 y hy
  let α : S0.homology 0 ≅ H0.obj (DerivedCategory.Q.obj S0) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app S0).symm
  let β : (mappingCone (a • 𝟙 S0)).homology 0 ≅ H0.obj (DerivedCategory.Q.obj (mappingCone (a • 𝟙 S0))) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app (mappingCone (a • 𝟙 S0))).symm
  have hnat2 : HomologicalComplex.homologyMap inr 0 ≫ β.hom = α.hom ≫ H0.map t.mor₂ :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).inv.naturality inr
  have hnat1 : HomologicalComplex.homologyMap (a • 𝟙 S0) 0 ≫ α.hom = α.hom ≫ H0.map t.mor₁ :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).inv.naturality (a • 𝟙 S0)
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap inr 0).hom := by
    have hepi' : Epi (HomologicalComplex.homologyMap inr 0) := by
      have : HomologicalComplex.homologyMap inr 0 = α.hom ≫ H0.map t.mor₂ ≫ β.inv := by
        rw [← Category.assoc, ← hnat2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [this]
      infer_instance
    exact (ModuleCat.epi_iff_surjective _).mp hepi'
  have hsmul_hom : HomologicalComplex.homologyMap (a • 𝟙 S0) 0 = a • 𝟙 (S0.homology 0) := by
    apply (cancel_epi (S0.homologyπ 0)).mp
    rw [HomologicalComplex.homologyπ_naturality, Linear.comp_smul, Category.comp_id,
      ← Category.id_comp (S0.homologyπ 0), ← Linear.smul_comp]
    congr 1
    apply (cancel_mono (S0.iCycles 0)).mp
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
      Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := hsurj x
    have hcomp : HomologicalComplex.homologyMap (a • 𝟙 S0) 0 ≫
        HomologicalComplex.homologyMap inr 0 = 0 := by
      rw [← cancel_mono β.hom, Category.assoc, hnat2, ← Category.assoc, hnat1, Category.assoc,
        ← H0.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ t ht, H0.map_zero, comp_zero,
        zero_comp]
    rw [hsmul_hom, Linear.smul_comp, Category.id_comp] at hcomp
    exact congrArg (fun φ ↦ φ.hom y) hcomp
  · intro r hr
    let γ : ModuleCat.of Sh Sh ≅ S0.homology 0 :=
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Sh Sh)).symm
    have hmem : (H0.map t.mor₂).hom (α.hom.hom (γ.hom.hom r)) = 0 := by
      have h := congrArg (fun φ ↦ φ.hom (γ.hom.hom r)) hnat2.symm
      change (H0.map t.mor₂).hom (α.hom.hom (γ.hom.hom r)) =
        β.hom.hom ((HomologicalComplex.homologyMap inr 0).hom (γ.hom.hom r)) at h
      rw [h]
      have hr' : (HomologicalComplex.homologyMap inr 0).hom (γ.hom.hom r) = 0 := hr
      rw [hr', map_zero]
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hEx1 _ hmem
    let c : Sh := γ.inv.hom (α.inv.hom z)
    refine ⟨c, ?_⟩
    have h1 : α.hom.hom (a • (α.inv.hom z)) = α.hom.hom (γ.hom.hom r) := by
      have h2 := congrArg (fun φ ↦ φ.hom (α.inv.hom z)) hnat1
      change α.hom.hom ((HomologicalComplex.homologyMap (a • 𝟙 S0) 0).hom (α.inv.hom z)) =
        (H0.map t.mor₁).hom (α.hom.hom (α.inv.hom z)) at h2
      rw [hsmul_hom] at h2
      have h3 : α.hom.hom (α.inv.hom z) = z := by
        change (α.inv ≫ α.hom).hom z = z
        rw [Iso.inv_hom_id]; rfl
      rw [h3, hz] at h2
      exact h2
    have h4 : a • (α.inv.hom z) = γ.hom.hom r := by
      have := congrArg α.inv.hom h1
      change (α.hom ≫ α.inv).hom _ = (α.hom ≫ α.inv).hom _ at this
      rw [Iso.hom_inv_id] at this
      exact this
    have h5 := congrArg γ.inv.hom h4
    rw [map_smul] at h5
    have h6 : γ.inv.hom (γ.hom.hom r) = r := by
      change (γ.hom ≫ γ.inv).hom r = r
      rw [Iso.hom_inv_id]; rfl
    rw [h6] at h5
    exact h5.symm

private theorem sec7c2_dp_iso_pCompletion_h0 (p : Nat.Primes) :
    let S0 : CochainComplex (ModuleCat.{0} Sh) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
    Nonempty ((ModuleCat.restrictScalars.{0} (shToDp p)).obj (ModuleCat.of Dp[p] Dp[p]) ≅
      ((Masullo.ADI.Comparison.pCompletion p).obj S0).homology 0) := by
  intro S0
  obtain ⟨L⟩ := exists_dpCompletion p
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
  let F := ModuleCat.extendScalars.{0, 0, 0} (shToDp p)
  let R := ModuleCat.restrictScalars.{0} (shToDp p)
  have hS0ge : S0.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff S0 0).mpr fun n hn ↦
      HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Sh Sh) n (by omega)
  have hS0le : S0.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff S0 0).mpr fun n hn ↦
      HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Sh Sh) n (by omega)
  have hS0P : ∀ n, Module.Finite Sh (S0.X n) ∧ Module.Projective Sh (S0.X n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Sh Sh)).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
    · have hz := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Sh Sh) n hn)
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨hu, _⟩ := perfect_pCompletion p L S0 S0 0 0 hS0ge hS0le hS0P (Iso.refl _)
  have hflat0 : ∀ n, Module.Flat Sh (S0.X n) := fun n ↦
    letI := (hS0P n).2
    Module.Flat.of_projective
  have hKFlat0 : S0.KFlat := CochainComplex.KFlat.kFlat_of_flat.{0, 0} S0 0
  have : IsIso (D.comparison.app S0) := D.comparison_isIso_of_kFlat S0 hKFlat0
  let eExt : F.obj (ModuleCat.of Sh Sh) ≅ ModuleCat.of Dp[p] Dp[p] :=
    letI : Algebra Sh Dp[p] := (shToDp p).toAlgebra
    (Algebra.TensorProduct.rid Sh Dp[p] Dp[p]).toLinearEquiv.toModuleIso
  let eFS0 : (F.mapHomologicalComplex (.up ℤ)).obj S0 ≅
      (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦
        if hk : k = 0 then
          eqToIso (by subst k; rfl) ≪≫
            F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Sh Sh)) ≪≫
            eExt ≪≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p])).symm ≪≫
            eqToIso (by subst k; rfl)
        else
          (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk)).iso
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk))
      (fun i j hij ↦ by
        by_cases hj : j = 0
        · have hi : i ≠ 0 := by simp only [ComplexShape.up_Rel] at hij; omega
          exact (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)).eq_of_src _ _
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _)
  let eLF : L.F.obj (DerivedCategory.Q.obj S0) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj
        (ModuleCat.of Dp[p] Dp[p])) :=
    (@asIso _ _ _ _ _ hu).symm ≪≫ asIso (D.comparison.app S0) ≪≫ DerivedCategory.Q.mapIso eFS0
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0
  let S0Dp := (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p])
  let eQ : DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj S0Dp) ≅
      R.mapDerivedCategory.obj (DerivedCategory.Q.obj S0Dp) :=
    (R.mapDerivedCategoryFactors).symm.app S0Dp
  let eRDp : ((R.mapHomologicalComplex (.up ℤ)).obj S0Dp).homology 0 ≅
      R.obj (ModuleCat.of Dp[p] Dp[p]) :=
    (S0Dp.sc 0).mapHomologyIso R ≪≫
      R.mapIso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p]))
  exact ⟨eRDp.symm ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _).symm ≪≫
    H0.mapIso (eQ ≪≫ R.mapDerivedCategory.mapIso eLF.symm ≪≫
      L.res.app (DerivedCategory.Q.obj S0) ≪≫ (pCompletionDIso p).app S0) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app ((Masullo.ADI.Comparison.pCompletion p).obj S0)⟩

private theorem sec7c2_shToDp_inj_and_not_dvd (p : Nat.Primes) :
    Function.Injective (shToDp p) ∧ ¬ ((p.val : Dp[p]) ∣ shToDp p (algebraMap S Sh h)) := by
  let S0 : CochainComplex (ModuleCat.{0} Sh) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
  obtain ⟨eMod0⟩ := sec7c2_dp_iso_pCompletion_h0 p
  let T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ := (Functor.ofOpSequence (pStep p)).flip.obj S0
  let eMod : (ModuleCat.restrictScalars.{0} (shToDp p)).obj (ModuleCat.of Dp[p] Dp[p]) ≅
      (milnor T).homology 0 := eMod0
  have hTmap : ∀ n : ℕ, T.map (homOfLE (Nat.le_succ n)).op = (pStep p n).app S0 := fun n ↦ by
    dsimp only [T]
    exact congrArg (fun α ↦ α.app S0) (Functor.ofOpSequence_map_homOfLE_succ (pStep p) n)
  obtain ⟨η, hη⟩ := sec7c2_milnor_lift (T := T) (L := S0)
    (fun n ↦ mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 S0))
    (fun n ↦ by rw [hTmap n]; exact sec7c2_pStep_inr p n S0)
  let γ : ModuleCat.of Sh Sh ≅ S0.homology 0 :=
    (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Sh Sh)).symm
  let m0 : (milnor T).homology 0 :=
    (HomologicalComplex.homologyMap η 0).hom (γ.hom.hom (1 : Sh))
  have hm0_proj : ∀ (n : ℕ) (r : Sh),
      (HomologicalComplex.homologyMap (milnorProj T n) 0).hom (r • m0) =
      (HomologicalComplex.homologyMap (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 S0)) 0).hom
        (γ.hom.hom r) := by
    intro n r
    rw [map_smul]
    have hcomp : (HomologicalComplex.homologyMap (milnorProj T n) 0).hom m0 =
        (HomologicalComplex.homologyMap (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 S0)) 0).hom
          (γ.hom.hom (1 : Sh)) := by
      change (HomologicalComplex.homologyMap η 0 ≫
        HomologicalComplex.homologyMap (milnorProj T n) 0).hom (γ.hom.hom (1 : Sh)) = _
      rw [← HomologicalComplex.homologyMap_comp, hη n]
      rfl
    rw [hcomp]
    have h1 : (HomologicalComplex.homologyMap
        (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 S0)) 0).hom (γ.hom.hom (r • (1 : Sh))) =
        r • (HomologicalComplex.homologyMap
          (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 S0)) 0).hom (γ.hom.hom (1 : Sh)) := by
      rw [LinearMap.map_smul, LinearMap.map_smul]
    exact h1.symm.trans (congrArg (fun z : Sh ↦ (HomologicalComplex.homologyMap
      (mappingCone.inr ((p.val : Sh) ^ (n + 1) • 𝟙 S0)) 0).hom (γ.hom.hom z))
      (by rw [smul_eq_mul, mul_one]))
  obtain ⟨eSh, heSh⟩ := Masullo.ADI.completion_base
  have hShEq : (hIdeal S : Ideal S) = Ideal.span (Set.singleton h) := rfl
  let eSh' : Sh ≃+* PowerSeries ℤ := hShEq ▸ eSh
  have heSh' : eSh' (algebraMap S Sh h) = PowerSeries.X := heSh
  let : Algebra Sh Dp[p] := (shToDp p).toAlgebra
  have hsmul_restrict : ∀ (r : Sh) (y : (ModuleCat.restrictScalars.{0} (shToDp p)).obj
      (ModuleCat.of Dp[p] Dp[p])),
      RestrictScalars.addEquiv Sh Dp[p] Dp[p] (r • y) =
        shToDp p r * RestrictScalars.addEquiv Sh Dp[p] Dp[p] y :=
    fun _ _ ↦ rfl
  constructor
  · intro x y hxy
    have hsub : shToDp p (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hann : ∀ v : (milnor T).homology 0, (x - y) • v = 0 := by
      intro v
      have hv : (x - y) • (eMod.inv.hom v) = 0 := by
        apply (RestrictScalars.addEquiv Sh Dp[p] Dp[p]).injective
        rw [hsmul_restrict, hsub, zero_mul]
        exact (map_zero (RestrictScalars.addEquiv Sh Dp[p] Dp[p])).symm
      have hv' := congrArg eMod.hom.hom hv
      rw [map_smul, map_zero] at hv'
      have hid : eMod.hom.hom (eMod.inv.hom v) = v := by
        change (eMod.inv ≫ eMod.hom).hom v = v
        rw [Iso.inv_hom_id]; rfl
      rw [hid] at hv'
      exact hv'
    have hdvd : ∀ n : ℕ, ((p.val : Sh) ^ (n + 1)) ∣ (x - y) := by
      intro n
      have h0 : (HomologicalComplex.homologyMap (milnorProj T n) 0).hom ((x - y) • m0) = 0 := by
        rw [hann m0, map_zero]
      rw [hm0_proj n (x - y)] at h0
      exact (sec7c2_single_cone_h0 ((p.val : Sh) ^ (n + 1))).2 (x - y) h0
    have hzero : x - y = 0 := by
      apply eSh'.injective
      rw [map_zero]
      ext k
      rw [map_zero]
      by_contra hne
      have hdiv : ∀ n : ℕ, ((p.val : ℤ) ^ (n + 1)) ∣ PowerSeries.coeff k (eSh' (x - y)) := by
        intro n
        obtain ⟨q, hq⟩ := hdvd n
        have hq' := congrArg (fun z ↦ PowerSeries.coeff k (eSh' z)) hq
        rw [map_mul, map_pow, map_natCast] at hq'
        refine ⟨PowerSeries.coeff k (eSh' q), ?_⟩
        rw [hq']
        have hnat : ((p.val : PowerSeries ℤ) ^ (n + 1)) = PowerSeries.C ((p.val : ℤ) ^ (n + 1)) := by
          rw [map_pow, map_natCast]
        rw [hnat, PowerSeries.coeff_C_mul]
      have hnat_div : ∀ n : ℕ, p.val ^ (n + 1) ∣ (PowerSeries.coeff k (eSh' (x - y))).natAbs := by
        intro n
        exact Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact hdiv n)
      have hpos : 0 < (PowerSeries.coeff k (eSh' (x - y))).natAbs := Int.natAbs_pos.mpr hne
      have hle := Nat.le_of_dvd hpos (hnat_div (PowerSeries.coeff k (eSh' (x - y))).natAbs)
      have hlt : (PowerSeries.coeff k (eSh' (x - y))).natAbs <
          p.val ^ ((PowerSeries.coeff k (eSh' (x - y))).natAbs + 1) := by
        calc (PowerSeries.coeff k (eSh' (x - y))).natAbs
            < 2 ^ (PowerSeries.coeff k (eSh' (x - y))).natAbs := Nat.lt_two_pow_self
          _ ≤ p.val ^ (PowerSeries.coeff k (eSh' (x - y))).natAbs :=
              Nat.pow_le_pow_left p.prop.two_le _
          _ ≤ p.val ^ ((PowerSeries.coeff k (eSh' (x - y))).natAbs + 1) :=
              Nat.pow_le_pow_right p.prop.pos (Nat.le_succ _)
      exact Nat.not_lt_of_ge hle hlt
    exact sub_eq_zero.mp hzero
  · rintro ⟨q, hq⟩
    let w : (ModuleCat.restrictScalars.{0} (shToDp p)).obj (ModuleCat.of Dp[p] Dp[p]) :=
      (RestrictScalars.addEquiv Sh Dp[p] Dp[p]).symm
        (q * RestrictScalars.addEquiv Sh Dp[p] Dp[p] (eMod.inv.hom m0))
    let v : (milnor T).homology 0 := eMod.hom.hom w
    have hsmul : algebraMap S Sh h • m0 = (p.val : Sh) • v := by
      have hv : algebraMap S Sh h • (eMod.inv.hom m0) = (p.val : Sh) • w := by
        apply (RestrictScalars.addEquiv Sh Dp[p] Dp[p]).injective
        rw [hsmul_restrict, hsmul_restrict]
        dsimp only [w]
        rw [AddEquiv.apply_symm_apply, map_natCast, hq, mul_assoc]
      have hv' := congrArg eMod.hom.hom hv
      rw [map_smul, map_smul] at hv'
      have hid : eMod.hom.hom (eMod.inv.hom m0) = m0 := by
        change (eMod.inv ≫ eMod.hom).hom m0 = m0
        rw [Iso.inv_hom_id]; rfl
      rw [hid] at hv'
      exact hv'
    have h0 : (HomologicalComplex.homologyMap (milnorProj T 0) 0).hom
        (algebraMap S Sh h • m0) = 0 := by
      rw [hsmul, map_smul]
      have hp1 : ((p.val : Sh) ^ (0 + 1)) = (p.val : Sh) := pow_one _
      rw [← hp1]
      exact (sec7c2_single_cone_h0 ((p.val : Sh) ^ (0 + 1))).1
        ((HomologicalComplex.homologyMap (milnorProj T 0) 0).hom v)
    rw [hm0_proj 0 (algebraMap S Sh h)] at h0
    obtain ⟨c, hc⟩ := (sec7c2_single_cone_h0 ((p.val : Sh) ^ (0 + 1))).2 (algebraMap S Sh h) h0
    rw [pow_one] at hc
    have hcoeff1 := congrArg (fun z ↦ PowerSeries.coeff 1 (eSh' z)) hc
    rw [heSh', PowerSeries.coeff_X, ite_eq_left rfl, map_mul, map_natCast] at hcoeff1
    have hmul : PowerSeries.coeff 1 ((p.val : PowerSeries ℤ) * eSh' c) =
        (p.val : ℤ) * PowerSeries.coeff 1 (eSh' c) := by
      rw [show (p.val : PowerSeries ℤ) = PowerSeries.C (p.val : ℤ) from (map_natCast _ _).symm,
        PowerSeries.coeff_C_mul]
    rw [hmul] at hcoeff1
    have hdvd1 : p.val ∣ 1 := by
      have : (p.val : ℤ) ∣ (1 : ℤ) := ⟨PowerSeries.coeff 1 (eSh' c), hcoeff1⟩
      exact Int.natCast_dvd_natCast.mp this
    exact p.prop.not_dvd_one hdvd1

private theorem sec7c2_p_dvd_constantCoeff_of_hom (p : ℕ) [Fact p.Prime]
    (f : PowerSeries ℤ →+* PowerSeries ℤ_[p]) :
    (p : ℤ_[p]) ∣ PowerSeries.constantCoeff (f PowerSeries.X) := by
  set a : ℤ_[p] := PowerSeries.constantCoeff (f PowerSeries.X)
  by_contra hndvd
  have hmem : a ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact hndvd
  have hne : PadicInt.toZMod a ≠ 0 := by
    intro hz
    exact hmem (by rw [← PadicInt.ker_toZMod]; exact hz)
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (-(PadicInt.toZMod a)⁻¹)
  have hunit_ps : IsUnit (1 + (n : PowerSeries ℤ) * PowerSeries.X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_one,
      PowerSeries.constantCoeff_X, mul_zero, add_zero]
    exact isUnit_one
  have hunit_a : IsUnit (1 + (n : ℤ_[p]) * a) := by
    have h1 := hunit_ps.map (PowerSeries.constantCoeff.comp f)
    rw [RingHom.comp_apply, map_add, map_one, map_mul, map_intCast, map_add, map_one, map_mul,
      map_intCast] at h1
    exact h1
  have hzero : PadicInt.toZMod (1 + (n : ℤ_[p]) * a) = 0 := by
    rw [map_add, map_one, map_mul, map_intCast, hn, neg_mul, inv_mul_cancel₀ hne, add_neg_cancel]
  have hmem1 : 1 + (n : ℤ_[p]) * a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; exact hzero
  exact IsLocalRing.notMem_maximalIdeal.mpr hunit_a hmem1

private theorem sec7c2_mul_eq_C_imp_zero (p : ℕ) [Fact p.Prime]
    (g r : PowerSeries ℤ_[p]) (d : ℤ_[p])
    (hg0 : (p : ℤ_[p]) ∣ PowerSeries.constantCoeff g)
    (hgnd : ¬ ((p : PowerSeries ℤ_[p]) ∣ g))
    (hmul : g * r = PowerSeries.C d) :
    d = 0 := by
  by_contra hd0
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr, mul_zero] at hmul
    exact hd0 (by have := congrArg PowerSeries.constantCoeff hmul; simpa only [map_zero,
      PowerSeries.constantCoeff_C] using this.symm)
  have hex : ∃ m : ℕ, ∃ n : ℕ, PowerSeries.coeff n r ≠ 0 ∧
      PadicInt.valuation (PowerSeries.coeff n r) = m := by
    have hexn : ∃ n : ℕ, PowerSeries.coeff n r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hr0 (PowerSeries.ext fun n ↦ by rw [hall n, map_zero])
    obtain ⟨n, hn⟩ := hexn
    exact ⟨PadicInt.valuation (PowerSeries.coeff n r), n, hn, rfl⟩
  classical
  let v : ℕ := Nat.find hex
  obtain ⟨n₀, hn₀_ne, hn₀_val⟩ := Nat.find_spec hex
  have hv_dvd : ∀ n : ℕ, (p : ℤ_[p]) ^ v ∣ PowerSeries.coeff n r := by
    intro n
    by_cases hcn : PowerSeries.coeff n r = 0
    · rw [hcn]; exact dvd_zero _
    · have hle : v ≤ PadicInt.valuation (PowerSeries.coeff n r) :=
        Nat.find_min' hex ⟨n, hcn, rfl⟩
      exact Ideal.mem_span_singleton.mp
        ((PadicInt.mem_span_pow_iff_le_valuation _ hcn v).mpr hle)
  let r' : PowerSeries ℤ_[p] := PowerSeries.mk fun n ↦ (hv_dvd n).choose
  have hr_eq : r = (p : PowerSeries ℤ_[p]) ^ v * r' := by
    refine PowerSeries.ext fun n ↦ ?_
    have hnat : (p : PowerSeries ℤ_[p]) ^ v = PowerSeries.C ((p : ℤ_[p]) ^ v) := by
      rw [map_pow, map_natCast]
    rw [hnat, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (hv_dvd n).choose_spec
  have hr'_nd : ¬ ((p : ℤ_[p]) ∣ PowerSeries.coeff n₀ r') := by
    rintro ⟨c, hc⟩
    have hc' : (hv_dvd n₀).choose = (p : ℤ_[p]) * c := by
      simpa only [r', PowerSeries.coeff_mk] using hc
    have hdvd1 : (p : ℤ_[p]) ^ (v + 1) ∣ PowerSeries.coeff n₀ r := by
      refine ⟨c, ?_⟩
      rw [(hv_dvd n₀).choose_spec, hc', pow_succ, mul_assoc]
    have hle := (PadicInt.mem_span_pow_iff_le_valuation _ hn₀_ne (v + 1)).mp
      (Ideal.mem_span_singleton.mpr hdvd1)
    omega
  have hd_dvd : (p : ℤ_[p]) ^ v ∣ d := by
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [hr_eq, map_mul, map_mul, map_pow, map_natCast, PowerSeries.constantCoeff_C] at h0
    exact ⟨PowerSeries.constantCoeff g * PowerSeries.constantCoeff r', by linear_combination h0.symm⟩
  obtain ⟨d', hd'⟩ := hd_dvd
  have hmul' : g * r' = PowerSeries.C d' := by
    have hcancel : (p : PowerSeries ℤ_[p]) ^ v * (g * r') =
        (p : PowerSeries ℤ_[p]) ^ v * PowerSeries.C d' := by
      have h1 : (p : PowerSeries ℤ_[p]) ^ v * (g * r') = g * r := by rw [hr_eq]; ring
      rw [h1, hmul, hd', map_mul, map_pow, map_natCast]
    have hpne : (p : PowerSeries ℤ_[p]) ^ v ≠ 0 := by
      apply pow_ne_zero
      intro h0
      have h0' : (p : ℤ_[p]) = 0 := by
        have := congrArg PowerSeries.constantCoeff h0
        simpa only [map_natCast, map_zero] using this
      exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h0'
    exact mul_left_cancel₀ hpne hcancel
  let φ : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) := PowerSeries.map (PadicInt.toZMod)
  have hφ_g_ne : φ g ≠ 0 := by
    intro h0
    apply hgnd
    have hdvd_coeff : ∀ n : ℕ, (p : ℤ_[p]) ∣ PowerSeries.coeff n g := by
      intro n
      have hn : PadicInt.toZMod (PowerSeries.coeff n g) = 0 := by
        have := congrArg (PowerSeries.coeff n) h0
        rw [PowerSeries.coeff_map, map_zero] at this
        exact this
      have hmem : PowerSeries.coeff n g ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod]; exact hn
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    refine ⟨PowerSeries.mk fun n ↦ (hdvd_coeff n).choose, ?_⟩
    refine PowerSeries.ext fun n ↦ ?_
    have hnat : (p : PowerSeries ℤ_[p]) = PowerSeries.C (p : ℤ_[p]) := (map_natCast _ _).symm
    rw [hnat, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (hdvd_coeff n).choose_spec
  have hφ_r'_ne : φ r' ≠ 0 := by
    intro h0
    apply hr'_nd
    have hn : PadicInt.toZMod (PowerSeries.coeff n₀ r') = 0 := by
      have := congrArg (PowerSeries.coeff n₀) h0
      rw [PowerSeries.coeff_map, map_zero] at this
      exact this
    have hmem : PowerSeries.coeff n₀ r' ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact hn
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  have hφ_g0 : PowerSeries.constantCoeff (φ g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have hmem : PowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hg0
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  have hφ_mul : φ g * φ r' = PowerSeries.C (PadicInt.toZMod d') := by
    have := congrArg φ hmul'
    rw [map_mul, PowerSeries.map_C] at this
    exact this
  have hd'0 : PadicInt.toZMod d' = 0 := by
    have := congrArg PowerSeries.constantCoeff hφ_mul
    rw [map_mul, hφ_g0, zero_mul, PowerSeries.constantCoeff_C] at this
    exact this.symm
  rw [hd'0, map_zero] at hφ_mul
  exact (mul_eq_zero.mp hφ_mul).elim hφ_g_ne hφ_r'_ne

private theorem sec7c2_frobDp_eq_subst (p : Nat.Primes) [Fact p.val.Prime]
    (e : Dp[p] ≃+* PowerSeries ℤ_[p.val]) (he : ∀ s : S, e (algebraMap S Dp[p] s) = toAp p s)
    (x : Dp[p]) :
    e (frobDp p x) = PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ_[p.val]) ^ p.val - 1) (e x) := by
  set g : PowerSeries ℤ_[p.val] := (1 + PowerSeries.X) ^ p.val - 1
  have hsub : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_sub, map_pow, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
        add_zero, one_pow, sub_self])
  let φ' : Dp[p] →+* Dp[p] :=
    e.symm.toRingHom.comp ((PowerSeries.substAlgHom hsub).toRingHom.comp e.toRingHom)
  have hφ' : ∀ s : S, φ' (algebraMap S Dp[p] s) = algebraMap S Dp[p] (Polynomial.expand ℤ p.val s) := by
    intro s
    apply e.injective
    simp only [φ', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, he]
    have hring : (PowerSeries.substAlgHom hsub).toRingHom.comp (toAp p) =
        (toAp p).comp (Polynomial.expand ℤ p.val).toRingHom := by
      refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.expand_X, toAp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_pow,
        map_add, map_one, PowerSeries.coe_substAlgHom]
      have hX : PowerSeries.subst g (PowerSeries.X : PowerSeries ℤ_[p.val]) = g := by
        rw [← PowerSeries.coe_substAlgHom hsub]
        exact PowerSeries.substAlgHom_X hsub
      rw [hX]
      dsimp only [g]
      ring
    exact RingHom.congr_fun hring s
  have heq : frobDp p = φ' := (exists_frobDp p).unique (frobDp_algebraMap p) hφ'
  rw [heq]
  simp only [φ', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
    RingEquiv.apply_symm_apply, RingHom.coe_coe, PowerSeries.coe_substAlgHom]

private theorem sec7c2_subst_fix_eq_C (p : ℕ) [Fact p.Prime] (u : PowerSeries ℤ_[p])
    (hfix : PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ p - 1) u = u) :
    u = PowerSeries.C (PowerSeries.constantCoeff u) := by
  set g : PowerSeries ℤ_[p] := (1 + PowerSeries.X) ^ p - 1
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [map_sub, map_pow, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
      add_zero, one_pow, sub_self]
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hg0
  have hcoeff1_pow : ∀ n : ℕ, PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ n) = (n : ℤ_[p]) := by
    intro n
    induction n with
    | zero => rw [pow_zero, PowerSeries.coeff_one, ite_eq_right one_ne_zero, Nat.cast_zero]
    | succ n ih =>
      rw [pow_succ, mul_add, mul_one, map_add, ih, mul_comm _ PowerSeries.X,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add,
        PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero, one_pow, Nat.cast_succ]
  have hq0 : PowerSeries.constantCoeff q = (p : ℤ_[p]) := by
    have h1 : PowerSeries.coeff 1 g = (p : ℤ_[p]) := by
      rw [map_sub, hcoeff1_pow, PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero]
    rw [hq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at h1
    exact h1
  have hcoeff_zero : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k u = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hEq : PowerSeries.coeff k (PowerSeries.subst g u) = PowerSeries.coeff k u :=
        congrArg (PowerSeries.coeff k) hfix
      rw [PowerSeries.coeff_subst' hsub] at hEq
      have hsingle : (∑ᶠ d : ℕ, PowerSeries.coeff d u • PowerSeries.coeff k (g ^ d)) =
          PowerSeries.coeff k u • PowerSeries.coeff k (g ^ k) := by
        refine finsum_eq_single _ k fun d hd ↦ ?_
        rcases lt_or_gt_of_ne hd with hlt | hgt
        · rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hk), smul_zero]
          · rw [ih d hlt hdpos, zero_smul]
        · have hdvd : (PowerSeries.X : PowerSeries ℤ_[p]) ^ d ∣ g ^ d :=
            ⟨q ^ d, by rw [hq, mul_pow]⟩
          rw [PowerSeries.X_pow_dvd_iff.mp hdvd k hgt, smul_zero]
      rw [hsingle, hq, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hq0, smul_eq_mul] at hEq
      have hmul : ((p : ℤ_[p]) ^ k - 1) * PowerSeries.coeff k u = 0 := by
        linear_combination hEq
      have hpne : (p : ℤ_[p]) ^ k - 1 ≠ 0 := by
        intro hzero
        have h1 : ((p ^ k : ℕ) : ℤ_[p]) = 1 := by rw [Nat.cast_pow]; exact sub_eq_zero.mp hzero
        have h2 : p ^ k = 1 := Nat.cast_eq_one.mp h1
        exact (Nat.ne_of_gt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt hk))) h2
      exact (mul_eq_zero.mp hmul).resolve_left hpne
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  | succ n => rw [hcoeff_zero (n + 1) (Nat.succ_pos n), PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n)]

private theorem sec7c2_tate_unique_core (p : Nat.Primes) {H V : Type} [AddCommGroup H] [Module Sh H]
    [AddCommGroup V] [Module Dp[p] V] (e : H) (hgenH : Function.Bijective (fun b : Sh ↦ b • e))
    (ip : H →+ V)
    (hip : ∀ (b : Sh) x, ip (b • x) = shToDp p b • ip x)
    (hgen : Function.Bijective (fun b : Dp[p] ↦ b • ip e))
    (Fr : V →+ V) (hFr : ∀ (b : Dp[p]) v, Fr (b • v) = frobDp p b • Fr v)
    (he : Fr (ip e) = algebraMap S Dp[p] (qInt p.val) • ip e)
    (e' : H) (hred : ∃ y : H, e' - e = algebraMap S Sh h • y)
    (he' : Fr (ip e') = algebraMap S Dp[p] (qInt p.val) • ip e') :
    e' = e := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  obtain ⟨y, hy⟩ := hred
  obtain ⟨c, rfl⟩ := hgenH.2 y
  have he'_eq : e' = (1 + algebraMap S Sh h * c) • e := by
    rw [add_smul, one_smul, mul_smul]
    exact eq_add_of_sub_eq' hy
  set uSh : Sh := 1 + algebraMap S Sh h * c
  set uDp : Dp[p] := shToDp p uSh
  have hipe' : ip e' = uDp • ip e := by rw [he'_eq, hip]
  have hFr1 : Fr (ip e') = (frobDp p uDp * algebraMap S Dp[p] (qInt p.val)) • ip e := by
    rw [hipe', hFr, he, mul_smul]
  have hFr2 : Fr (ip e') = (algebraMap S Dp[p] (qInt p.val) * uDp) • ip e := by
    rw [he', hipe', mul_smul]
  have hcomm : frobDp p uDp * algebraMap S Dp[p] (qInt p.val) =
      algebraMap S Dp[p] (qInt p.val) * uDp :=
    hgen.1 (hFr1.symm.trans hFr2)
  obtain ⟨eDp, heDp⟩ := exists_apEquiv_adic p
  have hqne : eDp (algebraMap S Dp[p] (qInt p.val)) ≠ 0 := by
    intro h0
    have h0' := congrArg PowerSeries.constantCoeff h0
    rw [heDp, toAp_qInt_constantCoeff, map_zero] at h0'
    exact (Nat.cast_ne_zero.mpr p.prop.ne_zero) h0'
  have hfix_dp : frobDp p uDp = uDp := by
    apply eDp.injective
    have hmul := congrArg eDp hcomm
    rw [map_mul, map_mul, mul_comm (eDp (algebraMap S Dp[p] (qInt p.val)))] at hmul
    exact mul_right_cancel₀ hqne hmul
  have hfix_ps : PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ_[p.val]) ^ p.val - 1) (eDp uDp) =
      eDp uDp := by
    rw [← sec7c2_frobDp_eq_subst p eDp heDp uDp, hfix_dp]
  have hconst : eDp uDp = PowerSeries.C (PowerSeries.constantCoeff (eDp uDp)) :=
    sec7c2_subst_fix_eq_C p.val (eDp uDp) hfix_ps
  obtain ⟨hsh_inj, hsh_ndvd⟩ := sec7c2_shToDp_inj_and_not_dvd p
  obtain ⟨eSh, heSh⟩ := Masullo.ADI.completion_base
  have hShEq : (hIdeal S : Ideal S) = Ideal.span (Set.singleton h) := rfl
  let eSh' : Sh ≃+* PowerSeries ℤ := hShEq ▸ eSh
  have heSh' : eSh' (algebraMap S Sh h) = PowerSeries.X := heSh
  let fPS : PowerSeries ℤ →+* PowerSeries ℤ_[p.val] :=
    eDp.toRingHom.comp ((shToDp p).comp eSh'.symm.toRingHom)
  have hfX : fPS PowerSeries.X = eDp (shToDp p (algebraMap S Sh h)) := by
    simp only [fPS, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← heSh', eSh'.symm_apply_apply]
  have hg0 : (p.val : ℤ_[p.val]) ∣ PowerSeries.constantCoeff (eDp (shToDp p (algebraMap S Sh h))) := by
    rw [← hfX]
    exact sec7c2_p_dvd_constantCoeff_of_hom p.val fPS
  have hgnd : ¬ ((p.val : PowerSeries ℤ_[p.val]) ∣ eDp (shToDp p (algebraMap S Sh h))) := by
    rintro ⟨q, hq⟩
    apply hsh_ndvd
    refine ⟨eDp.symm q, eDp.injective ?_⟩
    rw [map_mul, map_natCast, eDp.apply_symm_apply]
    exact hq
  have hprod : eDp (shToDp p (algebraMap S Sh h)) * eDp (shToDp p c) =
      PowerSeries.C (PowerSeries.constantCoeff (eDp uDp) - 1) := by
    have hu : eDp uDp = 1 + eDp (shToDp p (algebraMap S Sh h)) * eDp (shToDp p c) := by
      simp only [uDp, uSh, map_add, map_one, map_mul]
    rw [map_sub, map_one, ← hconst, hu, add_sub_cancel_left]
  have hd0 : PowerSeries.constantCoeff (eDp uDp) - 1 = 0 :=
    sec7c2_mul_eq_C_imp_zero p.val _ _ _ hg0 hgnd hprod
  have huDp1 : uDp = 1 := by
    apply eDp.injective
    rw [hconst, sub_eq_zero.mp hd0, map_one, map_one]
  have huSh1 : uSh = 1 := hsh_inj (huDp1.trans (map_one (shToDp p)).symm)
  rw [he'_eq, huSh1, one_smul]

end Sec7c2Unique

/-- Paper: Complete Lemma A.7.2.6, p. 575 ("The reduction of `e` at `h = 0` and its Frobenius formula at one
prime determine this generator uniquely"). Among the classes of `H_q²(ℙ¹)`, the Tate class is the
only one congruent to it modulo `h` whose image under a base change `ip` to `D_p` (in which `ip e`
is a free generator) satisfies `φ(ip e') = [p]_q ip e'` for a Frobenius-semilinear `φ` with
`φ(ip e) = [p]_q ip e`. -/
theorem tate_unique (M : GlobalModel (projLinePow 1).hom) (T : TateCover) (p : Nat.Primes)
    {V : Type} [AddCommGroup V] [Module Dp[p] V] (ip : Hq M 2 →+ V)
    (_hip : ∀ (b : Sh) x, ip (b • x) = shToDp p b • ip x)
    (_hgen : Function.Bijective (fun b : Dp[p] ↦ b • ip (tateClass M T)))
    (Fr : V →+ V) (_hFr : ∀ (b : Dp[p]) v, Fr (b • v) = frobDp p b • Fr v)
    (_he : Fr (ip (tateClass M T)) = algebraMap S Dp[p] (qInt p.val) • ip (tateClass M T))
    (e' : Hq M 2) (_hred : ∃ y : Hq M 2, e' - tateClass M T = algebraMap S Sh h • y)
    (_he' : Fr (ip e') = algebraMap S Dp[p] (qInt p.val) • ip e') :
    e' = tateClass M T :=
  sec7c2_tate_unique_core p (tateClass M T) (tate_generator M T) ip _hip _hgen Fr _hFr _he e'
    _hred _he'

section Sec7c2Series

private theorem sec7c2_coeff_one_one_add_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries R) ^ n) = (n : R) := by
  induction n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, ite_eq_right one_ne_zero, Nat.cast_zero]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih, mul_comm _ PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add,
      PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero, one_pow, Nat.cast_succ]

end Sec7c2Series

/-- Paper: Complete Lemma A.7.2.6, p. 575, with its proof: if `u ∈ ℤ_p⟦h⟧` satisfies `u(0) = 1` and
`u((1 + h)ᵖ − 1) = u(h)`, then `u = 1` (the first nonzero coefficient `u_k`, `k > 0`, would satisfy
`(pᵏ − 1) u_k = 0`). -/
theorem tate_unique_series (p : ℕ) [Fact p.Prime] (u : PowerSeries ℤ_[p])
    (_h0 : PowerSeries.constantCoeff u = 1)
    (_hfix : PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ p - 1) u = u) :
    u = 1 := by
  set g : PowerSeries ℤ_[p] := (1 + PowerSeries.X) ^ p - 1
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [map_sub, map_pow, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
      add_zero, one_pow, sub_self]
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hg0
  have hq0 : PowerSeries.constantCoeff q = (p : ℤ_[p]) := by
    have h1 : PowerSeries.coeff 1 g = (p : ℤ_[p]) := by
      rw [map_sub, sec7c2_coeff_one_one_add_X_pow, PowerSeries.coeff_one, ite_eq_right one_ne_zero,
        sub_zero]
    rw [hq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at h1
    exact h1
  have hcoeff_zero : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k u = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hEq : PowerSeries.coeff k (PowerSeries.subst g u) = PowerSeries.coeff k u :=
        congrArg (PowerSeries.coeff k) _hfix
      rw [PowerSeries.coeff_subst' hsub] at hEq
      have hsingle : (∑ᶠ d : ℕ, PowerSeries.coeff d u • PowerSeries.coeff k (g ^ d)) =
          PowerSeries.coeff k u • PowerSeries.coeff k (g ^ k) := by
        refine finsum_eq_single _ k fun d hd ↦ ?_
        rcases lt_or_gt_of_ne hd with hlt | hgt
        · rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hk), smul_zero]
          · rw [ih d hlt hdpos, zero_smul]
        · have hdvd : (PowerSeries.X : PowerSeries ℤ_[p]) ^ d ∣ g ^ d :=
            ⟨q ^ d, by rw [hq, mul_pow]⟩
          rw [PowerSeries.X_pow_dvd_iff.mp hdvd k hgt, smul_zero]
      rw [hsingle, hq, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hq0, smul_eq_mul] at hEq
      have hmul : ((p : ℤ_[p]) ^ k - 1) * PowerSeries.coeff k u = 0 := by
        linear_combination hEq
      have hpne : (p : ℤ_[p]) ^ k - 1 ≠ 0 := by
        intro hzero
        have h1 : ((p ^ k : ℕ) : ℤ_[p]) = 1 := by
          rw [Nat.cast_pow]
          exact sub_eq_zero.mp hzero
        have h2 : p ^ k = 1 := Nat.cast_eq_one.mp h1
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        have hlt : 1 < p ^ k := one_lt_pow₀ hp1 (Nat.ne_of_gt hk)
        exact (Nat.ne_of_gt hlt) h2
      exact (mul_eq_zero.mp hmul).resolve_left hpne
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, _h0, PowerSeries.constantCoeff_one]
  | succ n =>
    rw [hcoeff_zero (n + 1) (Nat.succ_pos n), PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]

/-- Paper: Complete Lemma A.7.2.6, p. 575. Non-vacuity of the hypotheses of `tate_unique_series`: `u = 1`
satisfies them. -/
theorem tate_unique_series_witness (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (1 : PowerSeries ℤ_[p]) = 1 ∧
      PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p : ℕ) - 1)
        (1 : PowerSeries ℤ_[p]) = 1 := by
  have hsub : PowerSeries.HasSubst ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ p - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_sub, map_pow, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
        add_zero, one_pow, sub_self])
  refine ⟨PowerSeries.constantCoeff_one, ?_⟩
  rw [← PowerSeries.coe_substAlgHom hsub, map_one]

/-- Paper: Complete Lemma A.7.2.7, p. 576, `lem:i7-tate-taylor` ("the inverse Taylor comparison carries `e` to
`h/log(1+h)` times the ordinary Tate generator"), with its proof ("`T_x` acts on `x^{−1}` by
`∑_{j≥0} (−h)ʲ/(j+1) = log(1+h)/h`"). The scalar identity of Lemma 7.2.7 in `ℚ⟦h⟧`:
`h · ∑_{j ≥ 0} (−h)ʲ/(j+1) = log(1 + h)`, where `log(1 + h) = ∑_{k ≥ 1} (−1)^{k+1} hᵏ/k`, and the
series `log(1+h)/h` is a unit, so `h/log(1+h)` is defined (the last clause of `TateIdentities`). -/
theorem tate_taylor_series :
    PowerSeries.X * PowerSeries.mk (fun j : ℕ ↦ ((-1 : ℚ) ^ j / (j + 1))) =
        (PowerSeries.mk fun k : ℕ ↦ if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / k) ∧
      IsUnit (PowerSeries.mk (fun j : ℕ ↦ ((-1 : ℚ) ^ j / (j + 1)))) := by
  constructor
  · ext k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, ite_eq_left rfl]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ite_eq_right (Nat.succ_ne_zero n)]
      push_cast
      have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
        rw [show n + 1 + 1 = n + 2 by omega, pow_add, show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one]
      rw [hpow]
  · rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk]
    norm_num

end Tate

end Masullo.ADI.Scholze
