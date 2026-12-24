module

public import Masullo.PartI.Chapter3.Periods.ScalarComparison.SiteOverD
public import Masullo.AppendixA.SingularComparison.ElementaryDivisors
public import Mathlib.NumberTheory.Padics.Complex
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import Masullo.PartI.Chapter3.Periods.ScalarComparison.LocalizedPeriodHomology_Imports

/-!
# Homology of the localized period complex

Paper: Complete Theorem I.3.5.3.2, pp. 103–104, TeX 7979–8028, 8045–8053 and 8062–8075.

We compare the two paths from D to Tₚ. On the derived side we extend to
A_inf and invert μ. Flatness reduces this to extending integral cohomology.
On the module side we first invert h in cohomology and then extend from L.
The two paths agree by the defining equations of the localized ring maps.

The comparison uses only smoothness. For a proper scheme, `localizedHOfIso`
allows a separate comparison with a completed complex to be inserted before
inverting μ. Both versions retain the specified pullbacks.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory AlgebraicGeometry
open Masullo.ADI.Scholze Masullo.ADI.Primewise
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu)
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "W(" p ")" => WittVector p (PreTilt (valuationRing ℂ_[p]) p)
local notation "Tp(" p "," ε ")" => Localization.Away (mu p ℂ_[p] ε)
local notation "Der(" R ")" => (DerivedCategory (ModuleCat R) : Type 1)
local notation "E(" f ")" => ModuleCat.extendScalars f
local notation "T(" f ")" => totalDerivedExtensionScalars f
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The prime is away from `N` and
the primitive roots determine the map into the period ring over ℂₚ. -/
structure PeriodCoefficients (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    [Fact ¬ IsUnit ((p.val : ℕ) : valuationRing ℂ_[p.val])]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing ℂ_[p.val])})
      (valuationRing ℂ_[p.val])] where
  hpN : ¬ p.val ∣ N.val
  ε : PreTilt (valuationRing ℂ_[p.val]) p.val
  hε : IsRootSystem p.val ℂ_[p.val] ε

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime]
  [Fact ¬ IsUnit ((p.val : ℕ) : valuationRing ℂ_[p.val])]
  [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing ℂ_[p.val])})
    (valuationRing ℂ_[p.val])]
  (d : PeriodCoefficients N p)

namespace PeriodCoefficients

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The integral period map
`D → Dₚ → A_inf`, before either localization. -/
@[expose] def dw : D(N) →+* W(p.val) :=
  (periodMapDp p ℂ_[p.val] d.ε d.hε).comp (bettiDToDp N p d.hpN)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The specified map
`L → Dₚ[1/h] → A_inf[1/μ]` used in the Betti comparison. -/
@[expose] def toTp : L(N) →+* Tp(p.val, d.ε) :=
  (periodMapDpH p ℂ_[p.val] d.ε d.hε).comp (bettiLToDpH N p d.hpN)

/-- The two period maps agree on every power series, including the constants. -/
theorem toTp_comp :
    (algebraMap W(p.val) Tp(p.val, d.ε)).comp d.dw =
      d.toTp.comp (algebraMap D(N) L(N)) := by
  rw [dw, ← RingHom.comp_assoc, ← periodMapDpH_spec, RingHom.comp_assoc,
    ← bettiLToDpH_spec, ← RingHom.comp_assoc]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Derived extension of scalars
to `A_inf` along the integral period map. -/
@[expose] def extendDW : Der(D(N)) ⥤ Der(W(p.val)) :=
  (T(d.dw)).functor

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Derived localization at μ. -/
@[expose] def invertMu : Der(W(p.val)) ⥤ Der(Tp(p.val, d.ε)) :=
  (T(algebraMap W(p.val) Tp(p.val, d.ε))).functor

end PeriodCoefficients

section Flatness

open Masullo.ADI.Comparison
open Masullo.ADII (h)
open Masullo.ADII.Scholze (periodBase_h periodBaseDp_unique periodBaseDp_flat)

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Dp[" p "]" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)

-- As in PeriodFlat, identify the module quotient in the adic criterion with the
-- ring quotient, retaining its module structure over the quotient of the base.
open scoped Pointwise in
private theorem flat_reduction {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : R)
    (hf : Module.Flat (R ⧸ Ideal.span {x}) (A ⧸ (Ideal.span {x}).map (algebraMap R A))) :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x A) := by
  let J := (Ideal.span {x}).map (algebraMap R A)
  have he : x • (⊤ : Submodule R A) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  apply Module.Flat.of_linearEquiv (M := A ⧸ J)
  apply LinearEquiv.extendScalarsOfSurjective (R := R) (S := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem flat_constants {N : ℕ+} {A : Type} [CommRing A] [Module.Flat ℤ A]
    (f : B(N) →+* A) : f.Flat := by
  let := f.toAlgebra
  have : @IsScalarTower ℤ B(N) A Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' (RingHom.ext_int _ _)
  exact (Module.flat_iff_of_isLocalization B(N) (Submonoid.powers (N : ℤ)) A).mpr
    inferInstance

-- The reduction of a parameter-preserving map is a map on constants B → A.
-- It is flat as soon as A is flat over the integers.
private theorem flat_series {N : ℕ+} {A : Type} [CommRing A] [Module.Flat ℤ A]
    (f : D(N) →+* PowerSeries A) (hx : f PowerSeries.X = PowerSeries.X) : f.Flat := by
  let I : Ideal D(N) := Ideal.span {PowerSeries.X}
  let := f.toAlgebra
  have hJ : I.map (algebraMap D(N) (PowerSeries A)) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, show algebraMap D(N) (PowerSeries A)
      PowerSeries.X = PowerSeries.X from hx]
  have hc : IsAdicComplete I (PowerSeries A) := by
    apply (IsAdicComplete.map_algebraMap_iff (S := PowerSeries A) I _).mp
    rw [hJ, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular (PowerSeries A) (PowerSeries.X : D(N)) := by
    rw [← isSMulRegular_algebraMap_iff (PowerSeries A),
      show algebraMap D(N) (PowerSeries A) PowerSeries.X = PowerSeries.X from hx]
    exact PowerSeries.X_mul_injective
  let J := I.map (algebraMap D(N) (PowerSeries A))
  let e := (PowerSeries.quotientSpanXAlgEquiv B(N) B(N)).symm.toRingEquiv
  let e' := (Ideal.quotEquivOfEq hJ).trans (PowerSeries.quotientSpanXAlgEquiv A A).toRingEquiv
  have hf : Module.Flat (D(N) ⧸ I) (PowerSeries A ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, ← RingHom.Flat.comp_iff_of_bijective_right
      (g := e.toRingHom) e.bijective]
    exact flat_constants _
  have := flat_reduction (PowerSeries.X : D(N)) hf
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem sh_h (N : ℕ+) :
    shToBettiD N (algebraMap (Polynomial ℤ) Sh h) = PowerSeries.X := by
  have hh : algebraMap (Polynomial ℤ) Sh h = algebraMap (Polynomial ℤ) Sh Polynomial.X - 1 :=
    (map_sub (algebraMap (Polynomial ℤ) Sh) Polynomial.X 1).trans (by rw [map_one])
  rw [hh, map_sub, map_one, (shToBettiD_spec N).1, add_sub_cancel_left]

private theorem dp_h (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    bettiDToDp N p hpN PowerSeries.X = algebraMap (Polynomial ℤ) Dp[p] h := by
  rw [← sh_h N, ← RingHom.comp_apply, (bettiDToDp_spec N p hpN).1]
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [shToDp_def, AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.factor_mk]

/-- The formal parameter maps to μ under the integral period map. -/
theorem PeriodCoefficients.dw_X : d.dw PowerSeries.X = mu p.val ℂ_[p.val] d.ε := by
  rw [← sh_h N, ← RingHom.comp_apply, PeriodCoefficients.dw, RingHom.comp_assoc,
    (bettiDToDp_spec N p d.hpN).1, (periodMapDp_spec p ℂ_[p.val] d.ε d.hε).1]
  exact periodBase_h p.val ℂ_[p.val] d.ε d.hε

-- In the Taylor coordinates on Dₚ the period map is the unique one
-- taking the variable to μ. Both factors are flat before localization.
private theorem dw_flat : d.dw.Flat := by
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  let a := e.toRingHom.comp (bettiDToDp N p d.hpN)
  have ha : a PowerSeries.X = PowerSeries.X :=
    (congrArg e (dp_h N p d.hpN)).trans ((he h).trans (toAp_h p))
  let b := (periodMapDp p ℂ_[p.val] d.ε d.hε).comp e.symm.toRingHom
  have heq : b.comp a = d.dw := by
    apply RingHom.ext
    intro x
    exact congrArg (periodMapDp p ℂ_[p.val] d.ε d.hε) (e.symm_apply_apply _)
  have hb : b PowerSeries.X = mu p.val ℂ_[p.val] d.ε := by
    rw [← ha, ← RingHom.comp_apply, heq, PeriodCoefficients.dw_X]
  rw [← heq, periodBaseDp_unique p.val ℂ_[p.val] d.ε d.hε b hb]
  exact (flat_series a ha).comp (periodBaseDp_flat p.val ℂ_[p.val] d.ε d.hε)

end Flatness

section Localization

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra S A]
  {M Q M' Q' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]
  [AddCommGroup Q'] [Module R Q'] [Module S Q'] [IsScalarTower R S Q']

-- The composite M → Q → A ⊗[S] Q is extension along u. Its equation
-- on generators lets us check the square on M, before localization.
private def baseChangeIso (u : R →+* A) (hu : u = (algebraMap S A).comp (algebraMap R S))
    {j : M →ₗ[R] Q} (hj : IsBaseChange S j) :
    (E(u)).obj (ModuleCat.of R M) ≅ ModuleCat.of A (A ⊗[S] Q) :=
  letI := u.toAlgebra
  haveI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' hu
  (hj.comp (TensorProduct.isBaseChange S Q A)).equiv.toModuleIso

open scoped ChangeOfRings in
private theorem baseChangeIso_apply (u : R →+* A) (hu : u = (algebraMap S A).comp (algebraMap R S))
    {j : M →ₗ[R] Q} (hj : IsBaseChange S j) (m : M) :
    (baseChangeIso u hu hj).hom ((1 : A) ⊗ₜ[R,u] m) = (1 : A) ⊗ₜ[S] j m := by
  let := u.toAlgebra
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' hu
  exact ((hj.comp (TensorProduct.isBaseChange S Q A)).equiv_tmul 1 m).trans (one_smul A _)

private theorem baseChangeIso_naturality (u : R →+* A)
    (hu : u = (algebraMap S A).comp (algebraMap R S))
    {j : M →ₗ[R] Q} {j' : M' →ₗ[R] Q'} (hj : IsBaseChange S j) (hj' : IsBaseChange S j')
    (v : M →ₗ[R] M') (w : Q →ₗ[S] Q') (hw : ∀ x, w (j x) = j' (v x)) :
    (E(u)).map (ModuleCat.ofHom v) ≫ (baseChangeIso u hu hj').hom =
      (baseChangeIso u hu hj).hom ≫ ModuleCat.ofHom (w.baseChange A) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  exact (baseChangeIso_apply u hu hj' (v m)).trans
    ((congrArg (fun x => (1 : A) ⊗ₜ[S] x) (hw m).symm).trans
      (congrArg (w.baseChange A) (baseChangeIso_apply u hu hj m).symm))

end Localization

section FlatTower

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

private def flatTowerH (a : R →+* S) (b : S →+* A) (ha : a.Flat) (hb : b.Flat) (i : ℤ) :
    ((T(a)).functor ⋙ (T(b)).functor) ⋙ H(A,i) ≅ H(R,i) ⋙ E(b.comp a) :=
  Functor.isoWhiskerRight ((T(a)).compIso (T(b)) (T(b.comp a))) _ ≪≫
    RingTheory.TorIndependence.flatDerivedHomologyIso (b.comp a) (ha.comp hb) i

end FlatTower

section Naturality

-- Paste the integral square with the homology and localization comparisons.
private theorem compare_natural {C E F : Type*} [Category* C] [Category* E] [Category* F]
    {H : C ⥤ E} {G : C ⥤ F} {P : E ⥤ F} (η : G ≅ H ⋙ P)
    {K K' : C} {M M' : E} {Q Q' : F}
    (e : H.obj K ≅ M) (e' : H.obj K' ≅ M') (j : P.obj M ≅ Q) (j' : P.obj M' ≅ Q')
    (f : K ⟶ K') (v : M ⟶ M') (w : Q ⟶ Q')
    (hv : H.map f ≫ e'.hom = e.hom ≫ v) (hw : P.map v ≫ j'.hom = j.hom ≫ w) :
    w ≫ (η.app K' ≪≫ P.mapIso e' ≪≫ j').symm.hom =
      (η.app K ≪≫ P.mapIso e ≪≫ j).symm.hom ≫ G.map f := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hw, ← Category.assoc (P.map _), ← P.map_comp, ← hv, P.map_comp, Category.assoc,
    ← Category.assoc (G.map f), η.hom.naturality, Functor.comp_map, Category.assoc]

-- A square over the period ring remains commutative after localization
-- and homology, and can be pasted onto the preceding comparison.
private theorem transport_natural {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {A B A' B' : C} {Q Q' : E} (e : A ≅ B) (e' : A' ≅ B')
    (q : Q ≅ F.obj A) (q' : Q' ≅ F.obj A') (w : Q ⟶ Q') (v : A ⟶ A') (k : B ⟶ B')
    (hw : w ≫ q'.hom = q.hom ≫ F.map v) (hk : v ≫ e'.hom = e.hom ≫ k) :
    w ≫ (q' ≪≫ F.mapIso e').hom = (q ≪≫ F.mapIso e).hom ≫ F.map k := by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    hw, Category.assoc, Category.assoc, ← F.map_comp, hk, F.map_comp]

end Naturality

section Comparison

local notation "Tₚ" => Tp(p.val, d.ε)
local notation "loc" => algebraMap W(p.val) Tₚ
local notation "dToTp" => RingHom.comp loc d.dw

private def periodHomology (i : ℤ) :
    (d.extendDW ⋙ d.invertMu) ⋙ H(Tₚ,i) ≅ H(D(N),i) ⋙ E(dToTp) :=
  flatTowerH d.dw loc (dw_flat d)
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Tₚ
      (Submonoid.powers (mu p.val ℂ_[p.val] d.ε)))) i

private theorem baseChange_QY {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (hg : Smooth g) (i : ℤ) :
    IsBaseChange L(N) (toQY g hg i) := by
  have := isLocalizedModule_toQY g hg i
  exact IsLocalizedModule.isBaseChange (Submonoid.powers (PowerSeries.X : D(N))) L(N) _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Extending `Q_Y` to `Tₚ` computes
cohomology of the derived period extension after inverting μ. -/
def localizedH {Y : Scheme.{0}} (g : Y ⟶ Base(N)) (hg : Smooth g) (i : ℤ) :
    letI := d.toTp.toAlgebra
    ModuleCat.of Tₚ (Tₚ ⊗[L(N)] QY g hg i) ≅
      Hmod i (d.invertMu.obj (d.extendDW.obj (siteD g hg))) :=
  letI := d.toTp.toAlgebra
  ((periodHomology d i).app (siteD g hg) ≪≫ (E(dToTp)).mapIso (siteDH g hg i) ≪≫
    baseChangeIso dToTp d.toTp_comp (baseChange_QY g hg i)).symm

variable {X Y : Over Base(N)}

/-- Paper: Complete Theorem I.3.5.3.2, p. 104, equation (I.3.5.3.6).
The source of the period comparison is natural for the actual localized pullback. -/
theorem localizedH_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    letI := d.toTp.toAlgebra
    ModuleCat.ofHom ((fQStar s t i f).baseChange Tₚ) ≫ (localizedH d X.hom s i).hom =
      (localizedH d Y.hom t i).hom ≫
        (H(Tₚ,i)).map (d.invertMu.map (d.extendDW.map (siteDPullback s t f))) := by
  let := d.toTp.toAlgebra
  exact compare_natural (periodHomology d i) (siteDH Y.hom t i) (siteDH X.hom s i)
    (baseChangeIso dToTp d.toTp_comp (baseChange_QY Y.hom t i))
    (baseChangeIso dToTp d.toTp_comp (baseChange_QY X.hom s i))
    (siteDPullback s t f) (ModuleCat.ofHom (qPullback s t i f))
    (ModuleCat.ofHom ((fQStar s t i f).baseChange Tₚ)) (siteDH_naturality s t i f)
    (baseChangeIso_naturality dToTp d.toTp_comp (baseChange_QY Y.hom t i) (baseChange_QY X.hom s i)
      (qPullback s t i f) (fQStar s t i f) (fQStar_toQY s t i f))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, equation (I.3.5.3.5).
Use any supplied comparison to a complex `K` over `A_inf`. In particular the
comparison can be the completion unit followed by the global period isomorphism. -/
@[expose] def localizedHOfIso {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (hg : Smooth g) (i : ℤ)
    {K : Der(W(p.val))} (e : d.extendDW.obj (siteD g hg) ≅ K) :
    letI := d.toTp.toAlgebra
    ModuleCat.of Tₚ (Tₚ ⊗[L(N)] QY g hg i) ≅ Hmod i (d.invertMu.obj K) :=
  localizedH d g hg i ≪≫ (H(Tₚ,i)).mapIso (d.invertMu.mapIso e)

/-- Naturality after passage through `K`, given a commuting square over `A_inf`. -/
theorem localizedHOfIso_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y)
    {KX KY : Der(W(p.val))} (eX : d.extendDW.obj (siteD X.hom s) ≅ KX)
    (eY : d.extendDW.obj (siteD Y.hom t) ≅ KY) (k : KY ⟶ KX)
    (hk : d.extendDW.map (siteDPullback s t f) ≫ eX.hom = eY.hom ≫ k) :
    letI := d.toTp.toAlgebra
    ModuleCat.ofHom ((fQStar s t i f).baseChange Tₚ) ≫ (localizedHOfIso d X.hom s i eX).hom =
      (localizedHOfIso d Y.hom t i eY).hom ≫ (H(Tₚ,i)).map (d.invertMu.map k) := by
  let := d.toTp.toAlgebra
  exact transport_natural (d.invertMu ⋙ H(Tₚ,i)) eY eX
    (localizedH d Y.hom t i) (localizedH d X.hom s i)
    (ModuleCat.ofHom ((fQStar s t i f).baseChange Tₚ))
    (d.extendDW.map (siteDPullback s t f)) k (localizedH_naturality d s t i f) hk

open scoped ChangeOfRings in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On an integral class, the localized
comparison uses the derived scalar extension unit for the composite D → W → Tₚ,
then the inverse associativity comparison. -/
theorem localizedH_one_tmul {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (i : ℤ)
    (y : cohomologyD g s i) :
    letI := d.toTp.toAlgebra
    (localizedH d g s i).hom.hom ((1 : Tₚ) ⊗ₜ[L(N)] toQY g s i y) =
      ((H(Tₚ,i)).map (((T(d.dw)).compIso (T(loc)) (T(dToTp))).inv.app (siteD g s))).hom
        ((((ModuleCat.restrictScalars dToTp).mapDerivedCategoryHomologyIso i).hom.app
          ((T(dToTp)).functor.obj (siteD g s))).hom
        (((H(D(N),i)).map ((T(dToTp)).adjunction.unit.app (siteD g s))).hom
          ((siteDH g s i).inv.hom y))) := by
  let := d.toTp.toAlgebra
  let e := baseChangeIso dToTp d.toTp_comp (baseChange_QY g s i)
  have he : e.inv.hom ((1 : Tₚ) ⊗ₜ[L(N)] toQY g s i y) =
      (1 : Tₚ) ⊗ₜ[D(N), dToTp] y :=
    (congrArg e.inv.hom (baseChangeIso_apply dToTp d.toTp_comp
      (baseChange_QY g s i) y).symm).trans (ModuleCat.inv_hom_apply e _)
  refine (congrArg (fun z => ((periodHomology d i).inv.app (siteD g s)).hom
    (((E(dToTp)).map (siteDH g s i).inv).hom z)) he).trans ?_
  exact congrArg ((H(Tₚ,i)).map
    (((T(d.dw)).compIso (T(loc)) (T(dToTp))).inv.app (siteD g s))).hom
    (RingTheory.TorIndependence.flatDerivedHomologyIso_inv_app_one_tmul dToTp
      ((dw_flat d).comp (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat Tₚ (Submonoid.powers (mu p.val ℂ_[p.val] d.ε)))))
      i (siteD g s) ((siteDH g s i).inv.hom y))

end Comparison

end Masullo.Complete.BettiLattices
