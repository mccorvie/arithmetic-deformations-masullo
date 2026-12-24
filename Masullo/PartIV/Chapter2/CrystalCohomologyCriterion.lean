module

public import Masullo.PartIV.Chapter2.PerfectRealizations
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration
public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Masullo.PartIV.Chapter2.CrystalCohomologyCriterion_Imports

/-! Complete §IV.2.5.2. All derived scalar extensions below use the unbounded
functor of Part III. The ring D is the integral local ring before puncturing.
The application to perfect shtukas is in `LubinTateCohomology`. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open AlgebraicGeometry Opposite Limits Pretriangulated
open scoped TensorProduct Simplicial

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

/-- Paper: Complete IV.2.5.2, p. 424. Fix m and s before the bound on the
total order of an operator. The finite product is Part III's factorialSeries. -/
@[expose] def factorialQuasiNilpotent {N : Type} [AddCommGroup N] [Module S N]
    {l : ℕ} (nabla : (Fin l → ℕ) → N → N) : Prop :=
  ∀ (m : N) (s : ℕ), ∃ b : ℕ, ∀ ν : Fin l → ℕ, b ≤ ∑ i, ν i →
    ∃ n : N, nabla ν m = factorialSeries G s • n

/-- Paper: Complete IV.2.5.2, p. 424. Finite locally free crystal on the Part III
site. The scalar extensions on affine objects must induce the sheaf restrictions. -/
structure LTCrystal (X : Sm) where
  sheaf : Sheaf (deformationSiteTopology G X) (ModuleCat.{1} (ULift.{1} S))
  action (T : DeformationSiteObj G X) : Module Γ(T.etale.left, ⊤) (sheaf.obj.obj (op T))
  compatible (T : DeformationSiteObj G X) (a : S) (m : sheaf.obj.obj (op T)) :
    letI := action T
    (ULift.up a : ULift.{1} S) • m = deformationObjAlgMap G T a • m
  map_smul {T U : DeformationSiteObj G X} (f : T ⟶ U)
      (r : Γ(U.etale.left, ⊤)) (m : sheaf.obj.obj (op U)) :
    letI := action U
    letI := action T
    sheaf.obj.map f.op (r • m) = f.schemeHom.appTop r • sheaf.obj.map f.op m
  locallyFree (T : DeformationSiteObj G X) (h : IsAffine T.etale.left) :
    letI := action T
    Module.Finite Γ(T.etale.left, ⊤) (sheaf.obj.obj (op T)) ∧
      Module.Projective Γ(T.etale.left, ⊤) (sheaf.obj.obj (op T))
  change {T U : DeformationSiteObj G X} (f : T ⟶ U)
      (hT : IsAffine T.etale.left) (hU : IsAffine U.etale.left) :
    letI := action U
    letI := action T
    ∃ e : PullbackModule f.schemeHom.appTop.hom (sheaf.obj.obj (op U)) ≃ₗ[Γ(T.etale.left, ⊤)]
        (sheaf.obj.obj (op T)),
      ∀ m, e (PullbackModule.tmul _ 1 m) = sheaf.obj.map f.op m

/-- Paper: Complete (IV.2.5.2.1), p. 424. Derived h-completion of site sections. -/
@[expose] def crystalCohomology {X : Sm} (C : LTCrystal G X) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  DerivedCategory.Q.obj (derivedElemCompletion (ULift.up (PowerSeries.X : S))
    (deformationSiteSheafComplex G X C.sheaf))

/-- Paper: Complete (IV.2.5.2.1), p. 424. A small representative for M, so that
base change uses exactly the same universes as Part III. -/
structure CrystalModel (X : Sm) where
  coeff : LTCrystal G X
  qc : QuasiCompact X.obj.hom
  sep : IsSeparated X.obj.hom
  M : DerivedCategory (ModuleCat.{0} S)
  computes : (moduleCatLift S).mapDerivedCategory.obj M ≅ crystalCohomology G coeff

/-- Paper: Complete IV.2.5.2 (1), p. 424. Reduction of the crystal at the origin
computes ramified crystalline cohomology over B. On affine thickenings
the chart lies over the given map to X, including on every generator. -/
theorem crystal_origin {X : Sm} (C : CrystalModel G X) :
    ∃ C₀ : RamifiedCrisCrystal G X.obj,
      (∀ U : RamifiedCrisObj G X.obj, IsAffine U.T.left → IsAffine U.U.left →
        letI := C₀.modStruct U
        ∃ (T : DeformationSiteObj G X) (_ : IsAffine T.etale.left)
          (u : Γ(T.etale.left, ⊤) →+* Γ(U.T.left, ⊤))
          (gU : U.U.left ⟶ Scheme.Spec.obj T.chart.Y.left),
          gU ≫ T.chart.Y.hom = U.U.hom ∧
          u.comp (deformationObjAlgMap G T) =
            (overSpecBAlgMap (T := U.T) ⊤).comp PowerSeries.constantCoeff ∧
          (letI : Algebra (𝓞 H) T.chart.Y.left.unop :=
             (Scheme.Spec.preimage (T.chart.Y.hom ≫ X.obj.hom)).unop.hom.toAlgebra
           ∀ (a : T.chart.Y.left.unop) (ha : a ∈ T.chart.U),
             let x₀ : adamsEnvelope G (deformationChartKer T.chart) :=
               algebraMap (MvPolynomial (Fin (T.chart.a.len + 1) × T.chart.U) S)
                 (adamsEnvelope G (deformationChartKer T.chart))
                 (MvPolynomial.X ((0 : Fin (T.chart.a.len + 1)), ⟨a, ha⟩))
             let t₀ : Γ(T.etale.left, ⊤) :=
               T.etale.hom.appTop.hom
                 ((Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing G T.chart))).inv.hom
                   (deformationChartRingEquiv G T.chart (Ideal.Quotient.mk _ x₀)))
             U.i.appTop.hom (u t₀) =
               gU.appTop.hom ((Scheme.ΓSpecIso T.chart.Y.left.unop).inv.hom a)) ∧
          (letI := C.coeff.action T
           Nonempty (PullbackModule u (C.coeff.sheaf.obj.obj (op T)) ≃ₗ[Γ(U.T.left, ⊤)]
             C₀.sheaf.obj.obj (op U)))) ∧
      Nonempty ((moduleCatLift (𝓞 H)).mapDerivedCategory.obj
        ((bc (PowerSeries.constantCoeff (R := 𝓞 H))).obj C.M) ≅
          ramifiedCrisSheafCohomology G X.obj C₀.sheaf) := by sorry

/-- Paper: Complete (IV.2.5.2.1), p. 424. Local factor at (w,h), computed
after extension to D by the two simultaneous Koszul towers. -/
@[expose] def localCompletion (x : PlaceIndex F H) (M : DerivedCategory (ModuleCat.{0} S)) :
    DerivedCategory (ModuleCat.{0} D[x]) :=
  DerivedCategory.Q.obj (derivedPairCompletion (PowerSeries.C π[x]) (PowerSeries.X : D[x])
    (DerivedCategory.Q.objPreimage ((bc (localDiscMap x.w)).obj M)))

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. The natural map from
ordinary derived extension to completed extension. -/
@[expose] def toLocalCompletion (x : PlaceIndex F H) (M : DerivedCategory (ModuleCat.{0} S)) :
    (bc (localDiscMap x.w)).obj M ⟶ localCompletion (g := g) x M :=
  (DerivedCategory.Q.objObjPreimageIso _).inv ≫ DerivedCategory.Q.map
    (derivedPairCompletionMap (PowerSeries.C π[x]) (PowerSeries.X : D[x]) _)

/-- Paper: Complete IV.2.5.2 (2), p. 424. Local comparison with a complex
carrying linearized Frobenius. This need not be an equivalence. -/
structure LocalComparison (x : PlaceIndex F H) (M : DerivedCategory (ModuleCat.{0} S)) where
  prism : DerivedCategory (ModuleCat.{0} D[x])
  compare : localCompletion (g := g) x M ≅ prism
  linearization : (bc φ[x]).obj prism ⟶ prism

/-- Paper: Complete IV.2.5.2 (2), p. 424. Transport of the local linearization. -/
@[expose] def LocalComparison.linear {x : PlaceIndex F H} {M : DerivedCategory (ModuleCat.{0} S)}
    (L : LocalComparison G x M) :
    (bc φ[x]).obj (localCompletion (g := g) x M) ⟶ localCompletion (g := g) x M :=
  (bc φ[x]).map L.compare.hom ≫ L.linearization ≫ L.compare.inv

/-- Paper: Complete IV.2.5.2 (4), p. 424. Invert t first, then complete
at ϖ. The underlying complex is written over the original ring. -/
@[expose] def laurentComplex {A : Type} [CommRing A] (π t : A)
    (K : DerivedCategory (ModuleCat.{0} A)) : DerivedCategory (ModuleCat.{0} A) :=
  let f := algebraMap A (Localization.Away t)
  DerivedCategory.Q.obj (derivedElemCompletion π (DerivedCategory.Q.objPreimage
    ((ModuleCat.restrictScalars f).mapDerivedCategory.obj ((bc f).obj K))))

/-- Paper: Complete IV.2.5.2 (4), p. 424. A derived fixed point complex over
the fixed coefficient ring, as a homotopy fibre with the printed sign. -/
@[expose] def IsFixedFibre {A : Type} [CommRing A]
    (E J : DerivedCategory (ModuleCat.{0} A)) (ψ : J ⟶ J) : Prop :=
  ∃ (ι : E ⟶ J) (δ : J ⟶ E⟦(1 : ℤ)⟧), Triangle.mk ι (ψ - 𝟙 J) δ ∈ distTriang _

section LaurentHelpers

private theorem isUnit_of_sub_pow_mem_span {A : Type} [CommRing A] {p t u : A}
    (n k : ℕ) (h : u - t ^ k ∈ Ideal.span {p}) :
    let q := Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)})
    IsUnit (algebraMap _ (Localization.Away (q t)) (q u)) := by
  let q := Ideal.Quotient.mk (Ideal.span {p ^ (n + 1)})
  let f := algebraMap (A ⧸ Ideal.span {p ^ (n + 1)}) (Localization.Away (q t))
  have hp : (q p) ^ (n + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h
  have hdiff : f (q u) - f (q t) ^ k = f (q p) * f (q a) := by
    simpa only [map_sub, map_pow, map_mul] using congrArg (fun z ↦ f (q z)) ha
  have hnil : IsNilpotent (f (q u) - f (q t) ^ k) := by
    refine ⟨n + 1, ?_⟩
    rw [hdiff, mul_pow, ← map_pow f (q p), hp, map_zero, zero_mul]
  have ht : IsUnit (f (q t) ^ k) := (IsLocalization.Away.algebraMap_isUnit (q t)).pow k
  simpa only [sub_add_cancel] using
    hnil.isUnit_add_right_of_commute ht (Commute.all _ _)

end LaurentHelpers

/-- Paper: Complete IV.2.5.2 (4), p. 424. After localization the image of t
is invertible modulo every positive power of ϖ. -/
theorem localFrobenius_laurent (x : PlaceIndex F H) (n : ℕ) :
    let t := G.localDivisionFactor x.v x.w 1
    let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.C π[x] : D[x]) ^ (n+1)})
    φ[x] t - t ^ x.v.asIdeal.absNorm ∈ Ideal.span {PowerSeries.C π[x]} ∧
      IsUnit (algebraMap _ (Localization.Away (q t)) (q (φ[x] t))) := by
  let s := canonicalLocalGround g x.liesOver
  let ϖ := canonicalLocalUniformizer x.v
  have hϖ := canonicalLocalUniformizer_irreducible x.v
  have h : φ[x] (G.localDivisionFactor x.v x.w 1) -
      G.localDivisionFactor x.v x.w 1 ^ x.v.asIdeal.absNorm ∈
      Ideal.span {PowerSeries.C π[x]} := by
    rw [Ideal.mem_span_singleton, PowerSeries.C_dvd_iff_map_mk_eq_zero,
      G.localFrobenius_divisionFactor_succ s 0, map_sub, map_pow,
      G.localDivisionFactor_mod_uniformizer s ϖ hϖ 1,
      G.localDivisionFactor_mod_uniformizer s ϖ hϖ 0,
      pow_one, pow_zero, one_mul, ← pow_mul, mul_comm (x.v.asIdeal.absNorm - 1), sub_self]
  exact ⟨h, isUnit_of_sub_pow_mem_span n _ h⟩

open Masullo.ADII.Scholze

/-- Paper: Complete IV.2.5.2 (2), p. 424. Ideal of the n+1 truncation
of the first division divisor. -/
@[expose] def twistIdeal (x : PlaceIndex F H) (n : ℕ) : Ideal D[x] :=
  Ideal.span {G.localDivisionFactor x.v x.w 1, (PowerSeries.C π[x] : D[x]) ^ (n+1)}

/-- Paper: Complete IV.2.5.2 (2), p. 424. Coefficient map of the twist. -/
@[expose] def twistBase (x : PlaceIndex F H) (n : ℕ) : 𝓞 H →+* D[x] ⧸ twistIdeal G x n :=
  let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal x.v))).toRingHom
  (Ideal.Quotient.mk (twistIdeal G x n)).comp ((PowerSeries.C.comp
    (algebraMap (𝓞 H) (x.w.adicCompletionIntegers H))).comp σ)

/-- Paper: Complete IV.2.5.2 (2), p. 424. Level n+1 of the formal twist
of X, over the division ring with the coefficient map twisted by σ_v. -/
@[expose] def twistedDivisionLevel (x : PlaceIndex F H) (X : Sm) (n : ℕ) : Scheme :=
  pullback X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (twistBase G x n)).op)

/-- Paper: Complete III.4.4.2.1 and III.4.4.3.1 as used on p. 424.
A finite affine cover with polynomial coordinates. The presentation on
each intersection uses one list of coordinates for every vertex. -/
structure PrismCover (X : Sm) where
  count : ℕ
  arity : ℕ
  U : Fin count → X.obj.left.Opens
  cover : iSup U = ⊤
  affine (i) : IsAffineOpen (U i)
  coord (i) : Fin arity → Γ(X.obj.left, U i)
  onto (i) : Function.Surjective
    (MvPolynomial.eval₂Hom (overSpecBAlgMap (T := X.obj) (U i)) (coord i))

local notation "Rows" U:arg a:arg => Fin (SimplexCategory.len a + 1) → Fin (PrismCover.count U)
local notation "Vars" U:arg a:arg => Fin (SimplexCategory.len a + 1) × Fin (PrismCover.arity U)

/-- Paper: Complete IV.2.5.2 (2), p. 424. Diagonal ideal on an intersection
of the cover, including the relation h = 0. -/
@[expose] def PrismCover.ker {X : Sm} (U : PrismCover X) (a : SimplexCategory)
    (s : Rows U a) : Ideal (MvPolynomial (Vars U a) S) :=
  let V := ⨅ j, U.U (s j)
  let u (i : Vars U a) := (X.obj.left.presheaf.map
    (homOfLE (iInf_le (fun j => U.U (s j)) i.1)).op).hom (U.coord (s i.1) i.2)
  RingHom.ker (MvPolynomial.eval₂Hom
    ((overSpecBAlgMap (T := X.obj) V).comp PowerSeries.constantCoeff) u)

section Charts
variable {X : ObjectProperty.FullSubcategory (smoothBSchemes H)} (x : PlaceIndex F H)
  (U : PrismCover (H := H) X)
local notation "Ad" a:arg s:arg => adamsEnvelope G (ι := Vars U a) (PrismCover.ker U a s)
local notation "PD" a:arg s:arg =>
  ramifiedPDEnvelope G (specialFibreIdeal (H := H) (ι := Vars U a) (PrismCover.ker U a s))

/-- Paper: Complete III.4.4.2.1 as used on p. 424. The completed
Adams envelope for one intersection in the affine cover. -/
@[expose] def prismComponent (a : SimplexCategory) (s : Rows U a) : CommRingCat.{0} :=
  CommRingCat.of (AdicCompletion ((idealWH x.w).map (algebraMap S (Ad a s))) (Ad a s))

/-- Paper: Complete III.4.4.2.1 as used on p. 424. The polynomial inside
the (w,h)-completed Adams envelope on one component of a Čech term. -/
@[expose] def prismPolynomial (a : SimplexCategory) (s : Rows U a)
    (p : MvPolynomial (Vars U a) S) : prismComponent G x U a s :=
  AdicCompletion.of ((idealWH x.w).map (algebraMap S (Ad a s))) (Ad a s)
    (algebraMap (MvPolynomial (Vars U a) S) (Ad a s) p)

/-- Paper: Complete IV.2.5.2 (2), p. 424. The completed ramified
divided power envelope for the same intersection at h = 0. -/
@[expose] def crisComponent (a : SimplexCategory) (s : Rows U a) : CommRingCat.{0} :=
  CommRingCat.of (AdicCompletion (x.w.asIdeal.map (algebraMap (𝓞 H) (PD a s))) (PD a s))

/-- Paper: Complete IV.2.5.2 (2), p. 424. The same polynomial at h = 0
in the w-completed ramified divided power envelope of Part III. -/
@[expose] def crisPolynomial (a : SimplexCategory) (s : Rows U a)
    (p : MvPolynomial (Vars U a) S) : crisComponent G x U a s :=
  AdicCompletion.of (x.w.asIdeal.map (algebraMap (𝓞 H) (PD a s))) (PD a s)
    (algebraMap (specialFibrePoly H (Vars U a)) (PD a s) (toSpecialFibrePoly H (Vars U a) p))

/-- Paper: Complete IV.2.5.2 (2), p. 424. A chart resolution, with the
actual Čech terms of III.4.4.2.1. Frobenius is specified on the polynomial
generators, as are all face and degeneracy maps. At h = 0 these are the
ramified crystalline envelopes with the lift of absolute Q-power Frobenius.
The formulas determine the maps on divided elements by torsion freeness
and on the completions by continuity. -/
structure PrismCharts (rings : SimplexCategory ⥤ CommAlgCat.{0} D[x])
    (frob : ∀ a, rings.obj a →+* rings.obj a) where
  chart (a) : rings.obj a ≃+* ∀ s : Rows U a, ↑(prismComponent G x U a s)
  scalar (a) (s : Rows U a) (b : S) :
    chart a (algebraMap D[x] (rings.obj a) (localDiscMap x.w b)) s =
      prismPolynomial G x U a s (MvPolynomial.C b)
  rename {a b} (f : a ⟶ b) (s : Rows U b) (z : rings.obj a) (p : MvPolynomial (Vars U a) S) :
    chart a z (s ∘ f.toOrderHom) = prismPolynomial G x U a (s ∘ f.toOrderHom) p →
    chart b (rings.map f z) s = prismPolynomial G x U b s
      (MvPolynomial.rename (fun i => (f.toOrderHom i.1, i.2)) p)
  lift (a) (s : Rows U a) (z : rings.obj a) (p : MvPolynomial (Vars U a) S) :
    chart a z s = prismPolynomial G x U a s p →
    chart a (frob a z) s = prismPolynomial G x U a s (polyFrobenius G x.v _ p)
  crystalline (a) : rings.obj a →+* ∀ s : Rows U a, ↑(crisComponent G x U a s)
  surj (a) : Function.Surjective (crystalline a)
  ker (a) : RingHom.ker (crystalline a) =
    Ideal.span {algebraMap D[x] (rings.obj a) PowerSeries.X}
  reduction (a) (s : Rows U a) (z : rings.obj a) (p : MvPolynomial (Vars U a) S) :
    chart a z s = prismPolynomial G x U a s p →
    crystalline a z s = crisPolynomial G x U a s p
  crystallineFrob (a) (s : Rows U a) (z : rings.obj a) (p : MvPolynomial (Vars U a) S) :
    crystalline a z s = crisPolynomial G x U a s p →
    crystalline a (frob a z) s =
      crisPolynomial G x U a s (polyFrobenius G x.v _ p)

end Charts

/-- Paper: Complete IV.2.5.2 (2), p. 424. The level ideals decrease
and are preserved by every map of D-algebras. -/
theorem twistIdeal_map (x : PlaceIndex F H) {A B : CommAlgCat.{0} D[x]}
    (u : A ⟶ B) {m n : ℕ} (h : n ≤ m) :
    (twistIdeal G x m).map (algebraMap D[x] A) ≤
      ((twistIdeal G x n).map (algebraMap D[x] B)).comap u.hom.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, AlgHom.toRingHom_eq_coe, u.hom.comp_algebraMap]
  apply Ideal.map_mono
  simp only [twistIdeal, Ideal.span_insert]
  exact sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow _ (Nat.succ_le_succ h)))

/-- Paper: Complete IV.2.5.2 (2), p. 424. Relative prismatic cochain input
to the comparison. A resolution by cosimplicial flat prisms over (D,t)
with Frobenius lifts on each ring and compatible maps to the twisted levels.
The site comparison itself is an input, as in III.4.4.3.1. -/
structure RelativePrismModel (X : Sm) (x : PlaceIndex F H) where
  rings : SimplexCategory ⥤ CommAlgCat.{0} D[x]
  flat (a) : Module.Flat D[x] (rings.obj a)
  complete (a) : IsAdicComplete
    ((Ideal.span {(PowerSeries.C π[x] : D[x]), G.localDivisionFactor x.v x.w 1}).map
      (algebraMap D[x] (rings.obj a))) (rings.obj a)
  overTwist (a) (n : ℕ) :
    let I := twistIdeal G x n
    Spec (CommRingCat.of (rings.obj a ⧸ I.map (algebraMap D[x] (rings.obj a)))) ⟶
      twistedDivisionLevel G x X n
  /-- The structural leg on each truncation is the quotient of the D-algebra map. -/
  overBaseTwist (a) (n : ℕ) :
    let I := twistIdeal G x n
    let i := algebraMap D[x] (rings.obj a)
    let u := Ideal.quotientMap (I := I) (I.map i) i Ideal.le_comap_map
    overTwist a n ≫ pullback.snd X.obj.hom
      (Scheme.Spec.map (CommRingCat.ofHom (twistBase G x n)).op) =
        Scheme.Spec.map (CommRingCat.ofHom u).op
  /-- Naturality on the X leg for both indices. The base leg is fixed by overBaseTwist. -/
  twistNatural {a b} (f : a ⟶ b) {m n : ℕ} (h : n ≤ m) :
    let q := Ideal.quotientMap _ (rings.map f).hom.toRingHom (twistIdeal_map G x (rings.map f) h)
    Scheme.Spec.map (CommRingCat.ofHom q).op ≫ overTwist a m ≫
        pullback.fst X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (twistBase G x m)).op) =
      overTwist b n ≫
        pullback.fst X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (twistBase G x n)).op)
  frob (a) : rings.obj a →+* rings.obj a
  overBase (a) (d : D[x]) : frob a (algebraMap D[x] _ d) = algebraMap D[x] _ (φ[x] d)
  liftQ (a) (z : rings.obj a) : frob a z - z ^ x.v.asIdeal.absNorm ∈
    Ideal.span {algebraMap D[x] (rings.obj a) (PowerSeries.C π[x])}
  natural {a b} (f : a ⟶ b) (z : rings.obj a) :
    rings.map f (frob a z) = frob b (rings.map f z)
  cover : PrismCover X
  charts : PrismCharts G x cover rings frob
  /-- On each degree-zero component the twisted coordinates pull back to the
  Q-th powers of the lifts. Naturality gives the other degrees. -/
  twistCoordinates (i : Fin cover.count) (n : ℕ) :
    let I := (twistIdeal G x n).map (algebraMap D[x] (rings.obj ⦋0⦌))
    let s : Rows cover ⦋0⦌ := fun _ => i
    ∀ {R : Type} [CommRing R] (ρ : rings.obj ⦋0⦌ ⧸ I →+* R),
      (∀ z, charts.chart ⦋0⦌ z s = 0 → ρ (Ideal.Quotient.mk I z) = 0) →
      ∃ u : Γ(X.obj.left, cover.U i) →+* R,
        Scheme.Spec.map (CommRingCat.ofHom ρ).op ≫ overTwist ⦋0⦌ n ≫
          pullback.fst X.obj.hom (Scheme.Spec.map (CommRingCat.ofHom (twistBase G x n)).op) =
            Scheme.Spec.map (CommRingCat.ofHom u).op ≫ (cover.affine i).fromSpec ∧
        ∀ j z, charts.chart ⦋0⦌ z s = prismPolynomial G x cover ⦋0⦌ s (MvPolynomial.X (0, j)) →
          u (cover.coord i j) = ρ (Ideal.Quotient.mk I z) ^ x.v.asIdeal.absNorm

/-- Paper: Complete IV.2.5.2 (2), p. 424. Normalized cochains extended by
zero in negative degrees. -/
@[expose] def prismCochains {A : Type} [CommRing A]
    (R : SimplexCategory ⥤ CommAlgCat.{0} A) : CochainComplex (ModuleCat.{0} A) ℤ :=
  ((RelativeAlgebra.cochains A).obj R).extend ComplexShape.embeddingUpNat

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The semilinear map on
normalized cochains is induced in each degree by the indicated ring map.
The derived arrow is its adjoint, with the same source and target. -/
structure NormalizedMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (R : SimplexCategory ⥤ CommAlgCat.{0} A) (T : SimplexCategory ⥤ CommAlgCat.{0} B)
    (u : ∀ a, R.obj a →+* T.obj a) where
  chain : prismCochains R ⟶
    ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (prismCochains T)
  onTerms (n : ℕ) :
    let e := ((RelativeAlgebra.cochains A).obj R).extendXIso
      ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
    let e' := ((RelativeAlgebra.cochains B).obj T).extendXIso
      ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
    let i := ((RelativeTotal.inclusion A).app ((RelativeAlgebra.modules A).obj R)).f n
    let j := ((RelativeTotal.inclusion B).app ((RelativeAlgebra.modules B).obj T)).f n
    ∀ z, j (e'.hom (chain.f n (e.inv z))) = u ⦋n⦌ (i z)
  derived : (bc f).obj (DerivedCategory.Q.obj (prismCochains R)) ⟶
    DerivedCategory.Q.obj (prismCochains T)
  adjoint :
    let adj := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
      f).adjunction
    adj.homEquiv _ _ derived ≫
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ =
        DerivedCategory.Q.map chain

/-- Paper: Complete IV.2.5.3.1, p. 427. Derived sections of the completed
ramified crystalline sheaf, evaluated at the terminal étale object. -/
@[expose] def completedCrisSections (x : PlaceIndex F H) (X : Sm) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H))) :=
    let V := x.w.adicCompletionIntegers H
    let Y := formalSiteFibre x.w X
    let pt : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance
    let Γét := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⋙
      (evaluation _ _).obj (op pt)
    let I := (exists_formalSiteKResolutions x.w X V).some.J.obj
      (completedRamifiedCrisComplex G x.liesOver π[x] X)
    DerivedCategory.Q.obj ((Γét.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

/-- Paper: Complete IV.2.5.2 (2), p. 424. Reduction of this resolution,
term for term, to the completed ramified crystalline Čech complex. The
action is the one on the divided envelopes in `PrismCharts.crystallineFrob`.
Its total complex computes sections of the completed crystalline sheaf. -/
structure CrystallineReduction {X : Sm} {x : PlaceIndex F H}
    (R : RelativePrismModel G X x) where
  rings : SimplexCategory ⥤ CommAlgCat.{0} (x.w.adicCompletionIntegers H)
  modH (a) : R.rings.obj a →+* rings.obj a
  surj (a) : Function.Surjective (modH a)
  ker (a) : RingHom.ker (modH a) = RingHom.ker (R.charts.crystalline a)
  scalar (a) (d : D[x]) :
    modH a (algebraMap D[x] (R.rings.obj a) d) =
      algebraMap (x.w.adicCompletionIntegers H) (rings.obj a) (PowerSeries.constantCoeff d)
  natural {a b} (f : a ⟶ b) (z : R.rings.obj a) :
    rings.map f (modH a z) = modH b (R.rings.map f z)
  reduction : NormalizedMap (PowerSeries.constantCoeff (R := x.w.adicCompletionIntegers H))
    R.rings rings modH
  frob (a) : rings.obj a →+* rings.obj a
  canonical (a) (z : R.rings.obj a) : frob a (modH a z) = modH a (R.frob a z)
  action : NormalizedMap ((PowerSeries.constantCoeff.comp φ[x]).comp PowerSeries.C)
    rings rings frob
  computes : (moduleCatLift (x.w.adicCompletionIntegers H)).mapDerivedCategory.obj
    (DerivedCategory.Q.obj (prismCochains rings)) ≅ completedCrisSections G x X

/-- Paper: Complete IV.2.5.2 (2), p. 424. Local structure comparison,
with semilinear action on cohomology induced by the cochain Frobenius. -/
structure PrismaticComparison (X : Sm) (x : PlaceIndex F H)
    (M : DerivedCategory (ModuleCat.{0} S)) extends LocalComparison G x M where
  resolution : RelativePrismModel G X x
  total : prism ≅ DerivedCategory.Q.obj (prismCochains resolution.rings)
  chainAction : NormalizedMap φ[x] resolution.rings resolution.rings resolution.frob
  induces : linearization ≫ total.hom = (bc φ[x]).map total.hom ≫ chainAction.derived
  origin : CrystallineReduction G resolution
  origin_scalars :
    let o := PowerSeries.constantCoeff (R := x.w.adicCompletionIntegers H)
    o.comp φ[x] = ((o.comp φ[x]).comp PowerSeries.C).comp o
  crystallineComparison :
    (bc (PowerSeries.constantCoeff (R := x.w.adicCompletionIntegers H))).obj
      (localCompletion (g := g) x M) ≅ DerivedCategory.Q.obj (prismCochains origin.rings)
  compare_mod_h :
    (bc PowerSeries.constantCoeff).map (compare.hom ≫ total.hom) ≫ origin.reduction.derived =
      crystallineComparison.hom
  /-- After reducing the local linearization along h = 0, tensor associativity
  and the coefficient square identify it with the action on crystalline cochains. -/
  frob_mod_h :
    let V := x.w.adicCompletionIntegers H
    let o := PowerSeries.constantCoeff (R := V)
    let σ := (o.comp φ[x]).comp PowerSeries.C
    let K := localCompletion (g := g) x M
    let change := eqToHom (congrArg (fun f : D[x] →+* V => (bc f).obj K) origin_scalars)
    (bc o).map (toLocalComparison.linear G) ≫ crystallineComparison.hom =
      (baseChangeComp φ[x] o).hom.app K ≫ change ≫ (baseChangeComp o σ).inv.app K ≫
        (bc σ).map crystallineComparison.hom ≫ origin.action.derived

/-- Paper: Complete IV.2.5.2 (3), p. 424. The normalized bar model of
III.4.4.1.1. The scaled monomials form the integral lattice inside the
polynomials on l copies per edge. Edge subdivision is addition. -/
structure HTBar (O : Type) [CommRing O] (π : O) (Q l : ℕ) where
  bar : SimplexCategory ⥤ CommAlgCat.{0} O
  embed (a) : bar.obj a →ₐ[O] MvPolynomial (Fin a.len × Fin l) (Localization.Away π)
  inj (a) : Function.Injective (embed a)
  lattice (a) : (embed a).range = Algebra.adjoin O
    { z | ∃ (i : Fin a.len × Fin l) (n : ℕ), z =
      MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) *
        MvPolynomial.X i ^ n }
  subdivision {a b} (f : a ⟶ b) (u : bar.obj a) :
    embed b (bar.map f u) = MvPolynomial.aeval (fun i : Fin a.len × Fin l =>
      ∑ j : Fin b.len, if f.toOrderHom i.1.castSucc ≤ j.castSucc ∧
        j.castSucc < f.toOrderHom i.1.succ then MvPolynomial.X (j, i.2) else 0) (embed a u)

section BarGenerator

private theorem htUniformizer_associated (x : PlaceIndex F H)
    (e : htFibreRing G x.v x.w ≃+*
      (PowerSeries (x.w.adicCompletionIntegers H) ⧸ Ideal.span {G.localDivisionFactor x.v x.w 1}))
    (he : ∀ z : S, e (toHtFibreRing G x.v x.w z) =
      Ideal.Quotient.mk _ (localDiscMap x.w z)) :
    Associated (e (htFibreUniformizer G x.v x.w))
      (Ideal.Quotient.mk _ (PowerSeries.C
        ((canonicalLocalGround g x.liesOver).intMap (canonicalLocalUniformizer x.v)))) := by
  rw [htFibreUniformizer, he, localDiscMap, PowerSeries.map_C]
  have ha := Ideal.span_singleton_eq_span_singleton.mp
    (localUniformizer_span_eq_pi (c := c) (canonicalLocalGround g x.liesOver)
      (canonicalLocalUniformizer x.v) (canonicalLocalUniformizer_irreducible x.v))
  exact (ha.map PowerSeries.C).map (Ideal.Quotient.mk (Ideal.span {G.localDivisionFactor x.v x.w 1}))

end BarGenerator

/-- Paper: Complete IV.2.5.2 (3), p. 424. Twisted framed chart and the
h-completed cochains on the bar construction. -/
theorem hodgeTate_bar (x : PlaceIndex F H) (R : (smoothBAlgebras H).FullSubcategory)
    (l : ℕ) (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj)
    (et : frame.toRingHom.Etale) :
    let q := Ideal.Quotient.mk (Ideal.span {G.localDivisionFactor x.v x.w 1})
    let O := D[x] ⧸ Ideal.span {G.localDivisionFactor x.v x.w 1}
    let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal x.v))).toRingHom
    let b := (q.comp (localDiscMap x.w)).comp (PowerSeries.C.comp σ)
    let T := (ScalarTarget b) ⊗[𝓞 H] (↑R.obj)
    let i : O →+* T := (algebraMap (ScalarTarget b) T).comp (ScalarTarget.ringEquiv b).symm.toRingHom
    ∃ U : HTBar O (q (PowerSeries.C π[x])) x.v.asIdeal.absNorm l,
      let B := ((RelativeAlgebra.cochains O).obj U.bar).extend ComplexShape.embeddingUpNat
      let Y := (bc i).obj (DerivedCategory.Q.obj B)
      let Z := (ModuleCat.restrictScalars i).mapDerivedCategory.obj Y
      (x.v.asIdeal.ramificationIdx ℤ = 1 → x.v.asIdeal.absNorm = residueChar x.v →
        letI : Algebra O T := i.toAlgebra
        ∀ a : ℕ, Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} O) (a : ℤ)).obj Z ≅
          (KaehlerDifferential.deRhamComplex O T).X a)) ∧
      Nonempty ((bc (q.comp (localDiscMap x.w))).obj ((adamsDerivedFunctor G).obj R.obj) ≅ Z) ∧
      Nonempty ((bc (q.comp (localDiscMap x.w))).obj
        (DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : S)
          ((adamsComplexExtFunctor G).obj R.obj))) ≅
        DerivedCategory.Q.obj (derivedElemCompletion (q PowerSeries.X)
          (DerivedCategory.Q.objPreimage Z))) := by
  intro q O σ b T i
  obtain ⟨_, _, e, he⟩ := htFibreRing_equiv_localDiscQuotient G x.v x.liesOver
  obtain ⟨V, hV⟩ := framedBarOverEquiv G x R frame et (q.comp (localDiscMap x.w)) e he _
    (htUniformizer_associated G x e he)
  have hX : (q.comp (localDiscMap x.w)) PowerSeries.X = q PowerSeries.X := by
    rw [RingHom.comp_apply, localDiscMap, PowerSeries.map_X]
  dsimp only at hV
  rw [hX] at hV
  exact ⟨⟨V.bar, V.embed, V.inj, V.lattice, V.subdivision⟩, hV⟩

/-- Paper: Complete IV.2.5.2 (3), p. 424. Sheaf-level comparison interface
for III.4.5.3.1 and III.4.5.5.1. Supply the décalage functors on the formal
site, completed forms and the graded objects of the second deformation.
No décalage of global sections is used here. -/
structure DecalageComparisons {V : Type} [CommRing V] {Y : Scheme.{0}} (π : V)
    (originFibre forms : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))))
    (gr otherGr : ℕ → DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))))
    (e p Q : ℕ) where
  N : ℕ
  s : ℕ
  J : ℕ
  delta : ℕ
  exponents :
    let c := if Q = p then e - 1 else e
    let u (j : ℕ) := qFactorialVal Q (p ^ j)
    (p-1) * u J ≥ c ∧ (∀ j < J, (p-1) * u j < c) ∧
      s = u J ∧ N = max c s ∧ delta + s = e * J
  eta : ℕ → DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))) ⥤
    DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)))
  model (n) (K) :
    let t := (ULift.up π : ULift.{1} V) ^ n
    ∃ (A B : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V))) ℤ)
      (_ : DerivedCategory.Q.obj A ≅ K) (_ : DerivedCategory.Q.obj B ≅ (eta n).obj K)
      (j : ∀ i, B.X i ⟶ A.X i), ∀ i U,
      IsSMulRegular ((A.X i).obj.obj U) t ∧ Function.Injective ((j i).hom.app U) ∧
      (∀ z, (A.d i (i+1)).hom.app U ((j i).hom.app U z) =
        t • (j (i+1)).hom.app U ((B.d i (i+1)).hom.app U z)) ∧
      ∀ z, z ∈ Set.range ((j i).hom.app U) ↔ ∃ y, (A.d i (i+1)).hom.app U z = t • y
  origin : (eta N).obj originFibre ≅ (eta (N - s + e * J)).obj forms
  graded (m) : (eta N).obj (gr m) ≅ (eta (N + delta)).obj (otherGr m)

/-- Paper: Complete IV.2.5.2 (3), p. 424. Completed relative forms on
the formal étale site. Lift the étale complex of Part I to the coefficient
universe of Part III, extend to V and complete a K-injective resolution. -/
@[expose] def formsC (x : PlaceIndex F H) (X : Sm) :
    CochainComplex (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
      (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))) ℤ :=
  let V := x.w.adicCompletionIntegers H
  let Ω := @relEtaleComplex (𝓞 H) _ X.obj.left X.obj.hom X.property _ _ (relDeRham (𝓞 H))
  let lift := sheafToPresheaf X.obj.left.smallEtaleTopology (ModuleCat.{0} (𝓞 H)) ⋙
    (Functor.whiskeringRight _ _ _).obj (moduleCatLift (𝓞 H)) ⋙
    presheafToSheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))
  let base := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite x.w X V
  let K := ((lift ⋙ base).mapHomologicalComplex (ComplexShape.up ℕ)).obj Ω
  derivedElemCompletion (ULift.up π[x])
    ((exists_formalSiteKResolutions x.w X V).some.J.obj (K.extend ComplexShape.embeddingUpNat))

/-- Paper: Complete IV.2.5.2 (3), p. 424. Both comparisons use the same
completed forms, tensoring with the line V h̄ᵐ for the second deformation. -/
@[expose] def sheafComparisons (x : PlaceIndex F H) (X : Sm)
    (formsC : CochainComplex
      (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))) ℤ) :=
  let res := sheafRestrictScalars (X := formalSiteFibre x.w X)
    (PowerSeries.C (R := x.w.adicCompletionIntegers H))
  DecalageComparisons (Y := formalSiteFibre x.w X) π[x]
    (DerivedCategory.Q.obj (completedRamifiedCrisComplex G x.liesOver π[x] X))
    (DerivedCategory.Q.obj formsC)
    (fun m => DerivedCategory.Q.obj ((res.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (gradedLubinTatePiece G x.liesOver π[x] X m)))
    (fun m => DerivedCategory.Q.obj
      (((sheafTensorHBarPow (X := formalSiteFibre x.w X) x.w m).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj formsC))
    (x.v.asIdeal.ramificationIdx ℤ) (residueChar x.v) x.v.asIdeal.absNorm

section Exponents

private theorem comparisonExponents (v : HeightOneSpectrum (𝓞 F)) :
    let p := residueChar v
    let Q := v.asIdeal.absNorm
    let e := v.asIdeal.ramificationIdx ℤ
    let J := placeIndexJ v
    let s := placeExponentS v
    let N := placeExponentN v
    let delta := placeDeltaV v
    let c := if Q = p then e - 1 else e
    let u (j : ℕ) := qFactorialVal Q (p ^ j)
    (p-1) * u J ≥ c ∧ (∀ j < J, (p-1) * u j < c) ∧
      s = u J ∧ N = max c s ∧ delta + s = e * J := by
  dsimp only
  rw [absNorm_eq_residueChar_pow_inertiaDeg]
  have hp := residueChar_prime v
  have he := v.asIdeal.ramificationIdx_pos ℤ
  have hf := v.asIdeal.inertiaDeg_pos ℤ
  have hc : (residueChar v ^ v.asIdeal.inertiaDeg ℤ = residueChar v) ↔
      v.asIdeal.inertiaDeg ℤ = 1 := by
    have hpow : residueChar v ^ v.asIdeal.inertiaDeg ℤ = residueChar v ^ 1 ↔
        v.asIdeal.inertiaDeg ℤ = 1 := (Nat.pow_right_injective hp.two_le).eq_iff
    simpa only [pow_one] using hpow
  simp only [hc, placeIndexJ_def, placeExponentS_def, placeExponentN_def, placeDeltaV_def,
    ← placeC_def, ← placeU_def]
  refine ⟨placeJ_spec hp hf _, ?_, placeS_def _ _ _, placeN_def _ _ _, ?_⟩
  · intro j hj
    by_contra! h
    apply (not_le_of_gt hj)
    rw [placeJ_def]
    exact Nat.sInf_le h
  · rw [placeDelta_def]
    exact Nat.sub_add_cancel (placeS_le hp he hf)

end Exponents

section FormsComparison

/-- Paper: Complete IV.2.5.2 (3), p. 424, and III.4.5.3.1, pp. 348–351.
Identify the continuous forms used by the Part III comparisons with the derived
completion of the lifted étale forms at the common target exponent. Include
tensoring by the free coefficient line in each grade as in III.4.5.5.1, p. 354.
This needs compatibility of the comparison on overlaps. The separate chart
isomorphisms of `formsSheaf_spec` alone do not supply such compatibility. -/
private theorem completedFormsAfterDecalage (x : PlaceIndex F H) (X : Sm)
    (qc : QuasiCompact X.obj.hom) (sep : IsSeparated X.obj.hom)
    (L : DerivedCategory (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))) ⥤
      DerivedCategory (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))))
    (hL : computesEta (ULift.up.{1} (π[x] ^ (placeExponentN x.v + placeDeltaV x.v))) L) :
    let Ω := formsSheaf x.w π[x] X
    let K := formsC (g := g) x X
    let T (m : ℕ) := (sheafTensorHBarPow (X := formalSiteFibre x.w X) x.w m).mapHomologicalComplex
      (ComplexShape.up ℤ)
    Nonempty (L.obj (DerivedCategory.Q.obj Ω) ≅ L.obj (DerivedCategory.Q.obj K)) ∧
      ∀ m, Nonempty (L.obj (DerivedCategory.Q.obj ((T m).obj Ω)) ≅
        L.obj (DerivedCategory.Q.obj ((T m).obj K))) := by
  sorry

end FormsComparison

/-- Paper: Complete IV.2.5.2 (3), p. 424. The two décalage comparisons
on the formal site of X, before taking derived sections. The hypotheses `qc`, `sep` are the
printed standing hypotheses "smooth quasi-compact separated X over B" under which (IV.2.5.2.1)
and the comparisons (1)–(4) are introduced (the same fields as `CrystalModel.qc`/`.sep`); they
are kept because the existence of the comparison is not known to be local on the formal site
(see `.agent/REPORT.md`). -/
theorem sheafComparisons_exist (x : PlaceIndex F H) (X : Sm)
    (qc : QuasiCompact X.obj.hom) (sep : IsSeparated X.obj.hom) :
    Nonempty (sheafComparisons G x X (formsC (g := g) x X)) := by
  let sg := canonicalLocalGround g x.liesOver
  have hp : Irreducible π[x] :=
    localUniformizer_irreducible sg _ (canonicalLocalUniformizer_irreducible x.v)
  have family (a : x.w.adicCompletionIntegers H) :
      ∃ L : DerivedCategory (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
            (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))) ⥤
          DerivedCategory (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
            (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))),
        a ≠ 0 → computesEta (ULift.up.{1} a) L := by
    by_cases ha : a = 0
    · exact ⟨𝟭 _, fun h => (h ha).elim⟩
    obtain ⟨L, hL⟩ := existsEtaleDecalage (Y := formalSiteFibre x.w X)
      (ULift.up.{1} a) (fun e => ha (congrArg ULift.down e))
    exact ⟨L, fun _ => hL⟩
  choose L hL using family
  have h := generalComparison_sheaf G sg x.liesOver π[x] hp X L hL
  rw [atX_def] at h
  obtain ⟨_, _, ⟨a⟩, ⟨b⟩, _, _⟩ := h
  have h' := gradedComparison_sheaf G sg x.liesOver π[x] hp X L hL
  rw [gradedAtX_def] at h'
  obtain ⟨_, _, hd, e, _⟩ := h'
  obtain ⟨⟨u⟩, v⟩ := completedFormsAfterDecalage x X qc sep _ hd
  have exp := comparisonExponents x.v
  have eq : placeExponentN x.v - placeExponentS x.v +
      x.v.asIdeal.ramificationIdx ℤ * placeIndexJ x.v = placeExponentN x.v + placeDeltaV x.v := by
    have hN := exp.2.2.2.1
    have hδ := exp.2.2.2.2
    omega
  rw [← eq] at u
  refine ⟨⟨placeExponentN x.v, placeExponentS x.v, placeIndexJ x.v, placeDeltaV x.v,
    exp, fun n => L (π[x] ^ n), ?_, a ≪≫ b ≪≫ u, fun m => e m ≪≫ (v m).some⟩⟩
  intro n K
  have hn := pow_ne_zero n hp.ne_zero
  exact etaleDecalageModel (ULift.up.{1} (π[x] ^ n))
    (fun h => hn (congrArg ULift.down h)) _ (hL _ hn) K

/-- Paper: Complete IV.2.5.2 (4), p. 424. Unit of the localization
followed by the completion map. -/
def toLaurent {A : Type} [CommRing A] (π t : A) (K : DerivedCategory (ModuleCat.{0} A)) :
    K ⟶ laurentComplex π t K :=
  let f := algebraMap A (Localization.Away t)
  let adj := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
    f).adjunction
  adj.unit.app K ≫ (DerivedCategory.Q.objObjPreimageIso _).inv ≫
    DerivedCategory.Q.map (derivedElemCompletionMap π _)

/-- Paper: Complete IV.2.5.2 (4), p. 424. The tower comparison over O_L
as a fibre sequence. The input E is the pro-étale complex of the completed
division tower. -/
structure TowerComparison (x : PlaceIndex F H) {M : DerivedCategory (ModuleCat.{0} S)}
    (L : LocalComparison G x M)
    (E : DerivedCategory (ModuleCat.{0} (x.v.adicCompletionIntegers F))) where
  frobenius :
    let J := (ModuleCat.restrictScalars (PowerSeries.C.comp
      (canonicalLocalGround g x.liesOver).intMap)).mapDerivedCategory.obj
      (laurentComplex (PowerSeries.C π[x]) (G.localDivisionFactor x.v x.w 1) L.prism)
    J ⟶ J
  extendsLocal (a : ℤ) :
    let r := PowerSeries.C.comp (canonicalLocalGround g x.liesOver).intMap
    let t := G.localDivisionFactor x.v x.w 1
    let J := laurentComplex (PowerSeries.C π[x]) t L.prism
    let e := ((ModuleCat.restrictScalars r).mapDerivedCategoryHomologyIso a).app J
    let op := (DerivedCategory.homologyFunctor (ModuleCat.{0} (x.v.adicCompletionIntegers F))
      a).map frobenius
    let m := (DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a).map
      (toLaurent (PowerSeries.C π[x]) t L.prism)
    ∃ ψ : coh J a →ₛₗ[φ[x]] coh J a, (∀ z, (e.inv ≫ op ≫ e.hom).hom z = ψ z) ∧
      ∀ z, ψ (m z) = m (cohomologyUnit φ[x] L.linearization a z)
  comparison : IsFixedFibre E ((ModuleCat.restrictScalars (PowerSeries.C.comp
    (canonicalLocalGround g x.liesOver).intMap)).mapDerivedCategory.obj
      (laurentComplex (PowerSeries.C π[x]) (G.localDivisionFactor x.v x.w 1) L.prism)) frobenius

section CompletionTransport

open CochainComplex (mappingCone)

/-- Transport a mapping cone along an isomorphism intertwining the two endomorphisms. -/
private def sw341_11_coneIso {A : Type} [CommRing A]
    {K L : CochainComplex (ModuleCat.{0} A) ℤ}
    (f : K ⟶ K) (g : L ⟶ L) (e : K ≅ L) (h : f ≫ e.hom = e.hom ≫ g) :
    mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g e.hom e.hom h
  inv := mappingCone.map g f e.inv e.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, h, e.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [e.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [e.inv_hom_id, mappingCone.map_id]

/-- A cochain isomorphism identifies the two Koszul towers and their Milnor cocones. -/
private def sw341_11_completionIso {A : Type} [CommRing A]
    (t : A) {K L : CochainComplex (ModuleCat.{0} A) ℤ} (e : K ≅ L) :
    derivedElemCompletion t K ≅ derivedElemCompletion t L := by
  let level (m : ℕ) : derivedElemStage t K m ≅ derivedElemStage t L m :=
    sw341_11_coneIso _ _ e (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  have step (m : ℕ) : derivedElemStep t K m ≫ (level m).hom =
      (level (m + 1)).hom ≫ derivedElemStep t L m := by
    rw [derivedElemStep_def, derivedElemStep_def]
    dsimp only [level, sw341_11_coneIso, derivedElemStage]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let prod := Pi.mapIso level
  refine (shiftFunctor _ (-1 : ℤ)).mapIso
    (sw341_11_coneIso (derivedElemOneMinusShift t K) (derivedElemOneMinusShift t L) prod ?_)
  apply Pi.hom_ext
  intro m
  rw [Category.assoc, Pi.mapIso_hom_π, ← Category.assoc, derivedElemOneMinusShift_π,
    Preadditive.sub_comp, Category.assoc, step, Category.assoc, derivedElemOneMinusShift_π,
    Preadditive.comp_sub, Pi.mapIso_hom_π, Pi.mapIso_hom_π_assoc]

end CompletionTransport

section ResidueRing

/-- Identify the two residue rings compatibly with their maps from the global disc. -/
private theorem sw341_11_residueEquiv (w : HeightOneSpectrum (𝓞 H))
    (q : S →+* (𝓞 H ⧸ w.asIdeal))
    (hq : q = (Ideal.Quotient.mk w.asIdeal).comp PowerSeries.constantCoeff) :
    ∃ e : specialResidue w ≃+* (𝓞 H ⧸ w.asIdeal),
      e.toRingHom.comp (Ideal.Quotient.mk (idealWH w)) = q := by
  have hsurj : Function.Surjective q := by
    rw [hq]
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨PowerSeries.C a, by rw [RingHom.comp_apply, PowerSeries.constantCoeff_C]⟩
  have hker : RingHom.ker q = idealWH w := by
    have hcompl := (discUnitMonoid_eq_compl_idealWH w).1
    have hq' : (discUnitMonoid w : Set S) = ((RingHom.ker q : Ideal S) : Set S)ᶜ := by
      ext f
      simp only [discUnitMonoid, Submonoid.coe_comap, Set.mem_preimage, Ideal.mem_primeCompl_iff,
        Set.mem_compl_iff, SetLike.mem_coe, RingHom.mem_ker, hq, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem]
    exact SetLike.coe_injective (compl_injective (hq'.symm.trans hcompl))
  let e : (S ⧸ idealWH w) ≃+* (𝓞 H ⧸ w.asIdeal) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  refine ⟨e, RingHom.ext fun f => ?_⟩
  show e (Ideal.Quotient.mk (idealWH w) f) = q f
  dsimp only [e]
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

end ResidueRing

/-- Paper: Complete IV.2.5.2, p. 425. In local degree greater than one,
the completed affine line has nonzero residue cohomology in every positive
even degree, so perfection is a genuine restriction. -/
theorem affineLine_residue (x : PlaceIndex F H)
    (degree : x.v.asIdeal.ramificationIdx ℤ ≠ 1 ∨ x.v.asIdeal.absNorm ≠ residueChar x.v) :
    let q := (Ideal.Quotient.mk x.w.asIdeal).comp (PowerSeries.constantCoeff (R := 𝓞 H))
    let R := CommAlgCat.of (𝓞 H) (Polynomial (𝓞 H))
    let K := DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : S)
      ((adamsComplexExtFunctor G).obj R))
    (∀ m : ℕ, 0 < m → Nontrivial ((DerivedCategory.homologyFunctor
      (ModuleCat.{0} (𝓞 H ⧸ x.w.asIdeal)) (2 * (m : ℤ))).obj ((bc q).obj K))) ∧
      ¬ StacksDraft.Perfect.IsPerfect K := by
  intro q R K
  let q₀ := Ideal.Quotient.mk (idealWH x.w)
  obtain ⟨e, he⟩ := sw341_11_residueEquiv x.w q rfl
  let p : (affineLineAlgebra H).obj ≅ R :=
    CommAlgCat.isoMk (MvPolynomial.uniqueAlgEquiv (𝓞 H) (Fin 1))
  let C := deformedDeRhamAffine G (affineLineAlgebra H)
  let eC : C ≅ K := DerivedCategory.Q.mapIso
    (sw341_11_completionIso PowerSeries.X ((adamsComplexExtFunctor G).mapIso p))
  let eK : (bc e.toRingHom).obj ((bc q₀).obj C) ≅ (bc q).obj K :=
    (baseChangeComp q₀ e.toRingHom).app C ≪≫
      eqToIso (congrArg (fun f => (bc f).obj C) he) ≪≫ (bc q).mapIso eC
  have h (m : ℕ) (hm : 0 < m) :
      Nontrivial ((DerivedCategory.homologyFunctor
        (ModuleCat.{0} (𝓞 H ⧸ x.w.asIdeal)) (2 * (m : ℤ))).obj ((bc q).obj K)) := by
    rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
    intro hz
    apply deformedDeRham_affineLine_higher G x.liesOver degree m hm
    let N := (bc q₀).obj C
    let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} (specialResidue x.w)) (2 * (m : ℤ))
    let H₁ := DerivedCategory.homologyFunctor (ModuleCat.{0} (𝓞 H ⧸ x.w.asIdeal)) (2 * (m : ℤ))
    let res := ModuleCat.restrictScalars e.symm.toRingHom
    let ι := RingHom.id (𝓞 H ⧸ x.w.asIdeal)
    let resIso : res.mapDerivedCategory.obj N ≅ (bc e.toRingHom).obj N :=
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsId.{0, 0} _).app
        (res.mapDerivedCategory.obj N) ≪≫
        (StacksDraft.DerivedRingIso.derivedExtensionScalarsRestrictIso
          e.toRingHom e.symm.toRingHom e.symm_apply_apply e.apply_symm_apply ι).app N
    have hz' : IsZero (res.obj (H₀.obj N)) := hz.of_iso
      (((res.mapDerivedCategoryHomologyIso (2 * (m : ℤ))).app N).symm ≪≫
        H₁.mapIso (resIso ≪≫ eK))
    have hs := ModuleCat.isZero_iff_subsingleton.mp hz'
    exact ModuleCat.isZero_iff_subsingleton.mpr hs
  refine ⟨h, fun hp => ?_⟩
  obtain ⟨P, _, b, _, hPb, _, _, ⟨eP⟩⟩ :=
    StacksDraft.Perfect.isPerfect_derivedExtensionScalars q K hp
  let m := b.toNat + 1
  have hb : b < 2 * (m : ℤ) := by omega
  have hP := DerivedCategory.isZero_of_isLE (DerivedCategory.Q.obj P) b _ hb
  have hz := hP.of_iso ((DerivedCategory.homologyFunctor _ _).mapIso eP)
  exact (not_subsingleton_iff_nontrivial.mpr (h m (Nat.zero_lt_succ _)))
    (ModuleCat.isZero_iff_subsingleton.mp hz)

/-- Paper: Complete IV.2.5.2, p. 424. Joint test at the point, structure
coefficients, operators with nonzero higher factorial terms, and invertible
linearization even before puncturing. -/
theorem crystal_criterion_witness :
    ∃ (X : Sm) (C : CrystalModel G X) (x : PlaceIndex F H)
      (L : ∀ y, PrismaticComparison G X y C.M),
      IsIso X.obj.hom ∧ C.coeff.sheaf = deformationStructureSheaf G X ∧
      StacksDraft.Perfect.IsPerfect C.M ∧
      Nonempty (C.M ≅ (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of S S)) ∧
      (∀ y, IsIso (L y).linearization) ∧
      Nonempty (sheafComparisons G x X (formsC (g := g) x X)) ∧
      (let q := Ideal.Quotient.mk (Ideal.span {G.localDivisionFactor x.v x.w 1})
       ∃ U : HTBar _ (q (PowerSeries.C π[x])) x.v.asIdeal.absNorm 1,
         ∃ z, U.embed ⦋1⦌ z = MvPolynomial.X ((0 : Fin 1), (0 : Fin 1)) ∧ z ≠ 0) ∧
      (∃ E, Nonempty (TowerComparison G x (L x).toLocalComparison E) ∧ Nontrivial (coh E 0)) ∧
      factorialQuasiNilpotent G (fun (ν : Fin 1 → ℕ) (a : S) => factorialSeries G (ν 0) • a) ∧
      (∀ n : ℕ, factorialSeries G n • (1 : S) ≠ 0) ∧
      (PowerSeries.X : S) ≠ 0 := by sorry

end Masullo.PartIV.Shtukas
