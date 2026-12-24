module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Left_Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Scalars
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Period
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Left_PointSite_Imports

/-!
# Geometric point site theory, skyscraper sheafification, and `pointWittIso`

Paper: Complete Theorem I.3.5.3.2, p. 104; BS Theorem 17.2, p. 117.
Proves that the analytic adic space `Y = (Analytification.ground c.C).space` is a single
locally Noetherian analytic point with `𝒪⁺(Y) ≃+* 𝒪[c.C]`, that every pro-étale covering
sieve splits at any geometric point `Q` over a complete Tate affinoid with surjective ring
evaluation onto `c.C`, and that sheafification is an isomorphism at such a point (via the
skyscraper sheaf adjunction), giving `pointWittIso : Ainf c ≃+* WSh(ν Q)` and
`groundWittIso : Ainf c ≃+* WSh_Y(⊤_Y)` directly without `cochainEvaluation_bijective`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite
open ProEtale AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-! ## Section 1: Ground space geometry -/

section GroundGeometry

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The ground affinoid `Spa(K, 𝒪[K])` is locally Noetherian analytic. -/
theorem ground_isLocallyNoetherianAnalytic :
    (Analytification.ground K).space.IsLocallyNoetherianAnalytic := by
  have : IsTateRing K := IsTateRing.of_nontriviallyNormedField K
  have : IsStronglyNoetherian K := IsStronglyNoetherian.of_normedField
  have : IsNoetherianType K := IsNoetherianType.of_isStronglyNoetherian
  let P := (Analytification.ground K).sheaf.exists_compatible_isSheaf.choose
  let hP := (Analytification.ground K).sheaf.exists_compatible_isSheaf.choose_spec.1
  exact AdicSpace.IsLocallyNoetherianAnalytic.of_iso
    (AdicSpace.ofPairIsoOfPresentation (Analytification.base K) (Analytification.ground K).sheaf P hP)
    (.spa _ _ (Analytification.base K).isRingOfIntegralElements.isPowerBounded_of_mem _)

private theorem isContinuous_valuedV :
    Valuation.IsContinuous (Valued.v : Valuation K NNReal) := by
  rw [Valuation.isContinuous_iff_forall_ne_zero]
  intro b _
  have heq : {x : K | (Valued.v x : NNReal) < (Valued.v b : NNReal)} = Metric.ball (0 : K) ‖b‖ := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    change (Valued.v x : NNReal) < (Valued.v b : NNReal) ↔ ‖x‖ < ‖b‖
    exact_mod_cast Iff.rfl
  rw [heq]
  exact Metric.isOpen_ball

/-- The defining valuation of `K` as a point of `spa (Analytification.base K).plus`. -/
def groundSpaPoint : spa (Analytification.base K).plus :=
  ⟨ofValuation (Valued.v : Valuation K NNReal), (mem_spa_iff _ _).mpr
    ⟨(isContinuous_ofValuation_iff _).mpr (isContinuous_valuedV K), fun a ha => by
      change (ofValuation (Valued.v : Valuation K NNReal)).toValuativeRel.vle a 1
      rw [vle_ofValuation, map_one]
      rw [Analytification.base_plus] at ha
      exact (Valuation.mem_integer_iff _ a).mp ha⟩⟩

/-- Every continuous valuation on a complete nontrivially normed ultrametric field `K`
bounded by `1` on `𝒪[K]` equals the defining valuation `Valued.v`. -/
theorem spa_base_subsingleton : Subsingleton (spa (Analytification.base K).plus) := by
  refine Subsingleton.intro fun x y => ?_
  suffices h : ∀ z : spa (Analytification.base K).plus, z = groundSpaPoint K from
    (h x).trans (h y).symm
  intro z
  apply Subtype.ext
  apply ValuationSpectrum.ext'
  intro a b
  change z.val.toValuativeRel.vle a b ↔
    (ofValuation (Valued.v : Valuation K NNReal)).toValuativeRel.vle a b
  rw [← ValuationSpectrum.valuation_le_iff, vle_ofValuation]
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero,
      Valuation.zero_iff, Valuation.zero_iff]
  · have hzb : z.val.valuation b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have ha : a ≠ 0 := by
        intro ha0
        subst ha0
        rw [map_zero] at hlt
        exact not_lt_of_ge zero_le hlt
      have hba_lt : ‖b / a‖ < 1 := by
        have hba_v : (Valued.v (b / a) : NNReal) < 1 := by
          rw [map_div₀]
          exact (div_lt_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha))).mpr hlt
        exact_mod_cast hba_v
      have hopen : IsOpen {t : K | z.val.valuation t < z.val.valuation 1} := by
        have hc : Valuation.IsContinuous z.val.valuation :=
          (ValuationSpectrum.isContinuous_def z.val).mp ((mem_spa_iff _ _).mp z.property).1
        exact (Valuation.isContinuous_iff_forall_ne_zero z.val.valuation).mp hc
          (1 : K) (by rw [map_one]; exact one_ne_zero)
      have h0mem : (0 : K) ∈ {t : K | z.val.valuation t < z.val.valuation 1} := by
        change z.val.valuation 0 < z.val.valuation 1
        rw [map_zero, map_one]
        exact zero_lt_one
      have htend : Filter.Tendsto (fun n : ℕ => (b / a) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hba_lt
      have hev := htend.eventually (hopen.mem_nhds h0mem)
      obtain ⟨n, hn⟩ := hev.exists_forall_of_atTop
      have hn1 : z.val.valuation ((b / a) ^ (n + 1)) < 1 := by
        have h' := hn (n + 1) (Nat.le_succ n)
        change z.val.valuation ((b / a) ^ (n + 1)) < z.val.valuation 1 at h'
        rwa [map_one] at h'
      have hba_ge : 1 ≤ z.val.valuation (b / a) := by
        have hza : z.val.valuation a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
        rw [map_div₀, one_le_div₀ (pos_iff_ne_zero.mpr hza)]
        exact hle
      have hpow_ge : 1 ≤ z.val.valuation ((b / a) ^ (n + 1)) := by
        rw [map_pow]
        exact one_le_pow₀ hba_ge
      exact not_lt_of_ge hpow_ge hn1
    · intro hle
      have hdiv : a / b ∈ (Analytification.base K).plus := by
        rw [Analytification.base_plus, Valuation.mem_integer_iff, map_div₀]
        exact div_le_one_of_le₀ hle zero_le
      have hle1 : z.val.valuation (a / b) ≤ 1 := by
        have h1 := ((mem_spa_iff _ _).mp z.property).2 (a / b) hdiv
        rwa [← ValuationSpectrum.valuation_le_iff, map_one] at h1
      rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr hzb)] at hle1

/-- The ground adic space `Spa(K, 𝒪[K])` has a unique point. -/
@[instance_reducible] def groundUnique : Unique (Analytification.ground K).space.obj :=
  let e : (Analytification.ground K).space.obj ≃ₜ spa (Analytification.base K).plus :=
    AdicSpace.ofPairHomeomorph (Analytification.base K) (Analytification.ground K).sheaf
  haveI : Subsingleton (spa (Analytification.base K).plus) := spa_base_subsingleton K
  haveI : Subsingleton (Analytification.ground K).space.obj := e.injective.subsingleton
  uniqueOfSubsingleton (e.symm (groundSpaPoint K))

/-- The unique point of `(Analytification.ground K).space`. -/
def groundPt : (Analytification.ground K).space.obj :=
  (groundUnique K).default

/-- Canonical ring isomorphism `𝒪[c.C] ≃+* adicPlus.obj (op (Analytification.ground c.C).space)`
realized by `Specialization.groundScalars c.C`. -/
def groundPlusEquiv {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    𝒪[c.C] ≃+* adicPlus.obj (op (Analytification.ground c.C).space) := by
  let B := Analytification.ground c.C
  let Cg := TiltedCech.groundChart c.C
  let T := Cg.sheaf.exists_compatible_isSheaf.choose
  have hT : T.ringOfDefinition ≤ Cg.pair.plus := Cg.sheaf.exists_compatible_isSheaf.choose_spec.1
  let eIso := AdicSpace.ofPairIsoOfPresentation Cg.pair Cg.sheaf T hT
  have hcoord : ∀ x : 𝒪[c.C],
      (chartFunctions Cg).hom
        (show B.space.obj.plusSubring ⊤ from Specialization.groundScalars c.C x).val = x.val :=
    TiltedCech.groundCoordinate_eq_val c
  have hmem : ∀ y : B.space.obj.plusSubring ⊤,
      (chartFunctions Cg).hom y.val ∈ 𝒪[c.C] := by
    intro y
    rw [← Analytification.base_plus]
    have := Cg.pair.isRingOfIntegralElements.isIntegrallyClosedIn
    let x : Cg.R := (chartFunctions Cg).hom y.val
    let topIso := presentationLimitPreAdicSpaceTopIso T Cg.pair.plus
      Cg.pair.isRingOfIntegralElements.isPowerBounded_of_mem hT
    have hx_eq : presentationLimitAppTop T Cg.pair.plus
        Cg.pair.isRingOfIntegralElements.isPowerBounded_of_mem hT eIso.hom.hom x = y.val := by
      apply (chartFunctions Cg).commRingCatIsoToRingEquiv.injective
      exact chartFunctions_presentationLimitAppTop Cg x
    have hx_top : topIso.hom.val (eIso.inv.hom.appTop y.val) = x := by
      rw [← hx_eq, presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply]
      have hid : eIso.inv.hom.appTop (eIso.hom.hom.appTop (topIso.inv.val x)) = topIso.inv.val x := by
        rw [← RingHom.comp_apply, ← PreAdicSpace.Hom.appTop_comp]
        have he : eIso.inv.hom ≫ eIso.hom.hom = 𝟙 _ := congrArg (fun m => m.hom) eIso.inv_hom_id
        rw [he, PreAdicSpace.Hom.appTop_id, RingHom.id_apply]
      rw [hid]
      exact ConcreteCategory.congr_hom topIso.inv_hom_id x
    show x ∈ Cg.pair.plus
    rw [← hx_top]
    exact presentationLimitPreAdicSpaceTopIso_hom_mem T Cg.pair.plus
      Cg.pair.isRingOfIntegralElements.isPowerBounded_of_mem hT
      Cg.pair.isRingOfIntegralElements.isOpen (eIso.inv.hom.appTop_mem_plusSubring y.property)
  refine RingEquiv.ofBijective (Specialization.groundScalars c.C) ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    apply Subtype.ext
    rw [← hcoord x₁, ← hcoord x₂, hx]
  · intro y
    let a : 𝒪[c.C] := ⟨(chartFunctions Cg).hom y.val, hmem y⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    have hinj : Function.Injective (chartFunctions Cg).hom :=
      (chartFunctions Cg).commRingCatIsoToRingEquiv.injective
    exact hinj (hcoord a)

theorem groundPlusEquiv_apply {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) (x : 𝒪[c.C]) :
    groundPlusEquiv c x = Specialization.groundScalars c.C x := by rfl

theorem groundPlusEquiv_symm_val {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (y : adicPlus.obj (op (Analytification.ground c.C).space)) :
    ((groundPlusEquiv c).symm y).val =
      (chartFunctions (TiltedCech.groundChart c.C)).hom
        (show (Analytification.ground c.C).space.obj.plusSubring ⊤ from y).val := by
  have h := TiltedCech.groundCoordinate_eq_val c ((groundPlusEquiv c).symm y)
  unfold TiltedCech.groundCoordinate at h
  rw [← groundPlusEquiv_apply c, RingEquiv.apply_symm_apply] at h
  exact h.symm

end GroundGeometry

/-! ## Section 2: Unique lifting at geometric points and triviality of `ProEtaleSite` -/

section GeometricPointSite

private theorem vle_congr_of_sub_mem_supp {A : Type*} [CommRing A] (v : Spv A)
    {a a' b b' : A} (ha : a - a' ∈ v.supp) (hb : b - b' ∈ v.supp) :
    v.toValuativeRel.vle a b ↔ v.toValuativeRel.vle a' b' := by
  have heq : ∀ {x y : A}, x - y ∈ v.supp → v.valuation x = v.valuation y := by
    intro x y hxy
    have h0 : v.valuation (x - y) = 0 := by
      have hle := (ValuationSpectrum.mem_supp_iff v (x - y)).mp hxy
      rw [← ValuationSpectrum.valuation_le_iff, map_zero] at hle
      exact le_antisymm hle zero_le
    have hle1 : v.valuation x ≤ v.valuation y := by
      have : x = (x - y) + y := by ring
      rw [this]
      calc v.valuation ((x - y) + y) ≤ max (v.valuation (x - y)) (v.valuation y) :=
            v.valuation.map_add _ _
        _ = v.valuation y := by rw [h0, max_eq_right zero_le]
    have hle2 : v.valuation y ≤ v.valuation x := by
      have : y = x - (x - y) := by ring
      rw [this]
      calc v.valuation (x - (x - y)) ≤ max (v.valuation x) (v.valuation (x - y)) :=
            v.valuation.map_sub _ _
        _ = v.valuation x := by rw [h0, max_eq_left zero_le]
    exact le_antisymm hle1 hle2
  rw [← ValuationSpectrum.valuation_le_iff, ← ValuationSpectrum.valuation_le_iff,
    heq ha, heq hb]

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A]
  {S_X : Pair A}

/-- Stage-level unique lifting at a geometric point `Q : AnalyticEtale X` whose carrier is `Y`
and whose induced ring map `A →+* c.C` is surjective. -/
theorem stage_existsUnique_lift
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom)
    (W : AnalyticEtale (AdicSpace.ofPair S_X hS_X)) (w : W.obj.left.obj)
    (hw : W.π.hom.base w = Q.π.hom.base (eQ.inv.hom.base (groundPt c.C))) :
    ∃! t : Q ⟶ W, t.hom.left.hom.base (eQ.inv.hom.base (groundPt c.C)) = w := by
  let X := AdicSpace.ofPair S_X hS_X
  let Y := (Analytification.ground c.C).space
  let x₀ : Y.obj := groundPt c.C
  have : Unique Y.obj := groundUnique c.C
  have hsubSpa : Subsingleton (spa (Analytification.ground c.C).pair.plus) :=
    spa_base_subsingleton c.C
  let F := (W.etale.exists_affinoid_factorization w).some
  have : PreAdicSpace.IsOpenImmersion F.i.hom := F.isOpenImmersion_i
  have : PreAdicSpace.IsOpenImmersion F.j.hom := F.isOpenImmersion_j
  have : PreAdicSpace.IsOpenImmersion F.u.hom := F.isOpenImmersion_u
  let d := F.data
  obtain ⟨u₀, hu₀⟩ := F.mem
  have hrange_i : Set.range (eQ.inv ≫ Q.π).hom.base ⊆ Set.range F.i.hom.base := by
    rintro _ ⟨y, rfl⟩
    have hy : y = x₀ := Subsingleton.elim y x₀
    subst hy
    refine ⟨(comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom).hom.base
      (F.j.hom.base u₀), ?_⟩
    have hfac := congrArg (fun m : F.U ⟶ X => m.hom.base u₀) F.fac
    change W.π.hom.base (F.u.hom.base u₀) = _ at hfac
    rw [hu₀, hw] at hfac
    exact hfac.symm
  let q' : Y ⟶ AdicSpace.ofPair d.targetPair d.isSheafyTarget :=
    AdicSpace.liftOfIsOpenImmersion F.i (eQ.inv ≫ Q.π) hrange_i
  have hq'_fac : q' ≫ F.i = eQ.inv ≫ Q.π :=
    AdicSpace.liftOfIsOpenImmersion_fac F.i (eQ.inv ≫ Q.π) hrange_i
  let χ : Pair.Hom d.targetPair (Analytification.base c.C) :=
    AdicSpace.ofPairHomEquiv d.isSheafyTarget (Analytification.ground c.C).sheaf q'
  have hχ_surj : Function.Surjective χ.toRingHom := by
    let φi : Pair.Hom S_X d.targetPair :=
      AdicSpace.ofPairHomEquiv hS_X d.isSheafyTarget F.i
    have hcomp : χ.comp φi =
        AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf (eQ.inv ≫ Q.π) := by
      have h := AdicSpace.ofPairHomEquiv_comp hS_X d.isSheafyTarget
        (Analytification.ground c.C).sheaf q' F.i
      erw [hq'_fac] at h
      exact h.symm
    have hring : χ.toRingHom.comp φi.toRingHom =
        (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
          (eQ.inv ≫ Q.π)).toRingHom := by
      rw [← Pair.Hom.toRingHom_comp, hcomp]
    rw [← hring] at hsurj
    exact Function.Surjective.of_comp hsurj
  let v : spa d.sourcePair.plus :=
    AdicSpace.ofPairHomeomorph d.sourcePair d.isSheafySource (F.j.hom.base u₀)
  have hv_map : d.pairHom.spaComap v = χ.spaComap (groundSpaPoint c.C) := by
    have hbase : (comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom).hom.base
        (F.j.hom.base u₀) = q'.hom.base x₀ := by
      apply F.i.hom.isOpenEmbedding.injective
      have h1 := congrArg (fun m : F.U ⟶ X => m.hom.base u₀) F.fac
      have h2 := congrArg (fun m : Y ⟶ X => m.hom.base x₀) hq'_fac
      change W.π.hom.base (F.u.hom.base u₀) = _ at h1
      rw [hu₀, hw] at h1
      exact h1.symm.trans h2.symm
    have hq'_comap : comapOfPair d.isSheafyTarget (Analytification.ground c.C).sheaf χ = q' :=
      AdicSpace.comapOfPair_ofPairHomEquiv d.isSheafyTarget (Analytification.ground c.C).sheaf q'
    have hpts : AdicSpace.ofPairHomeomorph d.targetPair d.isSheafyTarget (q'.hom.base x₀) =
        χ.spaComap (groundSpaPoint c.C) := by
      conv_lhs => rw [← hq'_comap]
      erw [AdicSpace.ofPairHomeomorph_comapOfPair_apply d.isSheafyTarget
        (Analytification.ground c.C).sheaf χ x₀]
      congr 1
      exact Subsingleton.elim _ _
    rw [← hpts, ← hbase]
    exact (AdicSpace.ofPairHomeomorph_comapOfPair_apply d.isSheafyTarget d.isSheafySource
      d.pairHom (F.j.hom.base u₀)).symm
  let P_src : Ideal d.Source := v.val.supp
  have : P_src.IsPrime := inferInstance
  have hP_comap : Ideal.comap d.pairHom.toRingHom P_src = RingHom.ker χ.toRingHom := by
    have hsupp := congrArg (fun z : spa d.targetPair.plus => z.val.supp) hv_map
    rw [Pair.Hom.spaComap_val, Pair.Hom.spaComap_val] at hsupp
    have hcomap_eq : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (g : R₁ →+* R₂) (u : Spv R₂),
        (ValuationSpectrum.comap g u).supp = Ideal.comap g u.supp := by
      intro R₁ R₂ _ _ g u
      ext r
      rw [ValuationSpectrum.mem_supp_iff, Ideal.mem_comap, ValuationSpectrum.mem_supp_iff,
        ValuationSpectrum.comap_vle, map_zero]
    rw [hcomap_eq, hcomap_eq] at hsupp
    have h0 : (groundSpaPoint c.C).val.supp = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [ValuationSpectrum.mem_supp_iff, groundSpaPoint,
        ValuationSpectrum.vle_ofValuation, map_zero, nonpos_iff_eq_zero,
        Valuation.zero_iff] at ha
      exact Ideal.mem_bot.mpr ha
    rw [h0, ← RingHom.ker_eq_comap_bot] at hsupp
    exact hsupp
  let e_tgt : (d.Target ⧸ RingHom.ker χ.toRingHom) ≃+* c.C :=
    RingHom.quotientKerEquivOfSurjective hχ_surj
  let ι_quot : c.C →+* (d.Source ⧸ P_src) :=
    (Ideal.quotientMap P_src d.pairHom.toRingHom (le_of_eq hP_comap.symm)).comp e_tgt.symm.toRingHom
  let : Algebra c.C (d.Source ⧸ P_src) := ι_quot.toAlgebra
  have : Module.Finite c.C (d.Source ⧸ P_src) := by
    let := d.pairHom.toRingHom.toAlgebra
    have : Module.Finite d.Target d.Source :=
      RingHom.finite_algebraMap.mp d.isFiniteEtale.finite
    have : Module.Finite d.Target (d.Source ⧸ P_src) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ d.Target P_src).toLinearMap
        Ideal.Quotient.mk_surjective
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := d.Target) (M := d.Source ⧸ P_src)
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span d.Target (S : Set (d.Source ⧸ P_src)) :=
      hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun s hs => Submodule.subset_span hs) (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun r x _ hx => ?_) hz
    have hsmul : r • x = χ.toRingHom r • x := by
      change Ideal.Quotient.mk P_src (d.pairHom.toRingHom r) * x = ι_quot (χ.toRingHom r) * x
      congr 1
      dsimp only [ι_quot]
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have he : e_tgt.symm (χ.toRingHom r) = Ideal.Quotient.mk (RingHom.ker χ.toRingHom) r := by
        apply e_tgt.injective
        rw [RingEquiv.apply_symm_apply]
        rfl
      rw [he]
      rfl
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx
  have hι_bij : Function.Bijective ι_quot :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := c.C) (K := d.Source ⧸ P_src)
  let e_src : c.C ≃+* (d.Source ⧸ P_src) := RingEquiv.ofBijective ι_quot hι_bij
  let ψ : d.Source →+* c.C := e_src.symm.toRingHom.comp (Ideal.Quotient.mk P_src)
  have hψ_comp : ψ.comp d.pairHom.toRingHom = χ.toRingHom := by
    apply RingHom.ext
    intro r
    apply e_src.injective
    dsimp only [ψ]
    rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]
    change Ideal.Quotient.mk P_src (d.pairHom.toRingHom r) = ι_quot (χ.toRingHom r)
    dsimp only [ι_quot]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have he : e_tgt.symm (χ.toRingHom r) = Ideal.Quotient.mk (RingHom.ker χ.toRingHom) r := by
      apply e_tgt.injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [he]
    rfl
  have hψ_ker : RingHom.ker ψ = P_src := by
    ext x
    rw [RingHom.mem_ker]
    dsimp only [ψ]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff _ e_src.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨ψ', hψ'_eq⟩ := d.isFiniteEtale.exists_hom χ ψ hψ_comp
  have hψ'_comp : ψ'.comp d.pairHom = χ := Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp, hψ'_eq, hψ_comp])
  have hψ'_spa : ψ'.spaComap (groundSpaPoint c.C) = v := by
    apply Subtype.ext
    apply ValuationSpectrum.ext'
    intro a b
    obtain ⟨a₀, ha₀⟩ := hχ_surj (ψ a)
    obtain ⟨b₀, hb₀⟩ := hχ_surj (ψ b)
    have ha_sub : a - d.pairHom.toRingHom a₀ ∈ P_src := by
      rw [← hψ_ker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hψ_comp, ha₀, sub_self]
    have hb_sub : b - d.pairHom.toRingHom b₀ ∈ P_src := by
      rw [← hψ_ker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hψ_comp, hb₀, sub_self]
    have hv_eq := vle_congr_of_sub_mem_supp v.val ha_sub hb_sub
    rw [Pair.Hom.spaComap_val, ValuationSpectrum.comap_vle, hv_eq, hψ'_eq, ← ha₀, ← hb₀]
    have hsp := congrArg (fun z : spa d.targetPair.plus => z.val.toValuativeRel.vle a₀ b₀) hv_map
    rw [Pair.Hom.spaComap_val, Pair.Hom.spaComap_val, ValuationSpectrum.comap_vle,
      ValuationSpectrum.comap_vle] at hsp
    exact Iff.of_eq hsp.symm
  let k : Y ⟶ AdicSpace.ofPair d.sourcePair d.isSheafySource :=
    comapOfPair d.isSheafySource (Analytification.ground c.C).sheaf ψ'
  have hk_pt : k.hom.base x₀ = F.j.hom.base u₀ := by
    apply (AdicSpace.ofPairHomeomorph d.sourcePair d.isSheafySource).injective
    erw [AdicSpace.ofPairHomeomorph_comapOfPair_apply d.isSheafySource
      (Analytification.ground c.C).sheaf ψ' x₀]
    have h1 : AdicSpace.ofPairHomeomorph (Analytification.ground c.C).pair
        (Analytification.ground c.C).sheaf x₀ = groundSpaPoint c.C := Subsingleton.elim _ _
    rw [h1]
    exact hψ'_spa
  have hrange_j : Set.range k.hom.base ⊆ Set.range F.j.hom.base := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x₀, hk_pt]
    exact ⟨u₀, rfl⟩
  let l : Y ⟶ F.U := AdicSpace.liftOfIsOpenImmersion F.j k hrange_j
  have hl_fac : l ≫ F.j = k := AdicSpace.liftOfIsOpenImmersion_fac F.j k hrange_j
  have hl_pt : l.hom.base x₀ = u₀ := by
    apply F.j.hom.isOpenEmbedding.injective
    have h := congrArg (fun m : Y ⟶ AdicSpace.ofPair d.sourcePair d.isSheafySource =>
      m.hom.base x₀) hl_fac
    exact h.trans hk_pt
  let tAdic : Q.obj.left ⟶ W.obj.left := eQ.hom ≫ l ≫ F.u
  have ht_over : tAdic ≫ W.π = Q.π := by
    have hk_comp : k ≫ comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom = q' := by
      dsimp only [k]
      erw [← comapOfPair_comp d.isSheafyTarget d.isSheafySource
        (Analytification.ground c.C).sheaf d.pairHom ψ', hψ'_comp]
      exact AdicSpace.comapOfPair_ofPairHomEquiv d.isSheafyTarget
        (Analytification.ground c.C).sheaf q'
    have h1 : (eQ.hom ≫ l ≫ F.u) ≫ W.π =
        eQ.hom ≫ (l ≫ F.j) ≫
          comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom ≫ F.i := by
      simp only [Category.assoc]
      congr 2
      exact F.fac
    have h2 : eQ.hom ≫ (l ≫ F.j) ≫
          comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom ≫ F.i =
        eQ.hom ≫ q' ≫ F.i := by
      rw [hl_fac, ← Category.assoc k, hk_comp]
    have h3 : eQ.hom ≫ q' ≫ F.i = Q.π := by
      rw [hq'_fac]
      exact eQ.hom_inv_id_assoc Q.π
    exact h1.trans (h2.trans h3)
  let t : Q ⟶ W := AnalyticEtale.homMk tAdic ht_over
  refine ⟨t, ?_, ?_⟩
  · change F.u.hom.base (l.hom.base (eQ.hom.hom.base (eQ.inv.hom.base x₀))) = w
    have he : eQ.hom.hom.base (eQ.inv.hom.base x₀) = x₀ := Subsingleton.elim _ _
    rw [he, hl_pt, hu₀]
  · intro t' ht'
    apply (AnalyticEtale.toAdic X).map_injective
    have hrange_u : Set.range (eQ.inv ≫ t'.hom.left).hom.base ⊆ Set.range F.u.hom.base := by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y x₀]
      exact ⟨u₀, hu₀.trans ht'.symm⟩
    let l' : Y ⟶ F.U := AdicSpace.liftOfIsOpenImmersion F.u (eQ.inv ≫ t'.hom.left) hrange_u
    have hl'_fac : l' ≫ F.u = eQ.inv ≫ t'.hom.left :=
      AdicSpace.liftOfIsOpenImmersion_fac F.u (eQ.inv ≫ t'.hom.left) hrange_u
    have hl'_pt : l'.hom.base x₀ = u₀ := by
      apply F.u.hom.isOpenEmbedding.injective
      have h := congrArg (fun m : Y ⟶ W.obj.left => m.hom.base x₀) hl'_fac
      exact h.trans (ht'.trans hu₀.symm)
    let k' : Y ⟶ AdicSpace.ofPair d.sourcePair d.isSheafySource := l' ≫ F.j
    let ψ'' : Pair.Hom d.sourcePair (Analytification.base c.C) :=
      AdicSpace.ofPairHomEquiv d.isSheafySource (Analytification.ground c.C).sheaf k'
    have hψ''_comp : ψ''.comp d.pairHom = χ := by
      have hcomp_sp : k' ≫ comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom = q' := by
        apply (cancel_mono F.i).mp
        have h1 : (k' ≫ comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom) ≫ F.i =
            l' ≫ F.u ≫ W.π := by
          dsimp only [k']
          rw [Category.assoc, Category.assoc, F.fac]
        have h2 : l' ≫ F.u ≫ W.π = (eQ.inv ≫ t'.hom.left) ≫ W.π := by
          rw [← Category.assoc l' F.u W.π, hl'_fac]
          rfl
        have h3 : (eQ.inv ≫ t'.hom.left) ≫ W.π = q' ≫ F.i :=
          (Category.assoc eQ.inv t'.hom.left W.π).trans
            ((congrArg (eQ.inv ≫ ·) t'.hom.w).trans hq'_fac.symm)
        exact h1.trans (h2.trans h3)
      have h := AdicSpace.ofPairHomEquiv_comp d.isSheafyTarget d.isSheafySource
        (Analytification.ground c.C).sheaf k'
        (comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom)
      erw [hcomp_sp, AdicSpace.ofPairHomEquiv_comapOfPair] at h
      exact h.symm
    have hψ''_spa : ψ''.spaComap (groundSpaPoint c.C) = v := by
      have hk'_eq : comapOfPair d.isSheafySource (Analytification.ground c.C).sheaf ψ'' = k' :=
        AdicSpace.comapOfPair_ofPairHomEquiv _ _ k'
      have h1 := AdicSpace.ofPairHomeomorph_comapOfPair_apply d.isSheafySource
        (Analytification.ground c.C).sheaf ψ'' x₀
      rw [hk'_eq] at h1
      have h2 : AdicSpace.ofPairHomeomorph (Analytification.ground c.C).pair
          (Analytification.ground c.C).sheaf x₀ = groundSpaPoint c.C := Subsingleton.elim _ _
      rw [h2] at h1
      exact h1.symm.trans (congrArg (AdicSpace.ofPairHomeomorph d.sourcePair d.isSheafySource)
        (congrArg F.j.hom.base hl'_pt))
    have hψ''_ker : RingHom.ker ψ''.toRingHom = P_src := by
      have hsupp := congrArg (fun z : spa d.sourcePair.plus => z.val.supp) hψ''_spa
      rw [Pair.Hom.spaComap_val] at hsupp
      have hcomap_eq : (ValuationSpectrum.comap ψ''.toRingHom (groundSpaPoint c.C).val).supp =
          Ideal.comap ψ''.toRingHom (groundSpaPoint c.C).val.supp := by
        ext r
        rw [ValuationSpectrum.mem_supp_iff, Ideal.mem_comap, ValuationSpectrum.mem_supp_iff,
          ValuationSpectrum.comap_vle, map_zero]
      rw [hcomap_eq] at hsupp
      have h0 : (groundSpaPoint c.C).val.supp = ⊥ := by
        rw [eq_bot_iff]
        intro a ha
        rw [ValuationSpectrum.mem_supp_iff, groundSpaPoint,
          ValuationSpectrum.vle_ofValuation, map_zero, nonpos_iff_eq_zero,
          Valuation.zero_iff] at ha
        exact Ideal.mem_bot.mpr ha
      rw [h0, ← RingHom.ker_eq_comap_bot] at hsupp
      exact hsupp
    have hψ''_eq : ψ'' = ψ' := by
      apply Pair.Hom.ext
      apply RingHom.ext
      intro a
      obtain ⟨a₀, ha₀⟩ := hχ_surj (ψ a)
      have hsub : a - d.pairHom.toRingHom a₀ ∈ P_src := by
        rw [← hψ_ker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hψ_comp, ha₀, sub_self]
      have hsub'' : ψ''.toRingHom (a - d.pairHom.toRingHom a₀) = 0 := by
        rw [← RingHom.mem_ker, hψ''_ker]
        exact hsub
      rw [map_sub, sub_eq_zero] at hsub''
      have hc1 : ψ''.toRingHom (d.pairHom.toRingHom a₀) = χ.toRingHom a₀ := by
        have hc0 := congrArg (fun f : Pair.Hom d.targetPair (Analytification.base c.C) => f.toRingHom a₀) hψ''_comp
        simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply] using hc0
      rw [hsub'', hc1, ha₀, hψ'_eq]
    have hl'_eq : l' = l := by
      apply (cancel_mono F.j).mp
      rw [hl_fac]
      change k' = k
      rw [← AdicSpace.comapOfPair_ofPairHomEquiv d.isSheafySource (Analytification.ground c.C).sheaf k']
      change comapOfPair d.isSheafySource (Analytification.ground c.C).sheaf ψ'' = k
      rw [hψ''_eq]
    change t'.hom.left = eQ.hom ≫ l ≫ F.u
    rw [← hl'_eq, hl'_fac]
    exact (eQ.hom_inv_id_assoc t'.hom.left).symm

private theorem pro_existsUnique_lift
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom)
    (V : (ProEtale.objects (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).FullSubcategory)
    (U : (ProEtale.objects (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).FullSubcategory)
    (f : V ⟶ U)
    (u : (ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q ⟶ U)
    (x : (ProEtale.proPoints (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj V)
    (hx : (ProEtale.proPoints (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).map f x =
      (ProEtale.proPoints (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).map u
        ((forget TopCat).map ((Pro.extendConst
          (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX).space).inv.app Q)
          (eQ.inv.hom.base (groundPt c.C)))) :
    ∃ v : (ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q ⟶ V,
      v ≫ f = u := by
  let X := AdicSpace.ofPair S_X hS_X
  let x₀ := groundPt c.C
  let S := ProEtale.analyticData X hX
  let : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hX
  let eν : ProEtale.ν S ⋙ ProEtale.proPoints S ≅ ProEtale.points S :=
    Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)
  let pQ : (ProEtale.proPoints S).obj ((ProEtale.ν S).obj Q) :=
    eν.inv.app Q (eQ.inv.hom.base x₀)
  have hstage : ∀ (W : AnalyticEtale X) (w : W.obj.left.obj),
      W.π.hom.base w = Q.π.hom.base (eQ.inv.hom.base x₀) →
      ∃! t : Q ⟶ W, t.hom.left.hom.base (eQ.inv.hom.base x₀) = w :=
    stage_existsUnique_lift c hS_X Q eQ hsurj
  have hlift : ∀ (Z : (ProEtale.objects S).FullSubcategory) (z : (ProEtale.proPoints S).obj Z),
      (ProEtale.proPoints S).map
          ((IsTerminal.isTerminalObj (ProEtale.ν S) _ (AnalyticEtale.baseIsTerminal hX)).from Z) z =
        (ProEtale.proPoints S).map
          ((IsTerminal.isTerminalObj (ProEtale.ν S) _ (AnalyticEtale.baseIsTerminal hX)).from
            ((ProEtale.ν S).obj Q)) pQ →
      ∃! v : (ProEtale.ν S).obj Q ⟶ Z, (ProEtale.proPoints S).map v pQ = z := by
    intro Z z hz
    obtain ⟨I, _, _, D, _, ⟨eZ⟩⟩ := Z.property
    let cSp : Cone (D ⋙ S.space) := Pro.stageCone D S.space
    let hcSp : IsLimit cSp := Pro.stageLimit D S.space
    let z₀ : (forget TopCat).obj ((Pro.extend S.space).obj (Pro.ofDiagram D)) :=
      (forget TopCat).map ((Pro.extend S.space).map eZ.hom) z
    let zPt (i : I) : (D.obj i).obj.left.obj :=
      (forget TopCat).map (cSp.π.app i) z₀
    have hz_nat : ∀ {i j : I} (α : i ⟶ j), (D.map α).hom.left.hom.base (zPt i) = zPt j := by
      intro i j α
      exact congrArg (fun m => (forget TopCat).map m z₀) (cSp.w α)
    have hsp_π (i : I) : (Pro.extend S.space).map (eZ.hom ≫ Pro.π D i) ≫
        (Pro.extendConst S.space).hom.app (D.obj i) =
        (Pro.extend S.space).map eZ.hom ≫ cSp.π.app i := by
      rw [Functor.map_comp, Category.assoc]
      rfl
    have hz_over : ∀ i : I, (D.obj i).π.hom.base (zPt i) = Q.π.hom.base (eQ.inv.hom.base x₀) := by
      intro i
      let t_top := AnalyticEtale.baseIsTerminal hX
      let π_i : Z.obj ⟶ (constPro (AnalyticEtale X)).obj (D.obj i) := eZ.hom ≫ Pro.π D i
      have hπ_top : π_i ≫ (constPro (AnalyticEtale X)).map (t_top.from (D.obj i)) =
          ((IsTerminal.isTerminalObj (ProEtale.ν S) _ t_top).from Z).hom :=
        (IsTerminal.isTerminalObj (constPro (AnalyticEtale X)) _ t_top).hom_ext _ _
      have hq_top : ((IsTerminal.isTerminalObj (ProEtale.ν S) _ t_top).from ((ProEtale.ν S).obj Q)).hom =
          (constPro (AnalyticEtale X)).map (t_top.from Q) :=
        (IsTerminal.isTerminalObj (constPro (AnalyticEtale X)) _ t_top).hom_ext _ _
      have h1 : eν.hom.app (AnalyticEtale.base hX)
          ((ProEtale.proPoints S).map
            ((IsTerminal.isTerminalObj (ProEtale.ν S) _ t_top).from Z) z) =
          (D.obj i).π.hom.base (zPt i) := by
        have hcomp : (Pro.extend S.space).map
            ((IsTerminal.isTerminalObj (ProEtale.ν S) _ t_top).from Z).hom ≫
            (Pro.extendConst S.space).hom.app (AnalyticEtale.base hX) =
            (Pro.extend S.space).map eZ.hom ≫ cSp.π.app i ≫ S.space.map (t_top.from (D.obj i)) := by
          erw [← hπ_top, Functor.map_comp, Category.assoc]
          have hnat := (Pro.extendConst S.space).hom.naturality (t_top.from (D.obj i))
          change (Pro.extend S.space).map π_i ≫
              (Pro.extend S.space).map ((constPro (AnalyticEtale X)).map (t_top.from (D.obj i))) ≫
              (Pro.extendConst S.space).hom.app (AnalyticEtale.base hX) = _
          erw [hnat, ← Category.assoc, hsp_π i, Category.assoc]
        have happ := ConcreteCategory.congr_hom ((forget TopCat).congr_map hcomp) z
        refine happ.trans ?_
        have hw : (t_top.from (D.obj i)).hom.left = (D.obj i).π := by
          have h : (t_top.from (D.obj i)).hom.left ≫ 𝟙 X = (D.obj i).π := (t_top.from (D.obj i)).hom.w
          exact (Category.comp_id _).symm.trans h
        exact congrArg (fun m : (D.obj i).obj.left ⟶ X => m.hom.base (zPt i)) hw
      have h2 : eν.hom.app (AnalyticEtale.base hX)
          ((ProEtale.proPoints S).map
            ((IsTerminal.isTerminalObj (ProEtale.ν S) _ t_top).from ((ProEtale.ν S).obj Q)) pQ) =
          Q.π.hom.base (eQ.inv.hom.base x₀) := by
        have hcomp : (Pro.extend S.space).map
            ((IsTerminal.isTerminalObj (ProEtale.ν S) _ t_top).from ((ProEtale.ν S).obj Q)).hom ≫
            (Pro.extendConst S.space).hom.app (AnalyticEtale.base hX) =
            (Pro.extendConst S.space).hom.app Q ≫ S.space.map (t_top.from Q) := by
          rw [hq_top]
          exact (Pro.extendConst S.space).hom.naturality (t_top.from Q)
        have happ := ConcreteCategory.congr_hom ((forget TopCat).congr_map hcomp) pQ
        refine happ.trans ?_
        change (S.space.map (t_top.from Q)) (eν.hom.app Q (eν.inv.app Q (eQ.inv.hom.base x₀))) = _
        have hid := ConcreteCategory.congr_hom (eν.inv_hom_id_app Q) (eQ.inv.hom.base x₀)
        change eν.hom.app Q (eν.inv.app Q (eQ.inv.hom.base x₀)) = eQ.inv.hom.base x₀ at hid
        rw [hid]
        have hw : (t_top.from Q).hom.left = Q.π := by
          have h : (t_top.from Q).hom.left ≫ 𝟙 X = Q.π := (t_top.from Q).hom.w
          exact (Category.comp_id _).symm.trans h
        exact congrArg (fun m : Q.obj.left ⟶ X => m.hom.base (eQ.inv.hom.base x₀)) hw
      rw [← h1, hz, h2]
    let t_i (i : I) : Q ⟶ D.obj i := (hstage (D.obj i) (zPt i) (hz_over i)).choose
    have ht_pt (i : I) : (t_i i).hom.left.hom.base (eQ.inv.hom.base x₀) = zPt i :=
      (hstage (D.obj i) (zPt i) (hz_over i)).choose_spec.1
    have ht_nat : ∀ {i j : I} (α : i ⟶ j), t_i i ≫ D.map α = t_i j := by
      intro i j α
      apply (hstage (D.obj j) (zPt j) (hz_over j)).choose_spec.2
      change (D.map α).hom.left.hom.base ((t_i i).hom.left.hom.base (eQ.inv.hom.base x₀)) = zPt j
      rw [ht_pt i, hz_nat α]
    let cInd : Cocone (D.op ⋙ Ind.yoneda) :=
      { pt := Ind.yoneda.obj (op Q)
        ι :=
          { app := fun i => Ind.yoneda.map (t_i i.unop).op
            naturality := fun i j α => by
              change Ind.yoneda.map (D.map α.unop).op ≫ Ind.yoneda.map (t_i j.unop).op =
                Ind.yoneda.map (t_i i.unop).op ≫ 𝟙 _
              rw [Category.comp_id, ← Functor.map_comp, ← op_comp, ht_nat α.unop] } }
    let vDiag : (constPro (AnalyticEtale X)).obj Q ⟶ Pro.ofDiagram D :=
      (colimit.desc (D.op ⋙ Ind.yoneda) cInd).op
    have hvDiag_π (i : I) : vDiag ≫ Pro.π D i = (constPro (AnalyticEtale X)).map (t_i i) := by
      apply Quiver.Hom.unop_inj
      exact colimit.ι_desc cInd (op i)
    let vHom : (constPro (AnalyticEtale X)).obj Q ⟶ Z.obj := vDiag ≫ eZ.inv
    let v : (ProEtale.ν S).obj Q ⟶ Z := ObjectProperty.homMk vHom
    have hv_pt : (ProEtale.proPoints S).map v pQ = z := by
      apply ((forget TopCat).mapIso ((Pro.extend S.space).mapIso eZ)).toEquiv.injective
      apply Concrete.isLimit_ext _ (isLimitOfPreserves (forget TopCat) hcSp)
      intro i
      have hcomp : (Pro.extend S.space).map vHom ≫
          (Pro.extend S.space).map eZ.hom ≫ cSp.π.app i =
          (Pro.extendConst S.space).hom.app Q ≫ S.space.map (t_i i) := by
        rw [← hsp_π i, ← Category.assoc, ← Functor.map_comp]
        have hv_π : vHom ≫ eZ.hom ≫ Pro.π D i = (constPro (AnalyticEtale X)).map (t_i i) := by
          dsimp only [vHom]
          rw [Category.assoc, Iso.inv_hom_id_assoc, hvDiag_π i]
        rw [hv_π]
        exact (Pro.extendConst S.space).hom.naturality (t_i i)
      have happ := congrArg (fun m => (forget TopCat).map m pQ) hcomp
      refine happ.trans ?_
      change (S.space.map (t_i i)) (eν.hom.app Q (eν.inv.app Q (eQ.inv.hom.base x₀))) = _
      have hid := ConcreteCategory.congr_hom (eν.inv_hom_id_app Q) (eQ.inv.hom.base x₀)
      change eν.hom.app Q (eν.inv.app Q _) = _ at hid
      rw [hid]
      exact ht_pt i
    refine ⟨v, hv_pt, ?_⟩
    intro v' hv'
    apply ObjectProperty.hom_ext
    apply (cancel_mono eZ.hom).mp
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro i
    have hproj : v'.hom ≫ eZ.hom ≫ Pro.π D i.unop =
        (constPro (AnalyticEtale X)).map (t_i i.unop) := by
      let r : Q ⟶ D.obj i.unop :=
        (constPro (AnalyticEtale X)).preimage (v'.hom ≫ eZ.hom ≫ Pro.π D i.unop)
      have hr_eq : (constPro (AnalyticEtale X)).map r = v'.hom ≫ eZ.hom ≫ Pro.π D i.unop :=
        (constPro (AnalyticEtale X)).map_preimage _
      rw [← hr_eq]
      congr 1
      apply (hstage (D.obj i.unop) (zPt i.unop) (hz_over i.unop)).choose_spec.2
      have hstep : (Pro.extend S.space).map ((constPro (AnalyticEtale X)).map r) ≫
          (Pro.extendConst S.space).hom.app (D.obj i.unop) =
        (Pro.extend S.space).map v'.hom ≫ (Pro.extend S.space).map eZ.hom ≫ cSp.π.app i.unop := by
        rw [hr_eq]
        erw [Functor.map_comp]
        rw [Category.assoc, hsp_π i.unop]
        rfl
      have hnat_r : (Pro.extend S.space).map ((constPro (AnalyticEtale X)).map r) ≫
          (Pro.extendConst S.space).hom.app (D.obj i.unop) =
        (Pro.extendConst S.space).hom.app Q ≫ S.space.map r :=
        (Pro.extendConst S.space).hom.naturality r
      have hcalc := congrArg (fun m => (forget TopCat).map m pQ) (hnat_r.symm.trans hstep)
      have hid := ConcreteCategory.congr_hom (eν.inv_hom_id_app Q) (eQ.inv.hom.base x₀)
      change eν.hom.app Q (eν.inv.app Q _) = _ at hid
      change r.hom.left.hom.base (eν.hom.app Q (eν.inv.app Q (eQ.inv.hom.base x₀))) =
        (forget TopCat).map ((Pro.extend S.space).map eZ.hom ≫ cSp.π.app i.unop)
          ((ProEtale.proPoints S).map v' pQ) at hcalc
      rw [hid, hv'] at hcalc
      exact hcalc
    have hv_proj : v.hom ≫ eZ.hom ≫ Pro.π D i.unop =
        (constPro (AnalyticEtale X)).map (t_i i.unop) := by
      change (vDiag ≫ eZ.inv) ≫ eZ.hom ≫ Pro.π D i.unop = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, hvDiag_π i.unop]
    change ((v'.hom ≫ eZ.hom) ≫ Pro.π D i.unop).unop = ((v.hom ≫ eZ.hom) ≫ Pro.π D i.unop).unop
    rw [Category.assoc, Category.assoc, hproj, hv_proj]
  let t_top := IsTerminal.isTerminalObj (ProEtale.ν S) _ (AnalyticEtale.baseIsTerminal hX)
  have hx_over : (ProEtale.proPoints S).map (t_top.from V) x =
      (ProEtale.proPoints S).map (t_top.from ((ProEtale.ν S).obj Q)) pQ := by
    have hf_top : f ≫ t_top.from U = t_top.from V := t_top.hom_ext _ _
    have hu_top : u ≫ t_top.from U = t_top.from ((ProEtale.ν S).obj Q) := t_top.hom_ext _ _
    rw [← hf_top, ← hu_top, Functor.map_comp, Functor.map_comp]
    exact congrArg ((ProEtale.proPoints S).map (t_top.from U)) hx
  have hu_over : (ProEtale.proPoints S).map (t_top.from U) ((ProEtale.proPoints S).map u pQ) =
      (ProEtale.proPoints S).map (t_top.from ((ProEtale.ν S).obj Q)) pQ := by
    have hu_top : u ≫ t_top.from U = t_top.from ((ProEtale.ν S).obj Q) := t_top.hom_ext _ _
    rw [← hu_top, Functor.map_comp]
    rfl
  obtain ⟨v, hv_pt, _⟩ := hlift V x hx_over
  obtain ⟨_, _, hu_uniq⟩ := hlift U ((ProEtale.proPoints S).map u pQ) hu_over
  refine ⟨v, ?_⟩
  have hv_comp : (ProEtale.proPoints S).map (v ≫ f) pQ = (ProEtale.proPoints S).map u pQ := by
    rw [Functor.map_comp]
    exact (congrArg ((ProEtale.proPoints S).map f) hv_pt).trans hx
  exact (hu_uniq (v ≫ f) hv_comp).trans (hu_uniq u rfl).symm

/-- Every covering sieve of `ProEtaleSite` contains every morphism from a geometric point `ν Q`. -/
theorem proEtale_point_sieve
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom) :
    ∀ (U : (ProEtale.objects (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).FullSubcategory)
      (R : Sieve U),
      R ∈ ProEtaleSite (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX) U →
      ∀ u : (ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q ⟶ U, R u := by
  let S := ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX
  let pQ : (ProEtale.proPoints S).obj ((ProEtale.ν S).obj Q) :=
    (forget TopCat).map ((Pro.extendConst S.space).inv.app Q) (eQ.inv.hom.base (groundPt c.C))
  intro U R hR
  induction hR with
  | of U T hT =>
    intro u
    obtain ⟨_, hsurjT⟩ := (ProEtale.mem_families (ProEtale.arrows S) (ProEtale.proPoints S)).mp hT
    obtain ⟨V, f, hfT, x, hx⟩ := hsurjT ((ProEtale.proPoints S).map u pQ)
    obtain ⟨v, hv⟩ := pro_existsUnique_lift c hS_X hX Q eQ hsurj V U f u x hx
    exact ⟨V, v, f, hfT, hv⟩
  | top U =>
    intro _
    trivial
  | pullback U R _ V f ih =>
    intro u
    exact ih (u ≫ f)
  | transitive U R₁ R₂ _ _ ih₁ ih₂ =>
    intro u
    have h1 := ih₂ (ih₁ u) (𝟙 ((ProEtale.ν S).obj Q))
    rw [Sieve.pullback_apply, Category.id_comp] at h1
    exact h1

end GeometricPointSite

/-! ## Section 3: Skyscraper sheafification isomorphism at a point -/

section SkyscraperSheafification

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (Q : C)

section

variable {D : Type 2} [Category.{1} D]

/-- Skyscraper presheaf at `Q` sending `U` to `∏_{u : Q ⟶ U} X`. -/
private def skyPresheaf (X : D) [∀ U : C, HasProduct (fun _ : Q ⟶ U => X)] : Cᵒᵖ ⥤ D where
  obj U := ∏ᶜ (fun _ : Q ⟶ U.unop => X)
  map f := Pi.lift (fun u => Pi.π (fun _ : Q ⟶ _ => X) (u ≫ f.unop))
  map_id U := by
    apply Pi.hom_ext
    intro u
    simp only [Pi.lift_comp_π, unop_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply Pi.hom_ext
    intro u
    simp only [Category.assoc, Pi.lift_comp_π, unop_comp]

private def skyProj (U : C) (v : Q ⟶ U) (X : D)
    [∀ W : C, HasProduct (fun _ : Q ⟶ W => X)] :
    (skyPresheaf Q X).obj (op U) ⟶ X :=
  Pi.π (fun _ : Q ⟶ U => X) v

private theorem skyPresheaf_map_π {U V : C} (f : V ⟶ U) (v : Q ⟶ V) (X : D)
    [∀ W : C, HasProduct (fun _ : Q ⟶ W => X)] :
    (skyPresheaf Q X).map f.op ≫ skyProj Q V v X = skyProj Q U (v ≫ f) X :=
  Pi.lift_comp_π _ v

private theorem skyPresheaf_isSheaf
    (hQ : ∀ (U : C) (R : Sieve U), R ∈ J U → ∀ u : Q ⟶ U, R u)
    (X : D) [∀ U : C, HasProduct (fun _ : Q ⟶ U => X)] :
    Presheaf.IsSheaf J (skyPresheaf Q X) := by
  intro E U R hR x hx
  let comp (u : Q ⟶ U) : E ⟶ X :=
    x u (hQ U R hR u) ≫ skyProj Q Q (𝟙 Q) X
  refine ⟨Pi.lift comp, ?_, ?_⟩
  · intro V f hf
    apply Pi.hom_ext
    intro u
    change (Pi.lift comp ≫ Pi.lift (fun v : Q ⟶ V => Pi.π (fun _ : Q ⟶ U => X) (v ≫ f))) ≫
        Pi.π (fun _ : Q ⟶ V => X) u =
      x f hf ≫ skyProj Q V u X
    simp only [Category.assoc, Pi.lift_comp_π]
    dsimp only [comp]
    have hcompat := hx (𝟙 Q) u (hQ U R hR (u ≫ f)) hf (by rw [Category.id_comp])
    have hcomp' := congrArg (· ≫ skyProj Q Q (𝟙 Q) X) hcompat
    change (x (u ≫ f) (hQ U R hR (u ≫ f)) ≫ (skyPresheaf Q X).map (𝟙 Q).op) ≫
        skyProj Q Q (𝟙 Q) X =
      (x f hf ≫ (skyPresheaf Q X).map u.op) ≫ skyProj Q Q (𝟙 Q) X at hcomp'
    rw [Category.assoc, Category.assoc, skyPresheaf_map_π, skyPresheaf_map_π, Category.comp_id,
      Category.id_comp] at hcomp'
    exact hcomp'
  · intro t ht
    apply Pi.hom_ext
    intro u
    have htu := ht u (hQ U R hR u)
    have htu' := congrArg (· ≫ skyProj Q Q (𝟙 Q) X) htu
    change (t ≫ (skyPresheaf Q X).map u.op) ≫ skyProj Q Q (𝟙 Q) X =
      x u (hQ U R hR u) ≫ skyProj Q Q (𝟙 Q) X at htu'
    rw [Category.assoc, skyPresheaf_map_π, Category.id_comp] at htu'
    change t ≫ skyProj Q U u X = Pi.lift comp ≫ Pi.π (fun _ : Q ⟶ U => X) u
    rw [Pi.lift_comp_π]
    exact htu'

private def skySheaf
    (hQ : ∀ (U : C) (R : Sieve U), R ∈ J U → ∀ u : Q ⟶ U, R u)
    (X : D) [∀ U : C, HasProduct (fun _ : Q ⟶ U => X)] : Sheaf J D :=
  ⟨skyPresheaf Q X, skyPresheaf_isSheaf J Q hQ X⟩

private def skyHomEquiv (P : Cᵒᵖ ⥤ D) (X : D) [∀ U : C, HasProduct (fun _ : Q ⟶ U => X)] :
    (P ⟶ skyPresheaf Q X) ≃ (P.obj (op Q) ⟶ X) where
  toFun η := η.app (op Q) ≫ Pi.π (fun _ : Q ⟶ Q => X) (𝟙 Q)
  invFun g :=
    { app := fun U => Pi.lift (fun u : Q ⟶ U.unop => P.map u.op ≫ g)
      naturality := fun U V f => by
        apply Pi.hom_ext
        intro u
        change (P.map f ≫ Pi.lift fun v : Q ⟶ V.unop => P.map v.op ≫ g) ≫
            Pi.π (fun _ : Q ⟶ V.unop => X) u =
          ((Pi.lift fun v : Q ⟶ U.unop => P.map v.op ≫ g) ≫
            Pi.lift fun v : Q ⟶ V.unop => Pi.π (fun _ : Q ⟶ U.unop => X) (v ≫ f.unop)) ≫
            Pi.π (fun _ : Q ⟶ V.unop => X) u
        simp only [Category.assoc, Pi.lift_comp_π]
        rw [← Category.assoc, ← P.map_comp]
        rfl }
  left_inv η := by
    ext U
    apply Pi.hom_ext
    intro u
    change (Pi.lift fun v : Q ⟶ U.unop => P.map v.op ≫ η.app (op Q) ≫
        Pi.π (fun _ : Q ⟶ Q => X) (𝟙 Q)) ≫ Pi.π (fun _ : Q ⟶ U.unop => X) u =
      η.app U ≫ Pi.π (fun _ : Q ⟶ U.unop => X) u
    rw [Pi.lift_comp_π]
    have hnat := congrArg (· ≫ skyProj Q Q (𝟙 Q) X) (η.naturality u.op)
    change (P.map u.op ≫ η.app (op Q)) ≫ skyProj Q Q (𝟙 Q) X =
      (η.app U ≫ (skyPresheaf Q X).map u.op) ≫ skyProj Q Q (𝟙 Q) X at hnat
    rw [Category.assoc, Category.assoc, skyPresheaf_map_π, Category.id_comp] at hnat
    exact hnat
  right_inv g := by
    change (Pi.lift fun v : Q ⟶ Q => P.map v.op ≫ g) ≫ Pi.π (fun _ : Q ⟶ Q => X) (𝟙 Q) = g
    rw [Pi.lift_comp_π, op_id, P.map_id, Category.id_comp]

private theorem skyHomEquiv_naturality {P₁ P₂ : Cᵒᵖ ⥤ D} (α : P₁ ⟶ P₂) (X : D)
    [∀ U : C, HasProduct (fun _ : Q ⟶ U => X)] (η : P₂ ⟶ skyPresheaf Q X) :
    skyHomEquiv Q P₁ X (α ≫ η) = α.app (op Q) ≫ skyHomEquiv Q P₂ X η :=
  Category.assoc _ _ _

end

/-- At a point `Q` where every covering sieve splits, sheafification `toSheafify J P` into
any category `D` with small limits and weak sheafification is an isomorphism at `op Q`. -/
theorem isIso_toSheafify_app_of_point {D : Type 2} [Category.{1} D]
    [HasLimits D] [HasWeakSheafify J D]
    (hQ : ∀ (U : C) (R : Sieve U), R ∈ J U → ∀ u : Q ⟶ U, R u)
    (P : Cᵒᵖ ⥤ D) :
    IsIso ((toSheafify J P).app (op Q)) := by
  have hbij : ∀ X : D, Function.Bijective (fun g : (sheafify J P).obj (op Q) ⟶ X =>
      (toSheafify J P).app (op Q) ≫ g) := by
    intro X
    have hsky : Presheaf.IsSheaf J (skyPresheaf Q X) := skyPresheaf_isSheaf J Q hQ X
    let eLift : (sheafify J P ⟶ skyPresheaf Q X) ≃ (P ⟶ skyPresheaf Q X) :=
      { toFun := fun η => toSheafify J P ≫ η
        invFun := fun η => sheafifyLift J η hsky
        left_inv := fun η => (sheafifyLift_unique J _ hsky η rfl).symm
        right_inv := fun η => toSheafify_sheafifyLift J η hsky }
    have hcomp : ∀ g : (sheafify J P).obj (op Q) ⟶ X,
        (toSheafify J P).app (op Q) ≫ g =
          skyHomEquiv Q P X (eLift ((skyHomEquiv Q (sheafify J P) X).symm g)) := by
      intro g
      change (toSheafify J P).app (op Q) ≫ g =
        skyHomEquiv Q P X (toSheafify J P ≫ (skyHomEquiv Q (sheafify J P) X).symm g)
      rw [skyHomEquiv_naturality, Equiv.apply_symm_apply]
    have hfun : (fun g : (sheafify J P).obj (op Q) ⟶ X => (toSheafify J P).app (op Q) ≫ g) =
        (skyHomEquiv Q P X).toFun ∘ eLift.toFun ∘
          (skyHomEquiv Q (sheafify J P) X).symm.toFun := funext hcomp
    rw [hfun]
    exact (skyHomEquiv Q P X).bijective.comp (eLift.bijective.comp
      (skyHomEquiv Q (sheafify J P) X).symm.bijective)
  obtain ⟨g, hg⟩ := (hbij (P.obj (op Q))).2 (𝟙 (P.obj (op Q)))
  refine ⟨⟨g, hg, ?_⟩⟩
  apply (hbij ((sheafify J P).obj (op Q))).1
  dsimp only at hg ⊢
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

end SkyscraperSheafification

/-! ## Section 4: `pointWittIso` at any geometric point (ZERO `cochainEvaluation_bijective`) -/

section PointWittIso

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

private theorem exists_p_root_O (x : 𝒪[c.C]) : ∃ y : 𝒪[c.C], y ^ p.val = x := by
  have hp_pos : 0 < p.val := p.property.pos
  let f : Polynomial c.C := Polynomial.X ^ p.val - Polynomial.C x.val
  have hdeg : f.degree ≠ 0 := by
    have h1 : f.degree = (p.val : WithBot ℕ) := by
      have : f = Polynomial.X ^ p.val + Polynomial.C (-x.val) := by
        simp [f, sub_eq_add_neg]
      rw [this, Polynomial.degree_X_pow_add_C hp_pos]
    rw [h1]
    exact_mod_cast hp_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg
  have hrpow : r ^ p.val = x.val := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hr
  have hmem : r ∈ 𝒪[c.C] := by
    rw [Valuation.mem_integer_iff]
    by_contra hgt
    push Not at hgt
    have hpow : (1 : NNReal) < (Valued.v r : NNReal) ^ p.val := one_lt_pow₀ hgt hp_pos.ne'
    rw [← map_pow, hrpow] at hpow
    exact not_lt_of_ge ((Valuation.mem_integer_iff _ x.val).mp x.property) hpow
  exact ⟨⟨r, hmem⟩, Subtype.ext hrpow⟩

private def pRootSeq (a : 𝒪[c.C]) : ℕ → 𝒪[c.C]
  | 0 => a
  | k + 1 => (exists_p_root_O c (pRootSeq a k)).choose

private theorem pRootSeq_succ (a : 𝒪[c.C]) (k : ℕ) :
    (pRootSeq c a (k + 1)) ^ p.val = pRootSeq c a k :=
  (exists_p_root_O c (pRootSeq c a k)).choose_spec

private theorem preTilt_coeff_surjective (n : ℕ) :
    Function.Surjective (PreTilt.coeff (O := 𝒪[c.C]) (p := p.val) n) := by
  intro x
  let mk : 𝒪[c.C] →+* ModP 𝒪[c.C] p.val := Ideal.Quotient.mk (Ideal.span {(p.val : 𝒪[c.C])})
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let seq : ℕ → ModP 𝒪[c.C] p.val := fun k =>
    if n ≤ k then mk (pRootSeq c a (k - n))
    else mk (a ^ (p.val ^ (n - k)))
  have hcompat : ∀ k : ℕ, seq (k + 1) ^ p.val = seq k := by
    intro k
    dsimp only [seq]
    split_ifs with h2 h1 h1
    · rw [← map_pow]
      have hsub : k + 1 - n = (k - n) + 1 := by omega
      rw [hsub, pRootSeq_succ]
    · rw [← map_pow]
      have hsub0 : k + 1 - n = 0 := by omega
      have hsub1 : n - k = 1 := by omega
      rw [hsub0, hsub1, pow_one]
      rfl
    · omega
    · rw [← map_pow, ← pow_mul]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
  refine ⟨⟨seq, hcompat⟩, ?_⟩
  change seq n = mk a
  dsimp only [seq]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pRootSeq]

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A]
  {S_X : Pair A}

/-- Ring isomorphism identifying integral presheaf sections at `ν Q` with `𝒪[c.C]`. -/
def pointIntegralEquiv
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space) :
    letI := AnalyticEtale.finiteLimits hX
    𝒪[c.C] ≃+* (integralPresheaf (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)
      (analyticPlus (AdicSpace.ofPair S_X hS_X))).obj
        (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q)) :=
  letI := AnalyticEtale.finiteLimits hX
  let X := AdicSpace.ofPair S_X hS_X
  let iso1 : adicPlus.obj (op (Analytification.ground c.C).space) ≅ (analyticPlus X).obj (op Q) :=
    adicPlus.mapIso eQ.op
  let iso2 : (analyticPlus X).obj (op Q) ≅
      (integralPresheaf (ProEtale.analyticData X hX) (analyticPlus X)).obj
        (op ((ProEtale.ν (ProEtale.analyticData X hX)).obj Q)) :=
    ((Pro.extendConst (analyticPlus X).rightOp).app Q).unop
  (groundPlusEquiv c).trans ((iso1.trans iso2).commRingCatIsoToRingEquiv)

/-- Induced mod-`p` ring isomorphism `ModP 𝒪[c.C] p ≃+* ModP (integralPresheaf(ν Q)) p`. -/
def pointModPEquiv
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space) :
    letI := AnalyticEtale.finiteLimits hX
    ModP 𝒪[c.C] p.val ≃+*
      ModP ((integralPresheaf (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)
        (analyticPlus (AdicSpace.ofPair S_X hS_X))).obj
          (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q))) p.val :=
  letI := AnalyticEtale.finiteLimits hX
  let e := pointIntegralEquiv c hS_X hX Q eQ
  { toFun := ModP.map p.val e.toRingHom
    invFun := ModP.map p.val e.symm.toRingHom
    left_inv := fun x => by
      rw [← RingHom.comp_apply, ← ModP.map_comp]
      have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
        RingHom.ext fun a => e.symm_apply_apply a
      rw [h, ModP.map_id, RingHom.id_apply]
    right_inv := fun x => by
      rw [← RingHom.comp_apply, ← ModP.map_comp]
      have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun a => e.apply_symm_apply a
      rw [h, ModP.map_id, RingHom.id_apply]
    map_mul' := fun a b => map_mul (ModP.map p.val e.toRingHom) a b
    map_add' := fun a b => map_add (ModP.map p.val e.toRingHom) a b }

private theorem pointIntegralEquiv_eq_integralBase
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (a : 𝒪[c.C] →+* adicPlus.obj (op (AdicSpace.ofPair S_X hS_X)))
    (ha : (adicPlus.map (eQ.inv ≫ Q.π).op).hom.comp a = Specialization.groundScalars c.C) :
    let := AnalyticEtale.finiteLimits hX
    (pointIntegralEquiv c hS_X hX Q eQ).toRingHom =
      ((integralBase (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)
        (analyticPlus (AdicSpace.ofPair S_X hS_X)) c (analyticScalars c a hX)).app
        (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q))).hom := by
  let := AnalyticEtale.finiteLimits hX
  let X := AdicSpace.ofPair S_X hS_X
  let S := ProEtale.analyticData X hX
  apply RingHom.ext
  intro r
  have hbase := integralBase_app S (analyticPlus X) c (analyticScalars c a hX)
    (op ((ProEtale.ν S).obj Q))
  have hterm : ((IsTerminal.isTerminalObj (ProEtale.ν S) _
      (terminalIsTerminal (C := AnalyticEtale X))).from ((ProEtale.ν S).obj Q)) =
      (ProEtale.ν S).map (terminal.from Q) :=
    (IsTerminal.isTerminalObj (ProEtale.ν S) _ terminalIsTerminal).hom_ext _ _
  have hr : ((integralBase S (analyticPlus X) c (analyticScalars c a hX)).app
      (op ((ProEtale.ν S).obj Q))).hom r =
      ((Pro.atConstant (analyticPlus X).rightOp Q).unop).hom
        ((adicPlus.map Q.π.op).hom (a r)) := by
    rw [hbase, hterm]
    have hn := congrArg Quiver.Hom.unop
      ((Pro.extendConst (analyticPlus X).rightOp).hom.naturality (terminal.from Q))
    have happ := congrArg (fun f : (analyticPlus X).obj (op (⊤_ (AnalyticEtale X))) ⟶
        (integralPresheaf S (analyticPlus X)).obj (op ((ProEtale.ν S).obj Q)) =>
        f.hom (analyticScalars c a hX r)) hn
    change ((integralPresheaf S (analyticPlus X)).map ((ProEtale.ν S).map (terminal.from Q)).op).hom
      ((Pro.atConstant (analyticPlus X).rightOp (⊤_ (AnalyticEtale X))).unop.hom
        (analyticScalars c a hX r)) =
      ((Pro.atConstant (analyticPlus X).rightOp Q).unop).hom
        (((analyticPlus X).map (terminal.from Q).op).hom (analyticScalars c a hX r)) at happ
    refine happ.trans ?_
    congr 1
    have htop : (AnalyticEtale.toAdic X).map (terminal.from Q) ≫
        (⊤_ (AnalyticEtale X)).π = Q.π := (terminal.from Q).hom.w
    change (adicPlus.map ((AnalyticEtale.toAdic X).map (terminal.from Q)).op).hom
      ((adicPlus.map (⊤_ (AnalyticEtale X)).π.op).hom (a r)) = _
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp, ← op_comp, htop]
  rw [hr]
  unfold pointIntegralEquiv
  change ((Pro.atConstant (analyticPlus X).rightOp Q).unop).hom
    ((adicPlus.map eQ.hom.op).hom (Specialization.groundScalars c.C r)) = _
  congr 1
  have hQ : eQ.hom ≫ eQ.inv ≫ Q.π = Q.π := eQ.hom_inv_id_assoc Q.π
  rw [← ha, RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp,
    ← op_comp, hQ]
  rfl

/-- Direct tilted evaluation isomorphism `PreTilt 𝒪[c.C] p ≃+* tiltedSheaf(ν Q)` at a geometric
point `Q`, proved via skyscraper sheafification and `tiltBase_proj` without unfolding `specialFrob`. -/
def pointTiltEquiv
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom)
    (a : 𝒪[c.C] →+* adicPlus.obj (op (AdicSpace.ofPair S_X hS_X)))
    (ha : (adicPlus.map (eQ.inv ≫ Q.π).op).hom.comp a = Specialization.groundScalars c.C) :
    letI := AnalyticEtale.finiteLimits hX
    PreTilt 𝒪[c.C] p.val ≃+* (analyticTilted hX p.val).obj.obj
      (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q)) :=
  letI := AnalyticEtale.finiteLimits hX
  let X := AdicSpace.ofPair S_X hS_X
  let S := ProEtale.analyticData X hX
  let Qop := op ((ProEtale.ν S).obj Q)
  let tMap : PreTilt 𝒪[c.C] p.val →+* (analyticTilted hX p.val).obj.obj Qop :=
    ((tiltBase S (analyticPlus X) c (analyticScalars c a hX)).app Qop).hom.comp
      ULift.ringEquiv.symm.toRingHom
  RingEquiv.ofBijective tMap (by
    have hpoint := proEtale_point_sieve c hS_X hX Q eQ hsurj
    let P_mod : (ProEtale.objects S).FullSubcategoryᵒᵖ ⥤ CommRingCat.{1} :=
      (integralPresheaf S (analyticPlus X) ⋙ reduction p.val) ⋙ liftRing
    have hIsoSheaf : IsIso ((toSheafify (ProEtaleSite S) P_mod).app Qop) :=
      isIso_toSheafify_app_of_point (ProEtaleSite S) ((ProEtale.ν S).obj Q) hpoint P_mod
    have hring := pointIntegralEquiv_eq_integralBase c hS_X hX Q eQ a ha
    let eMod := pointModPEquiv c hS_X hX Q eQ
    let Φ : ModP 𝒪[c.C] p.val ≃+* ((onSections S (analyticPlus X)).obj (reduction p.val)).obj.obj Qop :=
      eMod.trans (ULift.ringEquiv.symm.trans
        (@asIso _ _ _ _ ((toSheafify (ProEtaleSite S) P_mod).app Qop) hIsoSheaf).commRingCatIsoToRingEquiv)
    have hΦ_eq : ∀ u : ModP 𝒪[c.C] p.val, Φ u =
        ((toSheafify (ProEtaleSite S) P_mod).app Qop).hom
          (ULift.up (ModP.map p.val ((integralBase S (analyticPlus X) c
            (analyticScalars c a hX)).app Qop).hom u)) := by
      intro u
      change ((toSheafify (ProEtaleSite S) P_mod).app Qop).hom
        (ULift.up (ModP.map p.val (pointIntegralEquiv c hS_X hX Q eQ).toRingHom u)) = _
      rw [hring]
    have hproj (n : ℕ) (z : PreTilt 𝒪[c.C] p.val) :
        ((limit.π (tiltTower S (analyticPlus X) p.val) (op n)).hom.app Qop).hom (tMap z) =
          Φ (PreTilt.coeff n z) := by
      rw [hΦ_eq]
      exact tiltBase_proj S (analyticPlus X) c (analyticScalars c a hX) Qop z n
    have hfrob : ∀ u : ModP 𝒪[c.C] p.val,
        (((onSections S (analyticPlus X)).map (specialFrob p.val)).hom.app Qop).hom (Φ u) =
          Φ (u ^ p.val) := by
      intro u
      obtain ⟨z, hz⟩ := preTilt_coeff_surjective c 1 u
      have hw := limit.w (tiltTower S (analyticPlus X) p.val) (homOfLE (Nat.le_succ 0)).op
      have happ := congrArg (fun f : (analyticTilted hX p.val) ⟶ _ =>
        (f.hom.app Qop).hom (tMap z)) hw
      change (((onSections S (analyticPlus X)).map (specialFrob p.val)).hom.app Qop).hom
          (((limit.π (tiltTower S (analyticPlus X) p.val) (op 1)).hom.app Qop).hom (tMap z)) =
        ((limit.π (tiltTower S (analyticPlus X) p.val) (op 0)).hom.app Qop).hom (tMap z) at happ
      rw [hproj 1 z, hproj 0 z, ← PreTilt.coeff_pow_p z 0, hz] at happ
      exact happ
    constructor
    · intro z₁ z₂ hz
      apply PreTilt.ext
      intro n
      apply Φ.injective
      rw [← hproj n z₁, ← hproj n z₂]
      exact congrArg _ hz
    · intro y
      let seq : ℕ → ModP 𝒪[c.C] p.val := fun n =>
        Φ.symm (((limit.π (tiltTower S (analyticPlus X) p.val) (op n)).hom.app Qop).hom y)
      have hcompat : ∀ n : ℕ, seq (n + 1) ^ p.val = seq n := by
        intro n
        apply Φ.injective
        rw [← hfrob (seq (n + 1))]
        dsimp only [seq]
        erw [Φ.apply_symm_apply, Φ.apply_symm_apply]
        have hw := limit.w (tiltTower S (analyticPlus X) p.val) (homOfLE (Nat.le_succ n)).op
        have hstep : (tiltTower S (analyticPlus X) p.val).map (homOfLE (Nat.le_succ n)).op =
            (onSections S (analyticPlus X)).map (specialFrob p.val) :=
          Functor.ofOpSequence_map_homOfLE_succ _ n
        rw [hstep] at hw
        exact congrArg (fun f : (analyticTilted hX p.val) ⟶ _ => (f.hom.app Qop).hom y) hw
      refine ⟨⟨seq, hcompat⟩, ?_⟩
      apply Concrete.isLimit_ext _ (isLimitOfPreserves
        (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj Qop)
        (limit.isLimit (tiltTower S (analyticPlus X) p.val)))
      rintro ⟨n⟩
      change ((limit.π (tiltTower S (analyticPlus X) p.val) (op n)).hom.app Qop).hom
          (tMap ⟨seq, hcompat⟩) =
        ((limit.π (tiltTower S (analyticPlus X) p.val) (op n)).hom.app Qop).hom y
      exact (hproj n ⟨seq, hcompat⟩).trans (Φ.apply_symm_apply _))

/-- Direct Witt evaluation isomorphism `Ainf c ≃+* WSh(ν Q)` at any geometric point `Q`
with surjective ring evaluation `A ↠ c.C`, proved directly via skyscraper sheafification
and `pointTiltEquiv` (no `cochainEvaluation_bijective`). -/
def pointWittIso
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom)
    (a : 𝒪[c.C] →+* adicPlus.obj (op (AdicSpace.ofPair S_X hS_X)))
    (ha : (adicPlus.map (eQ.inv ≫ Q.π).op).hom.comp a = Specialization.groundScalars c.C) :
    letI := AnalyticEtale.finiteLimits hX
    Ainf c ≃+* (analyticWitt hX p.val).obj.obj
      (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q)) :=
  letI := AnalyticEtale.finiteLimits hX
  let X := AdicSpace.ofPair S_X hS_X
  let S := ProEtale.analyticData X hX
  let Qop := op ((ProEtale.ν S).obj Q)
  let eTilt := pointTiltEquiv c hS_X hX Q eQ hsurj a ha
  RingEquiv.ofBijective
    (((wittBase S (analyticPlus X) c (analyticScalars c a hX)).app Qop).hom.comp
      ULift.ringEquiv.symm.toRingHom)
    (by
      have heq : (((wittBase S (analyticPlus X) c (analyticScalars c a hX)).app Qop).hom.comp
          ULift.ringEquiv.symm.toRingHom : Ainf c →+* _) =
          WittVector.map eTilt.toRingHom := by
        apply RingHom.ext
        intro w
        apply WittVector.ext
        intro i
        exact wittBase_coeff S (analyticPlus X) c (analyticScalars c a hX) Qop w i
      rw [heq]
      exact ⟨WittVector.map_injective _ eTilt.injective,
        WittVector.map_surjective _ eTilt.surjective⟩)

/-- Compatibility of `pointWittIso` with `wittBase`. -/
theorem pointWittIso_wittBase
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom)
    (a : 𝒪[c.C] →+* adicPlus.obj (op (AdicSpace.ofPair S_X hS_X)))
    (ha : (adicPlus.map (eQ.inv ≫ Q.π).op).hom.comp a = Specialization.groundScalars c.C)
    (w : Ainf c) :
    letI := AnalyticEtale.finiteLimits hX
    pointWittIso c hS_X hX Q eQ hsurj a ha w =
      ((wittBase (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)
        (analyticPlus (AdicSpace.ofPair S_X hS_X)) c (analyticScalars c a hX)).app
        (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q))).hom
        (ULift.up w) := by rfl

/-- Compatibility of `pointWittIso` with `wittEvaluation` via `wittEvaluation_base`. -/
theorem pointWittIso_eq_wittEvaluation
    (hS_X : IsSheafyForEveryPresentation S_X.plus)
    (hX : (AdicSpace.ofPair S_X hS_X).IsLocallyNoetherianAnalytic)
    (Q : AnalyticEtale (AdicSpace.ofPair S_X hS_X))
    (eQ : Q.obj.left ≅ (Analytification.ground c.C).space)
    (hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv hS_X (Analytification.ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom)
    (a : 𝒪[c.C] →+* adicPlus.obj (op (AdicSpace.ofPair S_X hS_X)))
    (ha : (adicPlus.map (eQ.inv ≫ Q.π).op).hom.comp a = Specialization.groundScalars c.C)
    (w : Ainf c) :
    letI := AnalyticEtale.finiteLimits hX
    pointWittIso c hS_X hX Q eQ hsurj a ha w =
      wittEvaluation (p := p) (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)
        (analyticPlus (AdicSpace.ofPair S_X hS_X))
        (op ((ProEtale.ν (ProEtale.analyticData (AdicSpace.ofPair S_X hS_X) hX)).obj Q))
        (pointModPEquiv c hS_X hX Q eQ) w := by
  let := AnalyticEtale.finiteLimits hX
  let X := AdicSpace.ofPair S_X hS_X
  let S := ProEtale.analyticData X hX
  have hring := pointIntegralEquiv_eq_integralBase c hS_X hX Q eQ a ha
  have h1 := wittEvaluation_base S c (analyticPlus X) (analyticScalars c a hX)
    (op ((ProEtale.ν S).obj Q)) (pointModPEquiv c hS_X hX Q eQ) (RingHom.id 𝒪[c.C]) (by
      intro x
      unfold pointModPEquiv
      change ModP.map p.val (pointIntegralEquiv c hS_X hX Q eQ).toRingHom
        (ModP.map p.val (RingHom.id _) x) = _
      rw [ModP.map_id, RingHom.id_apply, hring]) w
  have hid : WittVector.map (PreTilt.map p.val (RingHom.id 𝒪[c.C])) w = w := by
    rw [PreTilt.map_id, WittVector.map_id]
    rfl
  rw [hid] at h1
  exact h1.symm

private theorem ground_self_surj :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    Function.Surjective
      (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
        (Analytification.ground c.C).sheaf
        ((Iso.refl (Analytification.ground c.C).space).inv ≫
          (AnalyticEtale.base hY).π)).toRingHom := by
  let Y := (Analytification.ground c.C).space
  let hY := ground_isLocallyNoetherianAnalytic c.C
  have hmap : (Iso.refl Y).inv ≫ (AnalyticEtale.base hY).π = 𝟙 Y :=
    Category.id_comp (𝟙 Y)
  have hid : AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
      (Analytification.ground c.C).sheaf
      ((Iso.refl Y).inv ≫ (AnalyticEtale.base hY).π) =
      Pair.Hom.id (Analytification.ground c.C).pair := by
    erw [hmap]
    have h1 := (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
      (Analytification.ground c.C).sheaf).apply_symm_apply
        (Pair.Hom.id (Analytification.ground c.C).pair)
    have h2 : AdicSpace.comapOfPair (Analytification.ground c.C).sheaf
        (Analytification.ground c.C).sheaf (Pair.Hom.id (Analytification.ground c.C).pair) = 𝟙 Y :=
      AdicSpace.comapOfPair_id (Analytification.ground c.C).pair (Analytification.ground c.C).sheaf
    rw [AdicSpace.ofPairHomEquiv_symm_apply, h2] at h1
    exact h1
  change Function.Surjective
    (AdicSpace.ofPairHomEquiv (Analytification.ground c.C).sheaf
      (Analytification.ground c.C).sheaf
      ((Iso.refl Y).inv ≫ (AnalyticEtale.base hY).π)).toRingHom
  rw [hid, Pair.Hom.toRingHom_id]
  exact Function.surjective_id

private theorem ground_self_scalars :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    (adicPlus.map ((Iso.refl (Analytification.ground c.C).space).inv ≫
      (AnalyticEtale.base hY).π).op).hom.comp (Specialization.groundScalars c.C) =
      Specialization.groundScalars c.C := by
  let Y := (Analytification.ground c.C).space
  let hY := ground_isLocallyNoetherianAnalytic c.C
  have hmap : (Iso.refl Y).inv ≫ (AnalyticEtale.base hY).π = 𝟙 Y :=
    Category.id_comp (𝟙 Y)
  change (adicPlus.map ((Iso.refl Y).inv ≫ (AnalyticEtale.base hY).π).op).hom.comp
    (Specialization.groundScalars c.C) = Specialization.groundScalars c.C
  rw [hmap, op_id, adicPlus.map_id]
  rfl

/-- Ground-point tilted isomorphism `PreTilt 𝒪[c.C] p ≃+* tiltedSheaf_Y(⊤_Y)`. -/
def groundTiltEquiv :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    letI := AnalyticEtale.finiteLimits hY
    PreTilt 𝒪[c.C] p.val ≃+* (analyticTilted hY p.val).obj.obj
      (op ((ProEtale.ν (ProEtale.analyticData (Analytification.ground c.C).space hY)).obj
        (AnalyticEtale.base hY))) :=
  let hY := ground_isLocallyNoetherianAnalytic c.C
  pointTiltEquiv c (Analytification.ground c.C).sheaf hY
    (AnalyticEtale.base hY) (Iso.refl (Analytification.ground c.C).space)
    (ground_self_surj c) (Specialization.groundScalars c.C) (ground_self_scalars c)

/-- Ground-point Witt isomorphism `Ainf c ≃+* WSh_Y(⊤_Y)`. -/
def groundWittIso :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    letI := AnalyticEtale.finiteLimits hY
    Ainf c ≃+* (analyticWitt hY p.val).obj.obj
      (op ((ProEtale.ν (ProEtale.analyticData (Analytification.ground c.C).space hY)).obj
        (AnalyticEtale.base hY))) :=
  let hY := ground_isLocallyNoetherianAnalytic c.C
  pointWittIso c (Analytification.ground c.C).sheaf hY
    (AnalyticEtale.base hY) (Iso.refl (Analytification.ground c.C).space)
    (ground_self_surj c) (Specialization.groundScalars c.C) (ground_self_scalars c)

theorem groundWittIso_wittBase (w : Ainf c) :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    letI := AnalyticEtale.finiteLimits hY
    groundWittIso c w =
      ((wittBase (ProEtale.analyticData (Analytification.ground c.C).space hY)
        (analyticPlus (Analytification.ground c.C).space) c
        (analyticScalars c (Specialization.groundScalars c.C) hY)).app
        (op ((ProEtale.ν (ProEtale.analyticData (Analytification.ground c.C).space hY)).obj
          (AnalyticEtale.base hY)))).hom
        (ULift.up w) := by rfl

theorem groundWittIso_eq_map (w : Ainf c) :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    letI := AnalyticEtale.finiteLimits hY
    groundWittIso c w = WittVector.map (groundTiltEquiv c).toRingHom w := by
  let hY := ground_isLocallyNoetherianAnalytic c.C
  let := AnalyticEtale.finiteLimits hY
  apply WittVector.ext
  intro i
  exact wittBase_coeff (ProEtale.analyticData (Analytification.ground c.C).space hY)
    (analyticPlus (Analytification.ground c.C).space) c
    (analyticScalars c (Specialization.groundScalars c.C) hY)
    (op ((ProEtale.ν (ProEtale.analyticData (Analytification.ground c.C).space hY)).obj
      (AnalyticEtale.base hY))) w i

/-- Every pro-étale covering sieve on the ground point `Y = Spa(c.C, 𝒪[c.C])` splits at `⊤_Y`. -/
theorem ground_point_sieve :
    let hY := ground_isLocallyNoetherianAnalytic c.C
    letI := AnalyticEtale.finiteLimits hY
    let SY := ProEtale.analyticData (Analytification.ground c.C).space hY
    ∀ (U : (ProEtale.objects SY).FullSubcategory) (R : Sieve U),
      R ∈ ProEtaleSite SY U →
      ∀ u : (ProEtale.ν SY).obj (AnalyticEtale.base hY) ⟶ U, R u :=
  proEtale_point_sieve c (Analytification.ground c.C).sheaf
    (ground_isLocallyNoetherianAnalytic c.C)
    (AnalyticEtale.base (ground_isLocallyNoetherianAnalytic c.C))
    (Iso.refl (Analytification.ground c.C).space) (ground_self_surj c)

end PointWittIso

end Masullo.Foundations.PrismaticSite.AOmega.GaussianSplit
