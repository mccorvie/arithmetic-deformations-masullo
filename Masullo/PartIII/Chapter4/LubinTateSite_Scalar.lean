module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.PowerSeries.Basic
public import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartIII.Chapter4.LubinTateSite_Scalar_Imports

/-! Scalar flatness and principal-quotient décalage comparisons for Complete,
Theorem III.4.2.2.1, pp. 312–313. -/

public section

noncomputable section

namespace Masullo.ADIII.LubinTateScalar

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct ChangeOfRings
open CochainComplex.DerivedExtensionScalars Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard

section Flat

-- The adic flatness argument is the one used in DeformedDeRhamFiltration.FormalSite.
open scoped Pointwise in
private theorem flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

theorem powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
    [IsNoetherianRing R] {f : R →+* T} (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let A := PowerSeries R
  let B := PowerSeries T
  let I : Ideal A := Ideal.span {PowerSeries.X}
  let := (PowerSeries.map f).toAlgebra
  have hX : algebraMap A B PowerSeries.X = PowerSeries.X := PowerSeries.map_X f
  have hI : I.map (algebraMap A B) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have hc : IsAdicComplete I B := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I B).mp
    rw [hI, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular B (PowerSeries.X : A) := by
    rw [← isSMulRegular_algebraMap_iff B, hX]
    exact PowerSeries.X_mul_injective
  -- Modulo X the map of power series rings is the original coefficient map.
  let J := I.map (algebraMap A B)
  let e := (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  let e' := (Ideal.quotEquivOfEq hI).trans (PowerSeries.quotientSpanXAlgEquiv T T).toRingEquiv
  have he : e'.toRingHom.comp (algebraMap (A ⧸ I) (B ⧸ J)) = f.comp e.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact (PowerSeries.quotientSpanXAlgEquiv_mk (A := T) (PowerSeries.map f p)).trans
      ((PowerSeries.constantCoeff_map f p).trans
        (congrArg f (PowerSeries.quotientSpanXAlgEquiv_mk (A := R) p)).symm)
  have hflat : Module.Flat (A ⧸ I) (B ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, he]
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have := flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr


/-- Total fraction rings are flat over their coefficient rings. -/
theorem fractionRing_flat (R : Type) [CommRing R] :
    (algebraMap R (FractionRing R)).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat
    (Localization (nonZeroDivisors R)) (nonZeroDivisors R))

end Flat

section Principal

variable {R : Type} [CommRing R] (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Singleton.singleton t))
local notation "G" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
local notation "u" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

-- The reduction argument follows HodgeTate.RationalComparison.EtaFibre.
private theorem unit_exact (M : ModuleCat.{0} R) :
    Function.Exact (fun x : M => t • x) ((u).app M) ∧ Function.Surjective ((u).app M) := by
  let I : Ideal R := Ideal.span {t}
  let e : ((ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).obj M) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) := TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((u).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero]
    unfold I
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def reduction (K : CochainComplex (ModuleCat.{0} R) ℤ) : K ⟶ (U).obj ((G).obj K) where
  f i := (u).app (K.X i)
  comm' i j _ := ((u).naturality (K.d i j)).symm

private theorem quotient_iso (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ e : cokernel (t • 𝟙 K) ≅ (U).obj ((G).obj K),
      cokernel.π (t • 𝟙 K) ≫ e.hom = reduction t K := by
  have w : (t • 𝟙 K) ≫ reduction t K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => ((unit_exact t (K.X i)).1 _).mpr ⟨x, rfl⟩
  have h : (ShortComplex.mk _ _ w).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    obtain ⟨hex, hs⟩ := unit_exact t (K.X i)
    exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs
  let a := cokernelIsCokernel (t • 𝟙 K)
  exact ⟨a.coconePointUniqueUpToIso h.gIsCokernel,
    a.comp_coconePointUniqueUpToIso_hom h.gIsCokernel WalkingParallelPair.one⟩

private theorem reduction_iso_of_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i (x : K.X i), t • x = 0) : IsIso (reduction t K) := by
  have hi (i : ℤ) : IsIso ((reduction t K).f i) := by
    obtain ⟨hex, hs⟩ := unit_exact t (K.X i)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(injective_iff_map_eq_zero ((u).app (K.X i)).hom).mpr ?_, hs⟩
    intro x hx
    obtain ⟨y, hy⟩ := (hex x).mp hx
    exact hy.symm.trans (hK i y)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem bockstein_annihilated (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : (bockstein t K hK).X i) :
    t • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) x
  apply (Submodule.Quotient.mk_eq_zero (bocksteinRel t K i)).mpr
  exact Submodule.mem_sup_left ⟨y.val, rfl⟩

/-- Restriction to the original ring detects quasi-isomorphisms. Under that
restriction the map on the quotient is the given projection conjugated by
the two unit comparisons. -/
private theorem reduce_projection {K W : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hW : ∀ i (x : W.X i), t • x = 0)
    (π : cokernel (t • 𝟙 K) ⟶ W) (hπ : QuasiIso π) :
    QuasiIso ((G).map (cokernel.π (t • 𝟙 K) ≫ π)) := by
  let f := cokernel.π (t • 𝟙 K) ≫ π
  obtain ⟨e, he⟩ := quotient_iso t K hK
  have hw := reduction_iso_of_annihilated t W hW
  have hnat : reduction t K ≫ (U).map ((G).map f) = f ≫ reduction t W := by
    ext i : 1
    exact ((u).naturality (f.f i)).symm
  have h : (U).map ((G).map f) = e.inv ≫ π ≫ reduction t W := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply (cancel_epi (cokernel.π (t • 𝟙 K))).mp
    rw [← Category.assoc, he, hnat, ← Category.assoc]
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  rw [h]
  infer_instance


/-- The natural projection from décalage to the Bockstein complex. -/
@[expose] def projection (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    decalage t K hK ⟶ bockstein t K hK :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (bocksteinRel t K i).mkQ)
    (fun i ↦ by
      apply ModuleCat.hom_ext
      ext x
      rw [decalage_d]
      exact (bockstein_d_mk t K hK i x).symm)

theorem projection_f (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : decalageCycles t K i) :
    (projection t K hK).f i x = Submodule.Quotient.mk (p := bocksteinRel t K i) x := rfl

/-- Extending the projection by a flat map out of the principal quotient is a
quasi-isomorphism. -/
theorem projection_quasiIso {T : Type} [CommRing T]
    (ht : IsSMulRegular R t) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (f : R →+* T)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* T, g.Flat ∧ g.comp q = f) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
      (projection t K hK)) := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨π, hπ, hspec⟩ := bockstein_projection ht K hK
  have hpr : cokernel.π (t • 𝟙 (decalage t K hK)) ≫ π = projection t K hK := by
    ext i x
    exact (hspec i x).trans (projection_f t K hK i x).symm
  have hreg : ∀ i, IsSMulRegular ((decalage t K hK).X i) t :=
    fun i ↦ IsSMulRegular.submodule (decalageCycles t K i) t (hK i)
  have hp := reduce_projection t hreg (bockstein_annihilated t K hK) π hπ
  rw [hpr] at hp
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : (ModuleCat.extendScalars g).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp q g).symm (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality (projection t K hK)).symm)).mp
    (quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars g))

/-- The ordinary scalar extension computes the derived scalar extension when
the scalar is regular on the complex and the further extension is flat. -/
theorem comparison_isIso {T : Type} [CommRing T]
    (ht : IsRegular t) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (f : R →+* T)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* T, g.Flat ∧ g.comp q = f) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).comparison.app K) := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact isIso_baseChange_comparison_comp_flat q g hg K
    (Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht K hK)

end Principal

end Masullo.ADIII.LubinTateScalar
