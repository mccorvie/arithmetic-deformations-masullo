module

public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Defs
public import StacksFrontier.Homology.DerivedComplete.CechReflection
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Coefficients
import Masullo.PartI.Chapter3.Periods.ScalarComparison.SiteOverD_Imports

/-!
# The completed crystalline site over ℤ[1/N]⟦h⟧

Paper: Complete Theorem I.3.5.3.2, pp. 103–104, TeX 7979–8028.

The complex `siteD` is obtained by derived extension along `habiroToD` and derived
completion at the power series variable. Its unit over the Habiro ring is an
isomorphism. To see this on the special fibre, use a termwise flat K-flat model
and compare the two regular quotients via ℤ → ℤ[1/N]. The comparison descends
from ℤ[1/N] because multiplication by N is invertible on the original cohomology.
Derived completeness then gives the result before reduction.

The inverse of `siteDH` comes from this unit. Uniqueness of the action recovers
the integral D-module used for the Betti lattices, and `siteDH_naturality` identifies
the induced pullback with `qPullback`. These constructions only require smoothness.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory Limits Pretriangulated AlgebraicGeometry
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open StacksDraft.DerivedCategoryHomology
open Masullo.ADII.Hab.TaylorNerve (aug aug_quotient)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "Der(" R ")" => (DerivedCategory (ModuleCat R) : Type 1)
local notation "E(" f ")" => ModuleCat.extendScalars f
local notation "U(" f ")" => ModuleCat.restrictScalars f
local notation "T(" f ")" => totalDerivedExtensionScalars f

variable {N : ℕ+}

/-- The Taylor parameter has exactly the prescribed image in the coefficient ring. -/
theorem habiroToD_h (N : ℕ+) : habiroToD N H = PowerSeries.X := by
  rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]

section Localization

local notation "loc(" N ")" => algebraMap ℤ B(N)

private theorem invert_map {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [Preadditive E] (F : C ⥤ E) [F.Additive] {n : ℕ} {K : C} (hk : IsIso (n • 𝟙 K)) :
    IsIso (n • 𝟙 (F.obj K)) := by
  rw [← F.map_id, ← F.map_nsmul]
  infer_instance

private theorem localization_unit {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (M : ModuleCat.{0} R)
    (hm : Function.Bijective (fun x : M => r • x)) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app M) := by
  let I := Submonoid.powers r
  have : IsLocalizedModule I (LinearMap.id : M →ₗ[R] M) := by
    apply IsLocalizedModule.Away.mk_of_addCommGroup
    · exact (Module.End.isUnit_iff _).mpr hm
    · exact fun x => ⟨0, _, rfl⟩
    · intro x hx
      change x = 0 at hx
      exact ⟨0, by rw [hx, smul_zero]⟩
  let j := TensorProduct.mk R S M 1
  have : IsLocalizedModule I j := IsLocalization.tensorProduct_isLocalizedModule I S
  have hj : Function.Bijective j := by
    let e := IsLocalizedModule.linearEquiv I (LinearMap.id : M →ₗ[R] M) j
    have he (x : M) : e x = j x := IsLocalizedModule.linearEquiv_apply I _ j x
    rw [← show ⇑e = ⇑j from funext he]
    exact e.bijective
  let X := (U(algebraMap R S)).obj (ModuleCat.of S S)
  have : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : X ≃ₗ[S] S := LinearEquiv.refl _ _
  let b := TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl R M)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff' b.bijective _).mp
  exact hj

private theorem loc_unit (M : ModuleCat.{0} ℤ) (hm : IsIso (N.val • 𝟙 M)) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj loc(N)).unit.app M) := by
  apply localization_unit (N : ℤ)
  have hb : Function.Bijective (fun x : M => N.val • x) :=
    ConcreteCategory.bijective_of_isIso (N.val • 𝟙 M)
  simpa only [Nat.cast_smul_eq_nsmul] using hb

private theorem reflect_localization {M P : ModuleCat.{0} ℤ} (u : M ⟶ P)
    (hm : IsIso (N.val • 𝟙 M)) (hp : IsIso (N.val • 𝟙 P))
    (hu : IsIso ((E(loc(N))).map u)) : IsIso u := by
  let η := (ModuleCat.extendRestrictScalarsAdj loc(N)).unit
  have : IsIso (η.app M) := loc_unit M hm
  have : IsIso (η.app P) := loc_unit P hp
  rw [← isIso_comp_right_iff u (η.app P)]
  erw [η.naturality u]
  exact IsIso.comp_isIso' inferInstance ((U(loc(N))).map_isIso _)

private theorem reflect_derived {K L : Der(ℤ)} (u : K ⟶ L)
    (hk : IsIso (N.val • 𝟙 K)) (hl : IsIso (N.val • 𝟙 L))
    (hf : (loc(N)).Flat)
    (hu : letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
          IsIso ((E(loc(N))).mapDerivedCategory.map u)) : IsIso u := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  let F := DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i
  apply reflect_localization _ (invert_map F hk) (invert_map F hl)
  rw [map_homologyFunctor_map]
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On the quotients by `h`,
identified by `TaylorNerve.aug_quotient` and `PowerSeries.X_dvd_iff`,
the coefficient map is localization of ℤ at `N`. -/
theorem habiroToD_specialFibre (N : ℕ+) :
    (loc(N)).comp aug = PowerSeries.constantCoeff.comp (habiroToD N) := by
  refine RingHom.ext fun x => ?_
  have hx : x - (aug x : Habiro) ∈ RingHom.ker aug := by
    rw [RingHom.mem_ker, map_sub, map_intCast, Int.cast_id, sub_self]
  rw [aug_quotient.2, Ideal.mem_span_singleton] at hx
  obtain ⟨a, ha⟩ := hx
  have he := congrArg (PowerSeries.constantCoeff.comp (habiroToD N)) ha
  rw [map_sub, map_intCast, map_mul, RingHom.comp_apply _ _ H, habiroToD_h,
    PowerSeries.constantCoeff_X, zero_mul, sub_eq_zero] at he
  rw [RingHom.comp_apply, eq_intCast (loc(N))]
  exact he.symm

end Localization

section Unit

private theorem precomp_adj {C E : Type*} [Category* C] [Category* E]
    {F : C ⥤ E} {G : E ⥤ C} (a : F ⊣ G) {K L : C} (u : K ⟶ L)
    (h : ∀ Y, Function.Bijective (fun v : L ⟶ G.obj Y => u ≫ v)) :
    IsIso (F.map u) := by
  apply isIso_of_coyoneda_map_bijective
  intro Y
  apply (Function.Bijective.of_comp_iff' (a.homEquiv K Y).bijective _).mp
  have e : (a.homEquiv K Y ∘ fun v => F.map u ≫ v) =
      ((fun v => u ≫ v) ∘ a.homEquiv L Y) :=
    funext (fun v => a.homEquiv_naturality_left u v)
  rw [e]
  exact (h Y).comp (a.homEquiv L Y).bijective

private theorem unit_precomp {C E : Type*} [Category* C] [Category* E]
    {F : C ⥤ E} {G : E ⥤ C} (a : F ⊣ G) (K : C) (Y : E)
    (h : Function.Bijective (G.map : (F.obj K ⟶ Y) → _)) :
    Function.Bijective (fun v : G.obj (F.obj K) ⟶ G.obj Y => a.unit.app K ≫ v) := by
  apply (Function.Bijective.of_comp_iff _ h).mp
  exact (a.homEquiv K Y).bijective

open PowerSeries

-- Clearing the denominator of the constant term suffices for linearity into a fibre.
private theorem restrict_to_fibre (M : ModuleCat.{0} D(N)) (P : ModuleCat.{0} B(N)) :
    Function.Bijective ((U(habiroToD N)).map :
      (M ⟶ (U(constantCoeff)).obj P) → _) := by
  let V := (U((constantCoeff : D(N) →+* B(N)))).obj P
  refine ⟨(U(habiroToD N)).map_injective, fun u => ?_⟩
  let w : M →+ V := u.hom.toAddMonoidHom
  have hx (x : M) : w ((X : D(N)) • x) = (X : D(N)) • w x := by
    rw [← habiroToD_h]
    exact u.hom.map_smul H x
  have hz (x : V) : (X : D(N)) • x = 0 := by
    rw [ModuleCat.restrictScalars.smul_def, constantCoeff_X, zero_smul]
    rfl
  have hc (b : B(N)) (x : M) : w (C b • x) = C b • w x := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (N : ℤ) b
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)).pow n
    apply (hu.map (C : B(N) →+* D(N))).smul_left_cancel.mp
    have hh (z : M) : w (C (algebraMap ℤ B(N) N ^ n) • z) =
        C (algebraMap ℤ B(N) N ^ n) • w z := by
      rw [map_pow, map_natCast (algebraMap ℤ B(N)), map_natCast, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [← hh, ← mul_smul, ← mul_smul, ← map_mul, mul_comm, ha, eq_intCast (algebraMap ℤ B(N)),
      map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  let v : M →ₗ[D(N)] V :=
    { toFun := w
      map_add' := w.map_add
      map_smul' := fun r x => by
        change w (r • x) = r • w x
        rw [eq_X_mul_shift_add_const r, add_smul, add_smul, mul_smul, mul_smul,
          map_add, hx, hz, hz, hc] }
  exact ⟨ModuleCat.ofHom (Y := V) v, rfl⟩

private theorem unit_localized (N : ℕ+) (M : ModuleCat.{0} Habiro) :
    IsIso ((E(algebraMap ℤ B(N))).map ((E(aug)).map
      ((ModuleCat.extendRestrictScalarsAdj (habiroToD N)).unit.app M))) := by
  rw [← Functor.comp_map, ← NatIso.isIso_map_iff (ModuleCat.extendScalarsComp aug _),
    habiroToD_specialFibre]
  apply precomp_adj (ModuleCat.extendRestrictScalarsAdj _)
  intro P
  exact unit_precomp (ModuleCat.extendRestrictScalarsAdj (habiroToD N)) M _
    (restrict_to_fibre _ P)

end Unit

section Reduction

variable {R S : Type} [CommRing R] [CommRing S]

-- Use the principal quotient resolution on a termwise flat model.
private theorem quotient_zero (π : R →+* S) (r : R) (hr : IsRegular r)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {r})
    (W : Der(R)) (hw : IsZero ((T(π)).functor.obj W)) :
    IsIso (r • 𝟙 W) := by
  obtain ⟨P, p, hP, hp, hq, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage W)
  let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  let F := totalDerivedExtensionScalars.{0,0,0} π
  have := F.comparison_isIso_of_kFlat P hP
  have hz := hw.of_iso ((asIso (F.comparison.app P)).symm ≪≫ F.functor.mapIso e)
  let L := ((E(π)).mapHomologicalComplex (.up ℤ)).obj P
  have hz' := (Functor.map_isZero (U(π)).mapDerivedCategory hz).of_iso
    ((U(π)).mapDerivedCategoryFactors.app L).symm
  obtain ⟨w, he⟩ := Scholze.Projectivity.scalarProjection_exact r π hs hk P
    (fun i => by
      have := hp i
      exact Module.Flat.isSMulRegular_of_isRegular hr)
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 P)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished he)).mp hz'
  rw [Functor.map_smul, DerivedCategory.Q.map_id, ← isIso_comp_right_iff _ e.hom,
    Linear.smul_comp, Category.id_comp] at hi
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id]
  exact hi

private theorem restrict_scalar (f : R →+* S) (r : R) (W : Der(S))
    (hw : IsIso (f r • 𝟙 W)) : IsIso (r • 𝟙 ((U(f)).mapDerivedCategory.obj W)) := by
  let P := DerivedCategory.Q.objPreimage W
  let F := ModuleCat.restrictScalars.{0} f
  let e := DerivedCategory.Q.objObjPreimageIso W
  let i := (F.mapDerivedCategoryFactors.app P).symm ≪≫ F.mapDerivedCategory.mapIso e
  have hp : IsIso (DerivedCategory.Q.map (f r • 𝟙 P)) := by
    rw [Functor.map_smul, DerivedCategory.Q.map_id, ← isIso_comp_right_iff _ e.hom,
      Linear.smul_comp, Category.id_comp, ← Category.comp_id e.hom, ← Linear.comp_smul]
    infer_instance
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hp
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj P))) := by
    have he : (r • 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj P)) =
        (F.mapHomologicalComplex (.up ℤ)).map (f r • 𝟙 P) := by
      ext j : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    rw [he]
    infer_instance
  rw [Functor.map_smul, DerivedCategory.Q.map_id, ← isIso_comp_right_iff _ i.hom,
    Linear.smul_comp, Category.id_comp] at hi
  rw [← isIso_comp_left_iff i.hom, Linear.comp_smul, Category.comp_id]
  exact hi

end Reduction

section Completion

variable {R S : Type} [CommRing R] [CommRing S]

private theorem parameter_regular (N : ℕ+) : IsRegular (PowerSeries.X : D(N)) := by
  have : IsDomain B(N) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Int.natCast_ne_zero.mpr N.ne_zero))
  exact isRegular_iff_ne_zero.mpr PowerSeries.X_ne_zero

-- Every complex over the quotient restricts to a complete complex. Adjunction
-- therefore turns the universal property of completion into a fibre isomorphism.
private theorem completion_fibre (π : R →+* S) (r : R) (hr : IsRegular r)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {r})
    (K : Der(R)) {W : Der(R)}
    {v : (derivedCompletionFunctor R ![r]).obj K ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧}
    (hd : Triangle.mk ((derivedCompletionUnit R ![r]).app K) v w ∈ distTriang _) :
    IsIso (r • 𝟙 W) := by
  let T := totalDerivedExtensionScalars.{0,0,0} π
  apply quotient_zero π r hr hs hk
  apply (Triangle.isZero₃_iff_isIso₁ _ (T.functor.map_distinguished _ hd)).mpr
  apply precomp_adj T.adjunction
  intro Y
  apply (derivedCompletion_isReflection R ![r]).2
  intro a ha
  have he : π a = 0 := by
    apply RingHom.mem_ker.mp
    rw [hk]
    exact (Ideal.span_mono (show Set.range ![r] ⊆ {r} from by
      rintro _ ⟨j, rfl⟩
      rw [Subsingleton.elim j 0]
      rfl)) ha
  apply (isIso_oneSubSmulShift_derived_restrictScalars_iff R S π Y a).mpr
  rw [he]
  exact isDerivedCompleteAt_zero Y

private theorem completion_reduction (N : ℕ+) (K : Der(D(N))) :
    IsIso ((derivedReduction H).map ((U(habiroToD N)).mapDerivedCategory.map
      ((derivedCompletionUnit D(N) ![PowerSeries.X]).app K))) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle
    ((derivedCompletionUnit D(N) ![PowerSeries.X]).app K)
  have hk : RingHom.ker (PowerSeries.constantCoeff : D(N) →+* B(N)) =
      Ideal.span {PowerSeries.X} := by
    ext
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hw := completion_fibre _ _ (parameter_regular N) PowerSeries.constantCoeff_surj hk K hd
  let F := (U(habiroToD N)).mapDerivedCategory
  apply (isIso_derivedReduction_map_iff (F.map_distinguished _ hd)
    UncompletedCrystalline.h_regular).mpr
  exact restrict_scalar (habiroToD N) H W (by rw [habiroToD_h]; exact hw)

end Completion

section Extension

local notation "Cx(" A ")" => (CochainComplex (ModuleCat A) ℤ : Type 1)

private theorem compare_fibre (P : Cx(Habiro)) (hp : ∀ i, IsSMulRegular (P.X i) H) :
    IsIso ((T(aug)).comparison.app P) := by
  obtain ⟨q, c, hc, hq⟩ := UncompletedCrystalline.exists_normalizedCone
  rw [← hc]
  exact IsIso.comp_isIso' (c.app P).isIso_hom
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hq P hp))

private theorem extension_regular {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hr : IsRegular (f r))
    (M : ModuleCat.{0} R) (hm : Module.Flat R M) :
    IsSMulRegular ((U(f)).obj ((E(f)).obj M)) r := by
  let := f.toAlgebra
  have : Module.Flat S ((E(f)).obj M) := Module.Flat.baseChange R S M
  have hh : IsSMulRegular ((E(f)).obj M) (f r) := Module.Flat.isSMulRegular_of_isRegular hr
  exact hh

-- On both sides h acts injectively term by term. Thus the comparison to
-- the ordinary fibre is invertible even after restricting back from D.
private theorem chain_unit_iso (N : ℕ+) (P : Cx(Habiro)) (hp : ∀ i, Module.Flat Habiro (P.X i)) :
    let F := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ B(N))
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (f := algebraMap ℤ B(N)) (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let u := ((ModuleCat.extendRestrictScalarsAdj (habiroToD N)).mapHomologicalComplex
      (.up ℤ)).unit.app P
    IsIso (F.mapDerivedCategory.map ((T(aug)).functor.map (DerivedCategory.Q.map u))) := by
  intro F u
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (f := algebraMap ℤ B(N)) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let J := (ModuleCat.extendScalars aug).mapHomologicalComplex (.up ℤ)
  let T := totalDerivedExtensionScalars.{0,0,0} aug
  let L := ((U(habiroToD N)).mapHomologicalComplex (.up ℤ)).obj
    (((E(habiroToD N)).mapHomologicalComplex (.up ℤ)).obj P)
  have hP : IsIso (T.comparison.app P) := compare_fibre _ fun i => by
    have := hp i
    exact Module.Flat.isSMulRegular_of_isRegular
      (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h)
  have hL : IsIso (T.comparison.app L) := by
    apply compare_fibre
    intro i
    exact extension_regular (habiroToD N) H
      (by rw [habiroToD_h]; exact parameter_regular N) _ (hp i)
  have hu : IsIso ((F.mapHomologicalComplex (.up ℤ)).map (J.map u)) := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    intro i
    exact unit_localized N (P.X i)
  have hv : IsIso (F.mapDerivedCategory.map (DerivedCategory.Q.map (J.map u))) :=
    (NatIso.isIso_map_iff F.mapDerivedCategoryFactors (J.map u)).mpr
      (DerivedCategory.Q.map_isIso _)
  have he : T.functor.map (DerivedCategory.Q.map u) ≫ T.comparison.app L =
      T.comparison.app P ≫ DerivedCategory.Q.map (J.map u) := T.comparison.naturality u
  erw [← isIso_comp_right_iff _ (F.mapDerivedCategory.map (T.comparison.app L)),
    ← F.mapDerivedCategory.map_comp, he, F.mapDerivedCategory.map_comp]
  exact IsIso.comp_isIso' inferInstance hv

-- The derived adjunction unit on a K-flat model agrees with the termwise
-- unit under the canonical comparison. Reflect the localized isomorphism.
private theorem extension_fibre (N : ℕ+) (K : Der(Habiro)) (hk : IsIso (N.val • 𝟙 K)) :
    IsIso ((T(aug)).functor.map ((T(habiroToD N)).adjunction.unit.app K)) := by
  let T := totalDerivedExtensionScalars.{0,0,0} (habiroToD N)
  let U := ModuleCat.restrictScalars.{0} (habiroToD N)
  let J := (totalDerivedExtensionScalars.{0,0,0} aug).functor
  have hf : (algebraMap ℤ B(N)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  apply reflect_derived _ (invert_map J hk)
    (invert_map J (invert_map U.mapDerivedCategory (invert_map T.functor hk))) hf
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let G := J ⋙ (E(algebraMap ℤ B(N))).mapDerivedCategory
  obtain ⟨P, p, hP, hp, hq, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage K)
  let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let v := Functor.whiskerRight T.adjunction.unit G
  apply (NatTrans.isIso_app_iff_of_iso v e).mp
  let u := ((ModuleCat.extendRestrictScalarsAdj (habiroToD N)).mapHomologicalComplex
    (.up ℤ)).unit.app P
  let L := ((E(habiroToD N)).mapHomologicalComplex (.up ℤ)).obj P
  have := T.comparison_isIso_of_kFlat P hP
  have he : T.adjunction.unit.app (DerivedCategory.Q.obj P) ≫
      U.mapDerivedCategory.map (T.comparison.app P) =
      DerivedCategory.Q.map u ≫ U.mapDerivedCategoryFactors.inv.app L :=
    @derivedExtensionScalarsAdjunction_unit_app.{0,0,0} _ _ _ _ _ _ _ T.functor
      T.comparison T.isLeftDerived P
  change IsIso (G.map (T.adjunction.unit.app (DerivedCategory.Q.obj P)))
  erw [← isIso_comp_right_iff _ (G.map (U.mapDerivedCategory.map (T.comparison.app P))),
    ← G.map_comp, he, G.map_comp]
  exact IsIso.comp_isIso' (chain_unit_iso N P hp)
    (G.map_isIso (U.mapDerivedCategoryFactors.inv.app L))

end Extension

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Derived extension to `D` followed
by restriction preserves the special fibre when `N` acts invertibly. -/
theorem habiroToD_unit_reduction (N : ℕ+) (K : Der(Habiro)) (hk : IsIso (N.val • 𝟙 K)) :
    IsIso ((derivedReduction H).map ((T(habiroToD N)).adjunction.unit.app K)) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle
    ((T(habiroToD N)).adjunction.unit.app K)
  have hr := isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h
  apply (isIso_derivedReduction_map_iff hd hr.left).mpr
  apply quotient_zero aug H hr aug_quotient.1 aug_quotient.2 W
  let J := (totalDerivedExtensionScalars.{0,0,0} aug).functor
  exact (Triangle.isZero₃_iff_isIso₁ _ (J.map_distinguished _ hd)).mpr (extension_fibre N K hk)

/-! ### The completed change of coefficients and its unit -/

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Extension from the Habiro ring
to `B⟦h⟧`, followed by derived completion at `h`. -/
@[expose] def extendCompleteD (N : ℕ+) : Der(Habiro) ⥤ Der(D(N)) :=
  (T(habiroToD N)).functor ⋙ derivedCompletionFunctor D(N) ![PowerSeries.X]

/-- The scalar adjunction unit followed by the completion unit, over the Habiro ring. -/
@[expose] def extendCompleteDUnit (N : ℕ+) :
    𝟭 Der(Habiro) ⟶ extendCompleteD N ⋙ (U(habiroToD N)).mapDerivedCategory where
  app K := (T(habiroToD N)).adjunction.unit.app K ≫
    (U(habiroToD N)).mapDerivedCategory.map ((derivedCompletionUnit D(N) ![PowerSeries.X]).app
      ((T(habiroToD N)).functor.obj K))
  naturality K L u := by
    let T := totalDerivedExtensionScalars.{0,0,0} (habiroToD N)
    let F := (U(habiroToD N)).mapDerivedCategory
    let η := derivedCompletionUnit D(N) ![PowerSeries.X]
    erw [← Category.assoc, T.adjunction.unit.naturality u, Category.assoc,
      Functor.comp_map, ← F.map_comp, η.naturality (T.functor.map u), F.map_comp, Category.assoc]
    rfl

/-- The composite unit preserves the derived special fibre of any complex on
which multiplication by `N` is invertible. -/
theorem extendCompleteDUnit_reduction (N : ℕ+) (K : Der(Habiro)) (hk : IsIso (N.val • 𝟙 K)) :
    IsIso ((derivedReduction H).map ((extendCompleteDUnit N).app K)) := by
  dsimp only [extendCompleteDUnit]
  rw [CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (habiroToD_unit_reduction N K hk) (completion_reduction N _)

/-- The value of the completed extension is derived complete at the variable. -/
theorem extendCompleteD_complete (N : ℕ+) (K : Der(Habiro)) :
    IsDerivedCompleteAt ((extendCompleteD N).obj K) (PowerSeries.X : D(N)) :=
  (derivedCompletion_isReflection D(N) ![PowerSeries.X]).1 _ _
    (Ideal.subset_span ⟨0, rfl⟩)

/-- Derived completeness on both sides promotes the special-fibre comparison
to an isomorphism over the Habiro ring. -/
theorem extendCompleteDUnit_isIso (N : ℕ+) (K : Der(Habiro)) (hk : IsIso (N.val • 𝟙 K))
    (hc : IsDerivedCompleteAt K H) : IsIso ((extendCompleteDUnit N).app K) := by
  let u := (extendCompleteDUnit N).app K
  have hu := extendCompleteDUnit_reduction N K hk
  have ht : IsDerivedCompleteAt ((U(habiroToD N)).mapDerivedCategory.obj
      ((extendCompleteD N).obj K)) H := by
    apply (isIso_oneSubSmulShift_derived_restrictScalars_iff _ _ _ _ H).mpr
    rw [habiroToD_h]
    exact extendCompleteD_complete N K
  obtain ⟨v, hv : u ≫ _ = 𝟙 _⟩ :=
    (bijective_precomp_of_taylor_reduction hu hc).surjective (𝟙 K)
  refine ⟨v, hv, (bijective_precomp_of_taylor_reduction hu ht).injective ?_⟩
  change u ≫ v ≫ u = u ≫ 𝟙 _
  rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

/-! ### The completed crystalline site -/

section

universe u v

/-- Cohomology in degree `i`, retaining the coefficient module. -/
@[expose] def Hmod {R : Type u} [Ring R] (i : ℤ) (K : DerivedCategory (ModuleCat.{v} R)) :
    ModuleCat.{v} R :=
  (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K

end

section Site

variable {Y : Scheme.{0}} (g : Y ⟶ Base(N))

local notation "site(" g ", " hg ")" =>
  DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme g hg))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The complex of the completed
structure sheaf on the crystalline site, over `D = ℤ[1/N]⟦h⟧`. -/
@[expose] def siteD (hg : Smooth g) : Der(D(N)) :=
  (extendCompleteD N).obj site(g, hg)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The natural coefficient unit
from the original site complex, after restriction from `D`. -/
@[expose] def siteDUnit (hg : Smooth g) :
    site(g, hg) ⟶ (U(habiroToD N)).mapDerivedCategory.obj (siteD g hg) :=
  (extendCompleteDUnit N).app site(g, hg)

/-- The complex over `D` is derived complete at `h`, without properness. -/
theorem siteD_complete (hg : Smooth g) :
    IsDerivedCompleteAt (siteD g hg) (PowerSeries.X : D(N)) :=
  extendCompleteD_complete N _

-- The existing cohomological action was constructed independently from
-- invertibility on the quotient sheaves. Use it to detect invertibility on C.
private theorem site_invert (hg : Smooth g) : IsIso (N.val • 𝟙 site(g, hg)) := by
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hn : IsUnit (N.val : D(N)) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)
    simpa only [map_natCast] using hu.map (PowerSeries.C : B(N) →+* D(N))
  have hb : Function.Bijective (fun x : cohomologyD g hg i => (N.val : D(N)) • x) :=
    hn.smul_bijective
  simp only [Nat.cast_smul_eq_nsmul] at hb
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

/-- The restricted coefficient unit is an isomorphism modulo `h`. -/
theorem siteDUnit_reduction (hg : Smooth g) :
    IsIso ((derivedReduction H).map (siteDUnit g hg)) :=
  extendCompleteDUnit_reduction N _ (site_invert g hg)

/-- The restricted unit identifies the two derived complete complexes. -/
theorem siteDUnit_isIso (hg : Smooth g) : IsIso (siteDUnit g hg) :=
  extendCompleteDUnit_isIso N _ (site_invert g hg)
    (completedSiteCohomology_isCompletion (smoothScheme g hg)).1

/-- The isomorphism on cohomology before transporting the coefficient action. -/
@[expose] def siteDUnitH (hg : Smooth g) (i : ℤ) : cohomologyHabiro g hg i ≅
    (U(habiroToD N)).obj (Hmod i (siteD g hg)) :=
  have := siteDUnit_isIso g hg
  (DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) i).mapIso (asIso (siteDUnit g hg)) ≪≫
    (mapDerivedCategoryHomologyIso (U(habiroToD N)) i).app (siteD g hg)

-- Transport the action across the restricted isomorphism. The uniqueness
-- theorem for derived complete cohomology forces this to be the Betti action.
private theorem unitH_linear (hg : Smooth g) (i : ℤ) (M : ModuleCat.{0} D(N))
    (e : cohomologyHabiro g hg i ≅ (U(habiroToD N)).obj M)
    (r : D(N)) (x : cohomologyD g hg i) :
    e.hom (r • x) = r • (show M from e.hom x) := by
  let a : cohomologyHabiro g hg i ≃+ M := e.toLinearEquiv.toAddEquiv
  let m := a.module D(N)
  have hm (b : Habiro) (y : cohomologyHabiro g hg i) : m.smul (habiroToD N b) y = b • y := by
    change a.symm (habiroToD N b • a y) = b • y
    apply a.symm_apply_eq.mpr
    exact (e.hom.hom.map_smul b y).symm
  have he : m = instModuleCohomologyD g hg i :=
    (existsUnique_dModule g hg i).unique hm (habiroToD_smul g hg i)
  have h₀ : a (m.smul r x) = r • a x := a.apply_symm_apply _
  rw [he] at h₀
  exact h₀

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Cohomology of the derived
coefficient complex is the integral module used in the Betti lattices.
Its inverse is induced by the coefficient unit. -/
def siteDH (hg : Smooth g) (i : ℤ) :
    Hmod i (siteD g hg) ≅ ModuleCat.of D(N) (cohomologyD g hg i) :=
  let e := siteDUnitH g hg i
  let a : cohomologyD g hg i ≃ₗ[D(N)] Hmod i (siteD g hg) :=
    { e.toLinearEquiv.toAddEquiv with
      map_smul' := unitH_linear g hg i _ e }
  a.toModuleIso.symm

/-- Characterization on elements, before localization at `h`. -/
theorem siteDH_inv_apply (hg : Smooth g) (i : ℤ) (x : cohomologyD g hg i) :
    (siteDH g hg i).inv x = (siteDUnitH g hg i).hom x := by rfl

end Site

/-! ### Pullback -/

section Pullback

open PairedSite

variable {X Y Z : Over Base(N)}

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Extension and completion of the
paired-site pullback on the completed structure sheaf. -/
@[expose] def siteDPullback (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y) :
    siteD Y.hom t ⟶ siteD X.hom s :=
  (extendCompleteD N).map (DerivedCategory.Plus.ι.map (completedPullback
    (ObjectProperty.homMk f.left : smoothScheme X.hom s ⟶ smoothScheme Y.hom t)))

/-- Identity law over `D`. -/
theorem siteDPullback_id (s : Smooth X.hom) : siteDPullback s s (𝟙 X) = 𝟙 _ := by
  change (extendCompleteD N).map (DerivedCategory.Plus.ι.map
    (completedPullback (𝟙 (smoothScheme X.hom s)))) = _
  rw [completedPullback_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Composition law over `D`. -/
theorem siteDPullback_comp (s : Smooth X.hom) (t : Smooth Y.hom) (v : Smooth Z.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    siteDPullback s v (f ≫ g) = siteDPullback t v g ≫ siteDPullback s t f := by
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  let b : smoothScheme Y.hom t ⟶ smoothScheme Z.hom v := ObjectProperty.homMk g.left
  change (extendCompleteD N).map (DerivedCategory.Plus.ι.map (completedPullback (a ≫ b))) = _
  rw [completedPullback_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- The restricted pullback is the original paired-site map under the unit. -/
theorem siteDUnit_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (f : X ⟶ Y) :
    DerivedCategory.Plus.ι.map (completedPullback
        (ObjectProperty.homMk f.left : smoothScheme X.hom s ⟶ smoothScheme Y.hom t)) ≫
      siteDUnit X.hom s =
    siteDUnit Y.hom t ≫ (U(habiroToD N)).mapDerivedCategory.map (siteDPullback s t f) :=
  (extendCompleteDUnit N).naturality _

private theorem unitH_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).map
      (completedPullback (ObjectProperty.homMk f.left : smoothScheme X.hom s ⟶
        smoothScheme Y.hom t)) ≫ (siteDUnitH X.hom s i).hom =
    (siteDUnitH Y.hom t i).hom ≫ (U(habiroToD N)).map
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} D(N)) i).map (siteDPullback s t f)) := by
  let F := DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) i
  let e := mapDerivedCategoryHomologyIso (U(habiroToD N)) i
  let a : smoothScheme X.hom s ⟶ smoothScheme Y.hom t := ObjectProperty.homMk f.left
  change F.map (DerivedCategory.Plus.ι.map (completedPullback a)) ≫
      F.map (siteDUnit X.hom s) ≫ e.hom.app _ =
    (F.map (siteDUnit Y.hom t) ≫ e.hom.app _) ≫ _
  erw [← Category.assoc, ← F.map_comp, siteDUnit_naturality s t f, F.map_comp,
    Category.assoc, ← Functor.comp_map, e.hom.naturality, Category.assoc]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 104, equation (I.3.5.3.6).
The integral pullback on cohomology is exactly `qPullback` before inverting `h`. -/
theorem siteDH_naturality (s : Smooth X.hom) (t : Smooth Y.hom) (i : ℤ) (f : X ⟶ Y) :
    (DerivedCategory.homologyFunctor (ModuleCat.{0} D(N)) i).map (siteDPullback s t f) ≫
        (siteDH X.hom s i).hom =
      (siteDH Y.hom t i).hom ≫ ModuleCat.ofHom (qPullback s t i f) := by
  apply (cancel_epi (siteDH Y.hom t i).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply (cancel_mono (siteDH X.hom s i).inv).mp
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change ((DerivedCategory.homologyFunctor (ModuleCat.{0} D(N)) i).map
    (siteDPullback s t f)).hom ((siteDH Y.hom t i).inv x) =
      (siteDH X.hom s i).inv (qPullback s t i f x)
  rw [siteDH_inv_apply, siteDH_inv_apply, qPullback_apply]
  exact (ConcreteCategory.congr_hom (unitH_naturality s t i f) x).symm

end Pullback
end Masullo.Complete.BettiLattices
