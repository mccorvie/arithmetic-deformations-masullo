module

public import Masullo.PartII.Chapter3.Comparisons.UncompletedProper
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperSmoothCurveConstructibility.FiniteCoefficients.ExtendScalarsAdjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquareTransComposition
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import Masullo.PartII.Chapter3.Comparisons.UncompletedSiteCompletion_Imports

/-!
# The completed structure sheaf `𝒪̂_P` on `𝒫_fac(X/A)` and `C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)`

Paper: Complete Lemma II.3.3.3.1, p. 179; Theorem II.3.3.3.2, p. 180; Corollary II.3.3.3.4, p. 181.

For a normalized base `G` (`I = (h)`, `h` regular or zero), `X` over `A₀ = A/I` and the site
`𝒫_fac(X/A)` of Part II, Chapter 2, this file builds, in the pattern of
`Masullo.Complete.CrystallineSite.completedSheaf` (Part I, §I.3.2):

* `baseSheaf`, `quotientSheaf`, `quotientTower`, `completedSheaf`, `completionSheafMap`: the sheaf
  `Â ⊗_A 𝒪_fac`, the quotients `𝒪_fac / I^s` (cokernels of `h^s`), the completed structure sheaf
  `𝒪̂_P = lim_s 𝒪_fac / I^s` of `Â`-modules and the `A`-linear map `𝒪_fac → 𝒪̂_P`;
* `completedSiteCohomology`, `completionMap`: `C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` in `D⁺(Â)` and the
  map `C_A^fac(X) ⊗ᴸ_A Â → C_A(X)` (using that `Â` is flat over `A`, so restriction of scalars
  preserves injective sheaves and derived sections commute with it);
* `completedSheaf_derived`, `completedSiteCohomology_isCompletion`: the two statements of Lemma
  II.3.3.3.1;
* `completedSiteCohomology_iso_completedSiteComplex`: the identification with
  `LΛ_I C_A^fac(X)` of `UncompletedProper`, from which `site_proper_perfect`,
  `site_proper_finite`, `site_proper_finite_support` (Corollary II.3.3.3.4) and
  `site_etale_comparison`, `site_zariski_comparison`, `site_deRham_comparison`
  (Theorem II.3.3.3.2, c1–c3) on `𝒪̂_P` itself are deduced.
-/

public section
noncomputable section

/-! ### Torsion at fixed factorial order

Paper: Complete Lemma II.3.3.3.1, pp. 179–180. Regularity of the weight modulo
`h` lets us cancel `h^s` from `h^s x = bᵣ y` in the algebra of fractions.
Once `x = bᵣ z`, the inclusion `h^r ∈ Mᵣ` gives `h^r x ∈ Gᵣ`. -/

namespace Masullo.ADIV.AllOrders
open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
universe u
variable {A : Type u} [CommRing A] {G : Prism A}

section Reduction
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
variable (U : Presentation G R σ) (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K

section

/-- The smooth special fibre has local flat coordinates at the equations. -/
private theorem usc357_coordinates {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth) (x : σ → R)
    (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

/-- On coordinate opens use flatness. On the complementary opens the divided
power identity makes each positive integer a unit. -/
private theorem usc357_pd_regular {K : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    [Algebra K B] {J : Ideal B} {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (D : DividedPowerEnvelope K (algebraMap K B) J hJ)
    (hc : HasLocalFlatCoordinates (A := K) J) (hf : Module.Flat ℤ K)
    (n : ℕ) (hn : 0 < n) : IsRegular (n : D.object) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Ideal D.object)
    (D.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let D' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hJ b)
    let : Algebra D.object D'.object := (envelopeMapOfAlgebra le_rfl D D').toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl D D'
    obtain ⟨ht', hr⟩ := exists_ulift_coordinates t ht
    have hflat := flat_structureMap_of_coordinates (t ∘ ULift.down) ht' (by rwa [hr]) D'
    have hf' : (D'.structureMap.toRingHom.comp (algebraMap ℤ K)).Flat :=
      RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr hf) hflat
    have hreg := RingHom.Flat.map_mem_nonZeroDivisors hf'
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0))
    rw [map_natCast, ← isRegular_iff_mem_nonZeroDivisors] at hreg
    have he := congrArg (algebraMap D.object D'.object) hz
    rw [map_mul, map_natCast, map_zero] at he
    have hzero := (isLeftRegular_iff_right_eq_zero_of_mul.mp hreg.left) _ he
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (D.algebraMap.toRingHom b)) D'.object z).mp hzero
    exact ⟨m, hm⟩
  · have hmem := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)
    have hd : (n : D.object) ∣ D.algebraMap.toRingHom b ^ n := by
      rw [← D.object.dividedPowers.factorial_mul_dpow_eq_pow hmem]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.dvd_factorial hn le_rfl)) _
    obtain ⟨y, hy⟩ := hd
    exact ⟨n, show D.algebraMap.toRingHom b ^ n * z = 0 by
      rw [hy, mul_comm (n : D.object) y, mul_assoc, hz, mul_zero]⟩

include N in
private theorem usc357_special_regular (n : ℕ) (hn : 0 < n) :
    IsRegular (n : U.pdEnvelope.object) := by
  have := U.finite
  have hs : Function.Surjective U.baseEval := fun y =>
    (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I) U.gen ▸ U.adjoin ▸
      Algebra.mem_top : y ∈ (MvPolynomial.aeval (R := A ⧸ G.I) U.gen).range)
  have hk : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  have hc := usc357_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hk U.gen hs
  exact usc357_pd_regular (K := botDPRing (A ⧸ G.I))
    (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.pdEnvelope hc N.flat n hn

private theorem usc357_weight_regular (ρ : U.Reduction N ch) (r : ℕ) :
    IsRegular (ρ.hom (algebraMap A F (N.b r))) := by
  let f := ρ.hom.comp (algebraMap A F)
  let g := Ideal.Quotient.lift G.I f fun a ha =>
    RingHom.mem_ker.mp (ρ.ker.ge (Ideal.mem_map_of_mem _ ha))
  suffices IsRegular (g (Ideal.Quotient.mk G.I (MixedOrders.weight N.d r))) from this
  rw [MixedOrders.weight_residue N.residue_mixed, MixedOrders.primeWeight, map_prod, map_prod]
  refine IsRegular.prod fun i hi => ?_
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff i).mp (Finset.mem_filter.mp hi).2
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [map_pow, N.residue_primePow ⟨p, hp⟩ a, map_pow, map_natCast]
  exact (usc357_special_regular U N p hp.pos).pow _
local notation "P" => MvPolynomial σ A
local notation "S" => Algebra.algebraMapSubmonoid P N.denoms
local notation "L" => Localization S
private theorem usc357_regular (h : A) (hh : IsLeftRegular h) :
    IsLeftRegular (algebraMap A F h) := by
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := L) (isLeftRegular_iff_isRegular.mp hh)
  have hf : IsSMulRegular F h := fun _ _ hxy => Subtype.ext (hs (congrArg Subtype.val hxy))
  intro x y hxy
  apply hf
  simpa only [Algebra.smul_def] using hxy

private theorem usc357_cancel {B : Type*} [CommRing B] (h b : B) (M : Ideal B) (r : ℕ)
    (hh : IsLeftRegular h) (hr : h ^ r ∈ M)
    (hb : ∀ z : B, b * z ∈ Ideal.span {h} → z ∈ Ideal.span {h})
    (k : ℕ) (x y : B) (e : h ^ k * x = b * y) :
    ∃ w ∈ M, h ^ r * x = b * w := by
  have aux : ∀ (i : ℕ) (z : B), h ^ i * x = b * z → ∃ t, x = b * t := by
    intro i
    induction i with
    | zero =>
      intro z hz
      exact ⟨z, by simpa only [pow_zero, one_mul] using hz⟩
    | succ i ih =>
      intro z hz
      rw [pow_succ', mul_assoc] at hz
      have hd : b * z ∈ Ideal.span {h} :=
        Ideal.mem_span_singleton.mpr ⟨_, hz.symm⟩
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (hb z hd)
      exact ih u (hh (hz.trans (mul_left_comm b h u)))
  obtain ⟨t, ht⟩ := aux k y e
  exact ⟨h ^ r * t, Ideal.mul_mem_right _ _ hr, by rw [ht, mul_left_comm (h ^ r) b]⟩

private theorem usc357_weighted (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r s : ℕ) (x : F)
    (hx : algebraMap A F h ^ s * x ∈ U.weighted N ch r) :
    algebraMap A F h ^ r * x ∈ U.weighted N ch r := by
  obtain ⟨ρ⟩ := exists_reduction_proved U N ch
  have hb (z : F) (hz : algebraMap A F (N.b r) * z ∈ Ideal.span {algebraMap A F h}) :
      z ∈ Ideal.span {algebraMap A F h} := by
    have hk : RingHom.ker ρ.hom = Ideal.span {algebraMap A F h} :=
      ρ.ker.trans (by rw [hI, Ideal.map_span, Set.image_singleton])
    rw [← hk, RingHom.mem_ker] at hz ⊢
    rw [map_mul] at hz
    exact (isLeftRegular_iff_right_eq_zero_of_mul.mp
      (usc357_weight_regular U N ch ρ r).left) _ hz
  have hr : algebraMap A F h ^ r ∈ U.order N ch r := by
    have he : U.eta N ch r (algebraMap A F h) = U.polyJet r (algebraMap A P h) :=
      U.tau_algebraMap N r (algebraMap A P h)
    rw [Presentation.order, RingHom.mem_ker, map_pow, he, ← map_pow, Presentation.polyJet,
      RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
    exact Ideal.pow_mem_pow (U.base_le_K (Ideal.mem_map_of_mem _
      (hI.symm ▸ Ideal.subset_span rfl))) r
  obtain ⟨y, _, hy⟩ := (mem_weightedKernel_iff _ _ _).mp hx
  obtain ⟨w, hw, he⟩ := usc357_cancel _ _ _ _ (usc357_regular U N ch h hh) hr hb s x y hy.symm
  exact (mem_weightedKernel_iff _ _ _).mpr ⟨w, hw, he.symm⟩

private theorem usc357_level (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) (r : ℕ+) (s : ℕ)
    (x : F ⧸ N.factorialLevel ch U.base_le_K r)
    (hx : algebraMap A (F ⧸ N.factorialLevel ch U.base_le_K r) h ^ s * x = 0) :
    algebraMap A (F ⧸ N.factorialLevel ch U.base_le_K r) h ^ r.val * x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mk_algebraMap, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, ← U.weighted_eq_factorialLevel] at hx ⊢
  exact usc357_weighted U N ch h hh hI _ _ x hx

end
end Reduction
end Masullo.ADIV.AllOrders

namespace Masullo.ADIV.UncompletedSiteCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.ADIV.UncompletedProper

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

/-! ### Derived completion over `Â`: universal property modulo `I` -/

section DerivedCompletionCore

open CategoryTheory.Pretriangulated
open Masullo.ADIV.CompletedSupplements
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Core

open scoped Pointwise
open CochainComplex.DerivedExtensionScalars

variable {R : Type u} [CommRing R]

private theorem p28usc_zero_of_complete (M : DerivedCategory (ModuleCat.{u} R)) (x : R)
    (hc : IsDerivedCompleteAt M x) (hi : IsIso (x • 𝟙 M)) : IsZero M := by
  let e := asIso (x • 𝟙 M)
  let f : ℕ → End M := fun n => (End.of e.inv) ^ n
  let p := Pi.lift (fun n => (f n).asHom)
  have hp : p ≫ oneSubSmulShift M x = 0 := by
    apply Pi.hom_ext
    intro n
    dsimp only [p]
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, zero_comp, sub_eq_zero]
    have h : (f (n + 1)).asHom = (f n).asHom ≫ e.inv := by
      dsimp only [f]
      rw [pow_succ']
      rfl
    rw [h, ← Linear.comp_smul]
    have he : x • e.inv = 𝟙 M := by
      have j : e.inv ≫ (x • 𝟙 M) = 𝟙 M := e.inv_hom_id
      rwa [Linear.comp_smul, Category.comp_id] at j
    rw [he, Category.comp_id]
  have : IsIso (oneSubSmulShift M x) := hc
  have he : p = 0 := (cancel_mono (oneSubSmulShift M x)).mp (hp.trans zero_comp.symm)
  rw [IsZero.iff_id_eq_zero]
  have h₀ := Pi.lift_comp_π (fun n => (f n).asHom) 0
  change p ≫ _ = 𝟙 M at h₀
  rw [he, zero_comp] at h₀
  exact h₀.symm

private theorem p28usc_scalar_iso (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hf : ∀ i, Module.Flat R (P.X i))
    (hz : let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
      IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj P))) :
    IsIso (s • 𝟙 (DerivedCategory.Q.obj P)) := by
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  let U := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let V := F ⋙ U
  let η := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit
  let q (L : ModuleCat.{u} R) : V.obj L ≃ₗ[R] L ⧸ (I • (⊤ : Submodule R L)) :=
    TensorProduct.quotTensorEquivQuotSMul L I
  have hq (L : ModuleCat.{u} R) (x : L) :
      q L (η.app L x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  have hker (L : ModuleCat.{u} R) (x : L) : η.app L x = 0 ↔ x ∈ s • (⊤ : Submodule R L) := by
    rw [← (q L).map_eq_zero_iff, hq, Submodule.Quotient.mk_eq_zero, hs,
      Submodule.ideal_span_singleton_smul]
  have hepi (L : ModuleCat.{u} R) : Epi (η.app L) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q L z)
    exact ⟨x, (q L).injective ((hq L x).trans hx)⟩
  let ρ : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj P :=
    { f n := η.app (P.X n)
      comm' _ _ _ := (η.naturality _).symm }
  let T := (F.mapHomologicalComplex (.up ℤ)).obj P
  have hz' : IsZero (DerivedCategory.Q.obj ((V.mapHomologicalComplex _).obj P)) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro i
    have h₁ : IsZero (T.homology i) :=
      ((DerivedCategory.homologyFunctor _ i).map_isZero hz).of_iso
        ((DerivedCategory.homologyFunctorFactors _ i).app T).symm
    let e : ((V.mapHomologicalComplex _).obj P).homology i ≅ U.obj (T.homology i) :=
      (T.sc i).mapHomologyIso U
    exact (U.map_isZero h₁).of_iso (((DerivedCategory.homologyFunctorFactors _ i).app _) ≪≫ e)
  rcases hr with rfl | hr
  · have (n : ℤ) : IsIso (ρ.f n) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (ModuleCat.epi_iff_surjective _).mp (hepi _)⟩
      intro x hx
      simpa only [zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot] using (hker _ x).mp hx
    have : IsIso ρ := HomologicalComplex.Hom.isIso_of_components _
    have h₀ := hz'.of_iso (DerivedCategory.Q.mapIso (asIso ρ))
    rw [IsZero.iff_id_eq_zero] at h₀
    rw [zero_smul, ← h₀]
    infer_instance
  · let S := ShortComplex.mk (s • 𝟙 P) ρ (by
      ext n x
      exact (hker (P.X n) _).mpr ⟨x, trivial, rfl⟩)
    have hS : S.ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro n
      have hreg : IsSMulRegular (P.X n) s :=
        Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all s)).mpr hr)
      refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hreg) (hepi _)
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, _, hy⟩ := (hker _ x).mp hx
      exact ⟨y, hy⟩
    have ht := DerivedCategory.triangleOfSES_distinguished hS
    have he : IsIso (DerivedCategory.Q.map (s • 𝟙 P)) :=
      (Triangle.isZero₃_iff_isIso₁ _ ht).mp hz'
    rwa [Functor.map_smul, DerivedCategory.Q.map_id] at he

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). If `W ⊗^L R/(s)` vanishes then `s` acts invertibly on `W`. -/
private theorem p28usc_invertible_of_reduction_zero (I : Ideal R) (s : R) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) (W : DerivedCategory (ModuleCat.{u} R))
    (hz : IsZero ((derivedBaseChange (Ideal.Quotient.mk I)).obj W)) : IsIso (s • 𝟙 W) := by
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u}
    (DerivedCategory.Q.objPreimage W)
  let e : DerivedCategory.Q.obj P ≅ W :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso W
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  have hi := D.comparison_isIso_of_kFlat P hP
  have := p28usc_scalar_iso I s hs hr P hf
    (hz.of_iso (D.functor.mapIso e.symm ≪≫ @asIso _ _ _ _ (D.comparison.app P) hi).symm)
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  infer_instance

section ReductionUnit

private abbrev p28usc_res {S : Type u} [CommRing S] (φ : R →+* S) :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory

private theorem p28usc_map_smul {S : Type u} [CommRing S] (φ : R →+* S) (a : R)
    (X : DerivedCategory (ModuleCat.{u} S)) :
    (p28usc_res φ).map (φ a • 𝟙 X) = a • 𝟙 ((p28usc_res φ).obj X) := by
  let e := (DerivedCategory.Q (C := ModuleCat.{u} S)).objObjPreimageIso X
  let Y := (DerivedCategory.Q (C := ModuleCat.{u} S)).objPreimage X
  have h0 : ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (φ a • 𝟙 Y) = a • 𝟙 _ := by
    ext n x
    rfl
  have h1 : (p28usc_res φ).map (φ a • 𝟙 (DerivedCategory.Q.obj Y)) = a • 𝟙 _ := by
    have hn := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.naturality
      (φ a • 𝟙 Y)
    rw [← cancel_mono ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryFactors.hom.app Y)]
    have h2 : φ a • 𝟙 (DerivedCategory.Q.obj Y) = DerivedCategory.Q.map (φ a • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h2]
    refine hn.trans ?_
    have h3 := (congrArg (DerivedCategory.Q (C := ModuleCat.{u} R)).map h0).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    refine (congrArg (_ ≫ ·) h3).trans ?_
    refine (Linear.comp_smul _ _ _ _ a _).trans ?_
    refine (congrArg (a • ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ a _ _).symm
    exact congrArg (a • ·) (Category.id_comp _).symm
  rw [← cancel_epi ((p28usc_res φ).map e.hom), ← CategoryTheory.Functor.map_comp, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h1, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Restriction of scalars along `R → R/I` lands in derived `I`-complete objects: `I` acts by zero. -/
private theorem p28usc_res_complete (I : Ideal R) (T : DerivedCategory (ModuleCat.{u} (R ⧸ I))) :
    _root_.IsDerivedComplete I ((p28usc_res (Ideal.Quotient.mk I)).obj T) := by
  intro x hx
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨1, ?_⟩
  refine End.ext ?_
  rw [pow_one]
  have h := p28usc_map_smul (Ideal.Quotient.mk I) x T
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_smul, Functor.map_zero] at h
  show x • 𝟙 _ = (0 : End _).asHom
  rw [← h]
  simp


/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Derived completion at a finitely generated ideal does not change the derived reduction modulo
that ideal (copy of the private `Masullo.ADIV.UncompletedProper.p28ii3334_reduction_unit`). -/
theorem isIso_reduction_completionUnit {I : Ideal R} (hI : I.FG)
    (Z : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk I)).map ((completionUnit I hI).app Z)) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (Ideal.Quotient.mk I)
  let adj := @CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, 0}
    R (R ⧸ I) _ _ (Ideal.Quotient.mk I) _ _ D.functor D.comparison D.isLeftDerived
  have hc := DerivedCompletion.derivedCompletion_isReflection R
    (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at hc
  show IsIso (D.functor.map ((completionUnit I hI).app Z))
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have hb := hc.2 Z ((p28usc_res (Ideal.Quotient.mk I)).obj T) (p28usc_res_complete I T)
  have e : (fun g : D.functor.obj ((completionFunctor I hI).obj Z) ⟶ T =>
      D.functor.map ((completionUnit I hI).app Z) ≫ g) =
      (adj.homEquiv Z T).symm ∘ (fun g => (completionUnit I hI).app Z ≫ g) ∘
        adj.homEquiv ((completionFunctor I hI).obj Z) T := by
    funext g
    simp only [Function.comp_apply]
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [e]
  exact (adj.homEquiv Z T).symm.bijective.comp (hb.comp (adj.homEquiv _ T).bijective)

end ReductionUnit

end Core

section Main

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}

private theorem p28usc_exists_gen (N : AllOrders.Normalized G) :
    ∃ h : A, G.I = Ideal.span {h} ∧ (h = 0 ∨ IsLeftRegular h) := by
  rcases N.principal with hI | ⟨h, hr, hI⟩
  · exact ⟨0, by rw [hI]; exact (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
  · exact ⟨h, hI, Or.inr hr⟩

private theorem p28usc_gen_data (N : AllOrders.Normalized G) :
    ∃ x : AdicCompletion G.I A, completedIdeal G = Ideal.span {x} ∧ (x = 0 ∨ IsLeftRegular x) := by
  obtain ⟨h, hI, hr⟩ := p28usc_exists_gen N
  refine ⟨algebraMap A (AdicCompletion G.I A) h, ?_, ?_⟩
  · rw [completedIdeal, hI, Ideal.map_span, Set.image_singleton]
  · rcases hr with rfl | hr
    · exact Or.inl (map_zero _)
    · right
      have := N.noetherian
      have hreg : IsSMulRegular (AdicCompletion G.I A) h :=
        Module.Flat.isSMulRegular_of_isRegular ((Commute.isRegular_iff (Commute.all h)).mpr hr)
      intro a b hab
      apply hreg
      simpa only [Algebra.smul_def] using hab

private theorem p28usc_inv (N : AllOrders.Normalized G) :
    ∃ x : AdicCompletion G.I A, completedIdeal G = Ideal.span {x} ∧
      ∀ W : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A)),
        IsZero ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).obj W) →
          IsIso (x • 𝟙 W) := by
  obtain ⟨x, hx, hr⟩ := p28usc_gen_data N
  exact ⟨x, hx, fun W hz => p28usc_invertible_of_reduction_zero _ x hx hr W hz⟩

private theorem p28usc_eq_zero {W Y : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))}
    {x : AdicCompletion G.I A} (hxI : x ∈ completedIdeal G) (hi : IsIso (x • 𝟙 W))
    (hY : _root_.IsDerivedComplete (completedIdeal G) Y) (g : W ⟶ Y) : g = 0 := by
  refine DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective (hY x hxI) ?_ g
  exact (isIso_iff_coyoneda_map_bijective _).mp hi Y

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Maps from an object with vanishing derived reduction modulo `IÂ` to a derived `IÂ`-complete
object vanish. -/
theorem eq_zero_of_reduction_zero (N : AllOrders.Normalized G)
    {W Y : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))}
    (hz : IsZero ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).obj W))
    (hY : _root_.IsDerivedComplete (completedIdeal G) Y) (g : W ⟶ Y) : g = 0 := by
  obtain ⟨x, hx, hinv⟩ := p28usc_inv N
  exact p28usc_eq_zero (hx ▸ Ideal.subset_span (Set.mem_singleton x)) (hinv W hz) hY g

private theorem p28usc_bijective_of_orthogonal
    {K C W Y : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))}
    {η : K ⟶ C} {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang _)
    (h₀ : ∀ f : W ⟶ Y, f = 0) (h₁ : ∀ f : W⟦(-1 : ℤ)⟧ ⟶ Y, f = 0) :
    Function.Bijective (fun f : C ⟶ Y => η ≫ f) := by
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [h₀ k, comp_zero]))
  · intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f (h₁ _)
    exact ⟨g, hg.symm⟩

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). A map which is an isomorphism modulo `IÂ` induces a bijection on maps to every derived
`IÂ`-complete object (no completeness of source or target is needed). -/
theorem bijective_precomp_of_reduction (N : AllOrders.Normalized G)
    {K C Y : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))} (η : K ⟶ C)
    (hη : IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map η))
    (hY : _root_.IsDerivedComplete (completedIdeal G) Y) :
    Function.Bijective (fun g : C ⟶ Y => η ≫ g) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (Ideal.Quotient.mk (completedIdeal G))
  have hW : IsZero ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).obj W) :=
    Triangle.isZero₃_of_isIso₁ _ (D.functor.map_distinguished _ hd) hη
  obtain ⟨x, hx, hinv⟩ := p28usc_inv N
  have hxI : x ∈ completedIdeal G := hx ▸ Ideal.subset_span (Set.mem_singleton x)
  have hi := hinv W hW
  have hi1 : IsIso (x • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
    rw [← (shiftFunctor _ (-1 : ℤ)).map_id, ← Functor.map_smul]
    infer_instance
  exact p28usc_bijective_of_orthogonal hd (p28usc_eq_zero hxI hi hY)
    (p28usc_eq_zero hxI hi1 hY)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Existence and uniqueness of the identification with the derived completion. -/
theorem existsUnique_iso_completion (N : AllOrders.Normalized G)
    {K Y : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))} (η : K ⟶ Y)
    (hY : _root_.IsDerivedComplete (completedIdeal G) Y)
    (hη : IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map η)) :
    ∃! φ : Y ≅ (completionFunctor (completedIdeal G) completedIdeal_fg).obj K,
      η ≫ φ.hom = (completionUnit (completedIdeal G) completedIdeal_fg).app K := by
  have hc := DerivedCompletion.derivedCompletion_isReflection (AdicCompletion G.I A)
    (completionGenerators (completedIdeal G) completedIdeal_fg).val
  rw [(completionGenerators (completedIdeal G) completedIdeal_fg).property] at hc
  have hK : _root_.IsDerivedComplete (completedIdeal G)
      ((completionFunctor (completedIdeal G) completedIdeal_fg).obj K) := hc.1 K
  have hb := bijective_precomp_of_reduction N η hη hK
  have hbY := bijective_precomp_of_reduction N η hη hY
  obtain ⟨g, hg⟩ := hb.surjective ((completionUnit (completedIdeal G) completedIdeal_fg).app K)
  obtain ⟨k, hk⟩ := (hc.2 K Y hY).surjective η
  change η ≫ g = _ at hg
  change (completionUnit (completedIdeal G) completedIdeal_fg).app K ≫ k = η at hk
  have h1 : k ≫ g = 𝟙 _ := by
    apply (hc.2 K _ hK).injective
    change (completionUnit (completedIdeal G) completedIdeal_fg).app K ≫ k ≫ g =
      (completionUnit (completedIdeal G) completedIdeal_fg).app K ≫ 𝟙 _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hk).trans
      (hg.trans (Category.comp_id _).symm))
  have h2 : g ≫ k = 𝟙 _ := by
    apply hbY.injective
    change η ≫ g ≫ k = η ≫ 𝟙 _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) hg).trans
      (hk.trans (Category.comp_id _).symm))
  refine ⟨⟨g, k, h2, h1⟩, hg, fun φ' hφ' => ?_⟩
  exact Iso.ext (hb.injective (hφ'.trans hg.symm))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Derived completion inverts maps which are isomorphisms modulo `IÂ`. -/
theorem isIso_completion_map (N : AllOrders.Normalized G)
    {K K' : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))} (g : K ⟶ K')
    (hg : IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map g)) :
    IsIso ((completionFunctor (completedIdeal G) completedIdeal_fg).map g) := by
  have hc := DerivedCompletion.derivedCompletion_isReflection (AdicCompletion G.I A)
    (completionGenerators (completedIdeal G) completedIdeal_fg).val
  rw [(completionGenerators (completedIdeal G) completedIdeal_fg).property] at hc
  let F := completionFunctor (completedIdeal G) completedIdeal_fg
  let u := completionUnit (completedIdeal G) completedIdeal_fg
  have hFg : IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map (F.map g)) := by
    have hn : u.app K ≫ F.map g = g ≫ u.app K' := (u.naturality g).symm
    have h1 := isIso_reduction_completionUnit (I := completedIdeal G) completedIdeal_fg K
    have h2 := isIso_reduction_completionUnit (I := completedIdeal G) completedIdeal_fg K'
    have h3 : IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map
        (u.app K ≫ F.map g)) := by
      rw [hn, Functor.map_comp]
      infer_instance
    rw [Functor.map_comp] at h3
    exact (isIso_comp_left_iff _ _).mp h3
  have hK : _root_.IsDerivedComplete (completedIdeal G) (F.obj K) := hc.1 K
  have hK' : _root_.IsDerivedComplete (completedIdeal G) (F.obj K') := hc.1 K'
  have hb := bijective_precomp_of_reduction N (F.map g) hFg hK
  have hb' := bijective_precomp_of_reduction N (F.map g) hFg hK'
  obtain ⟨ψ, hψ⟩ := hb.surjective (𝟙 _)
  change F.map g ≫ ψ = 𝟙 _ at hψ
  refine ⟨ψ, hψ, ?_⟩
  apply hb'.injective
  change F.map g ≫ ψ ≫ F.map g = F.map g ≫ 𝟙 _
  rw [← Category.assoc, hψ, Category.id_comp, Category.comp_id]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The derived `IÂ`-completion of any object is derived `IÂ`-complete. -/
theorem isDerivedComplete_completion
    (Z : DerivedCategory (ModuleCat.{u} (AdicCompletion G.I A))) :
    _root_.IsDerivedComplete (completedIdeal G)
      ((completionFunctor (completedIdeal G) completedIdeal_fg).obj Z) := by
  have hc := DerivedCompletion.derivedCompletion_isReflection (AdicCompletion G.I A)
    (completionGenerators (completedIdeal G) completedIdeal_fg).val
  rw [(completionGenerators (completedIdeal G) completedIdeal_fg).property] at hc
  exact hc.1 Z

end Main

end DerivedCompletionCore

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Sheafification for `Â`-modules on the site `𝒫_fac(X/A)` (pinned, since the generic instance
search gets stuck on universes). -/
local instance p28usc_hasSheafify (R : Type u) [CommRing R]
    (J : GrothendieckTopology (EtaleChart f N k)) : HasSheafify J (ModuleCat.{u} R) :=
  instHasSheafifyModule R J

/-! ### The generator of `I` -/

theorem exists_generator (N : AllOrders.Normalized G) : ∃ h : A, G.I = Ideal.span {h} ∧ (h = 0 ∨ IsLeftRegular h) := by
  rcases N.principal with hI | ⟨h, hr, hI⟩
  · exact ⟨0, by rw [hI]; exact (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
  · exact ⟨h, hI, Or.inr hr⟩

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). A generator `h` of `I`, regular unless zero. -/
@[expose] def generator (N : AllOrders.Normalized G) : A := (exists_generator N).choose

theorem generator_spec (N : AllOrders.Normalized G) :
    G.I = Ideal.span {generator N} ∧ (generator N = 0 ∨ IsLeftRegular (generator N)) :=
  (exists_generator N).choose_spec

section Local
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

private theorem usc357_chart [Smooth f] (C : Chart f) (a : ℕ) (r : ℕ+) (s : ℕ)
    (x : C.Level N k a r) (hx : algebraMap A (C.Level N k a r) (generator N) ^ s * x = 0) :
    algebraMap A (C.Level N k a r) (generator N) ^ r.val * x = 0 := by
  rcases generator_spec N with ⟨hI, hz | hh⟩
  · rw [hz, map_zero, zero_pow r.pos.ne', zero_mul]
  let := (chartScalars f C.U).toAlgebra
  have hgen : Algebra.adjoin (A ⧸ G.I) (Set.range (Subtype.val : C.V → C.U.left.unop)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact top_unique fun x _ => C.generates x
  let U : AllOrders.Presentation G C.U.left.unop (C.Variables a) :=
    { finite := inferInstanceAs (Finite (Fin (a + 1) × C.V))
      gen := fun i => i.2.val
      adjoin := by
        refine top_unique (hgen.symm.trans_le (Algebra.adjoin_mono ?_))
        rintro _ ⟨v, rfl⟩
        exact ⟨(0, v), rfl⟩
      smooth := etaleAlgebra_smooth f C.U }
  exact AllOrders.usc357_level U N k _ hh hI r s x hx

private theorem usc357_flat {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) (t : A) (k r : ℕ) (hk : ∀ x : A, t ^ k * x = 0 → t ^ r * x = 0)
    (x : B) (hx : f t ^ k * x = 0) : f t ^ r * x = 0 := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  have he : ∑ _ : Unit, t ^ k • x = 0 := by
    rw [Fintype.sum_unique, Algebra.smul_def, map_pow]
    exact hx
  obtain ⟨m, a, y, ha, hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => t ^ k) (x := fun _ => x) he
  suffices t ^ r • x = 0 by
    rw [Algebra.smul_def, map_pow] at this
    exact this
  have hxsum : x = ∑ j, a () j • y j := ha ()
  rw [hxsum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_smul, hk _ (by simpa only [Fintype.sum_unique] using hy j), zero_smul]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. On an affine étale chart of
order `r`, multiplication by `h^r` kills every section killed by a power of `h`. -/
private theorem usc357_chartTorsion [Smooth f] (W : EtaleChart f N k)
    (s : ℕ) (x : W.W.left.unop) (hx : EtaleChart.scalars N k W (generator N) ^ s * x = 0) :
    EtaleChart.scalars N k W (generator N) ^ (OrderDual.ofDual W.index.2).val * x = 0 := by
  have hf : (Spec.preimage W.W.hom).hom.Flat := by
    exact Flat.SpecMap_iff.mp ((Spec.map_preimage W.W.hom).symm ▸
      (Etale.iff_flat_and_formallyUnramified.mp (W.W.prop : Etale W.W.hom)).1)
  exact usc357_flat _ hf _ _ _
    (usc357_chart N k W.index.1.1 W.index.1.2.len (OrderDual.ofDual W.index.2) s) x hx

end Local

/-! ### The tower of quotient sheaves -/

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The site `𝒫_fac(X/A)` topology. -/
local notation "𝒥" => EtaleChart.topology f N k

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The base change `Â ⊗_A 𝒪_fac` as a sheaf of `Â`-modules. -/
@[expose] def baseSheaf : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A)) :=
  (extendScalarsSheaf.{0} (EtaleChart.topology f N k) A (AdicCompletion G.I A)
    (algebraMap A (AdicCompletion G.I A))).obj (EtaleChart.structureSheaf f N k)


/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Multiplication by `h ^ s` on a sheaf of `Â`-modules, `h` the generator of `I`. -/
@[expose] def hPowMul (s : ℕ)
    (F : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A))) : F ⟶ F :=
  (algebraMap A (AdicCompletion G.I A) (generator N) ^ s) • 𝟙 F

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). On each object of the site, `hPowMul` is multiplication by `h ^ s`. -/
theorem hPowMul_app (s : ℕ)
    (F : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A)))
    (W : (EtaleChart f N k)ᵒᵖ) :
    (hPowMul f N k s F).hom.app W =
      (algebraMap A (AdicCompletion G.I A) (generator N) ^ s) • 𝟙 (F.obj.obj W) := by rfl

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The quotient sheaf `𝒪_fac / I^s`: the cokernel of multiplication by `h ^ s` on `Â ⊗_A 𝒪_fac`. -/
@[expose] def quotientSheaf (s : ℕ) :
    Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A)) :=
  cokernel (hPowMul f N k s (baseSheaf f N k))

theorem hPowMul_succ (s : ℕ) :
    hPowMul f N k (s + 1) (baseSheaf f N k) =
      hPowMul f N k 1 (baseSheaf f N k) ≫ hPowMul f N k s (baseSheaf f N k) := by
  simp only [hPowMul, pow_one, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  rw [pow_succ]

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The quotient maps `Â ⊗ 𝒪_fac → 𝒪_fac / I^s`. -/
@[expose] def quotientProjection (s : ℕ) : baseSheaf f N k ⟶ quotientSheaf f N k s :=
  cokernel.π (hPowMul f N k s (baseSheaf f N k))

theorem hPowMul_quotientProjection (s : ℕ) :
    hPowMul f N k s (baseSheaf f N k) ≫ quotientProjection f N k s = 0 :=
  cokernel.condition _

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The transition map `𝒪_fac/I^{s+1} → 𝒪_fac/I^s`. -/
@[expose] def quotientSheafMap (s : ℕ) : quotientSheaf f N k (s + 1) ⟶ quotientSheaf f N k s :=
  cokernel.desc _ (quotientProjection f N k s) (by
    rw [hPowMul_succ, Category.assoc, hPowMul_quotientProjection, comp_zero])

theorem quotientProjection_quotientSheafMap (s : ℕ) :
    quotientProjection f N k (s + 1) ≫ quotientSheafMap f N k s = quotientProjection f N k s :=
  cokernel.π_desc _ _ _

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The tower `s ↦ 𝒪_fac / I^s`. -/
@[expose] def quotientTower :
    ℕᵒᵖ ⥤ Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A)) :=
  Functor.ofOpSequence (X := fun s => quotientSheaf f N k s) (quotientSheafMap f N k)

theorem quotientTower_map_succ (s : ℕ) :
    (quotientTower f N k).map (homOfLE (s.le_add_right 1)).op = quotientSheafMap f N k s :=
  Functor.ofOpSequence_map_homOfLE_succ _ s

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The completed structure sheaf `𝒪̂_P = lim_s 𝒪_fac / I^s`. -/
@[expose] def completedSheaf :
    Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A)) :=
  limit (quotientTower f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The projection `𝒪̂_P → 𝒪_fac / I^s`. -/
@[expose] def completedProjection (s : ℕ) : completedSheaf f N k ⟶ quotientSheaf f N k s :=
  limit.π (quotientTower f N k) ⟨s⟩

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The cone on the tower with vertex `Â ⊗ 𝒪_fac`. -/
@[expose] def completionCone : Cone (quotientTower f N k) :=
  Cone.mk (baseSheaf f N k)
    (NatTrans.ofOpSequence (F := (Functor.const ℕᵒᵖ).obj (baseSheaf f N k))
      (G := quotientTower f N k) (fun s => quotientProjection f N k s) (fun s => by
        rw [Functor.const_obj_map, quotientTower_map_succ]
        exact (Category.id_comp (quotientProjection f N k s)).trans
          (quotientProjection_quotientSheafMap f N k s).symm))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The `Â`-linear completion map `Â ⊗ 𝒪_fac → 𝒪̂_P`. -/
@[expose] def baseCompletionMap : baseSheaf f N k ⟶ completedSheaf f N k :=
  limit.lift (quotientTower f N k) (completionCone f N k)

theorem baseCompletionMap_completedProjection (s : ℕ) :
    baseCompletionMap f N k ≫ completedProjection f N k s = quotientProjection f N k s :=
  limit.lift_π (completionCone f N k) (op s)


/-! ### Comparison with the uncompleted structure sheaf -/

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Restriction of scalars `A → Â` of sheaves of modules on `𝒫_fac(X/A)`. -/
@[expose] def restrictSheaf :
    Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A)) ⥤
      Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A) :=
  sheafCompose (EtaleChart.topology f N k)
    (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Extension of scalars `A → Â` of sheaves of modules is left adjoint to `restrictSheaf`. -/
@[expose] def baseChangeAdj :
    extendScalarsSheaf.{0} (EtaleChart.topology f N k) A (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A)) ⊣ restrictSheaf f N k :=
  extendScalarsSheafAdj.{0} (EtaleChart.topology f N k) A (AdicCompletion G.I A)
    (algebraMap A (AdicCompletion G.I A))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The `A`-linear completion map `𝒪_fac → 𝒪̂_P`, the target viewed as a sheaf of `A`-modules. -/
@[expose] def completionSheafMap :
    EtaleChart.structureSheaf f N k ⟶ (restrictSheaf f N k).obj (completedSheaf f N k) :=
  (baseChangeAdj f N k).unit.app _ ≫ (restrictSheaf f N k).map (baseCompletionMap f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). `C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` in `D⁺(Â)`. -/
@[expose] def completedSiteCohomology : DerivedCategory.Plus (ModuleCat.{u} (AdicCompletion G.I A)) :=
  (derivedGlobalSections (AdicCompletion G.I A) (EtaleChart.topology f N k)).obj
    (DerivedCategory.Plus.Q.obj (inDegreeZero (completedSheaf f N k)))

theorem completedSiteCohomology_def : completedSiteCohomology f N k =
    (derivedGlobalSections (AdicCompletion G.I A) (EtaleChart.topology f N k)).obj
      (DerivedCategory.Plus.Q.obj (inDegreeZero (completedSheaf f N k))) := by rfl

/-! ### The residue map `A/I → Â/IÂ` and base change -/

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map of special fibres `A/I → Â/IÂ`. -/
@[expose] def residue (G : AllOrders.Prism A) :
    A ⧸ G.I →+* AdicCompletion G.I A ⧸ completedIdeal G :=
  Ideal.quotientMap (completedIdeal G) (algebraMap A (AdicCompletion G.I A)) Ideal.le_comap_map

theorem residue_mk (a : A) : residue G (Ideal.Quotient.mk G.I a) =
    Ideal.Quotient.mk (completedIdeal G) (algebraMap A (AdicCompletion G.I A) a) := by rfl

private def p28usc_congr {R T : Type u} [CommRing R] [CommRing T] {k l : R →+* T} (h : k = l) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} k).functor ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0} l).functor := by
  subst h
  exact Iso.refl _

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Reducing the derived base change `A → Â` modulo `IÂ` is the base change along the residue map
of the reduction modulo `I`, naturally. -/
private def p28usc_squareIso (G : AllOrders.Prism A) :
    derivedBaseChange (algebraMap A (AdicCompletion G.I A)) ⋙
        derivedBaseChange (Ideal.Quotient.mk (completedIdeal G)) ≅
      derivedBaseChange (Ideal.Quotient.mk G.I) ⋙ derivedBaseChange (residue G) :=
  have h : (Ideal.Quotient.mk (completedIdeal G)).comp (algebraMap A (AdicCompletion G.I A)) =
      (residue G).comp (Ideal.Quotient.mk G.I) := RingHom.ext fun a => (residue_mk a).symm
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, 0}
    (algebraMap A (AdicCompletion G.I A)) (Ideal.Quotient.mk (completedIdeal G)) ≪≫
  p28usc_congr h ≪≫
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp.{u, 0}
    (Ideal.Quotient.mk G.I) (residue G)).symm

/-! ### The comparison map and the universal property -/

section Acyclic

private theorem p28usc_flat (N : AllOrders.Normalized G) : Module.Flat A (AdicCompletion G.I A) :=
  have := N.noetherian
  AdicCompletion.flat_of_isNoetherian (R := A) G.I

private theorem p28usc_ext_limits : PreservesFiniteLimits
    (extendScalarsSheaf.{0} (EtaleChart.topology f N k) A (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A))) := by
  have := p28usc_flat N
  unfold extendScalarsSheaf
  have h1 : PreservesFiniteLimits (sheafToPresheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) :=
    inferInstance
  have h2 : PreservesFiniteLimits ((Functor.whiskeringRight (EtaleChart f N k)ᵒᵖ (ModuleCat.{u} A)
      (ModuleCat.{u} (AdicCompletion G.I A))).obj
        (ModuleCat.extendScalars.{u, u, u} (algebraMap A (AdicCompletion G.I A)))) := by
    have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A (AdicCompletion G.I A))) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 inferInstance)
    exact ⟨fun J _ _ => preservesLimitsOfShape_of_evaluation _ J (fun K =>
      preservesLimitsOfShape_of_natIso (F := (evaluation (EtaleChart f N k)ᵒᵖ (ModuleCat.{u} A)).obj K ⋙
        ModuleCat.extendScalars.{u, u, u} (algebraMap A (AdicCompletion G.I A))) (Iso.refl _))⟩
  have h3 : PreservesFiniteLimits (presheafToSheaf (EtaleChart.topology f N k)
      (ModuleCat.{u} (AdicCompletion G.I A))) := inferInstance
  infer_instance


private instance p28usc_hasSheafComposeCoextend :
    (EtaleChart.topology f N k).HasSheafCompose
      (ModuleCat.coextendScalars.{u, u, u} (algebraMap A (AdicCompletion G.I A))) :=
  letI : PreservesLimitsOfSize.{0, u + 1}
      (ModuleCat.coextendScalars.{u, u, u} (algebraMap A (AdicCompletion G.I A))) :=
    (ModuleCat.restrictCoextendScalarsAdj.{u, u, u}
      (algebraMap A (AdicCompletion G.I A))).rightAdjoint_preservesLimits
  ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf _ P _ hP⟩

private def p28usc_restrictAdj :
    restrictSheaf f N k ⊣ sheafCompose (EtaleChart.topology f N k)
      (ModuleCat.coextendScalars.{u, u, u} (algebraMap A (AdicCompletion G.I A))) :=
  ((ModuleCat.restrictCoextendScalarsAdj.{u, u, u}
    (algebraMap A (AdicCompletion G.I A))).whiskerRight (EtaleChart f N k)ᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)

theorem restrictSheaf_preservesFiniteColimits : PreservesFiniteColimits (restrictSheaf f N k) :=
  have := (p28usc_restrictAdj f N k).isLeftAdjoint
  inferInstance

theorem restrictSheaf_preservesFiniteLimits : PreservesFiniteLimits (restrictSheaf f N k) := by
  have := (baseChangeAdj f N k).isRightAdjoint
  infer_instance


private theorem p28usc_ext_monos : (extendScalarsSheaf.{0} (EtaleChart.topology f N k) A
    (AdicCompletion G.I A) (algebraMap A (AdicCompletion G.I A))).PreservesMonomorphisms := by
  have := p28usc_ext_limits f N k
  infer_instance

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Restriction of scalars of sheaves sends injectives to injectives (`Â` flat over `A`). -/
theorem restrictSheaf_injective
    (I : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A))) [Injective I] :
    Injective ((restrictSheaf f N k).obj I) :=
  have := p28usc_ext_monos f N k
  (baseChangeAdj f N k).map_injective I inferInstance

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Restriction of scalars sends injectives to objects right acyclic for global sections. -/
theorem restrictSheaf_rightAcyclic
    (I : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A))) [Injective I] :
    (globalSections A (EtaleChart.topology f N k)).rightAcyclic ((restrictSheaf f N k).obj I) :=
  have := restrictSheaf_injective f N k I
  Functor.rightAcyclic_of_injective _ _


end Acyclic

attribute [local instance] restrictSheaf_preservesFiniteLimits restrictSheaf_preservesFiniteColimits

section Iso

instance instPreservesLimitsRestrictScalarsSite :
    PreservesLimitsOfSize.{u, u + 1}
      (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A))) :=
  (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A (AdicCompletion G.I A))).rightAdjoint_preservesLimits

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Global sections commute with restriction of scalars. -/
def sectionsRestrictIso :
    restrictSheaf f N k ⋙ globalSections A (EtaleChart.topology f N k) ≅
      globalSections (AdicCompletion G.I A) (EtaleChart.topology f N k) ⋙
        ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)) :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ _)
    (preservesLimitNatIso (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)))
      (J := (EtaleChart f N k)ᵒᵖ)).symm


instance instAdditiveRestrictSheaf : (restrictSheaf f N k).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (restrictSheaf f N k)
  Functor.additive_of_preservesBinaryBiproducts (restrictSheaf f N k)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). Derived global sections commute with restriction of scalars (`Â` flat over `A`). -/
def derivedSectionsRestrict :
    (restrictSheaf f N k).mapDerivedCategoryPlus ⋙
        derivedGlobalSections A (EtaleChart.topology f N k) ≅
      derivedGlobalSections (AdicCompletion G.I A) (EtaleChart.topology f N k) ⋙
        (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus :=
  Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
    (restrictSheaf f N k) (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)))
    (globalSections (AdicCompletion G.I A) (EtaleChart.topology f N k))
    (globalSections A (EtaleChart.topology f N k)) (sectionsRestrictIso f N k)
    (fun I _ => restrictSheaf_rightAcyclic f N k I)

/-- Characterizing equation of `sectionsRestrictIso` (additive, Batch 435). -/
theorem sectionsRestrictIso_def : sectionsRestrictIso f N k =
    Functor.isoWhiskerLeft (sheafToPresheaf _ _)
      (preservesLimitNatIso (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)))
        (J := (EtaleChart f N k)ᵒᵖ)).symm := by rfl

/-- Characterizing equation of `derivedSectionsRestrict` (additive, Batch 435). -/
theorem derivedSectionsRestrict_def : derivedSectionsRestrict f N k =
    Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
      (restrictSheaf f N k) (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A)))
      (globalSections (AdicCompletion G.I A) (EtaleChart.topology f N k))
      (globalSections A (EtaleChart.topology f N k)) (sectionsRestrictIso f N k)
      (fun I _ => restrictSheaf_rightAcyclic f N k I) := by rfl

end Iso

section CompletionMap

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). `X[0]` in `D⁺` as `Q` of the complex `X` in degree zero. -/
def qSingleIso {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] (M : C) :
    DerivedCategory.Plus.Q.obj (inDegreeZero M) ≅ (DerivedCategory.Plus.singleFunctor C 0).obj M :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QCompιIso C).app (inDegreeZero M) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app M).symm)

def restrictSingleIso
    (K : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A))) :
    DerivedCategory.Plus.Q.obj (inDegreeZero ((restrictSheaf f N k).obj K)) ≅
      (restrictSheaf f N k).mapDerivedCategoryPlus.obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero K)) :=
  qSingleIso _ ≪≫ (Functor.mapDerivedCategoryPlusObjSingleIso (restrictSheaf f N k) K).symm ≪≫
    (restrictSheaf f N k).mapDerivedCategoryPlus.mapIso (qSingleIso K).symm


/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). `𝒪_fac[0] → res 𝒪̂_P[0]` as a map of bounded below complexes of sheaves. -/
def structureIncl : structureComplex f N k ⟶
    inDegreeZero ((restrictSheaf f N k).obj (completedSheaf f N k)) :=
  ObjectProperty.homMk
    ((CochainComplex.singleFunctor (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) 0).map
      (completionSheafMap f N k))

/-- Characterizing equation of `structureIncl`. -/
theorem structureIncl_def : structureIncl f N k =
    ObjectProperty.homMk
      ((CochainComplex.singleFunctor (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) 0).map
        (completionSheafMap f N k)) := by
  rfl

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (setup). The map `RΓ(𝒫_fac, 𝒪_fac) → res RΓ(𝒫_fac, 𝒪̂_P)` in `D⁺(A)`, induced by `completionSheafMap`. -/
def completionTheta :
    siteCohomology f N k ⟶
      (ModuleCat.restrictScalars.{u} (algebraMap A (AdicCompletion G.I A))).mapDerivedCategoryPlus.obj
        (completedSiteCohomology f N k) :=
  (derivedGlobalSections A (EtaleChart.topology f N k)).map
      (DerivedCategory.Plus.Q.map (structureIncl f N k)) ≫
    (derivedGlobalSections A (EtaleChart.topology f N k)).map
      (restrictSingleIso f N k (completedSheaf f N k)).hom ≫
    (derivedSectionsRestrict f N k).hom.app
      (DerivedCategory.Plus.Q.obj (inDegreeZero (completedSheaf f N k)))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The map `C_A^fac(X) ⊗^L_A Â → C_A(X)` induced by
`𝒪_fac → 𝒪̂_P`, as a map in `D(Â)`: the adjoint transpose of the `A`-linear map
`RΓ(𝒪_fac) → RΓ(𝒪̂_P)`. -/
@[expose] def completionMap :
    (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
        (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) :=
  ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A (AdicCompletion G.I A))).adjunction.homEquiv _ _).symm
    (DerivedCategory.Plus.ι.map (completionTheta f N k))

/-- Characterizing equation of `completionMap`: the adjoint transpose of `ι θ`. -/
theorem completionMap_def : completionMap f N k =
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (algebraMap A (AdicCompletion G.I A))).adjunction.homEquiv _ _).symm
      (DerivedCategory.Plus.ι.map (completionTheta f N k)) := by rfl

/-- Characterizing equation of `qSingleIso` (additive, Batch 435). -/
theorem qSingleIso_def {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] (M : C) :
    qSingleIso M =
      (DerivedCategory.Plus.ι.preimageIso
        (X := DerivedCategory.Plus.Q.obj (inDegreeZero M))
        (Y := (DerivedCategory.Plus.singleFunctor C 0).obj M)
        ((DerivedCategory.Plus.QCompιIso C).app (inDegreeZero M) ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ C 0).app M).symm)) := by rfl

/-- Characterizing equation of `restrictSingleIso` (additive, Batch 435). -/
theorem restrictSingleIso_def
    (K : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A))) :
    restrictSingleIso f N k K =
      qSingleIso _ ≪≫ (Functor.mapDerivedCategoryPlusObjSingleIso (restrictSheaf f N k) K).symm ≪≫
        (restrictSheaf f N k).mapDerivedCategoryPlus.mapIso (qSingleIso K).symm := by rfl

/-- Characterizing equation of `completionTheta` (additive, Batch 435). -/
theorem completionTheta_def : completionTheta f N k =
    (derivedGlobalSections A (EtaleChart.topology f N k)).map
        (DerivedCategory.Plus.Q.map (structureIncl f N k)) ≫
      (derivedGlobalSections A (EtaleChart.topology f N k)).map
        (restrictSingleIso f N k (completedSheaf f N k)).hom ≫
      (derivedSectionsRestrict f N k).hom.app
        (DerivedCategory.Plus.Q.obj (inDegreeZero (completedSheaf f N k))) := by rfl

end CompletionMap

/-! ### Detecting derived completion by maps from test complexes

We first apply the tower triangle to sources on which the generator is invertible
or has square zero, as in Part I, Proposition I.3.2.1.3. We then transport both
tests through restriction of scalars and derived sections. Finally we apply them
to the Milnor difference and to the specific adjoint transpose defining the map
on cohomology. -/

section
open CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars Dualizing.PowerTorsionBaseChange
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section CompletionTests

private theorem usc346_shift_cancel {C : Type*} [Category* C] [Abelian C]
    {N A B : DerivedCategory C} (p : A ⟶ B)
    (h : ∀ f : N⟦(-1 : ℤ)⟧ ⟶ A, f ≫ p = 0 → f = 0)
    (g : N ⟶ A⟦(1 : ℤ)⟧) (hg : g ≫ p⟦(1 : ℤ)⟧' = 0) : g = 0 := by
  let adj := (shiftEquiv' (DerivedCategory C) (-1) 1 (by decide)).toAdjunction
  obtain ⟨f, hf⟩ := (adj.homEquiv N A).surjective g
  have hp : f ≫ p = 0 := by
    apply (adj.homEquiv N B).injective
    rw [adj.homEquiv_naturality_right, hf, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]
    exact hg
  rw [← hf, h f hp, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]

/- On towers, twisting each transition by a and taking the successor tower give two
exact functors. Their natural maps to the identity test the completion on objects where
a is invertible and on objects killed by a², respectively. -/
section Towers
variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
local notation "Tw" => (ℕᵒᵖ ⥤ C)
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "st(" n ")" => Quiver.Hom.op (homOfLE (Nat.le_add_right n 1))

private def usc346_reindex (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) : Tw ⥤ Tw where
  obj X := Functor.ofOpSequence (X := fun n => X.obj (op (k n)))
    (fun n => a • X.map (homOfLE (hk n)).op)
  map {X Y} f := NatTrans.ofOpSequence (fun n => f.app (op (k n))) (fun n => by
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ,
      Linear.smul_comp, Linear.comp_smul, f.naturality]
    rfl)
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

private instance usc346_add (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    (usc346_reindex (C := C) a k hk).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

private instance usc346_lim (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    PreservesFiniteLimits (usc346_reindex (C := C) a k hk) where
  preservesFiniteLimits S _ _ := preservesLimitsOfShape_of_evaluation _ _ fun i =>
    inferInstanceAs (PreservesLimitsOfShape S ((evaluation ℕᵒᵖ C).obj (op (k i.unop))))

private instance usc346_colim (a : R) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ k (n+1)) :
    PreservesFiniteColimits (usc346_reindex (C := C) a k hk) where
  preservesFiniteColimits S _ _ := preservesColimitsOfShape_of_evaluation _ _ fun i =>
    inferInstanceAs (PreservesColimitsOfShape S ((evaluation ℕᵒᵖ C).obj (op (k i.unop))))

private def usc346_twist (a : R) : usc346_reindex (C := C) a id (fun n => Nat.le_succ n) ⟶ 𝟭 Tw where
  app X := NatTrans.ofOpSequence (fun n => a ^ n • 𝟙 (X.obj (op n))) (fun n => by
    dsimp only [usc346_reindex, Functor.id_obj]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Category.id_comp, smul_smul, pow_succ])
  naturality X Y f := NatTrans.ext (funext fun i => by
    exact (Linear.comp_smul _ _ _ _ (a ^ i.unop) _).trans
      ((congrArg (a ^ i.unop • ·) (Category.comp_id (f.app i))).trans
        ((congrArg (a ^ i.unop • ·) (Category.id_comp (f.app i)).symm).trans
          (Linear.smul_comp _ _ _ _ _ _).symm)))

private def usc346_step (R : Type u) [CommRing R] [Linear R C] :
    usc346_reindex (C := C) (1 : R) Nat.succ (fun n => Nat.le_succ (n+1)) ⟶ 𝟭 Tw where
  app X := NatTrans.ofOpSequence (fun n => X.map st(n)) (fun n => by
    dsimp only [usc346_reindex, Functor.id_obj]
    erw [Functor.ofOpSequence_map_homOfLE_succ, one_smul]
    rfl)
  naturality X Y f := NatTrans.ext (funext fun i => (f.naturality st(i.unop)).symm)

private def usc346_derive {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) : F.mapDerivedCategory ⟶ 𝟭 _ :=
  t.mapDerivedCategory ≫ (Functor.mapDerivedCategoryIdIso Tw).hom

private theorem usc346_single {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) (M : Tw) :
    (usc346_derive t).app ((J).obj M) =
      (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ (J).map (t.app M) := by
  rw [usc346_derive, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  exact congrArg ((F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ ·) (Category.comp_id _)

private theorem usc346_iso {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw) (Z : DerivedCategory C)
    (h : ∀ K : CochainComplex C ℤ, (DerivedCategory.Q.obj K ≅ Z) → IsIso (DerivedCategory.Q.map
      ((t.mapHomologicalComplex (.up ℤ)).app (((Δ).mapHomologicalComplex (.up ℤ)).obj K)))) :
    IsIso ((usc346_derive t).app ((L).obj Z)) := by
  let K := DerivedCategory.Q.objPreimage Z
  let e := ((L).mapIso (DerivedCategory.Q.objObjPreimageIso Z)).symm ≪≫
    (Δ).mapDerivedCategoryFactors.app K
  have hi := h K (DerivedCategory.Q.objObjPreimageIso Z)
  rw [← isIso_comp_right_iff _ ((𝟭 _).map e.hom), ← (usc346_derive t).naturality e.hom,
    isIso_comp_left_iff]
  dsimp only [Functor.comp_obj]
  rw [usc346_derive, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj]
  infer_instance

private theorem usc346_twist_iso (a : R) (Z : DerivedCategory C) (h : IsIso (a • 𝟙 Z)) :
    IsIso ((usc346_derive (usc346_twist a)).app ((L).obj Z)) := by
  apply usc346_iso
  intro K e
  · have hi : IsIso (a • 𝟙 (DerivedCategory.Q.obj K)) := by
      rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp,
        ← Category.comp_id e.hom, ← Linear.comp_smul]
      infer_instance
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    suffices QuasiIso (a ^ i.unop • 𝟙 K) from this
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, CategoryTheory.Functor.map_id]
    induction i.unop with
    | zero => rw [pow_zero, one_smul]; infer_instance
    | succ n ih =>
      have heq : a ^ (n+1) • 𝟙 (DerivedCategory.Q.obj K) =
          (a ^ n • 𝟙 (DerivedCategory.Q.obj K)) ≫ (a • 𝟙 _) := by
        rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ]
      rw [heq]
      infer_instance

private theorem usc346_step_iso (R : Type u) [CommRing R] [Linear R C] (Z : DerivedCategory C) :
    IsIso ((usc346_derive (usc346_step R)).app ((L).obj Z)) := by
  apply usc346_iso
  intro K e
  let u := ((usc346_step R).mapHomologicalComplex (.up ℤ)).app
    (((Δ).mapHomologicalComplex (.up ℤ)).obj K)
  suffices IsIso u from DerivedCategory.Q.map_isIso u
  suffices ∀ n, IsIso (u.f n) from HomologicalComplex.Hom.isIso_of_components u
  intro i
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  exact fun j => inferInstanceAs (IsIso (𝟙 (K.X i)))

/-- If t is invertible at Z, the two factorizations of t give an inverse on Hom from Z. -/
private theorem usc346_transfer {F : Tw ⥤ Tw} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (t : F ⟶ 𝟭 Tw)
    {T M : Tw} (m : T ⟶ M) (l : F.obj M ⟶ T)
    (hl : l ≫ m = t.app M) (hr : F.map m ≫ l = t.app T)
    {Z : DerivedCategory Tw} (hi : IsIso ((usc346_derive t).app Z)) :
    Function.Bijective (fun f : Z ⟶ (J).obj T => f ≫ (J).map m) := by
  let U := F.mapDerivedCategory
  let s := usc346_derive t
  let d := (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ (J).map l
  have hd : d ≫ (J).map m = s.app ((J).obj M) := by
    dsimp only [d,s]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hl, usc346_single]
  have he : U.map ((J).map m) ≫ d = s.app ((J).obj T) := by
    have hn : U.map ((J).map m) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app M =
        (F.mapDerivedCategorySingleFunctor 0).hom.app T ≫ (J).map (F.map m) :=
      (F.mapDerivedCategorySingleFunctor 0).hom.naturality m
    dsimp only [d,s]
    rw [← Category.assoc, hn, Category.assoc, ← CategoryTheory.Functor.map_comp, hr, usc346_single]
  constructor
  · intro x y h
    have hx (f : Z ⟶ (J).obj T) : s.app Z ≫ f = U.map (f ≫ (J).map m) ≫ d :=
      (s.naturality f).symm.trans (by rw [U.map_comp, Category.assoc, he])
    exact (cancel_epi (s.app Z)).mp ((hx x).trans
      ((congrArg (fun b => U.map b ≫ d) h).trans (hx y).symm))
  · intro y
    refine ⟨inv (s.app Z) ≫ U.map y ≫ d, ?_⟩
    have hn : U.map y ≫ s.app ((J).obj M) = s.app Z ≫ y := s.naturality y
    exact (Category.assoc _ _ _).trans (by
      rw [Category.assoc, hd, hn, IsIso.inv_hom_id_assoc])

private theorem usc346_twist_bij (a : R) (O : C) (Z : DerivedCategory C) (hi : IsIso (a • 𝟙 Z)) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ m : T ⟶ (Δ).obj O, (∀ n : ℕ, m.app (op n) = a ^ n • 𝟙 O) →
      Function.Bijective (fun f : (L).obj Z ⟶ (J).obj T => f ≫ (J).map m) := by
  intro T m hm
  let F := usc346_reindex (C := C) a id (fun n => Nat.le_succ n)
  let l : F.obj ((Δ).obj O) ⟶ T := NatTrans.ofOpSequence (fun _ => 𝟙 O) (fun n => by
    dsimp only [F, usc346_reindex, T]
    erw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.comp_id (a • 𝟙 O)).trans (Category.id_comp _).symm)
  exact usc346_transfer (usc346_twist a) m l
    (NatTrans.ext (funext fun i => (Category.id_comp (m.app i)).trans (hm i.unop)))
    (NatTrans.ext (funext fun i => (Category.comp_id (m.app i)).trans (hm i.unop)))
    (usc346_twist_iso a Z hi)

/-- Successor reindexing is invertible on constant diagrams. On the multiplication
tower the same transition is divisible by a, hence so is every map from a constant
diagram. Iterating twice suffices for a source killed by a². -/
private theorem usc346_step_zero (a : R) (O : C) (Z : DerivedCategory C)
    (hz : a ^ 2 • 𝟙 Z = 0) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => a • 𝟙 O)
    ∀ f : (L).obj Z ⟶ (J).obj T, f = 0 := by
  intro T
  let F := usc346_reindex (C := C) (1 : R) Nat.succ (fun n => Nat.le_succ (n+1))
  let t := usc346_step (C := C) R
  let l : F.obj T ⟶ T := NatTrans.ofOpSequence (fun _ => 𝟙 O) (fun n => by
    dsimp only [F, usc346_reindex, T]
    erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ,
      one_smul]
    exact (Category.comp_id (a • 𝟙 O)).trans (Category.id_comp _).symm)
  have ht : t.app T = a • l :=
    NatTrans.ext (funext fun i => Functor.ofOpSequence_map_homOfLE_succ _ i.unop)
  let d := (F.mapDerivedCategorySingleFunctor 0).hom.app T ≫ (J).map l
  have hd : (usc346_derive t).app ((J).obj T) = a • d := by
    rw [usc346_single, ht, Functor.map_smul, Linear.comp_smul]
  let s := (usc346_derive t).app ((L).obj Z)
  have hs : IsIso s := usc346_step_iso R Z
  have div (f : (L).obj Z ⟶ (J).obj T) :
      ∃ g : (L).obj Z ⟶ (J).obj T, f = a • g := by
    refine ⟨inv s ≫ F.mapDerivedCategory.map f ≫ d, ?_⟩
    have hn : F.mapDerivedCategory.map f ≫ (usc346_derive t).app ((J).obj T) =
        s ≫ f := (usc346_derive t).naturality f
    rw [← Linear.comp_smul, ← Linear.comp_smul, ← hd, hn, IsIso.inv_hom_id_assoc]
  intro f
  obtain ⟨g, rfl⟩ := div f
  obtain ⟨b, rfl⟩ := div g
  have : (Δ).Linear R := ⟨fun _ _ => rfl⟩
  have h := congrArg (L).map hz
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  rw [smul_smul, ← pow_two, ← Category.id_comp b, ← Linear.smul_comp, h, zero_comp]

private def usc346_adj : (evaluation ℕᵒᵖ C).obj (op 0) ⊣ (Δ) where
  unit :=
    { app := fun X =>
        { app := fun i => X.map (homOfLE (Nat.zero_le i.unop)).op
          naturality := fun i j f => by
            exact (X.map_comp f (homOfLE (Nat.zero_le j.unop)).op).symm.trans
              ((congrArg X.map (Subsingleton.elim _ (homOfLE (Nat.zero_le i.unop)).op)).trans
                (Category.comp_id _).symm) }
      naturality := fun X Y f => NatTrans.ext (funext fun i =>
        (f.naturality (homOfLE (Nat.zero_le i.unop)).op).symm) }
  counit := (Functor.constCompEvaluationObj C (op 0)).inv
  left_triangle_components X := (Category.comp_id _).trans (X.map_id (op 0))
  right_triangle_components Y := NatTrans.ext (funext fun _ => Category.id_comp _)

private theorem usc346_const_bij [EnoughInjectives C] (Z : DerivedCategory C) (O : C) :
    Function.Bijective ((L).map : (Z ⟶ (DerivedCategory.singleFunctor C 0).obj O) → _) := by
  have : (Δ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms usc346_adj
  exact (Δ).mapDerivedCategory_map_bijective_of_isGE Z _ 0

private theorem usc346_shift_inj {X Y : DerivedCategory Tw} (p : X ⟶ Y)
    (Z : DerivedCategory C)
    (h : ∀ f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X, f ≫ p = 0 → f = 0)
    (x : (L).obj Z ⟶ X⟦(1 : ℤ)⟧) (hx : x ≫ p⟦(1 : ℤ)⟧' = 0) :
    x = 0 := by
  refine usc346_shift_cancel p ?_ x hx
  intro f hf
  let e := ((L).commShiftIso (-1 : ℤ)).app Z
  exact (cancel_epi e.hom).mp ((h (e.hom ≫ f)
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hf).trans comp_zero))).trans
      comp_zero.symm)

private theorem usc346_orth {X Y K : DerivedCategory Tw} {p : X ⟶ Y} {v : Y ⟶ K}
    {w : K ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk p v w ∈ distTriang _)
    (Z : DerivedCategory C)
    (h : Function.Surjective (fun f : (L).obj Z ⟶ X => f ≫ p))
    (h' : Function.Injective (fun f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X => f ≫ p))
    (g : (L).obj Z ⟶ K) : g = 0 := by
  have hw : g ≫ w = 0 := by
    apply usc346_shift_inj p Z (fun f hf => h' (a₁ := f) (a₂ := 0) (hf.trans zero_comp.symm))
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero)
  obtain ⟨b,hb⟩ := Triangle.coyoneda_exact₃ _ hd g hw
  obtain ⟨f,hf⟩ := h b
  have e : f ≫ p = b := hf
  have hp : p ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  rw [hb, Triangle.mk_mor₂, ← e, Category.assoc, hp, comp_zero]

private theorem usc346_test_bij {X Y K : DerivedCategory Tw} {p : X ⟶ Y} {v : Y ⟶ K}
    {w : K ⟶ X⟦(1 : ℤ)⟧} (hd : Triangle.mk p v w ∈ distTriang _)
    (Z : DerivedCategory C) (h : ∀ f : (L).obj Z ⟶ X, f = 0)
    (h' : ∀ f : (L).obj (Z⟦(-1 : ℤ)⟧) ⟶ X, f = 0) :
    Function.Bijective (fun f : (L).obj Z ⟶ Y => f ≫ v) := by
  constructor
  · intro x y he
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hd (x - y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he))
    exact sub_eq_zero.mp (hf.trans (by rw [h f, zero_comp]))
  · intro z
    have hw := usc346_shift_inj p Z (fun f _ => h' f) (z ≫ w)
      ((Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero))
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hd z hw
    exact ⟨f, hf.symm⟩

private theorem usc346_square_shift (a : R) {Z : DerivedCategory C} (h : a ^ 2 • 𝟙 Z = 0) :
    a ^ 2 • 𝟙 (Z⟦(-1 : ℤ)⟧) = 0 := by
  simpa only [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] using
    congrArg (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map h

private theorem usc346_square_compare
    {A B : DerivedCategory C} {Y K : DerivedCategory Tw} (i : A ⟶ B)
    (e : (L).obj A ≅ Y) (v : Y ⟶ K) (π : (L).obj B ⟶ K)
    (hi : (L).map i ≫ π = e.hom ≫ v)
    (Z : DerivedCategory C)
    (hπ : Function.Bijective (fun f : Z ⟶ B => (L).map f ≫ π))
    (hv : Function.Bijective (fun f : (L).obj Z ⟶ Y => f ≫ v))
    (ha : Function.Bijective ((L).map : (Z ⟶ A) → _)) :
    Function.Bijective (fun f : Z ⟶ A => f ≫ i) := by
  have hb : Function.Bijective (fun f : (L).obj Z ⟶ (L).obj A => f ≫ e.hom) :=
    ⟨fun _ _ he => (cancel_mono _).mp he, fun g =>
      ⟨g ≫ e.inv, (Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) e.inv_hom_id).trans (Category.comp_id _))⟩⟩
  have he (f : Z ⟶ A) : (L).map (f ≫ i) ≫ π = ((L).map f ≫ e.hom) ≫ v := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hi, Category.assoc]
  constructor
  · intro x y h
    exact ha.injective (hb.injective (hv.injective
      ((he x).symm.trans ((congrArg (fun b => (L).map b ≫ π) h).trans (he y)))))
  · intro y
    obtain ⟨x,hx⟩ := (hv.surjective.comp (hb.surjective.comp ha.surjective)) ((L).map y ≫ π)
    exact ⟨x, hπ.injective ((he x).trans hx)⟩

/-- Apply the two tests to the distinguished triangle in the category of diagrams.
The unit equation identifies the specific map inducing the second bijection. -/
private theorem usc346_sheaf [EnoughInjectives C] (a : R) (O M : C) (i : O ⟶ M)
    (b : O ⟶ O) (hb : b = a • 𝟙 O) :
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => b)
    let I := DerivedCategory.singleFunctor C 0
    ∀ (m : T ⟶ (Δ).obj O), (∀ n : ℕ, m.app (op n) = a ^ n • 𝟙 O) →
    ∀ (K : DerivedCategory Tw) (v : (J).obj ((Δ).obj O) ⟶ K)
      (w : K ⟶ ((J).obj T)⟦(1 : ℤ)⟧) (π : (L).obj (I.obj M) ⟶ K),
      Triangle.mk ((J).map m) v w ∈ distTriang _ →
      (L).map (I.map i) ≫ π = ((Δ).mapDerivedCategorySingleFunctor 0).hom.app O ≫ v →
      (∀ Z : DerivedCategory C, Function.Bijective (fun f : Z ⟶ I.obj M => (L).map f ≫ π)) →
      (∀ Z : DerivedCategory C, IsIso (a • 𝟙 Z) → ∀ g : Z ⟶ I.obj M, g = 0) ∧
      (∀ Z : DerivedCategory C, a ^ 2 • 𝟙 Z = 0 →
        Function.Bijective (fun g : Z ⟶ I.obj O => g ≫ I.map i)) := by
  subst b
  intro T I m hm K v w π hd hi hπ
  constructor
  · intro Z hZ g
    have hs : IsIso (a • 𝟙 (Z⟦(-1 : ℤ)⟧)) := by
      simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using
        (inferInstance : IsIso ((shiftFunctor (DerivedCategory C) (-1 : ℤ)).map (a • 𝟙 Z)))
    apply (hπ Z).injective
    exact (usc346_orth hd Z (usc346_twist_bij a O Z hZ m hm).surjective
      (usc346_twist_bij a O _ hs m hm).injective ((L).map g ≫ π)).trans
        ((congrArg (· ≫ π) ((L).map_zero Z (I.obj M))).trans zero_comp).symm
  · intro Z hZ
    exact usc346_square_compare (I.map i) (((Δ).mapDerivedCategorySingleFunctor 0).app O)
      v π hi Z (hπ Z) (usc346_test_bij hd Z (usc346_step_zero a O Z hZ)
        (usc346_step_zero a O _ (usc346_square_shift a hZ))) (usc346_const_bij Z O)
end Towers

section
variable {R S : Type u} [CommRing R] [CommRing S]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear R C] [Linear S D]

/-- Orthogonality to objects on which the generator acts invertibly, and
agreement on maps out of objects annihilated by its square. -/
private def usc346_tests (a : R) {X Y : C} (i : X ⟶ Y) : Prop :=
  (∀ Z : C, IsIso (a • 𝟙 Z) → ∀ g : Z ⟶ Y, g = 0) ∧
  (∀ Z : C, a ^ 2 • 𝟙 Z = 0 → Function.Bijective (fun g : Z ⟶ X => g ≫ i))

private theorem usc346_post (a : R) {X Y T : C} {i : X ⟶ Y} (h : usc346_tests a i)
    (p : Y ⟶ T) [IsIso p] : usc346_tests a (i ≫ p) := by
  refine ⟨fun Z hz g => (cancel_mono (inv p)).mp ((h.1 Z hz _).trans zero_comp.symm), ?_⟩
  intro Z hz
  have hp := (isIso_iff_yoneda_map_bijective p).mp inferInstance Z
  simpa only [Function.comp_def, Category.assoc] using hp.comp (h.2 Z hz)

private theorem usc346_pre (a : R) {X Y T : C} {i : Y ⟶ T} (h : usc346_tests a i)
    (p : X ⟶ Y) (hp : ∀ Z : C, a ^ 2 • 𝟙 Z = 0 →
      Function.Bijective (fun g : Z ⟶ X => g ≫ p)) : usc346_tests a (p ≫ i) := by
  refine ⟨h.1, fun Z hz => ?_⟩
  simpa only [Function.comp_def, Category.assoc] using (h.2 Z hz).comp (hp Z hz)

private theorem usc346_transport (a : R) (b : S) (F : C ⥤ D) [F.Additive]
    (hs : ∀ Z, F.map (a • 𝟙 Z) = b • 𝟙 (F.obj Z))
    (hs' : ∀ Z, F.map (a ^ 2 • 𝟙 Z) = b ^ 2 • 𝟙 (F.obj Z))
    {X Y : D} {X' Y' : C} (i : X ⟶ Y) (j : X' ⟶ Y')
    (e : ∀ Z, (F.obj Z ⟶ X) ≃ (Z ⟶ X')) (d : ∀ Z, (F.obj Z ⟶ Y) ≃ (Z ⟶ Y'))
    (hd : ∀ Z (g : F.obj Z ⟶ X), d Z (g ≫ i) = e Z g ≫ j)
    (h : usc346_tests b i) : usc346_tests a j := by
  constructor
  · intro Z hz g
    have hi : IsIso (b • 𝟙 (F.obj Z)) := by rw [← hs]; infer_instance
    apply (d Z).symm.injective
    exact (h.1 _ hi _).trans (h.1 _ hi _).symm
  · intro Z hz
    have he : b ^ 2 • 𝟙 (F.obj Z) = 0 := by rw [← hs', hz, Functor.map_zero]
    have eq : (fun g : Z ⟶ X' => g ≫ j) =
        d Z ∘ (fun g => g ≫ i) ∘ (e Z).symm := by
      funext g
      simp only [Function.comp_apply, hd, Equiv.apply_symm_apply]
    rw [eq]
    exact (d Z).bijective.comp ((h.2 _ he).comp (e Z).symm.bijective)

private theorem usc346_adjScalar {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (a : R) (b : S) (hs : ∀ Y, G.map (b • 𝟙 Y) = a • 𝟙 (G.obj Y)) (X : C) :
    F.map (a • 𝟙 X) = b • 𝟙 (F.obj X) := by
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (a • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hs,
    G.map_id, Linear.comp_smul]

end

section
variable {R S : Type u} [CommRing R] [CommRing S]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear R C] [Linear S D]

private theorem usc346_scalar (G : D ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : R) (b : S) (hg : ∀ Y, G.map (b • 𝟙 Y) = a • 𝟙 (G.obj Y))
    (X : DerivedCategory D) :
    G.mapDerivedCategory.map (b • 𝟙 X) = a • 𝟙 (G.mapDerivedCategory.obj X) := by
  let e := (DerivedCategory.Q (C := D)).objObjPreimageIso X
  let Y := (DerivedCategory.Q (C := D)).objPreimage X
  have h0 : (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (b • 𝟙 Y) = a • 𝟙 _ := by
    exact HomologicalComplex.hom_ext _ _ (fun n => hg (Y.X n))
  have h1 : G.mapDerivedCategory.map (b • 𝟙 (DerivedCategory.Q.obj Y)) = a • 𝟙 _ := by
    have hn := G.mapDerivedCategoryFactors.hom.naturality
      (b • 𝟙 Y)
    rw [← cancel_mono (G.mapDerivedCategoryFactors.hom.app Y)]
    have h2 : b • 𝟙 (DerivedCategory.Q.obj Y) = DerivedCategory.Q.map (b • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h2]
    refine hn.trans ?_
    have h3 := (congrArg (DerivedCategory.Q (C := C)).map h0).trans
      ((Functor.map_smul _ a _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
    refine (congrArg (_ ≫ ·) h3).trans ?_
    refine (Linear.comp_smul _ _ _ _ a _).trans ?_
    refine (congrArg (a • ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ a _ _).symm
    exact congrArg (a • ·) (Category.id_comp _).symm
  rw [← cancel_epi (G.mapDerivedCategory.map e.hom), ← CategoryTheory.Functor.map_comp, Linear.comp_smul,
    Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp,
    CategoryTheory.Functor.map_comp, h1, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]
private theorem usc346_sq (h : R) {X Z : DerivedCategory C} {g : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (h • 𝟙 X) g w ∈ distTriang (DerivedCategory C)) :
    h ^ 2 • 𝟙 Z = 0 := by
  have hg : (h • 𝟙 X) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hw : w ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (h • 𝟙 X) = 0 :=
    comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hg
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hw
  have he : g ≫ (h • 𝟙 Z) = 0 := by rw [Linear.comp_smul, Category.comp_id, hg]
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ _ hd (h • 𝟙 Z) he
  have ha' : h • 𝟙 Z = w ≫ a := ha
  rw [pow_two, mul_smul, ha', ← Linear.smul_comp, hw, zero_comp]

/-- The derived unit is invertible on complexes annihilated by a power of h. -/
private theorem usc346_torsion (L : C ⥤ C) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (τ : 𝟭 C ⟶ L) (a : R)
    (hu : ∀ M : C, a ^ 2 • 𝟙 M = 0 → IsIso (τ.app M))
    (Z : DerivedCategory C) (hz : a ^ 2 • 𝟙 Z = 0) :
    IsIso (τ.mapDerivedCategory.app Z) := by
  let K := DerivedCategory.Q.objPreimage Z
  let e := DerivedCategory.Q.objObjPreimageIso Z
  have hK : a ^ 2 • 𝟙 (DerivedCategory.Q.obj K) = 0 := by
    rw [← cancel_mono e.hom, Linear.smul_comp, Category.id_comp, ← Category.comp_id e.hom,
      ← Linear.comp_smul, hz, comp_zero, zero_comp]
  have hq : QuasiIso ((τ.mapHomologicalComplex (.up ℤ)).app K) := by
    rw [quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hh := congrArg (DerivedCategory.homologyFunctor C j).map hK
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at hh
    exact homologyMap_complexUnit_isIso L τ K j
      (isIso_app_of_iso τ ((DerivedCategory.homologyFunctorFactors C j).app K).symm (hu _ hh))
  apply isIso_app_of_iso τ.mapDerivedCategory e.symm
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  have : IsIso (DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app K)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr hq
  infer_instance

/-- A cone detects injectivity and a fibre gives lifts for the base change unit. -/
private theorem usc346_unitTest (L : C ⥤ C) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (τ : 𝟭 C ⟶ L) (a : R)
    (hs : ∀ Y, L.map (a • 𝟙 Y) = a • 𝟙 (L.obj Y))
    (hu : ∀ M : C, a ^ 2 • 𝟙 M = 0 → IsIso (τ.app M))
    (Y Z : DerivedCategory C) (hz : a • 𝟙 Z = 0) :
    let η := (Functor.mapDerivedCategoryIdIso C).inv ≫ τ.mapDerivedCategory
    Function.Bijective (fun g : Z ⟶ Y => g ≫ η.app Y) := by
  intro η
  have ht (W : DerivedCategory C) (hw : a ^ 2 • 𝟙 W = 0) : IsIso (η.app W) := by
    have := usc346_torsion L τ a hu W hw
    dsimp only [η, NatTrans.comp_app]
    infer_instance
  have kill {V : DerivedCategory C} (g : Z ⟶ V) : g ≫ (a • 𝟙 V) = 0 := by
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp g, ← Linear.smul_comp, hz,
      zero_comp]
  constructor
  · intro x y he
    obtain ⟨W, p, w, hd⟩ := distinguished_cocone_triangle (a • 𝟙 Y)
    have := ht W (usc346_sq a hd)
    have eq : (x - y) ≫ η.app Y = 0 := (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he)
    have hp : (x - y) ≫ p = 0 := by
      have hn : p ≫ η.app W = η.app Y ≫ L.mapDerivedCategory.map p := η.naturality p
      rw [← cancel_mono (η.app W), Category.assoc, hn,
        ← Category.assoc, eq, zero_comp, zero_comp]
    obtain ⟨t, he⟩ := Triangle.coyoneda_exact₂ _ hd (x - y) hp
    exact sub_eq_zero.mp (he.trans (kill t))
  · intro g
    obtain ⟨W,p,w,hd⟩ := distinguished_cocone_triangle₁ (a • 𝟙 Y)
    have : IsIso (η.app W) := ht W (by
      apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
      exact usc346_sq a (rot_of_distTriang _ hd))
    have hg : g ≫ L.mapDerivedCategory.map (a • 𝟙 Y) = 0 := by
      rw [usc346_scalar L a a hs]
      exact kill g
    obtain ⟨t, he⟩ := Triangle.coyoneda_exact₂ _ (L.mapDerivedCategory.map_distinguished _ hd) g hg
    have hn : p ≫ η.app Y = η.app W ≫ L.mapDerivedCategory.map p := η.naturality p
    refine ⟨(t ≫ inv (η.app W)) ≫ p, ?_⟩
    exact (Category.assoc _ p _).trans ((congrArg (_ ≫ ·) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (IsIso.inv_hom_id_assoc _ _)).trans he.symm)))

private theorem usc346_singleUnit (L : C ⥤ C) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (τ : 𝟭 C ⟶ L) (a : R)
    (hs : ∀ Y, L.map (a • 𝟙 Y) = a • 𝟙 (L.obj Y))
    (hu : ∀ M : C, a ^ 2 • 𝟙 M = 0 → IsIso (τ.app M))
    (Y : C) (Z : DerivedCategory C) (hz : a • 𝟙 Z = 0) :
    let I := DerivedCategory.singleFunctor C 0
    Function.Bijective (fun g : Z ⟶ I.obj Y => g ≫ I.map (τ.app Y)) := by
  intro I
  have h := usc346_unitTest L τ a hs hu (I.obj Y) Z hz
  dsimp only [NatTrans.comp_app, I] at h
  rw [Functor.mapDerivedCategoryIdIso_inv_app_singleFunctor_obj,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj, Iso.inv_hom_id_app_assoc] at h
  have hb := (isIso_iff_yoneda_map_bijective ((L.mapDerivedCategorySingleFunctor 0).inv.app Y)).mp
    inferInstance Z
  apply (Function.Bijective.of_comp_iff' hb _).mp
  simpa only [Function.comp_def, Category.assoc] using h

/-- Read the two tests after restriction using the exact adjunction. -/
private theorem usc346_change {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G)
    (a : R) (b : S) (hg : ∀ Y, G.map (b • 𝟙 Y) = a • 𝟙 (G.obj Y))
    (hg' : ∀ Y, G.map (b ^ 2 • 𝟙 Y) = a ^ 2 • 𝟙 (G.obj Y))
    (hu : ∀ M : C, (a ^ 2) ^ 2 • 𝟙 M = 0 → IsIso (adj.unit.app M))
    (X : C) (Y : D) (i : F.obj X ⟶ Y)
    (h : usc346_tests b ((DerivedCategory.singleFunctor D 0).map i)) :
    usc346_tests a ((DerivedCategory.singleFunctor C 0).map (adj.unit.app X ≫ G.map i)) := by
  let I := DerivedCategory.singleFunctor C 0
  let J := DerivedCategory.singleFunctor D 0
  let d := adj.mapDerivedCategory
  have hh : usc346_tests a (G.mapDerivedCategory.map (J.map i)) :=
    usc346_transport a b F.mapDerivedCategory
      (usc346_adjScalar d a b (usc346_scalar G a b hg))
      (usc346_adjScalar d _ _ (usc346_scalar G _ _ hg')) (J.map i) _
      (fun Z => d.homEquiv Z _) (fun Z => d.homEquiv Z _)
      (fun Z g => d.homEquiv_naturality_right g (J.map i)) h
  let e := G.mapDerivedCategorySingleFunctor 0
  have hn : G.mapDerivedCategory.map (J.map i) ≫ e.hom.app Y =
      e.hom.app (F.obj X) ≫ I.map (G.map i) := e.hom.naturality i
  have hp := usc346_post a hh (e.hom.app Y)
  rw [hn] at hp
  have hr := usc346_pre a hp (e.inv.app (F.obj X)) (fun Z _ =>
    (isIso_iff_yoneda_map_bijective _).mp inferInstance Z)
  rw [Iso.inv_hom_id_app_assoc] at hr
  rw [CategoryTheory.Functor.map_comp]
  exact usc346_pre a hr _ (usc346_singleUnit (F ⋙ G) adj.unit (a ^ 2)
    (fun V => (congrArg G.map (usc346_adjScalar adj _ _ hg' V)).trans (hg' _)) hu X)

end

section
variable {R : Type u} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
    [EnoughInjectives C]

private theorem usc346_global {F : ModuleCat.{u} R ⥤ C} {T : C ⥤ ModuleCat.{u} R}
    [F.Additive] [T.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Linear R] (adj : F ⊣ T) (a : R) {X Y : DerivedCategory.Plus C} (i : X ⟶ Y)
    (h : usc346_tests a i.hom) :
    usc346_tests a (T.rightDerivedFunctorPlus.map i).hom :=
  usc346_transport a a F.mapDerivedCategory
    (fun _ => by rw [Functor.map_smul, CategoryTheory.Functor.map_id])
    (fun _ => by rw [Functor.map_smul, CategoryTheory.Functor.map_id]) i.hom _
    (fun Z => adj.unboundedHomEquiv Z X) (fun Z => adj.unboundedHomEquiv Z Y)
    (fun Z g => adj.unboundedHomEquiv_naturality_right Z i g) h
end

section
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (J : GrothendieckTopology C) {R S : Type u} [CommRing R] [CommRing S]

local instance (priority := 2100) usc346_sheafifyModules (R : Type u) [CommRing R] :
    HasSheafify J (ModuleCat.{u} R) := instHasSheafifyModule R J

private theorem usc346_linear {R : Type u} [CommRing R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Linear R] (adj : F ⊣ G) : F.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  exact usc346_adjScalar adj r r (fun Y => by rw [Functor.map_smul, G.map_id]) X

private theorem usc346_globalTests (a : R) {X Y : DerivedCategory.Plus (Sheaf J (ModuleCat.{u} R))}
    (i : X ⟶ Y) (h : usc346_tests a i.hom) :
    usc346_tests a ((derivedGlobalSections R J).map i).hom := by
  let F := Functor.const Cᵒᵖ (C := ModuleCat.{u} R) ⋙ presheafToSheaf J _
  have : (sheafToPresheaf J (ModuleCat.{u} R)).Linear R := ⟨fun _ _ => rfl⟩
  have : (presheafToSheaf J (ModuleCat.{u} R)).Linear R :=
    usc346_linear (sheafificationAdjunction J _)
  have : (Functor.const Cᵒᵖ (C := ModuleCat.{u} R)).Linear R := ⟨fun _ _ => rfl⟩
  let adj : F ⊣ globalSections R J :=
    (constLimAdj (J := Cᵒᵖ) (C := ModuleCat.{u} R)).comp (sheafificationAdjunction J _)
  have : F.Linear R := inferInstanceAs
    ((Functor.const Cᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{u} R)).Linear R)
  exact usc346_global adj a i h

/-- On torsion sheaves the presheaf extension is already a sheaf, since its
restriction is isomorphic to the original sheaf on every object. -/
private theorem usc346_sheafUnit [Algebra R S]
    [J.HasSheafCompose (ModuleCat.restrictScalars.{u} (algebraMap R S))]
    (a : R) (hflat : Module.Flat R S)
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {a}).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    (M : Sheaf J (ModuleCat.{u} R)) (hm : (a ^ 2) ^ 2 • 𝟙 M = 0) :
    IsIso ((extendScalarsSheafAdj.{0} J R S (algebraMap R S)).unit.app M) := by
  let φ := algebraMap R S
  let P := M.obj ⋙ ModuleCat.extendScalars φ
  let t := (Adjunction.whiskerRight Cᵒᵖ (ModuleCat.extendRestrictScalarsAdj.{u} φ)).unit.app M.obj
  have hi : IsIso t := by
    apply (NatTrans.isIso_iff_isIso_app t).mpr
    intro W
    refine extendRestrictScalars_unit_isIso_of_powerTorsion.{u,u,u} R S _ hflat hq
      (M.obj.obj W) ?_
    intro x
    refine ⟨2 * 2, by decide, fun r hr => ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_mul] at hr
    obtain ⟨b,rfl⟩ := hr
    rw [mul_smul]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun g : M ⟶ M => g.hom) hm) W)
      (b • x)
  have hp : Presheaf.IsSheaf J P := by
    apply Presheaf.isSheaf_of_isSheaf_comp J P (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u})
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
    have h := (Presheaf.isSheaf_of_iso_iff (asIso t)).mp M.property
    exact Presheaf.isSheaf_comp_of_isSheaf J _ (forget (ModuleCat.{u} R)) h
  have ht : IsIso (toSheafify J P) := isIso_toSheafify J hp
  refine (isIso_iff_of_reflects_iso _ (sheafToPresheaf J (ModuleCat.{u} R))).mp ?_
  show IsIso ((extendScalarsSheafAdj.{0} J R S φ).unit.app M).hom
  rw [extendScalarsSheafAdj_unit_app_val]
  exact inferInstanceAs (IsIso (t ≫ Functor.whiskerRight (toSheafify J P)
    (ModuleCat.restrictScalars.{u} φ)))
end

/-! ### From the scalar cone to the ordinary limit

Paper: Complete Lemma II.3.3.3.1, pp. 179–180. We work in the derived category
of towers. The cone of multiplication maps to its cokernel with fibre the
shifted kernel. The lemmas below first give a criterion for this projection
to induce bijections on maps from constant towers, then check the criterion
on sections using injective resolutions. -/

section TowerComparison

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
local notation "I" => DerivedCategory.singleFunctor A 0
local notation "J" => DerivedCategory.singleFunctor B 0
local notation "L" => F.mapDerivedCategory

private theorem usc357_congr {X Y : Sort*} {f g : X → Y} (hg : Function.Bijective g)
    (h : ∀ x, f x = g x) : Function.Bijective f := (funext h : f = g).symm ▸ hg

variable [EnoughInjectives A] [EnoughInjectives B] [G.Additive]

private theorem usc357_heart (adj : F ⊣ G) (Q : B) (X : A) :
    Function.Bijective (fun f : (I).obj X ⟶ (I).obj (G.obj Q) =>
      (L).map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
      (J).map (adj.counit.app Q)) := by
  let t := F.mapDerivedCategorySingleFunctor 0
  let e := (adj.homEquiv X Q).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful (J)).homEquiv.trans
      ((t.app X).symm.homCongr (Iso.refl _)))
  have hi : Function.Bijective ((I).map : (X ⟶ G.obj Q) → _) :=
    ⟨(I).map_injective, (I).map_surjective⟩
  apply (Function.Bijective.of_comp_iff _ hi).mp
  refine usc357_congr e.bijective fun f => ?_
  have hn : (L).map ((I).map f) ≫ t.hom.app (G.obj Q) =
      t.hom.app X ≫ (J).map (F.map f) := t.hom.naturality f
  let q := adj.counit.app Q
  exact (Category.assoc _ (t.hom.app (G.obj Q)) ((J).map q)).symm.trans
    ((congrArg (· ≫ (J).map q) hn).trans ((Category.assoc _ _ _).trans
      ((congrArg (t.hom.app X ≫ ·) (((J).map_comp _ _).symm.trans
        (congrArg (J).map (adj.homEquiv_counit X Q f).symm))).trans
          (congrArg (t.hom.app X ≫ ·) (Category.comp_id _).symm))))

-- Test the adjoint of the counit on the degree-zero object itself.
-- Acyclicity identifies the derived right adjoint there with the ordinary one.
private theorem usc357_adj (adj : F ⊣ G) (Q : B) (hQ : G.rightAcyclic Q)
    (hh : Function.Bijective (fun f : (I).obj (G.obj Q) ⟶ (I).obj (G.obj Q) =>
      (L).map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
      (J).map (adj.counit.app Q)))
    (Z : DerivedCategory A) :
    Function.Bijective (fun f : Z ⟶ (I).obj (G.obj Q) =>
      (L).map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
      (J).map (adj.counit.app Q)) := by
  let V := (DerivedCategory.Plus.singleFunctor B 0).obj Q
  let E := fun X => adj.unboundedHomEquiv X V
  let M := (I).obj (G.obj Q)
  let p : (L).obj M ⟶ V.obj := (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj Q) ≫
    (J).map (adj.counit.app Q)
  let a := E M p
  let d : (G.rightDerivedFunctorPlus.obj V).obj ≅ M := DerivedCategory.Plus.ι.mapIso
    (Stacks.Cohomology.AffineComparison.rightDerivedFunctorPlusObjSingleIso G Q hQ)
  have h : Function.Bijective (fun f : M ⟶ M => f ≫ a) := by
    have eq : (fun f : M ⟶ M => f ≫ a) = E M ∘ (fun f => (L).map f ≫ p) := by
      funext f
      exact (adj.unboundedHomEquiv_naturality_left f V p).symm
    rw [eq]
    exact (E M).bijective.comp hh
  obtain ⟨b, hb : b ≫ a = d.inv⟩ := h.surjective d.inv
  have ha : IsIso a := by
    refine ⟨d.hom ≫ b, h.injective ?_, by rw [Category.assoc, hb, d.hom_inv_id]⟩
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (d.hom ≫ ·) hb).trans d.hom_inv_id))).trans
        ((Category.comp_id a).trans (Category.id_comp a).symm))
  apply (Function.Bijective.of_comp_iff' (E Z).bijective _).mp
  exact usc357_congr ((isIso_iff_yoneda_map_bijective a).mp ha Z)
    (fun f => adj.unboundedHomEquiv_naturality_left f V p)
end

section
variable {C : Type*} [Category* C] [Abelian C]
local notation "I" => DerivedCategory.singleFunctor C 0
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)

private theorem usc357_bij {A B E Z : DerivedCategory C}
    {u : A ⟶ B} {v : B ⟶ E} {w : E ⟶ A⟦(1 : ℤ)⟧}
    (hd : Triangle.mk u v w ∈ distTriang _) (h : ∀ f : Z ⟶ A, f = 0)
    (h' : ∀ f : Z ⟶ A⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective (fun f : Z ⟶ B => f ≫ v) := by
  constructor
  · intro x y he
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hd (x - y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr he))
    exact sub_eq_zero.mp (hf.trans (by rw [h f, zero_comp]))
  · intro z
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hd z (h' _)
    exact ⟨f, hf.symm⟩

-- Apply the octahedral axiom to the factorization through the image of m.
private theorem usc357_cone {A B E : C} (m : A ⟶ B) (q : B ⟶ E)
    (hz : m ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q hz)) :
    ∃ (K : DerivedCategory C) (v : (I).obj B ⟶ K)
      (w : K ⟶ ((I).obj A)⟦(1 : ℤ)⟧) (a : K ⟶ (I).obj E),
      Triangle.mk ((I).map m) v w ∈ distTriang _ ∧ v ≫ a = (I).map q ∧
      ∀ (Z : DerivedCategory C),
        (∀ f : Z ⟶ ((I).obj (kernel m))⟦(1 : ℤ)⟧, f = 0) →
        (∀ f : Z ⟶ (((I).obj (kernel m))⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, f = 0) →
        Function.Bijective (fun f : Z ⟶ K => f ≫ a) := by
  let e := kernel.lift q m hz
  have he : Epi e := ((ShortComplex.mk m q hz).exact_of_g_is_cokernel hc).epi_kernelLift
  have hq : Epi q := epi_of_isColimit_cofork hc
  have hk : kernel.ι m ≫ e = 0 := by
    rw [← cancel_mono (kernel.ι q), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι m) e hk
  let φ : S ⟶ ShortComplex.kernelSequence m :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι q)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp m).trans (kernel.lift_ι q m hz).symm)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel m)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 A))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι q))
  have hs : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.kernelSequence_exact m))
    (inferInstanceAs (Mono (kernel.ι m))) he
  have ht : (ShortComplex.kernelSequence q).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q) (inferInstanceAs (Mono (kernel.ι q))) hq
  obtain ⟨K,v,w,hd⟩ := distinguished_cocone_triangle ((I).map m)
  have hfac : (I).map e ≫ (I).map (kernel.ι q) = (I).map m :=
    ((I).map_comp _ _).symm.trans (congrArg (I).map (kernel.lift_ι _ _ _))
  let o := Triangulated.someOctahedron hfac (rot_of_distTriang _ hs.singleTriangle_distinguished)
    ht.singleTriangle_distinguished hd
  exact ⟨K, v, w, o.m₃, hd, o.comm₃, fun _ => usc357_bij o.mem⟩

private theorem usc357_represent {O M : C} {T Q : ℕᵒᵖ ⥤ C}
    (m : T ⟶ (Δ).obj O) (q : (Δ).obj O ⟶ Q) (hz : m ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hz))
    (p : (Δ).obj M ⟶ Q) (i : O ⟶ M) (hi : (Δ).map i ≫ p = q)
    (hk : ∀ Z : DerivedCategory C,
      (∀ f : (L).obj Z ⟶ ((J).obj (kernel m))⟦(1 : ℤ)⟧, f = 0) ∧
      (∀ f : (L).obj Z ⟶ (((J).obj (kernel m))⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, f = 0))
    (hp : ∀ Z : DerivedCategory C, Function.Bijective
      (fun f : Z ⟶ (I).obj M => (L).map f ≫ ((Δ).mapDerivedCategorySingleFunctor 0).hom.app M ≫
        (J).map p)) :
    ∃ (K : DerivedCategory (ℕᵒᵖ ⥤ C)) (v : (J).obj ((Δ).obj O) ⟶ K)
      (w : K ⟶ ((J).obj T)⟦(1 : ℤ)⟧) (π : (L).obj ((I).obj M) ⟶ K),
      Triangle.mk ((J).map m) v w ∈ distTriang _ ∧
      (L).map ((I).map i) ≫ π = ((Δ).mapDerivedCategorySingleFunctor 0).hom.app O ≫ v ∧
      ∀ Z : DerivedCategory C, Function.Bijective
        (fun f : Z ⟶ (I).obj M => (L).map f ≫ π) := by
  obtain ⟨K,v,w,a,hd,hv,ha⟩ := usc357_cone m q hz hc
  have hb (Z : DerivedCategory C) := ha ((L).obj Z) (hk Z).1 (hk Z).2
  let t := ((Δ).mapDerivedCategorySingleFunctor 0).hom
  obtain ⟨π,hπ⟩ := (hb ((I).obj M)).surjective (t.app M ≫ (J).map p)
  refine ⟨K,v,w,π,hd,?_,fun Z => ?_⟩
  · apply (hb ((I).obj O)).injective
    have hn : (L).map ((I).map i) ≫ t.app M = t.app O ≫ (J).map ((Δ).map i) :=
      t.naturality i
    exact (Category.assoc _ π a).trans (((congrArg ((L).map ((I).map i) ≫ ·) hπ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (J).map p) hn).trans
      ((Category.assoc _ _ _).trans (congrArg (t.app O ≫ ·)
        (((J).map_comp _ _).symm.trans (congrArg (J).map hi))))))).trans
      ((congrArg (t.app O ≫ ·) hv.symm).trans (Category.assoc _ _ _).symm))
  · have eq (f : Z ⟶ (I).obj M) : ((L).map f ≫ π) ≫ a =
        (L).map f ≫ t.app M ≫ (J).map p :=
      (Category.assoc _ π a).trans (congrArg ((L).map f ≫ ·) hπ)
    constructor
    · intro x y he
      exact (hp Z).injective ((eq x).symm.trans ((congrArg (· ≫ a) he).trans (eq y)))
    · intro y
      obtain ⟨f, hf⟩ := (hp Z).surjective (y ≫ a)
      exact ⟨f, (hb Z).injective ((eq f).trans hf)⟩
end

section
variable {C : Type*} [Category* C] [Abelian C]
local notation "I" => DerivedCategory.singleFunctor C 0
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
private theorem usc357_shift {Y : DerivedCategory (ℕᵒᵖ ⥤ C)}
    (h : ∀ Z : DerivedCategory C, ∀ f : (L).obj Z ⟶ Y, f = 0)
    (Z : DerivedCategory C) (g : (L).obj Z ⟶ Y⟦(1 : ℤ)⟧) : g = 0 := by
  let adj := (shiftEquiv' (DerivedCategory (ℕᵒᵖ ⥤ C)) (-1) 1 (by decide)).toAdjunction
  obtain ⟨f, hf⟩ := (adj.homEquiv ((L).obj Z) Y).surjective g
  let e := ((L).commShiftIso (-1 : ℤ)).app Z
  have he : f = 0 := (cancel_epi e.hom).mp ((h _ (e.hom ≫ f)).trans comp_zero.symm)
  rw [← hf, he, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero]

end

section
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
section

/- For a tower of abelian groups, its limit is the kernel of 1 minus the shift
on the product. If this difference is epi degreewise, the short exact sequence
of complexes lets us compare limits by comparing the two product complexes. -/
private def usc357_towerTerms : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Discrete ℕ ⥤ AddCommGrpCat.{u} where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map f := Discrete.natTrans fun n ↦ f.app (op n.as)

private instance usc357_towerTermsAdditive : usc357_towerTerms.{u}.Additive where
  map_add := rfl

private def usc357_towerProduct : (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  usc357_towerTerms ⋙ lim

private instance usc357_towerProductAdditive : usc357_towerProduct.{u}.Additive where
  map_add := by
    intro F G f g
    apply limit.hom_ext
    intro n
    dsimp only [usc357_towerProduct, Functor.comp_map]
    refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm
    simp only [lim_map, limMap_π, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]

private def usc357_towerLimitToProduct :
    (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})) ⟶ usc357_towerProduct.{u} where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by
    change (lim.map f ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ f.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.map_π, lim_map, limMap_π]

private def usc357_towerProductDifference : usc357_towerProduct.{u} ⟶ usc357_towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def usc357_towerExactSequence (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  ShortComplex.mk ((usc357_towerLimitToProduct.{u}.mapHomologicalComplex upN).app K)
    ((usc357_towerProductDifference.mapHomologicalComplex upN).app K) (by
      apply HomologicalComplex.hom_ext
      intro j
      exact (K.X j).lift_π_app_towerDifference (limit.cone _))

private theorem usc357_towerExactSequence_shortExact (K : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (h : ∀ j, Epi (K.X j).towerDifference) : (usc357_towerExactSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit (K.X j))
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h j)

private theorem usc357_towerProduct_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((usc357_towerProduct.mapHomologicalComplex upN).map f) := by
  let T := usc357_towerTerms.{u}
  have hT : QuasiIso ((T.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((T.mapHomologicalComplex upN).map f) lim

private theorem usc357_towerLimit_quasiIso {K L : CochainComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) [QuasiIso f] (hK : ∀ j, Epi (K.X j).towerDifference)
    (hL : ∀ j, Epi (L.X j).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let φ : usc357_towerExactSequence K ⟶ usc357_towerExactSequence L :=
    { τ₁ := (lim.mapHomologicalComplex upN).map f
      τ₂ := (usc357_towerProduct.mapHomologicalComplex upN).map f
      τ₃ := (usc357_towerProduct.mapHomologicalComplex upN).map f
      comm₁₂ := (usc357_towerLimitToProduct.{u}.mapHomologicalComplex upN).naturality f
      comm₂₃ := (usc357_towerProductDifference.mapHomologicalComplex upN).naturality f }
  let O := HomologicalComplex.opFunctor AddCommGrpCat.{u} upN
  have hp := usc357_towerProduct_quasiIso f
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (O.mapShortComplex.map (ShortComplex.opMap φ))
    ((usc357_towerExactSequence_shortExact L hL).op.map_of_exact O)
    ((usc357_towerExactSequence_shortExact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end

section

private theorem usc357_towerDifference_epi {T : ℕᵒᵖ ⥤ AddCommGrpCat.{u}}
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := Concrete.productEquiv M
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  refine ⟨e.symm x, e.injective ?_⟩
  funext n
  rw [Concrete.productEquiv_apply_apply, ← congrFun hx n]
  have hd := ConcreteCategory.congr_hom (T.towerDifference_π n) (e.symm x)
  change Pi.π M n (T.towerDifference (e.symm x)) =
    x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1))
  change Pi.π M n (T.towerDifference (e.symm x)) =
    Pi.π M n (e.symm x) - T.map (homOfLE (Nat.le_succ n)).op
      (Pi.π M (n+1) (e.symm x)) at hd
  have hπ (i : ℕ) : Pi.π M i (e.symm x) = x i := Concrete.productEquiv_symm_apply_π M x i
  rw [hπ n, hπ (n+1)] at hd
  exact hd

-- The left adjoints to evaluation turn a transition into a monomorphism.
-- Extension into an injective diagram supplies a section of the transition.
private theorem usc357_towerInjectiveTransition {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] (I : ℕᵒᵖ ⥤ A) [Injective I] (n : ℕ) :
    IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let f : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op
  let M := I.obj (op n)
  let E := fun a : ℕᵒᵖ ↦ (evaluationLeftAdjoint A a).obj M
  let i : E (op n) ⟶ E (op (n+1)) :=
    { app a := Sigma.map' (fun g : op n ⟶ a ↦ f ≫ g) (fun _ ↦ 𝟙 M)
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint, Category.assoc] }
  have (a : ℕᵒᵖ) : Mono (i.app a) :=
    MonoCoprod.mono_map'_of_injective (fun _ ↦ M) (fun g : op n ⟶ a ↦ f ≫ g)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have : Mono i := NatTrans.mono_of_mono_app _
  let j : E (op n) ⟶ I :=
    { app a := Sigma.desc fun g ↦ I.map g
      naturality := fun _ _ _ ↦ Sigma.hom_ext _ _ fun _ ↦ by
        simp [E, evaluationLeftAdjoint] }
  let r := Injective.factorThru j i
  let t := Sigma.ι (fun _ : op (n+1) ⟶ op (n+1) ↦ M) (𝟙 _)
  refine ⟨⟨t ≫ r.app _, (Category.assoc _ _ _).trans
    ((t ≫= (r.naturality f).symm).trans ?_)⟩⟩
  let rn : (∐ fun _ : op (n+1) ⟶ op n ↦ M) ⟶ M := r.app (op n)
  have h := Sigma.ι (fun _ : op n ⟶ op n ↦ M) (𝟙 _) ≫=
    congr_app (Injective.comp_factorThru j i) (op n)
  change Sigma.ι _ (𝟙 (op n)) ≫ Sigma.map' (fun g : op n ⟶ op n ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ rn =
    Sigma.ι _ (𝟙 (op n)) ≫ Sigma.desc (fun g : op n ⟶ op n ↦ I.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 (op (n+1))) ≫ Sigma.desc (fun g : op (n+1) ⟶ op (n+1) ↦
    Sigma.ι _ (g ≫ f)) ≫ rn = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (I.map_id _)

private theorem usc357_evaluationTower_preservesInjectives {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A] (n : ℕᵒᵖ) :
    ((evaluation ℕᵒᵖ A).obj n).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint A n).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : ℕᵒᵖ) : Mono (((evaluationLeftAdjoint A n).map f).app j) := by
      let D := Discrete (n ⟶ j)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := A)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight A n)

private def usc357_evaluationTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    {T : ℕᵒᵖ ⥤ A} (I : InjectiveResolution T) (n : ℕᵒᵖ) :
    InjectiveResolution (T.obj n) := by
  let E := (evaluation ℕᵒᵖ A).obj n
  have := usc357_evaluationTower_preservesInjectives (A := A) n
  refine
    { cocomplex := (E.mapHomologicalComplex upN).obj I.cocomplex
      ι := ((HomologicalComplex.singleMapHomologicalComplex E upN 0).app T).inv ≫
        (E.mapHomologicalComplex upN).map I.ι
      injective := fun j ↦ E.injective_obj_of_injective (I.injective j)
      quasiIso := ?_ }
  have : QuasiIso ((E.mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι E
  infer_instance

private theorem usc357_mapResolution_quasiIsoAt_zero {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T] :
    QuasiIsoAt ((T.mapHomologicalComplex upN).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork T⟩
  · exact T.map_zero _ _
  · exact T.map_zero _ _
  · change T.map (I.cocomplex.d 0 0) = 0
    rw [HomologicalComplex.shape _ _ _ (by simp), T.map_zero]

end

section

private theorem usc357_mapResolution_quasiIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {X : A} (I : InjectiveResolution X)
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    (h : ∀ j, 0 < j → IsZero (((T.mapHomologicalComplex upN).obj I.cocomplex).homology j)) :
    QuasiIso ((T.mapHomologicalComplex upN).map I.ι) := by
  constructor
  intro j
  rcases j with _ | j
  · exact usc357_mapResolution_quasiIsoAt_zero I T
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hz := T.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 X (j+1) (Nat.succ_ne_zero _))
    have hs := ShortComplex.isZero_homology_of_isZero_X₂
      (((T.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj X)).sc (j+1)) hz
    exact isIso_of_source_target_iso_zero _ hs.isoZero (h (j+1) (Nat.succ_pos _)).isoZero

-- Evaluate an injective tower resolution one level at a time. Acyclicity
-- at each level gives a quasi-isomorphism after applying T. Split transitions
-- in the resolution make the product difference epi in every degree.
private theorem usc357_sectionsOfTowerResolution {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A]
    [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (G : ℕᵒᵖ ⥤ A) (I : InjectiveResolution G) (T : A ⥤ AddCommGrpCat.{u})
    [T.Additive] [PreservesFiniteLimits T] [PreservesLimitsOfShape ℕᵒᵖ T]
    (hlim : Epi (G ⋙ T).towerDifference)
    (hH : ∀ n (J : InjectiveResolution (G.obj n)) j, 0 < j →
      IsZero (((T.mapHomologicalComplex upN).obj J.cocomplex).homology j))
    (k : ℕ) (hk : 0 < k) :
    IsZero (((T.mapHomologicalComplex upN).obj ((lim.mapHomologicalComplex upN).obj
      I.cocomplex)).homology k) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ A AddCommGrpCat.{u}).obj T
  let K := (W.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj G)
  let L := (W.mapHomologicalComplex upN).obj I.cocomplex
  let f : K ⟶ L := (W.mapHomologicalComplex upN).map I.ι
  have : QuasiIso f := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    let E := (evaluation ℕᵒᵖ A).obj n
    let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app G
    let J := usc357_evaluationTowerResolution I n
    have hq := usc357_mapResolution_quasiIso J T (hH n J)
    let U := T.mapHomologicalComplex upN
    have hq' : QuasiIso (U.map e.hom ≫ U.map J.ι) := quasiIso_comp _ _
    rw [← U.map_comp] at hq'
    have he : e.hom ≫ J.ι = (E.mapHomologicalComplex upN).map I.ι :=
      e.hom_inv_id_assoc _
    rw [he] at hq'
    exact hq'
  have hK (j : ℕ) : Epi (K.X j).towerDifference := by
    rcases j with _ | j
    · exact hlim
    · have hz := W.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 G (j+1) (Nat.succ_ne_zero _))
      exact (usc357_towerProduct.map_isZero hz).epi _
  have hL (j : ℕ) : Epi (L.X j).towerDifference := by
    have := I.injective j
    have (n : ℕ) : IsSplitEpi ((L.X j).map (homOfLE (Nat.le_succ n)).op) := by
      have := usc357_towerInjectiveTransition (I.cocomplex.X j) n
      exact inferInstanceAs (IsSplitEpi (T.map ((I.cocomplex.X j).map (homOfLE (Nat.le_succ n)).op)))
    have := (L.X j).isSplitEpi_towerDifference
      (fun n ↦ section_ ((L.X j).map (homOfLE (Nat.le_succ n)).op)) (fun _ ↦ IsSplitEpi.id _)
    infer_instance
  have hf := usc357_towerLimit_quasiIso f hK hL
  have hz := (lim (J := ℕᵒᵖ) (C := AddCommGrpCat.{u})).map_isZero (show IsZero (K.X k) from W.map_isZero
      (HomologicalComplex.isZero_single_obj_X upN 0 G k (Nat.ne_of_gt hk)))
  have hs : IsZero (((lim.mapHomologicalComplex upN).obj K).homology k) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hz
  let e := preservesLimitNatIso (J := ℕᵒᵖ) T
  let e' := (NatIso.mapHomologicalComplex e upN).app I.cocomplex
  exact (hs.of_iso (asIso (HomologicalComplex.homologyMap
    ((lim.mapHomologicalComplex upN).map f) k)).symm).of_iso
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso e')

end

section
attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
variable {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C] {R : Type u} [CommRing R]
    {J : GrothendieckTopology C}

-- Vanishing of the presheaf homology implies vanishing after exact sheafification.
private theorem usc357_detect (K : CochainComplex (Sheaf J (ModuleCat.{u} R)) ℕ) (k : ℕ)
    (h : ∀ W : Cᵒᵖ, IsZero (((((sheafToPresheaf J (ModuleCat.{u} R) ⋙
      (evaluation _ _).obj W) ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mapHomologicalComplex
        upN).obj K).homology k)) :
    IsZero (K.homology k) := by
  let F := sheafToPresheaf J (ModuleCat.{u} R)
  let G := presheafToSheaf J (ModuleCat.{u} R)
  let P := (F.mapHomologicalComplex upN).obj K
  have hp : IsZero (P.homology k) := by
    refine (CategoryTheory.Functor.isZero_iff _).mpr (fun W => ?_)
    let E := (evaluation Cᵒᵖ (ModuleCat.{u} R)).obj W ⋙ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    have hz : IsZero (E.obj (P.homology k)) :=
      (h W).of_iso (ShortComplex.mapHomologyIso (P.sc k) E).symm
    rw [IsZero.iff_id_eq_zero]
    apply (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map_injective
    exact hz.eq_of_src _ _
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction J (ModuleCat.{u} R)).counit
  let u := NatIso.mapHomologicalComplex e upN ≪≫ Functor.mapHomologicalComplexIdIso _ upN
  have hz : IsZero (((G.mapHomologicalComplex upN).obj P).homology k) :=
    (G.map_isZero hp).of_iso (ShortComplex.mapHomologyIso (P.sc k) G)
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ upN k).mapIso (u.app K)).symm

private theorem usc357_acyclic [EnoughInjectives (ℕᵒᵖ ⥤ (Sheaf J (ModuleCat.{u} R)))]
    (T : ℕᵒᵖ ⥤ (Sheaf J (ModuleCat.{u} R)))
    (hd : ∀ W : Cᵒᵖ, Function.Surjective
      (fun x : ∀ n : ℕ, (T.obj (op n)).obj.obj W => fun n =>
        x n - (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1))))
    (ha : ∀ W : Cᵒᵖ, ∀ n, ((sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W) ⋙
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).rightAcyclic (T.obj n)) :
    lim.rightAcyclic T := by
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived lim T).mpr
  intro k hk
  let I := InjectiveResolution.of T
  refine (I.isoRightDerivedObj lim k).isZero_iff.mpr (usc357_detect _ k (fun W => ?_))
  let E := (sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W) ⋙
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  have : HasCoproducts.{0} (Sheaf J (ModuleCat.{u} R)) := hasCoproducts_shrink.{0, u}
  have : AB4OfSize.{0} (Sheaf J (ModuleCat.{u} R)) := AB4OfSize_shrink.{0, u} _
  refine usc357_sectionsOfTowerResolution T I E (usc357_towerDifference_epi (T := T ⋙ E) (hd W)) ?_ k hk
  intro n P j hj
  exact (P.isoRightDerivedObj E j).isZero_iff.mp
    ((CategoryTheory.rightAcyclic_iff_isZero_rightDerived E _).mp (ha W n) j hj)
end

section
variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
local notation "I" => DerivedCategory.singleFunctor C 0
local notation "J" => DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "Δ" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "L" => Functor.mapDerivedCategory (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)

-- Acyclicity computes both derived limits. The kernel contributes zero,
-- so the ordinary limit of Q represents maps from constant towers to the cone.
private theorem usc357_derived {O : C} {T Q : ℕᵒᵖ ⥤ C}
    (m : T ⟶ (Δ).obj O) (q : (Δ).obj O ⟶ Q) (hz : m ≫ q = 0)
    (hc : IsColimit (CokernelCofork.ofπ q hz))
    (i : O ⟶ limit Q) (hi : ∀ n, i ≫ limit.π Q n = q.app n)
    (hk : lim.rightAcyclic (kernel m)) (hk0 : IsZero (limit (kernel m)))
    (hq : lim.rightAcyclic Q) :
    ∃ (K : DerivedCategory (ℕᵒᵖ ⥤ C)) (v : (J).obj ((Δ).obj O) ⟶ K)
      (w : K ⟶ ((J).obj T)⟦(1 : ℤ)⟧) (π : (L).obj ((I).obj (limit Q)) ⟶ K),
      Triangle.mk ((J).map m) v w ∈ distTriang _ ∧
      (L).map ((I).map i) ≫ π = ((Δ).mapDerivedCategorySingleFunctor 0).hom.app O ≫ v ∧
      ∀ Z : DerivedCategory C, Function.Bijective
        (fun f : Z ⟶ (I).obj (limit Q) => (L).map f ≫ π) := by
  let a : Δ ⊣ lim := constLimAdj
  have hv (Z : DerivedCategory C) (f : (L).obj Z ⟶ (J).obj (kernel m)) : f = 0 := by
    obtain ⟨g, hg⟩ := (usc357_adj a _ hk (usc357_heart a _ _) Z).surjective f
    have hg0 : g = 0 := ((I).map_isZero hk0).eq_of_tgt _ _
    simp only [← hg, hg0, Functor.map_zero, zero_comp]
  exact usc357_represent m q hz hc (a.counit.app Q) i (NatTrans.ext (funext hi))
    (fun Z => ⟨usc357_shift hv Z, usc357_shift (usc357_shift hv) Z⟩)
    (usc357_adj a Q hq (usc357_heart a Q _))
end
end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
variable {R : Type u} [CommRing R]

private theorem usc357_diff {M : ℕ → Type u} [∀ n, AddCommGroup (M n)]
    (d : ∀ n, M (n+1) → M n) (hd : ∀ n, Function.Surjective (d n)) :
    Function.Surjective (fun x : ∀ n, M n => fun n => x n - d n (x (n+1))) := by
  intro b
  choose s hs using hd
  let x : ∀ n, M n := Nat.rec (motive := M) 0 (fun n a => s n (a - b n))
  refine ⟨x, funext fun n => ?_⟩
  exact (congrArg (x n - ·) (hs n (x n - b n))).trans (sub_sub_cancel _ _)

-- On the kernel tower, the r-th power of the shift is zero. A finite
-- geometric sum therefore inverts 1 minus the shift, even when t = 0.
private theorem usc357_solve (t : R) (M : ModuleCat.{u} R) (r : ℕ)
    (ht : ∀ k : ℕ, ∀ b : M, t ^ k • b = 0 → t ^ r • b = 0)
    (x : ℕ → M) (hx : ∀ s, t ^ s • x s = 0) :
    ∃ y : ℕ → M, (∀ s, t ^ s • y s = 0) ∧ ∀ s, y s - t • y (s+1) = x s := by
  let y (s : ℕ) := ∑ j ∈ Finset.range r, t ^ j • x (s+j)
  have hy (s : ℕ) : t ^ s • y s = 0 := by
    dsimp only [y]
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_smul, ← pow_add, hx]
  refine ⟨y, hy, fun s => ?_⟩
  have hsum := (Finset.sum_range_succ (fun j => t ^ j • x (s+j)) r).symm.trans
    (Finset.sum_range_succ' (fun j => t ^ j • x (s+j)) r)
  rw [ht _ _ (hx _), add_zero, pow_zero, one_smul, add_zero] at hsum
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm (x s)]
  refine hsum.trans (congrArg (· + x s) ?_)
  dsimp only [y]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', smul_smul, Nat.add_right_comm s 1 j, Nat.add_assoc]

private theorem usc357_points (t : R) (M : ModuleCat.{u} R) (r : ℕ)
    (ht : ∀ k : ℕ, ∀ b : M, t ^ k • b = 0 → t ^ r • b = 0)
    (K : ℕ → ModuleCat.{u} R) (i : ∀ n, K n ⟶ M)
    (a : ℕ → (M ⟶ M)) (ha : ∀ n, ∀ x : M, a n x = t ^ n • x)
    (d : ∀ n, K (n+1) ⟶ K n) (hd : ∀ n, d n ≫ i n = i (n+1) ≫ a 1)
    (hz : ∀ n, i n ≫ a n = 0) (hi : ∀ n, IsLimit (KernelFork.ofι (i n) (hz n))) :
    Function.Surjective (fun x : ∀ n, K n => fun n => x n - d n (x (n+1))) ∧
    ∀ x : ∀ n, K n, (∀ n, d n (x (n+1)) = x n) → ∀ n, x n = 0 := by
  have hin (n : ℕ) := (ModuleCat.mono_iff_injective (i n)).mp (mono_of_isLimit_fork (hi n))
  have hker (n : ℕ) (b : K n) : t ^ n • i n b = 0 :=
    (ha _ _).symm.trans (ConcreteCategory.congr_hom (hz n) b)
  have hstep (n : ℕ) (b : K (n+1)) : i n (d n b) = t • i (n+1) b := by
    exact (ConcreteCategory.congr_hom (hd n) b).trans
      ((ha 1 _).trans (congrArg (· • i (n+1) b) (pow_one t)))
  constructor
  · intro b
    obtain ⟨y, hy, he⟩ := usc357_solve t M r ht (fun n => i n (b n)) (fun n => hker n _)
    have lift (n : ℕ) : ∃ z : K n, i n z = y n :=
      (ShortComplex.moduleCat_exact_iff (ShortComplex.mk (i n) (a n) (hz n))).mp
        (ShortComplex.exact_of_f_is_kernel _ (hi n)) (y n) ((ha n _).trans (hy n))
    choose z h using lift
    refine ⟨z, funext fun n => hin n ?_⟩
    exact (map_sub (i n).hom (z n) (d n (z (n+1)))).trans
      ((congrArg₂ (· - ·) (h n) ((hstep n _).trans (congrArg (t • ·) (h (n+1))))).trans (he n))
  · intro x hx n
    have iter (k : ℕ) : i n (x n) = t ^ k • i (n+k) (x (n+k)) := by
      induction k with
      | zero => rw [pow_zero, one_smul, add_zero]
      | succ k ih =>
        refine ih.trans ?_
        rw [← hx (n+k), hstep, smul_smul, pow_succ, Nat.add_assoc]
    exact hin n (((iter r).trans (ht _ _ (hker _ _))).trans (map_zero (i n).hom).symm)

section
variable {A : Type*} [Category* A] [Abelian A] {O : A}
local notation "Seq" => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
private theorem usc357_at (a : ℕ → (O ⟶ O))
    (m : Functor.ofOpSequence (X := fun _ => O) (fun _ => a 1) ⟶ (Seq).obj O)
    (hm : ∀ n, m.app (op n) = a n)
    (E : A ⥤ ModuleCat.{u} R) [E.Additive] [PreservesFiniteLimits E]
    (t : R) (ha : ∀ n, ∀ x : E.obj O, E.map (a n) x = t ^ n • x)
    (r : ℕ) (ht : ∀ k : ℕ, ∀ b : E.obj O, t ^ k • b = 0 → t ^ r • b = 0) :
    Function.Surjective (fun x : ∀ n : ℕ, E.obj ((kernel m).obj (op n)) => fun n =>
      x n - E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op) (x (n+1))) ∧
    ∀ x : ∀ n : ℕ, E.obj ((kernel m).obj (op n)),
      (∀ n, E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op) (x (n+1)) = x n) →
      ∀ n, x n = 0 := by
  let F := fun n : ℕ => (evaluation ℕᵒᵖ A).obj (op n) ⋙ E
  let i := fun n : ℕ => (F n).map (kernel.ι m)
  have hz (n : ℕ) : i n ≫ (F n).map m = 0 :=
    ((F n).map_comp _ _).symm.trans ((congrArg (F n).map (kernel.condition m)).trans
      ((F n).map_zero _ _))
  refine usc357_points t (E.obj O) r ht (fun n => (F n).obj (kernel m)) i
    (fun n => (F n).map m) ?_ (fun n => E.map ((kernel m).map (homOfLE (Nat.le_succ n)).op))
    ?_ hz (fun n => isLimitForkMapOfIsLimit' (F n) (kernel.condition m) (kernelIsKernel m))
  · intro n x
    exact (congrArg (fun f => E.map f x) (hm n)).trans (ha n x)
  · intro n
    let u : op (n+1) ⟶ op n := (homOfLE (Nat.le_add_right n 1)).op
    let g : (kernel m).obj (op (n+1)) ⟶ O := (kernel.ι m).app (op (n+1))
    let v : (kernel m).obj (op n) ⟶ O := (kernel.ι m).app (op n)
    have step : (Functor.ofOpSequence (X := fun _ => O) (fun _ => a 1)).map u =
        m.app (op 1) :=
      (Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => O) (fun _ => a 1) n).trans
        (hm 1).symm
    have h : (kernel m).map u ≫ v = g ≫ m.app (op 1) :=
      ((kernel.ι m).naturality u).trans (congrArg (fun f : O ⟶ O => g ≫ f) step)
    exact (E.map_comp ((kernel m).map u) v).symm.trans
      ((congrArg E.map h).trans (E.map_comp g (m.app (op 1))))

private theorem usc357_coker [EnoughInjectives A] (a : O ⟶ O)
    (E : A ⥤ AddCommGrpCat.{u}) [E.Additive] [PreservesFiniteLimits E]
    (ho : E.rightAcyclic O) (hker : E.rightAcyclic (kernel a)) :
    E.rightAcyclic (cokernel a) ∧ Epi (E.map (cokernel.π a)) := by
  let m := a
  let q := cokernel.π m
  have hz := cokernel.condition m
  let hc := cokernelIsCokernel m
  let e := kernel.lift q m hz
  have he : Epi e := ((ShortComplex.mk m q hz).exact_of_g_is_cokernel hc).epi_kernelLift
  have hq : Epi q := inferInstanceAs (Epi (cokernel.π m))
  have hk : kernel.ι m ≫ e = 0 := by
    rw [← cancel_mono (kernel.ι q), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι m) e hk
  let φ : S ⟶ ShortComplex.kernelSequence m :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι q)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp m).trans (kernel.lift_ι q m hz).symm)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel m)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 O))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι q))
  have hs : S.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.kernelSequence_exact m))
    (inferInstanceAs (Mono (kernel.ι m))) he
  have ht : (ShortComplex.kernelSequence q).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q) (inferInstanceAs (Mono (kernel.ι q))) hq
  have h := (E.rightAcyclic_and_shortExact_map_of_shortExact S hs).2.1 hker ho
  have g := (E.rightAcyclic_and_shortExact_map_of_shortExact _
    ht).2.1 h.1 ho
  exact ⟨g.1, g.2.epi_g⟩

end
end

section
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

private theorem usc357_limit_zero {C : Type (u+1)} [Category.{u} C] [EssentiallySmall.{u} C]
    {R : Type u} [CommRing R] {J : GrothendieckTopology C}
    (T : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u} R))
    (h : ∀ W : Cᵒᵖ, ∀ x : ∀ n : ℕ, (T.obj (op n)).obj.obj W,
      (∀ n, (T.map (homOfLE (Nat.le_succ n)).op).hom.app W (x (n+1)) = x n) →
      ∀ n, x n = 0) : IsZero (limit T) := by
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  intro n
  rw [Category.id_comp, zero_comp]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)))
  let E := sheafToPresheaf J (ModuleCat.{u} R) ⋙ (evaluation _ _).obj W
  refine h W (fun i => E.map (limit.π T (op i)) b) (fun i => ?_) n.unop
  let f := (homOfLE (Nat.le_succ i)).op
  exact ConcreteCategory.congr_hom (((E.map_comp (limit.π T (op (i+1))) (T.map f)).symm).trans
    (congrArg E.map (limit.w T f))) b

end

section Transfer
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {R : Type u} [CommRing R]

-- Every section killed by a power after extension lifts from the original kernel.
private theorem usc357_lift (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T]
    (η : 𝟭 C ⟶ T) (P : C ⥤ ModuleCat.{u} R) [P.Additive] [PreservesFiniteLimits P]
    {O : C} (a b : O ⟶ O) (hu : IsIso (η.app (kernel a)))
    (h : ∀ x : P.obj O, P.map a x = 0 → P.map b x = 0)
    (x : P.obj (T.obj O)) (hx : P.map (T.map a) x = 0) : P.map (T.map b) x = 0 := by
  let V := T ⋙ P
  have hz : V.map (kernel.ι a) ≫ V.map a = 0 :=
    (V.map_comp _ _).symm.trans ((congrArg V.map (kernel.condition a)).trans (V.map_zero _ _))
  obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff (ShortComplex.mk _ _ hz)).mp
    (ShortComplex.exact_of_f_is_kernel _
      (isLimitForkMapOfIsLimit' V (kernel.condition a) (kernelIsKernel a))) x hx
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (P.map (η.app (kernel a)))).2 y
  have nat {X Y : C} (f : X ⟶ Y) (v : P.obj X) :
      P.map (T.map f) (P.map (η.app X) v) = P.map (η.app Y) (P.map f v) :=
    ConcreteCategory.congr_hom ((P.map_comp _ _).symm.trans
      ((congrArg P.map (η.naturality f).symm).trans (P.map_comp _ _))) v
  have he : P.map a (P.map (kernel.ι a) z) = 0 :=
    ConcreteCategory.congr_hom ((P.map_comp _ _).symm.trans
      ((congrArg P.map (kernel.condition a)).trans (P.map_zero _ _))) z
  exact (congrArg (P.map (T.map b)) (nat (kernel.ι a) z)).trans
    ((nat b _).trans (by rw [h _ he, map_zero]))

variable [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

private theorem usc357_push (adj : F ⊣ U) (E : C ⥤ AddCommGrpCat.{u}) [E.Additive] [PreservesFiniteLimits E]
    (M : C) (hu : IsIso (adj.unit.app M)) (h : E.rightAcyclic M) :
    (U ⋙ E).rightAcyclic (F.obj M) := by
  have hu' := E.rightAcyclic.prop_of_iso (asIso (adj.unit.app M)) h
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  exact ((CategoryTheory.rightAcyclic_iff_isZero_rightDerived E _).mp hu' n hn).of_iso
    (Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso U E
      (fun I hI => by
        have := adj.map_injective I hI
        exact E.rightAcyclic_of_injective _) _ (U.rightAcyclic_of_exact _) n)

-- Only the two torsion sheaves need to descend along the flat completion.
private theorem usc357_descend (adj : F ⊣ U) (E : C ⥤ AddCommGrpCat.{u}) [E.Additive]
    [PreservesFiniteLimits E] {O : C} (a : O ⟶ O) (b : F.obj O ⟶ F.obj O) (hb : F.map a = b)
    (hk : IsIso (adj.unit.app (kernel a))) (hc : IsIso (adj.unit.app (cokernel a)))
    (ho : E.rightAcyclic O) (ha : E.rightAcyclic (kernel a)) :
    (U ⋙ E).rightAcyclic (kernel b) ∧ (U ⋙ E).rightAcyclic (cokernel b) ∧
      Epi ((U ⋙ E).map (cokernel.π b)) := by
  subst b
  obtain ⟨h, hp⟩ := usc357_coker a E ho ha
  refine ⟨(U ⋙ E).rightAcyclic.prop_of_iso (PreservesKernel.iso F a)
    (usc357_push adj E _ hk ha), (U ⋙ E).rightAcyclic.prop_of_iso (PreservesCokernel.iso F a)
      (usc357_push adj E _ hc h), ?_⟩
  have he : E.map (adj.unit.app O) ≫ (U ⋙ E).map (F.map (cokernel.π a)) =
      E.map (cokernel.π a) ≫ E.map (adj.unit.app (cokernel a)) :=
    (E.map_comp _ _).symm.trans ((congrArg E.map (adj.unit.naturality (cokernel.π a)).symm).trans
      (E.map_comp _ _))
  have := epi_of_epi_fac he
  rw [← PreservesCokernel.π_iso_hom F a, Functor.map_comp]
  infer_instance

end Transfer

/-! ### The two towers on affine étale charts

At level `n` both kernel and cokernel are killed by `h^n`. The completion
unit on either one is invertible since `A → Â` is flat and induces an
isomorphism modulo `h^n`. Thus we can apply fibre acyclicity over `A`,
then transfer the conclusions to `Â` by exact extension and restriction. -/

section ChartTowers

local notation "S" => AdicCompletion G.I A
local notation "φ" => algebraMap A S
local notation "h" => generator N
local notation "O" => EtaleChart.structureSheaf f N k
local notation "B" => baseSheaf f N k

private theorem usc357_unit (n : ℕ) (M : Sheaf 𝒥 (ModuleCat.{u} A)) (hm : h ^ n • 𝟙 M = 0) :
    IsIso ((baseChangeAdj f N k).unit.app M) := by
  have := p28usc_flat N
  have hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {h ^ n}).map φ) φ
      Ideal.le_comap_map) := by
    rw [← Ideal.span_singleton_pow, ← (generator_spec N).1]
    exact quotientMap_pow_bijective_of_flat _
      (AdicCompletion.quotientMap_bijective _ (CompletedSupplements.prismFg_I G)) n
  apply usc346_sheafUnit _ _ (p28usc_flat N) hq
  simp only [pow_two, mul_smul, hm, smul_zero]

private theorem usc357_kernelUnit (n : ℕ) :
    IsIso ((baseChangeAdj f N k).unit.app (kernel (h ^ n • 𝟙 O))) := by
  apply usc357_unit f N k n
  rw [← cancel_mono (kernel.ι (h ^ n • 𝟙 O)), Linear.smul_comp, Category.id_comp, zero_comp]
  simpa only [Linear.comp_smul, Category.comp_id] using kernel.condition (h ^ n • 𝟙 O)

private theorem usc357_cokerKilled {R : Type*} [CommRing R] {C : Type*} [Category* C]
    [Abelian C] [Linear R C] (a : R) (M : C) :
    a • 𝟙 (cokernel (a • 𝟙 M)) = 0 := by
  rw [← cancel_epi (cokernel.π (a • 𝟙 M)), Linear.comp_smul, Category.comp_id, comp_zero]
  simpa only [Linear.smul_comp, Category.id_comp] using cokernel.condition (a • 𝟙 M)

private theorem usc357_cokerUnit (n : ℕ) :
    IsIso ((baseChangeAdj f N k).unit.app (cokernel (h ^ n • 𝟙 O))) := by
  apply usc357_unit f N k n
  exact usc357_cokerKilled _ _

private theorem usc357_mul (n : ℕ) :
    (extendScalarsSheaf.{0} 𝒥 A S φ).map (h ^ n • 𝟙 O) = hPowMul f N k n B := by
  exact usc346_adjScalar (baseChangeAdj f N k) (h ^ n) (φ h ^ n)
    (fun Y => by rw [← map_pow]; rfl) O

@[reducible] private def usc357_sections (W : (EtaleChart f N k)ᵒᵖ) :=
  (sheafToPresheaf 𝒥 (ModuleCat.{u} S) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}

private theorem usc357_fibre (W : (EtaleChart f N k)ᵒᵖ) (n : ℕ) :
    (usc357_sections f N k W).rightAcyclic (kernel (hPowMul f N k n B)) ∧
    (usc357_sections f N k W).rightAcyclic (quotientSheaf f N k n) ∧
    Epi ((usc357_sections f N k W).map (quotientProjection f N k n)) := by
  have := p28usc_ext_limits f N k
  have hf := (baseChangeAdj f N k).isLeftAdjoint
  have : (extendScalarsSheaf.{0} 𝒥 A S φ).Additive :=
    (baseChangeAdj f N k).left_adjoint_additive
  let E := (sheafToPresheaf 𝒥 (ModuleCat.{u} A) ⋙ (evaluation _ _).obj W) ⋙
    forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  exact usc357_descend (baseChangeAdj f N k) E _ _ (usc357_mul f N k n)
    (usc357_kernelUnit f N k n) (usc357_cokerUnit f N k n)
    (Foundations.ChartSite.structureSheaf_rightAcyclic (levelFunctor f N k) W.unop)
    (Foundations.ChartSite.kernel_mul_structureSheaf_rightAcyclic (levelFunctor f N k) W.unop _)

private theorem usc357_bound [Smooth f] (W : (EtaleChart f N k)ᵒᵖ)
    (n : ℕ) (x : (B).obj.obj W) (hx : φ h ^ n • x = 0) :
    φ h ^ (OrderDual.ofDual W.unop.index.2).val • x = 0 := by
  let r := (OrderDual.ofDual W.unop.index.2).val
  let F := extendScalarsSheaf.{0} 𝒥 A S φ
  let U := restrictSheaf f N k
  let P := sheafToPresheaf 𝒥 (ModuleCat.{u} A) ⋙ (evaluation _ _).obj W
  have : PreservesFiniteLimits F := p28usc_ext_limits f N k
  have : F.Additive := (baseChangeAdj f N k).left_adjoint_additive
  have ht (y : P.obj O) (hy : P.map (h ^ n • 𝟙 O) y = 0) : P.map (h ^ r • 𝟙 O) y = 0 := by
    let z : W.unop.W.left.unop := y
    have hy' : EtaleChart.scalars N k W.unop (h ^ n) * z = 0 := hy
    rw [map_pow] at hy'
    suffices EtaleChart.scalars N k W.unop (h ^ r) * z = 0 from this
    rw [map_pow]
    exact usc357_chartTorsion N k W.unop n y hy'
  have he := usc357_lift (F ⋙ U) (baseChangeAdj f N k).unit P _ _
    (usc357_kernelUnit f N k n) ht x
  dsimp only [Functor.comp_map, F] at he
  rw [usc357_mul, usc357_mul] at he
  exact he hx

attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

variable [EnoughInjectives (ℕᵒᵖ ⥤ Sheaf (EtaleChart.topology f N k)
    (ModuleCat.{u} (AdicCompletion G.I A)))]

private theorem usc357_quotient : lim.rightAcyclic (quotientTower f N k) := by
  refine usc357_acyclic _ ?_ (fun W n => (usc357_fibre f N k W n.unop).2.1)
  intro W
  refine usc357_diff (M := fun n => ((quotientTower f N k).obj (op n)).obj.obj W)
    (fun n => ((quotientTower f N k).map (homOfLE (Nat.le_succ n)).op).hom.app W) (fun n => ?_)
  let E := usc357_sections f N k W
  have hp : Epi (E.map (quotientProjection f N k n)) := (usc357_fibre f N k W n).2.2
  have hf : E.map (quotientProjection f N k (n+1)) ≫ E.map (quotientSheafMap f N k n) =
      E.map (quotientProjection f N k n) := (E.map_comp _ _).symm.trans
        (congrArg E.map (quotientProjection_quotientSheafMap f N k n))
  rw [quotientTower_map_succ]
  exact (AddCommGrpCat.epi_iff_surjective (E.map (quotientSheafMap f N k n))).mp (epi_of_epi_fac hf)

private theorem usc357_kernel [Smooth f]
    (m : Functor.ofOpSequence (X := fun _ => B)
      (fun _ => hPowMul f N k 1 B) ⟶ (Functor.const ℕᵒᵖ).obj B)
    (hm : ∀ n, m.app (op n) = hPowMul f N k n B) :
    lim.rightAcyclic (kernel m) ∧ IsZero (limit (kernel m)) := by
  let E := fun W : (EtaleChart f N k)ᵒᵖ =>
    sheafToPresheaf 𝒥 (ModuleCat.{u} S) ⋙ (evaluation _ _).obj W
  have hx (W : (EtaleChart f N k)ᵒᵖ) :=
    usc357_at (fun n => hPowMul f N k n B) m hm (E W) (φ h) (fun _ _ => rfl)
      _ (usc357_bound f N k W)
  refine ⟨usc357_acyclic _ (fun W => (hx W).1) ?_, usc357_limit_zero _ (fun W => (hx W).2)⟩
  intro W n
  let P := (evaluation ℕᵒᵖ (Sheaf 𝒥 (ModuleCat.{u} S))).obj n
  refine (usc357_sections f N k W).rightAcyclic.prop_of_iso (PreservesKernel.iso P m).symm ?_
  have he : P.map m = hPowMul f N k n.unop B := hm n.unop
  exact Eq.mpr (congrArg (fun g : B ⟶ B =>
    (usc357_sections f N k W).rightAcyclic (kernel g)) he) (usc357_fibre f N k W n.unop).1

end ChartTowers

end TowerComparison

section DerivedCompletion

open CategoryTheory.Pretriangulated
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. For `X` smooth over `A₀ = A/I`, on `𝒫_fac(X/A)` the
completed structure sheaf `𝒪̂_P = lim_s 𝒪_fac / I^s` computes the derived limit
`R lim_s (𝒪_fac ⊗ᴸ_A A/I^s)`, concentrated in degree zero, with the completion map as unit. The
derived limit is taken over the cones of multiplication by `h ^ s` on `Â ⊗_A 𝒪_fac`, `h` the
generator of `I`:

* for `I = (h)` with `h` regular, `Â` is flat over `A` and `Â/I^s = A/I^s`, so the cone at `s` is
  `𝒪_fac ⊗ᴸ_A A/I^s`;
* for `I = 0` (`h = 0`, `Â = A`) the cone at `s ≥ 1` is not `𝒪_fac ⊗ᴸ_A A/I^s = 𝒪_fac` but
  `𝒪_fac ⊕ 𝒪_fac[1]`. The transition maps are zero on `H⁻¹`, which is therefore pro-zero, and the
  identity on `H⁰`, so `R lim K = 𝒪_fac[0] = 𝒪̂_P[0]` still holds.

Smoothness of `X` over `A₀` is the standing hypothesis of the print, whose proof uses it to bound
the `h`-torsion. The statement is: the diagram
`Â ⊗ 𝒪_fac →(h^s) Â ⊗ 𝒪_fac` has a cone `K` in the derived category of towers, with the constant
tower on `Â ⊗ 𝒪_fac` mapping to it, such that `completionMap` composed with the map to `K` exhibits
`𝒪̂_P` (in degree zero) as the derived limit: every map from `Z` to `𝒪̂_P` corresponds bijectively
to a map of constant towers into `K`.

Deviation: the manuscript defines `𝒪̂_P = LΛ_I 𝒪_fac` and proves that it is the ordinary limit; the
ordinary limit is taken as the definition. -/
theorem completedSheaf_derived [Smooth f] :
    let ShX := Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} (AdicCompletion G.I A))
    let O := baseSheaf f N k
    let Δ₀ : ShX ⥤ ℕᵒᵖ ⥤ ShX := Functor.const _
    let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => hPowMul f N k 1 O)
    let m : T ⟶ Δ₀.obj O := NatTrans.ofOpSequence (fun s => hPowMul f N k s O)
      (fun s => by
        rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
        exact (hPowMul_succ f N k s).symm.trans (Category.comp_id _).symm)
    let I := DerivedCategory.singleFunctor ShX 0
    let J := DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ ShX) 0
    let Δd := Δ₀.mapDerivedCategory
    ∃ (K : DerivedCategory (ℕᵒᵖ ⥤ ShX)) (v : J.obj (Δ₀.obj O) ⟶ K)
      (w : K ⟶ (J.obj T)⟦(1 : ℤ)⟧) (π : Δd.obj (I.obj (completedSheaf f N k)) ⟶ K),
      Triangle.mk (J.map m) v w ∈ distTriang _ ∧
      Δd.map (I.map (baseCompletionMap f N k)) ≫ π =
        (Δ₀.mapDerivedCategorySingleFunctor 0).hom.app O ≫ v ∧
      ∀ Z : DerivedCategory ShX, Function.Bijective
        (fun g : Z ⟶ I.obj (completedSheaf f N k) => Δd.map g ≫ π) := by
  intro ShX O Δ₀ T m I J Δd
  have : EnoughInjectives (ℕᵒᵖ ⥤ ShX) := CoefficientReduction.enoughDiagrams
  let q := (completionCone f N k).π
  have hz : m ≫ q = 0 := NatTrans.ext (funext fun n => hPowMul_quotientProjection f N k n.unop)
  let hc : IsColimit (CokernelCofork.ofπ q hz) :=
    evaluationJointlyReflectsColimits _ (fun n =>
      (isColimitMapCoconeCoforkEquiv' ((evaluation ℕᵒᵖ ShX).obj n) hz).symm
        (cokernelIsCokernel (hPowMul f N k n.unop O)))
  have hK := usc357_kernel f N k m (fun _ => rfl)
  exact usc357_derived m q hz hc (baseCompletionMap f N k)
    (fun n => baseCompletionMap_completedProjection f N k n.unop) hK.1 hK.2
    (usc357_quotient f N k)

end DerivedCompletion

section
local notation "S" => AdicCompletion G.I A
local notation "φ" => algebraMap A S
local notation "h" => generator N

private theorem usc346_base [Smooth f] :
    usc346_tests (φ h) ((DerivedCategory.singleFunctor
      (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} S)) 0).map (baseCompletionMap f N k)) := by
  let O := baseSheaf f N k
  let T := Functor.ofOpSequence (X := fun _ => O) (fun _ => hPowMul f N k 1 O)
  let m : T ⟶ (Functor.const ℕᵒᵖ).obj O := NatTrans.ofOpSequence (fun s => hPowMul f N k s O)
    (fun s => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hPowMul_succ f N k s).symm.trans (Category.comp_id _).symm)
  obtain ⟨K,v,w,π,hd,hi,hπ⟩ := completedSheaf_derived f N k
  exact usc346_sheaf (φ h) _ _ (baseCompletionMap f N k) (hPowMul f N k 1 O)
    (by rw [hPowMul, pow_one]) m (fun _ => rfl) K v w π hd hi hπ

private theorem usc346_original [Smooth f] :
    usc346_tests h ((DerivedCategory.singleFunctor
      (Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A)) 0).map (completionSheafMap f N k)) := by
  have := p28usc_ext_limits f N k
  have hf := (baseChangeAdj f N k).isLeftAdjoint
  have : (extendScalarsSheaf.{0} (EtaleChart.topology f N k) A S φ).Additive :=
    (baseChangeAdj f N k).left_adjoint_additive
  have hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {h}).map φ) φ
      Ideal.le_comap_map) := by
    rw [← (generator_spec N).1]
    exact AdicCompletion.quotientMap_bijective _ (CompletedSupplements.prismFg_I G)
  have hg (a : A) (Y : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} S)) : (restrictSheaf f N k).map (φ a • 𝟙 Y) =
      a • 𝟙 ((restrictSheaf f N k).obj Y) := by rfl
  exact usc346_change (baseChangeAdj f N k) h (φ h) (hg h)
    (fun Y => by rw [← map_pow]; exact hg _ Y)
    (usc346_sheafUnit _ h (p28usc_flat N) hq) (EtaleChart.structureSheaf f N k)
    (completedSheaf f N k) (baseCompletionMap f N k) (usc346_base f N k)

private theorem usc346_theta [Smooth f] :
    usc346_tests h (DerivedCategory.Plus.ι.map (completionTheta f N k)) := by
  let Γ := derivedGlobalSections A (EtaleChart.topology f N k)
  let e := Γ.map (restrictSingleIso f N k (completedSheaf f N k)).hom ≫
    (derivedSectionsRestrict f N k).hom.app
      (DerivedCategory.Plus.Q.obj (inDegreeZero (completedSheaf f N k)))
  have he : IsIso e := by dsimp only [e]; infer_instance
  have h₀ := usc346_globalTests _ h (DerivedCategory.Plus.Q.map (structureIncl f N k))
    (usc346_original f N k)
  exact usc346_post h h₀ (DerivedCategory.Plus.ι.map e)
end
end CompletionTests

section
variable {R : Type u} [CommRing R]

private theorem usc346_orthogonal
    {K C W Y : DerivedCategory (ModuleCat.{u} R)}
    {η : K ⟶ C} {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang _)
    (h₀ : ∀ f : W ⟶ Y, f = 0) (h₁ : ∀ f : W⟦(-1 : ℤ)⟧ ⟶ Y, f = 0) :
    Function.Bijective (fun f : C ⟶ Y => η ≫ f) := by
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [h₀ k, comp_zero]))
  · intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f (h₁ _)
    exact ⟨g, hg.symm⟩

/-- The cone of a map passing the square-torsion test is h-invertible. -/
private theorem usc346_coneTest (a : R) {A B W : DerivedCategory (ModuleCat.{u} R)}
    (i : A ⟶ B) (h : ∀ Z : DerivedCategory (ModuleCat.{u} R), a ^ 2 • 𝟙 Z = 0 →
      Function.Bijective (fun f : Z ⟶ A => f ≫ i))
    {v : B ⟶ W} {w : W ⟶ A⟦(1 : ℤ)⟧} (hd : Triangle.mk i v w ∈ distTriang _) :
    IsIso (a • 𝟙 W) := by
  have hz (Z : (DerivedCategory (ModuleCat.{u} R))) (hZ : a ^ 2 • 𝟙 Z = 0) (g : Z ⟶ W) : g = 0 := by
    have hw : g ≫ w = 0 := by
      refine usc346_shift_cancel i (fun x hx => ?_) _ ?_
      · exact (h _ (usc346_square_shift a hZ)).injective (a₁ := x) (a₂ := 0)
          (hx.trans zero_comp.symm)
      · have he : w ≫ i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
        rw [Category.assoc, he, comp_zero]
    obtain ⟨y,hy⟩ := Triangle.coyoneda_exact₃ _ hd g hw
    obtain ⟨x,hx⟩ := (h Z hZ).surjective y
    have he : i ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
    have hxy : x ≫ i = y := hx
    rw [hy, Triangle.mk_mor₂, ← hxy, Category.assoc, he, comp_zero]
  obtain ⟨Z,p,d,ht⟩ := distinguished_cocone_triangle₁ (a • 𝟙 W)
  have hs := usc346_sq a (rot_of_distTriang _ ht)
  have hp : p = 0 := hz Z (by
    apply (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (1 : ℤ)).map_injective
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact hs) p
  apply (Triangle.isZero₁_iff_isIso₂ _ ht).mp
  obtain ⟨x,hx⟩ := Triangle.coyoneda_exact₁ _ ht (𝟙 (Z⟦(1 : ℤ)⟧))
    (by rw [Triangle.mk_mor₁, hp, Functor.map_zero, comp_zero])
  rw [IsZero.iff_id_eq_zero]
  apply (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (1 : ℤ)).map_injective
  rw [Triangle.mk_obj₁, CategoryTheory.Functor.map_id, Functor.map_zero, hx, hz _ hs x, zero_comp]

/-- The difference on products has inverse 1 + a·shift on maps from a source killed by a². -/
private theorem usc346_difference (a : R) (M Z : DerivedCategory (ModuleCat.{u} R))
    (hz : a ^ 2 • 𝟙 Z = 0) : Function.Bijective
      (fun g : Z ⟶ (∏ᶜ fun _ : ℕ => M) => g ≫ oneSubSmulShift M a) := by
  let P := ∏ᶜ fun _ : ℕ => M
  let s : P ⟶ P := Pi.lift fun n => Pi.π (fun _ : ℕ => M) (n + 1)
  have he : oneSubSmulShift M a = 𝟙 P - a • s := by
    apply Pi.hom_ext
    intro n
    rw [oneSubSmulShift_π, Preadditive.sub_comp, Category.id_comp, Linear.smul_comp,
      Pi.lift_comp_π]
  let t : (Z ⟶ P) → (Z ⟶ P) := fun g => a • (g ≫ s)
  have ht (g : Z ⟶ P) : t (t g) = 0 := by
    dsimp only [t]
    rw [Linear.smul_comp, smul_smul, ← pow_two, ← Category.id_comp ((g ≫ s) ≫ s),
      ← Linear.smul_comp, hz, zero_comp]
  have hf : (fun g : Z ⟶ P => g ≫ oneSubSmulShift M a) = fun g => g - t g := by
    funext g
    rw [he, Preadditive.comp_sub, Category.comp_id, Linear.comp_smul]
  rw [hf]
  have hs (g k : Z ⟶ P) : t (g - k) = t g - t k := by
    dsimp only [t]
    rw [Preadditive.sub_comp, smul_sub]
  have ha (g k : Z ⟶ P) : t (g + k) = t g + t k := by
    dsimp only [t]
    rw [Preadditive.add_comp, smul_add]
  have hl : Function.LeftInverse (fun g => g + t g) (fun g => g - t g) := by
    intro g
    dsimp only
    rw [hs, ht, sub_zero, sub_add_cancel]
  refine ⟨hl.injective, fun g => ⟨g + t g, ?_⟩⟩
  dsimp only
  rw [ha, ht, add_zero, add_sub_cancel_right]

/-- Orthogonality to h-invertible objects kills the fibre of the Milnor difference. -/
private theorem usc346_complete (a : R) (M : DerivedCategory (ModuleCat.{u} R))
    (h : ∀ Z : DerivedCategory (ModuleCat.{u} R), IsIso (a • 𝟙 Z) → ∀ g : Z ⟶ M, g = 0) :
    IsDerivedComplete (Ideal.span {a}) M := by
  obtain ⟨I, -, hI⟩ := exists_isRadical_ideal_isDerivedCompleteAt R M
  suffices ha : IsDerivedCompleteAt M a from fun b hb =>
    (hI b).mp ((I.span_singleton_le_iff_mem.mpr ((hI a).mpr ha)) hb)
  obtain ⟨L, q, d, hL⟩ := distinguished_cocone_triangle₁ (oneSubSmulShift M a)
  have hi := usc346_coneTest a _ (usc346_difference a M) (rot_of_distTriang _ hL)
  have hi₀ : IsIso (a • 𝟙 L) := by
    have : IsIso ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (1 : ℤ)).map (a • 𝟙 L)) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
      exact hi
    exact isIso_of_reflects_iso _ (shiftFunctor _ (1 : ℤ))
  have hq : q = 0 := Pi.hom_ext _ _ fun n =>
    (h _ hi₀ (q ≫ Pi.π (fun _ : ℕ => M) n)).trans zero_comp.symm
  apply (Triangle.isZero₁_iff_isIso₂ _ hL).mp
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₁ _ hL (𝟙 (L⟦(1 : ℤ)⟧))
    (by rw [Triangle.mk_mor₁, hq, Functor.map_zero, comp_zero])
  have hx0 : x = 0 := Pi.hom_ext _ _ fun n =>
    (h _ hi (x ≫ Pi.π (fun _ : ℕ => M) n)).trans zero_comp.symm
  rw [IsZero.iff_id_eq_zero]
  apply (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (1 : ℤ)).map_injective
  rw [Triangle.mk_obj₁, CategoryTheory.Functor.map_id, Functor.map_zero, hx, hx0, zero_comp]

/-- An h-invertible cone is left orthogonal to all objects killed by h. -/
private theorem usc346_criterion (a : R) {A B : (DerivedCategory (ModuleCat.{u} R))} (i : A ⟶ B)
    (h : ∀ Z : (DerivedCategory (ModuleCat.{u} R)), a ^ 2 • 𝟙 Z = 0 → Function.Bijective (fun f : Z ⟶ A => f ≫ i)) :
    ∀ T : (DerivedCategory (ModuleCat.{u} R)), a • 𝟙 T = 0 → Function.Bijective (fun g : B ⟶ T => i ≫ g) := by
  obtain ⟨W,v,w,hd⟩ := distinguished_cocone_triangle i
  have hi := usc346_coneTest a i h hd
  intro T ht
  have kill {V : (DerivedCategory (ModuleCat.{u} R))} (hv : IsIso (a • 𝟙 V)) (g : V ⟶ T) : g = 0 := by
    apply (cancel_epi (a • 𝟙 V)).mp
    rw [comp_zero, Linear.smul_comp, Category.id_comp, ← Category.comp_id g,
      ← Linear.comp_smul, ht, comp_zero]
  have hs : IsIso (a • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
    simpa only [Functor.map_smul, CategoryTheory.Functor.map_id] using
      (inferInstance : IsIso ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (-1 : ℤ)).map (a • 𝟙 W)))
  exact usc346_orthogonal hd (kill hi) (kill hs)
end

section
variable {R : Type u} [CommRing R]
private theorem usc346_homologyIso {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : DerivedCategory C} (f : X ⟶ Y) (n : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) ↔
      IsIso (F.map ((DerivedCategory.homologyFunctor C n).map f)) := by
  have e := StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso F n
  have hnat := e.hom.naturality f
  simp only [Functor.comp_map] at hnat
  rw [← isIso_comp_right_iff _ (e.hom.app Y), hnat, isIso_comp_left_iff]

/-- An exact additive functor which reflects isomorphisms of objects reflects isomorphisms in the
derived category, cohomology being computed before or after it indifferently. -/
private theorem usc346_reflect {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.ReflectsIsomorphisms] {X Y : DerivedCategory C} (f : X ⟶ Y)
    (hf : IsIso (F.mapDerivedCategory.map f)) : IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  have := (usc346_homologyIso F f n).1 inferInstance
  exact isIso_of_reflects_iso _ F

private theorem usc346_power (h : R) (X : DerivedCategory (ModuleCat.{u} R))
    (hz : h ^ 2 • 𝟙 X = 0) (i : ℤ) :
    IsIPowerTorsion R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X) (Ideal.span {h}) := by
  have hh := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map hz
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at hh
  intro x
  refine ⟨2, by decide, fun a ha => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [mul_smul]
  exact ConcreteCategory.congr_hom hh (b • x)

private theorem usc346_bijective_counit {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X Y : D) (hc : IsIso (adj.counit.app X)) :
    Function.Bijective (fun g : X ⟶ Y => G.map g) := by
  have hb : Function.Bijective (fun g : X ⟶ Y => adj.counit.app X ≫ g) :=
    ⟨fun _ _ e => (cancel_epi _).mp e, fun z => ⟨inv (adj.counit.app X) ≫ z,
      IsIso.hom_inv_id_assoc _ _⟩⟩
  have he : (fun g : X ⟶ Y => G.map g) =
      adj.homEquiv (G.obj X) Y ∘ (fun g : X ⟶ Y => adj.counit.app X ≫ g) := by
    funext g
    rw [Function.comp_apply, Adjunction.homEquiv_unit, G.map_comp, ← Category.assoc,
      adj.right_triangle_components, Category.id_comp]
  rw [he]
  exact (adj.homEquiv _ _).bijective.comp hb

variable {S : Type u} [CommRing S] [Algebra R S]
local notation "φ" => algebraMap R S
open Dualizing.PowerTorsionBaseChange

private theorem usc346_torsionSource (h : R) (hflat : Module.Flat R S)
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {h}).map φ) φ Ideal.le_comap_map))
    (X Y : (DerivedCategory (ModuleCat.{u} S))) (hx : φ h ^ 2 • 𝟙 X = 0) :
    Function.Bijective (fun g : X ⟶ Y => (p28usc_res φ).map g) := by
  have hz := p28usc_map_smul φ (h ^ 2) X
  rw [map_pow, hx, Functor.map_zero] at hz
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} φ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 hflat)
  let : PreservesFiniteColimits (ModuleCat.extendScalars.{u,u,u} φ) :=
    ModuleCat.extendScalars_preservesFiniteColimits φ
  let : (ModuleCat.extendScalars.{u,u,u} φ).Additive :=
    (ModuleCat.extendScalars φ).additive_of_preserves_binary_products
  let adj := ModuleCat.extendRestrictScalarsAdj.{u,u,u} φ
  have hu : IsIso (adj.mapDerivedCategory.unit.app ((p28usc_res φ).obj X)) :=
    mapDerivedAdjunction_unit_isIso adj _ fun i =>
      extendRestrictScalars_unit_isIso_of_powerTorsion.{u,u,u} R S _ hflat hq _
        (usc346_power h _ hz.symm i)
  apply usc346_bijective_counit adj.mapDerivedCategory X Y
  apply usc346_reflect (ModuleCat.restrictScalars.{u} φ)
  exact IsIso.of_isIso_fac_left (adj.mapDerivedCategory.right_triangle_components X)

private theorem usc346_restrictHom (h : R) (hflat : Module.Flat R S)
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {h}).map φ) φ Ideal.le_comap_map))
    (X Y : (DerivedCategory (ModuleCat.{u} S))) (hy : φ h • 𝟙 Y = 0) :
    Function.Bijective (fun g : X ⟶ Y => (p28usc_res φ).map g) := by
  have hu := p28usc_map_smul φ h Y
  rw [hy, Functor.map_zero] at hu
  constructor
  · intro a b e
    have ee : (p28usc_res φ).map a = (p28usc_res φ).map b := e
    obtain ⟨Z, p, w, hd⟩ := distinguished_cocone_triangle₁ (φ h • 𝟙 X)
    have hs := usc346_sq (φ h) (rot_of_distTriang _ hd)
    have hz : φ h ^ 2 • 𝟙 Z = 0 := by
      apply (shiftFunctor (DerivedCategory (ModuleCat.{u} S)) (1 : ℤ)).map_injective
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero]
      exact hs
    have he : p ≫ a = p ≫ b := (usc346_torsionSource h hflat hq Z Y hz).1 (by
      simp only [(p28usc_res φ).map_comp, ee])
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hd (a - b)
      (by rw [Triangle.mk_mor₁, Preadditive.comp_sub, he, sub_self])
    have hh (d : X ⟶ Y) : (φ h • 𝟙 X) ≫ d = 0 := by
      rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id d, ← Linear.comp_smul,
        hy, comp_zero]
    exact sub_eq_zero.mp (hc.trans (hh c))
  · intro a
    obtain ⟨Z, p, w, hd⟩ := distinguished_cocone_triangle (φ h • 𝟙 X)
    have hz : (p28usc_res φ).map (φ h • 𝟙 X) ≫ a = 0 := by
      rw [p28usc_map_smul, Linear.smul_comp, Category.id_comp, ← Category.comp_id a,
        ← Linear.comp_smul, ← hu, comp_zero]
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ ((p28usc_res φ).map_distinguished _ hd) a hz
    obtain ⟨b, hb⟩ := (usc346_torsionSource h hflat hq Z Y (usc346_sq _ hd)).2 c
    exact ⟨p ≫ b, ((p28usc_res φ).map_comp p b).trans ((congrArg ((p28usc_res φ).map p ≫ ·) hb).trans hc.symm)⟩

private theorem usc346_transpose {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D}
    (θ : X ⟶ G.obj Y) (T : D)
    (hr : Function.Bijective (fun g : Y ⟶ T => G.map g))
    (hb : Function.Bijective (fun g : G.obj Y ⟶ G.obj T => θ ≫ g)) :
    Function.Bijective (fun g : Y ⟶ T => (adj.homEquiv X Y).symm θ ≫ g) := by
  have he : (fun g : Y ⟶ T => (adj.homEquiv X Y).symm θ ≫ g) =
      (adj.homEquiv X T).symm ∘ (fun g => θ ≫ g) ∘ (fun g : Y ⟶ T => G.map g) := by
    funext g
    exact (adj.homEquiv_naturality_right_symm θ g).symm
  rw [he]
  exact (adj.homEquiv _ _).symm.bijective.comp (hb.comp hr)

private theorem usc346_reduce {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X Y : C} (f : X ⟶ Y)
    (hf : ∀ T : D, Function.Bijective (fun g : Y ⟶ G.obj T => f ≫ g)) :
    IsIso (F.map f) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have he : (fun g : F.obj Y ⟶ T => F.map f ≫ g) =
      (adj.homEquiv X T).symm ∘ (fun g => f ≫ g) ∘ adj.homEquiv Y T := by
    funext g
    simp only [Function.comp_apply]
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [he]
  exact (adj.homEquiv X T).symm.bijective.comp ((hf T).comp (adj.homEquiv _ T).bijective)

/-- Descend completeness and test the adjoint transpose by derived reduction. -/
private theorem usc346_descend (I : Ideal R) (h : R) (hI : I = Ideal.span {h})
    (hflat : Module.Flat R S)
    (hq : Function.Bijective (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map))
    (X : DerivedCategory (ModuleCat.{u} R)) (Y : DerivedCategory (ModuleCat.{u} S))
    (θ : X ⟶ (p28usc_res φ).obj Y)
    (he : usc346_tests h θ) :
    IsDerivedComplete (I.map φ) Y ∧
      IsIso ((derivedBaseChange (Ideal.Quotient.mk (I.map φ))).map
        (((totalDerivedExtensionScalars.{u,u,0} φ).adjunction.homEquiv _ _).symm θ)) := by
  subst I
  constructor
  · apply (isDerivedComplete_restrictScalars_iff R S φ _ Y).mp
    exact usc346_complete h _ he.1
  · let q := Ideal.Quotient.mk ((Ideal.span {h}).map φ)
    apply usc346_reduce (totalDerivedExtensionScalars.{u,u,0} q).adjunction
    intro T
    have hz := p28usc_map_smul q (φ h) T
    have hzero : q (φ h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
    rw [hzero, zero_smul, Functor.map_zero] at hz
    apply usc346_transpose (totalDerivedExtensionScalars.{u,u,0} φ).adjunction θ
      ((p28usc_res q).obj T) (usc346_restrictHom h hflat hq Y _ hz.symm)
    have ht := p28usc_map_smul φ h ((p28usc_res q).obj T)
    rw [← hz, Functor.map_zero] at ht
    exact usc346_criterion h θ he.2 _ ht.symm
end
end

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, Equation (II.3.3.3.2). The cohomology
`C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` of the completed structure sheaf is derived `IÂ`-complete, and the
map `completionMap : C_A^fac(X) ⊗ᴸ_A Â → C_A(X)` induced by `𝒪_fac → 𝒪̂_P` is an isomorphism after
derived reduction modulo `IÂ`. Equivalently (`completedSiteCohomology_iso_completedSiteComplex`)
`C_A(X) = LΛ_I C_A^fac(X)`: derived sections commute with limits and finite cofibres, and
`𝒪̂_P ⊗ᴸ Â/I = 𝒪_fac ⊗ᴸ A/I` (`completedSheaf_derived`). -/
theorem completedSiteCohomology_isCompletion [Smooth f] :
    _root_.IsDerivedComplete (completedIdeal G) (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) ∧
      IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map (completionMap f N k)) := by
  rw [completionMap_def]
  have := N.noetherian
  exact usc346_descend G.I (generator N) (generator_spec N).1 (p28usc_flat N)
    (AdicCompletion.quotientMap_bijective _ (CompletedSupplements.prismFg_I G))
    (DerivedCategory.Plus.ι.obj (siteCohomology f N k))
    (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))
    (DerivedCategory.Plus.ι.map (completionTheta f N k)) (usc346_theta f N k)

private theorem p28usc_existsUnique_iso {C : Type*} [Category C] {K Y Y' : C} (η : K ⟶ Y) (η' : K ⟶ Y')
    (h₁ : Function.Bijective (fun g : Y ⟶ Y => η ≫ g))
    (h₂ : Function.Bijective (fun g : Y ⟶ Y' => η ≫ g))
    (h₃ : Function.Bijective (fun g : Y' ⟶ Y => η' ≫ g))
    (h₄ : Function.Bijective (fun g : Y' ⟶ Y' => η' ≫ g)) :
    ∃! φ : Y ≅ Y', η ≫ φ.hom = η' := by
  obtain ⟨g, hg⟩ := h₂.surjective η'
  obtain ⟨k, hk⟩ := h₃.surjective η
  change η ≫ g = η' at hg
  change η' ≫ k = η at hk
  have e1 : g ≫ k = 𝟙 Y := by
    apply h₁.injective
    change η ≫ g ≫ k = η ≫ 𝟙 Y
    rw [← Category.assoc, hg, hk, Category.comp_id]
  have e2 : k ≫ g = 𝟙 Y' := by
    apply h₄.injective
    change η' ≫ k ≫ g = η' ≫ 𝟙 Y'
    rw [← Category.assoc, hk, hg, Category.comp_id]
  refine ⟨⟨g, k, e1, e2⟩, hg, fun φ' hφ' => ?_⟩
  exact Iso.ext (h₂.injective (hφ'.trans hg.symm))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179 (consequence). `C_A(X) = RΓ(𝒫_fac(X/A), 𝒪̂_P)` is
identified with `completedSiteComplex = LΛ_I C_A^fac(X)` of Corollary II.3.3.3.4, by a unique
`Â`-linear isomorphism compatible with `completionMap` and the completion unit. Proved from
`completedSiteCohomology_isCompletion` by the universal property of derived completion. -/
theorem completedSiteCohomology_iso_completedSiteComplex [Smooth f] :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅ completedSiteComplex f N k,
      completionMap f N k ≫ φ.hom = (completionUnit (completedIdeal G) completedIdeal_fg).app
        ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
          (DerivedCategory.Plus.ι.obj (siteCohomology f N k))) :=
  existsUnique_iso_completion N _ (completedSiteCohomology_isCompletion f N k).1
    (completedSiteCohomology_isCompletion f N k).2

private theorem p28usc_isIso_reduction_bc {K K' : DerivedCategory.Plus (ModuleCat.{u} A)}
    (g : K ⟶ K') (hg : IsIso ((reduceToBase G.I).map g)) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).map
      ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
        (DerivedCategory.Plus.ι.map g))) := by
  have hs' : IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Plus.ι.map g)) := hg
  have h0 : IsIso ((derivedBaseChange (residue G)).map
      ((derivedBaseChange (Ideal.Quotient.mk G.I)).map (DerivedCategory.Plus.ι.map g))) :=
    inferInstance
  have e := NatIso.naturality_1 (p28usc_squareIso G).symm (DerivedCategory.Plus.ι.map g)
  have hf : IsIso (((derivedBaseChange (Ideal.Quotient.mk G.I)) ⋙
      derivedBaseChange (residue G)).map (DerivedCategory.Plus.ι.map g)) := h0
  have hh : IsIso ((p28usc_squareIso G).symm.inv.app (DerivedCategory.Plus.ι.obj K) ≫
      ((derivedBaseChange (Ideal.Quotient.mk G.I)) ⋙
        derivedBaseChange (residue G)).map (DerivedCategory.Plus.ι.map g) ≫
      (p28usc_squareIso G).symm.hom.app (DerivedCategory.Plus.ι.obj K')) := inferInstance
  rw [e] at hh
  exact hh

/-- Paper: Complete Theorem II.3.3.3.2, p. 180, clause c1 (`C_A(X) ≃ LΛ_I C_A^et(X)`), on the printed
completed structure sheaf `𝒪̂_P`. For an `I`-crystalline normalized base and `X` smooth over `A₀`,
the cohomology `RΓ(𝒫_fac(X/A), 𝒪̂_P)` is identified with the derived `IÂ`-completion of
`C_A^et(X) ⊗ᴸ_A Â` by a unique isomorphism compatible with `completionMap` and the completion unit
applied to `facToEt`. -/
theorem site_etale_comparison [Smooth f] (hc : G.IsICrystalline) :
    ∃! φ : DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
        (completionFunctor (completedIdeal G) completedIdeal_fg).obj
          ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
            (DerivedCategory.Plus.ι.obj (etaleCohomology f N k))),
      completionMap f N k ≫ φ.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (DerivedCategory.Plus.ι.map (facToEt f N k)) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ := by
  let bc := derivedBaseChange (algebraMap A (AdicCompletion G.I A))
  let red := derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))
  let Λ := completionFunctor (completedIdeal G) completedIdeal_fg
  let u := completionUnit (completedIdeal G) completedIdeal_fg
  let η := completionMap f N k
  let η' := bc.map (DerivedCategory.Plus.ι.map (facToEt f N k)) ≫ u.app _
  obtain ⟨hY, hη⟩ := completedSiteCohomology_isCompletion f N k
  have hY' := isDerivedComplete_completion (G := G) (bc.obj (DerivedCategory.Plus.ι.obj (etaleCohomology f N k)))
  have hs : IsIso ((reduceToBase G.I).map (facToEt f N k)) := by
    have := ((comparisons f N k hc).1 1).1
    rw [PNat.one_coe, pow_one] at this
    exact this
  have hη' : IsIso (red.map η') := by
    rw [Functor.map_comp]
    have h1 : IsIso (red.map (bc.map (DerivedCategory.Plus.ι.map (facToEt f N k)))) :=
      p28usc_isIso_reduction_bc (G := G) _ hs
    have h2 := isIso_reduction_completionUnit (I := completedIdeal G) completedIdeal_fg
      (bc.obj (DerivedCategory.Plus.ι.obj (etaleCohomology f N k)))
    infer_instance
  exact p28usc_existsUnique_iso η η'
    (bijective_precomp_of_reduction N η hη hY)
    (bijective_precomp_of_reduction N η hη hY')
    (bijective_precomp_of_reduction N η' hη' hY)
    (bijective_precomp_of_reduction N η' hη' hY')

/-- Paper: Complete Theorem II.3.3.3.2, p. 180, clause c2 (`C_A(X) ≃ LΛ_I C_A^Zar(X)`), on the
printed completed structure sheaf `𝒪̂_P`. Together with the identification of clause c1, the
derived completion of `zarToEt` is the comparison between the Zariski and étale versions. The pair
`p = (φ, ψ)` of the étale and Zariski identifications is the unique one compatible with
`completionMap`, the completion unit and the completion of `zarToEt`. -/
theorem site_zariski_comparison [Smooth f] (hc : G.IsICrystalline) :
    ∃! p : (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
          (completionFunctor (completedIdeal G) completedIdeal_fg).obj
            ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
              (DerivedCategory.Plus.ι.obj (etaleCohomology f N k)))) ×
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) ≅
          (completionFunctor (completedIdeal G) completedIdeal_fg).obj
            ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
              (DerivedCategory.Plus.ι.obj (zariskiCohomology f N k)))),
      completionMap f N k ≫ p.1.hom =
        (derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (DerivedCategory.Plus.ι.map (facToEt f N k)) ≫
        (completionUnit (completedIdeal G) completedIdeal_fg).app _ ∧
      p.2.hom ≫ (completionFunctor (completedIdeal G) completedIdeal_fg).map
        ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (DerivedCategory.Plus.ι.map (zarToEt f N k))) = p.1.hom := by
  obtain ⟨φ, hφ, hu⟩ := site_etale_comparison f N k hc
  have hz : IsIso ((reduceToBase G.I).map (zarToEt f N k)) := by
    have := ((comparisons f N k hc).1 1).2
    rw [PNat.one_coe, pow_one] at this
    exact this
  have hZ := isIso_completion_map N
    ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
      (DerivedCategory.Plus.ι.map (zarToEt f N k)))
    (p28usc_isIso_reduction_bc (G := G) _ hz)
  have hψ : (φ ≪≫ (@asIso _ _ _ _ _ hZ).symm).hom ≫
      (completionFunctor (completedIdeal G) completedIdeal_fg).map
        ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).map
          (DerivedCategory.Plus.ι.map (zarToEt f N k))) = φ.hom := by
    change (φ.hom ≫ inv _) ≫ _ = φ.hom
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨(φ, φ ≪≫ (@asIso _ _ _ _ _ hZ).symm), ⟨hφ, hψ⟩, ?_⟩
  rintro ⟨φ', ψ'⟩ ⟨h₁, h₂⟩
  obtain rfl : φ' = φ := hu φ' h₁
  exact Prod.ext rfl (Iso.ext ((cancel_mono _).mp (h₂.trans hψ.symm)))

/-- Paper: Complete Theorem II.3.3.3.2, p. 180, clause c3 (`C_A(X) ⊗ᴸ_Â A₀ ≃ RΓ(X_ét, Ω^•_{X/A₀})`),
on the printed completed structure sheaf `𝒪̂_P`. The derived reduction of `RΓ(𝒫_fac(X/A), 𝒪̂_P)`
modulo `IÂ` is the base change along the residue isomorphism `A₀ = A/I → Â/IÂ` of the de Rham
cohomology `RΓ(X, Ω^•_{X/A₀})` (`zariskiDeRhamCohomology`, equal to the étale one). -/
theorem site_deRham_comparison [Smooth f] (hc : G.IsICrystalline) :
    Nonempty ((derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).obj
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) ≅
      (derivedBaseChange (residue G)).obj (zariskiDeRhamCohomology f)) := by
  obtain ⟨⟨L, ⟨e₁⟩, _, ⟨e₂⟩⟩, _⟩ := fac_site_classical_identification f N k hc
  have hu := isIso_reduction_completionUnit (I := completedIdeal G) completedIdeal_fg
    ((derivedBaseChange (algebraMap A (AdicCompletion G.I A))).obj
      (DerivedCategory.Plus.ι.obj (siteCohomology f N k)))
  let e := (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose
  exact ⟨(derivedBaseChange (Ideal.Quotient.mk (completedIdeal G))).mapIso e ≪≫
    (@asIso _ _ _ _ _ hu).symm ≪≫
    (p28usc_squareIso G).app (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ≪≫
    (derivedBaseChange (residue G)).mapIso (e₁.symm ≪≫ e₂)⟩

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (first clause), on `RΓ(𝒫_fac(X/A), 𝒪̂_P)` itself.
For a normalized `I`-crystalline base and `X` smooth and proper over `A₀`, `C_A(X)` is a perfect
complex of `Â`-modules. -/
theorem site_proper_perfect [Smooth f] [IsProper f] (hc : G.IsICrystalline) :
    StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) :=
  StacksDraft.Perfect.isPerfect_of_iso
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose
    (uncompleted_proper_perfect f N k hc)

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (second clause). Every cohomology module of
`RΓ(𝒫_fac(X/A), 𝒪̂_P)` is finite over `Â`. -/
theorem site_proper_finite [Smooth f] [IsProper f] (hc : G.IsICrystalline) (i : ℤ) :
    Module.Finite (AdicCompletion G.I A)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (AdicCompletion G.I A)) i).obj
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))) := by
  have e := (DerivedCategory.homologyFunctor (ModuleCat.{u} (AdicCompletion G.I A)) i).mapIso
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose
  have := uncompleted_proper_finite f N k hc i
  exact Module.Finite.of_surjective (e.inv.hom)
    ((ConcreteCategory.bijective_of_isIso e.inv).2)

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (third clause). Only finitely many cohomology
modules of `RΓ(𝒫_fac(X/A), 𝒪̂_P)` are nonzero. -/
theorem site_proper_finite_support [Smooth f] [IsProper f] (hc : G.IsICrystalline) :
    {i : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (AdicCompletion G.I A)) i).obj
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)))}.Finite := by
  refine (uncompleted_proper_finite_support f N k hc).subset fun i hi => ?_
  intro hz
  exact hi (((DerivedCategory.homologyFunctor (ModuleCat.{u} (AdicCompletion G.I A)) i).mapIso
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose).isZero_iff.mpr hz)

/-- Paper: Complete Corollary II.3.3.3.4, p. 181 (non-vacuity). The hypotheses of the three clauses
hold jointly over the integral prism `intPrism` (`I = 0`, `Â = ℤ`): the base is normalized and
`I`-crystalline, the identity of `Spec (ℤ/I)` is smooth and proper, and `RΓ(𝒫_fac, 𝒪̂_P)` is
perfect with finitely many nonzero cohomology modules. -/
theorem site_proper_witness :
    ∃ (G : AllOrders.Prism ℤ) (N : AllOrders.Normalized G) (k : AllOrders.Choice),
      G.IsICrystalline ∧
      ∃ f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)),
        Smooth f ∧ IsProper f ∧
        StacksDraft.Perfect.IsPerfect
          (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) ∧
        {i : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{0} (AdicCompletion G.I ℤ)) i).obj
            (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)))}.Finite := by
  have hs : Smooth (𝟙 (Spec (CommRingCat.of (ℤ ⧸ AllOrders.intPrism.I)))) := inferInstance
  have hp : IsProper (𝟙 (Spec (CommRingCat.of (ℤ ⧸ AllOrders.intPrism.I)))) := inferInstance
  exact ⟨AllOrders.intPrism, AllOrders.intNormalized, .all, AllOrders.intPrism_isICrystalline,
    𝟙 _, hs, hp, site_proper_perfect _ _ _ AllOrders.intPrism_isICrystalline,
    site_proper_finite_support _ _ _ AllOrders.intPrism_isICrystalline⟩

end Masullo.ADIV.UncompletedSiteCompletion
